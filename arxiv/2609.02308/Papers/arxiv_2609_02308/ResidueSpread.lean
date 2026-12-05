module

/- Source paper attribution (adapted work): Samuel Korsky, "Affine Copies of Three-Point Patterns
in Sets of Integers", arXiv:2609.02308 (v1, 2026), https://arxiv.org/abs/2609.02308.
Copyright © 2026 Samuel Korsky. Licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/, legal code:
https://creativecommons.org/licenses/by/4.0/legalcode); distributed without warranties
(Section 5 of CC BY 4.0). Adapted into an AI-generated Lean 4 formalization; modified from
the original LaTeX source. No endorsement by the original author is implied. -/

public import Mathlib.Data.ZMod.Defs
public import Papers.arxiv_2609_02308.Basic

import Mathlib.Data.Finset.Sort
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Coprime.Lemmas

/-!
# Residue Class Spread and Positive-Dilation Copy Bounds

Formalization of Section 2.1 (`\label{sec:common}`, `\label{lem:residue-spread}`) and the
residue-class quotient machinery used in Section 3.1 of Samuel Korsky, *Affine Copies of
Three-Point Patterns in Sets of Integers* (`arXiv:2609.02308v1`):

1. **Residue class splitting and quotients**: `residueClass` (`S ∩ (r + qℤ)`), `residueQuot`
   (the translated and scaled residue class `(S ∩ (r + qℤ) - r) / q`), and `residueExcess`
   ($\nu_q(S) = |S| - \max_{r \bmod q} |S \cap (r + q\mathbb{Z})|$), together with
   cardinality, maximizer existence, zero-excess characterization, and coprime quotient
   invariance (`posCopyCount_residueQuot_eq`, `posCopyCount_residueQuot_eq_of_coprime`).
2. **Spread loss function**: `spreadLoss` ($G(s) = s^2/4$ for $s \le 1/2$ and
   $(1 + (2s - 1)^2)/16$ for $s \ge 1/2$), nonnegativity, monotonicity on $[0, \infty)$ and
   $[0, 1]$, evaluation `spreadLoss_one_tenth`, and monotonicity of $X^2 G(\nu / X)$
   (`sq_mul_spreadLoss_div_mono`).
3. **Residue spread bound**: the sharper even-cardinality bound
   (`posCopyCount_le_sub_spreadLoss_even`) and the general bound for all nonempty finite
   `S : Finset ℤ` (`posCopyCount_le_sub_spreadLoss`). Note that the proof requires only
   `0 < a`, `0 < g`, `2 ≤ q`, and `q ∣ g`, without needing `Nat.Coprime a q`.

## Main declarations

* Residue class helpers: `residueClass`, `residueClass_def`, `mem_residueClass_iff`,
  `residueClass_empty`, `residueClass_subset`, `card_residueClass_le`, `disjoint_residueClass`,
  `sum_card_residueClass`, `residueQuot`, `residueQuot_def`, `mem_residueQuot_iff`,
  `residueQuot_empty`, `image_add_mul_residueQuot`, `card_residueQuot`,
  `posCopyCount_residueQuot_eq`, `posCopyCount_residueQuot_eq_of_coprime`, `residueExcess`,
  `residueExcess_def`, `residueExcess_eq_sub_sup'`, `residueExcess_empty`,
  `residueExcess_singleton`, `residueExcess_le_card`, `residueExcess_lt_card`,
  `exists_max_residueClass`, `residueExcess_le_card_sub_residueClass`,
  `residueExcess_eq_zero_iff`.
* Spread loss function: `spreadLoss`, `spreadLoss_def`, `spreadLoss_of_le_half`,
  `spreadLoss_of_half_le`, `spreadLoss_nonneg`, `spreadLoss_le_of_le`, `monotoneOn_spreadLoss`,
  `spreadLoss_one_tenth`, `sq_mul_spreadLoss_div_mono`.
* Residue spread bounds: `posCopyCount_le_sub_spreadLoss_even`, `posCopyCount_le_sub_spreadLoss`,
  `posCopyCount_le_sub_spreadLoss_of_dvd_sub`.

## Source correspondence

Anchored to `_0,1,3__Shifts.tex` (lines 325–496 and 635–705):
* `\label{eq:def-nu-q}`: `residueClass`, `residueExcess`.
* `\label{eq:def-G}`: `spreadLoss`.
* `\label{lem:residue-spread}`, `\label{eq:residue-spread}`: `posCopyCount_le_sub_spreadLoss_even`,
  `posCopyCount_le_sub_spreadLoss`.
* Section 3.1 (`R + q B` residue-class quotient): `residueQuot`, `card_residueQuot`,
  `posCopyCount_residueQuot_eq`, `posCopyCount_residueQuot_eq_of_coprime`.
-/

@[expose] public section

namespace Papers.arxiv_2609_02308

open Finset

/-! ### 1. Residue class splitting and quotients -/

section ResidueClasses

/-- Elements of `S : Finset ℤ` lying in the residue class `r : ZMod q`. -/
def residueClass (S : Finset ℤ) (q : ℕ) (r : ZMod q) : Finset ℤ :=
  S.filter fun x : ℤ ↦ (x : ZMod q) = r

/-- Definitional unfolding of `residueClass`. -/
theorem residueClass_def (S : Finset ℤ) (q : ℕ) (r : ZMod q) :
    residueClass S q r = S.filter fun x : ℤ ↦ (x : ZMod q) = r := rfl

/-- Membership characterization for `residueClass`. -/
@[simp, grind =]
theorem mem_residueClass_iff {S : Finset ℤ} {q : ℕ} {r : ZMod q} {x : ℤ} :
    x ∈ residueClass S q r ↔ x ∈ S ∧ (x : ZMod q) = r := by
  rw [residueClass_def, Finset.mem_filter]

/-- Every residue class of the empty set is empty. -/
@[simp]
theorem residueClass_empty (q : ℕ) (r : ZMod q) : residueClass ∅ q r = ∅ := by
  rw [residueClass_def, Finset.filter_empty]

/-- Each residue class of `S` is a subset of `S`. -/
theorem residueClass_subset (S : Finset ℤ) (q : ℕ) (r : ZMod q) : residueClass S q r ⊆ S :=
  Finset.filter_subset _ _

/-- The cardinality of each residue class of `S` is at most `S.card`. -/
theorem card_residueClass_le (S : Finset ℤ) (q : ℕ) (r : ZMod q) :
    (residueClass S q r).card ≤ S.card :=
  Finset.card_le_card (residueClass_subset S q r)

/-- Distinct residues modulo `q` give disjoint residue classes of `S`. -/
theorem disjoint_residueClass (S : Finset ℤ) (q : ℕ) {r₁ r₂ : ZMod q} (hne : r₁ ≠ r₂) :
    Disjoint (residueClass S q r₁) (residueClass S q r₂) := by
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  rw [mem_residueClass_iff] at hx₁ hx₂
  exact hne (hx₁.2.symm.trans hx₂.2)

/-- The cardinalities of all residue classes of `S` modulo `q` sum to `S.card`
when `[NeZero q]`. -/
theorem sum_card_residueClass (S : Finset ℤ) {q : ℕ} [NeZero q] :
    ∑ r : ZMod q, (residueClass S q r).card = S.card := by
  have hsum :
      ∑ r : ZMod q, (residueClass S q r).card =
        ∑ r : ZMod q, (S.filter fun x : ℤ ↦ (x : ZMod q) = r).card :=
    Finset.sum_congr rfl fun r _ ↦ by rw [residueClass_def]
  rw [hsum, ← Finset.card_eq_sum_card_fiberwise (f := fun x : ℤ ↦ (x : ZMod q))
    (s := S) (t := Finset.univ)]
  intro x _
  exact Finset.mem_univ _

/-- Quotient of the residue class `(r : ZMod q)` of `S` translated by `-r` and divided by `q`. -/
def residueQuot (S : Finset ℤ) (q : ℕ) (r : ℤ) : Finset ℤ :=
  (S.filter fun x : ℤ ↦ (x : ZMod q) = (r : ZMod q)).image fun x ↦ (x - r) / (q : ℤ)

/-- Definitional unfolding of `residueQuot`. -/
theorem residueQuot_def (S : Finset ℤ) (q : ℕ) (r : ℤ) :
    residueQuot S q r =
      (S.filter fun x : ℤ ↦ (x : ZMod q) = (r : ZMod q)).image fun x ↦ (x - r) / (q : ℤ) := rfl

/-- Membership characterization for `residueQuot` when `0 < q`: `y ∈ residueQuot S q r` if and
only if `r + q * y ∈ S`. -/
@[simp, grind =]
theorem mem_residueQuot_iff {S : Finset ℤ} {q : ℕ} (hq : 0 < q) {r y : ℤ} :
    y ∈ residueQuot S q r ↔ r + (q : ℤ) * y ∈ S := by
  have hqZ : (q : ℤ) ≠ 0 := by positivity
  rw [residueQuot_def, Finset.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [Finset.mem_filter] at hx
    have hdvd : (q : ℤ) ∣ x - r :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub r x q).mp hx.2.symm
    have hmul : (q : ℤ) * ((x - r) / (q : ℤ)) = x - r := Int.mul_ediv_cancel' hdvd
    have hEq : r + (q : ℤ) * ((x - r) / (q : ℤ)) = x := by linarith
    rw [hEq]
    exact hx.1
  · intro hmem
    refine ⟨r + (q : ℤ) * y, Finset.mem_filter.mpr ⟨hmem, ?_⟩, ?_⟩
    · rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
      exact ⟨-y, by ring⟩
    · rw [add_sub_cancel_left, Int.mul_ediv_cancel_left y hqZ]

/-- The residue quotient of the empty set is empty. -/
@[simp]
theorem residueQuot_empty (q : ℕ) (r : ℤ) : residueQuot ∅ q r = ∅ := by
  rw [residueQuot_def, Finset.filter_empty, Finset.image_empty]

/-- Reconstructing `residueClass S q (r : ZMod q)` from `residueQuot S q r` via `y ↦ r + q * y`
when `0 < q`. -/
theorem image_add_mul_residueQuot {q : ℕ} (hq : 0 < q) (S : Finset ℤ) (r : ℤ) :
    (residueQuot S q r).image (fun y ↦ r + (q : ℤ) * y) = residueClass S q (r : ZMod q) := by
  ext x
  rw [Finset.mem_image, mem_residueClass_iff]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [mem_residueQuot_iff hq] at hy
    refine ⟨hy, ?_⟩
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
    exact ⟨-y, by ring⟩
  · rintro ⟨hx, hmod⟩
    have hdvd : (q : ℤ) ∣ x - r := (ZMod.intCast_eq_intCast_iff_dvd_sub r x q).mp hmod.symm
    have hmul : (q : ℤ) * ((x - r) / (q : ℤ)) = x - r := Int.mul_ediv_cancel' hdvd
    have hEq : r + (q : ℤ) * ((x - r) / (q : ℤ)) = x := by linarith
    refine ⟨(x - r) / (q : ℤ), (mem_residueQuot_iff hq).mpr ?_, hEq⟩
    rw [hEq]
    exact hx

/-- Cardinality preservation between `residueQuot S q r` and `residueClass S q (r : ZMod q)`
when `0 < q`. -/
theorem card_residueQuot {q : ℕ} (hq : 0 < q) (S : Finset ℤ) (r : ℤ) :
    (residueQuot S q r).card = (residueClass S q (r : ZMod q)).card := by
  have hqZ : (q : ℤ) ≠ 0 := by positivity
  rw [← image_add_mul_residueQuot hq S r, Finset.card_image_of_injective]
  intro y₁ y₂ h
  have hmul : (q : ℤ) * y₁ = (q : ℤ) * y₂ := by linarith
  exact mul_left_cancel₀ hqZ hmul

/-- Positive-dilation copy count invariance when passing from `residueClass S q (r : ZMod q)` to
`residueQuot S q r`, provided `0 < b`, `0 < q`, and `Nat.Coprime a q`. -/
theorem posCopyCount_residueQuot_eq {a b q : ℕ} (hb : 0 < b) (hq : 0 < q)
    (hcop : Nat.Coprime a q) (S : Finset ℤ) (r : ℤ) :
    posCopyCount a b (residueQuot S q r) = posCopyCount a b (residueClass S q (r : ZMod q)) := by
  have hqZ : (0 : ℤ) < (q : ℤ) := Nat.cast_pos.mpr hq
  simp only [posCopyCount_def]
  refine Finset.card_bij (fun p _ ↦ (r + (q : ℤ) * p.1, (q : ℤ) * p.2)) ?_ ?_ ?_
  · rintro ⟨y, d⟩ hp
    rw [mem_posCopyFinset_iff hb] at hp ⊢
    rcases hp with ⟨hd, hy, hya, hyb⟩
    rw [mem_residueQuot_iff hq] at hy hya hyb
    have hr : ∀ k : ℤ, ((r + (q : ℤ) * k : ℤ) : ZMod q) = (r : ZMod q) := fun k ↦ by
      rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
      exact ⟨-k, by ring⟩
    refine ⟨mul_pos hqZ hd, mem_residueClass_iff.mpr ⟨hy, hr y⟩, ?_, ?_⟩
    · have heq : r + (q : ℤ) * y + (a : ℤ) * ((q : ℤ) * d) = r + (q : ℤ) * (y + (a : ℤ) * d) := by
        ring
      rw [heq]
      exact mem_residueClass_iff.mpr ⟨hya, hr _⟩
    · have heq : r + (q : ℤ) * y + (b : ℤ) * ((q : ℤ) * d) = r + (q : ℤ) * (y + (b : ℤ) * d) := by
        ring
      rw [heq]
      exact mem_residueClass_iff.mpr ⟨hyb, hr _⟩
  · rintro ⟨y₁, d₁⟩ _ ⟨y₂, d₂⟩ _ heq
    rcases Prod.mk.inj heq with ⟨hy_eq, hd_eq⟩
    have hy' : (q : ℤ) * y₁ = (q : ℤ) * y₂ := by linarith
    exact Prod.ext (mul_left_cancel₀ hqZ.ne' hy') (mul_left_cancel₀ hqZ.ne' hd_eq)
  · rintro ⟨x, d'⟩ hp
    rw [mem_posCopyFinset_iff hb] at hp
    rcases hp with ⟨hd', hx, hxa, hxb⟩
    rw [mem_residueClass_iff] at hx hxa hxb
    have hx_dvd : (q : ℤ) ∣ x - r :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub r x q).mp hx.2.symm
    have hxa_dvd : (q : ℤ) ∣ x + (a : ℤ) * d' - r :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub r (x + (a : ℤ) * d') q).mp hxa.2.symm
    have had_dvd : (q : ℤ) ∣ (a : ℤ) * d' := by
      have heq : (a : ℤ) * d' = (x + (a : ℤ) * d' - r) - (x - r) := by ring
      rw [heq]
      exact dvd_sub hxa_dvd hx_dvd
    obtain ⟨d, hd_eq⟩ := hcop.symm.isCoprime.dvd_of_dvd_mul_left had_dvd
    have hd_pos : 0 < d := by nlinarith
    set y : ℤ := (x - r) / (q : ℤ)
    have hy_eq : x = r + (q : ℤ) * y := by
      have hmul : (q : ℤ) * y = x - r := Int.mul_ediv_cancel' hx_dvd
      linarith
    refine ⟨(y, d), ?_, Prod.ext hy_eq.symm hd_eq.symm⟩
    rw [mem_posCopyFinset_iff hb]
    refine ⟨hd_pos, (mem_residueQuot_iff hq).mpr (hy_eq ▸ hx.1), ?_, ?_⟩
    · rw [mem_residueQuot_iff hq]
      have heq : r + (q : ℤ) * (y + (a : ℤ) * d) = x + (a : ℤ) * d' := by
        rw [hy_eq, hd_eq]; ring
      exact heq ▸ hxa.1
    · rw [mem_residueQuot_iff hq]
      have heq : r + (q : ℤ) * (y + (b : ℤ) * d) = x + (b : ℤ) * d' := by
        rw [hy_eq, hd_eq]; ring
      exact heq ▸ hxb.1

/-- Positive-dilation copy count invariance when passing from `residueClass S q (r : ZMod q)` to
`residueQuot S q r`, provided `0 < b`, `0 < q`, and `Nat.Coprime a b`. -/
theorem posCopyCount_residueQuot_eq_of_coprime {a b q : ℕ} (hb : 0 < b) (hq : 0 < q)
    (hcop : Nat.Coprime a b) (S : Finset ℤ) (r : ℤ) :
    posCopyCount a b (residueQuot S q r) = posCopyCount a b (residueClass S q (r : ZMod q)) := by
  rw [← image_add_mul_residueQuot hq S r]
  have himg :
      (residueQuot S q r).image (fun y ↦ r + (q : ℤ) * y) =
        ((residueQuot S q r).image ((q : ℤ) * ·)).image (· + r) := by
    rw [Finset.image_image]
    refine Finset.image_congr fun y _ ↦ ?_
    dsimp only [Function.comp_apply]
    ring
  rw [himg, posCopyCount_translate, posCopyCount_mul_pos hb hcop _ hq]

/-- Number `ν_q(S)` of elements of `S : Finset ℤ` outside a largest residue class modulo `q`
(returning `0` when `q = 0`). -/
def residueExcess (S : Finset ℤ) (q : ℕ) : ℕ :=
  if h : 0 < q then
    have : NeZero q := ⟨Nat.ne_of_gt h⟩
    S.card - Finset.univ.sup' Finset.univ_nonempty fun r : ZMod q ↦ (residueClass S q r).card
  else 0

/-- Definitional unfolding of `residueExcess`. -/
theorem residueExcess_def (S : Finset ℤ) (q : ℕ) :
    residueExcess S q =
      if h : 0 < q then
        have : NeZero q := ⟨Nat.ne_of_gt h⟩
        S.card - Finset.univ.sup' Finset.univ_nonempty fun r : ZMod q ↦ (residueClass S q r).card
      else 0 := rfl

/-- Evaluation of `residueExcess` as `S.card - sup'` under `[NeZero q]`. -/
theorem residueExcess_eq_sub_sup' (S : Finset ℤ) {q : ℕ} [NeZero q] :
    residueExcess S q =
      S.card - Finset.univ.sup' Finset.univ_nonempty
        fun r : ZMod q ↦ (residueClass S q r).card := by
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  rw [residueExcess_def]
  split_ifs
  rfl

/-- The residue excess of the empty set is `0`. -/
@[simp]
theorem residueExcess_empty (q : ℕ) : residueExcess ∅ q = 0 := by
  rw [residueExcess_def]
  split_ifs <;> simp

/-- The residue excess of a singleton `{x}` is `0`. -/
@[simp]
theorem residueExcess_singleton (x : ℤ) (q : ℕ) : residueExcess {x} q = 0 := by
  by_cases hq : 0 < q
  · have : NeZero q := ⟨Nat.ne_of_gt hq⟩
    rw [residueExcess_eq_sub_sup']
    have hsup :
        1 ≤ Finset.univ.sup' Finset.univ_nonempty
          fun r : ZMod q ↦ (residueClass {x} q r).card := by
      have hx : (residueClass {x} q (x : ZMod q)).card = 1 := by
        have heq : residueClass {x} q (x : ZMod q) = {x} := by
          ext y
          simp only [mem_residueClass_iff, Finset.mem_singleton]
          exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ rfl⟩⟩
        rw [heq, Finset.card_singleton]
      calc
        1 = (residueClass {x} q (x : ZMod q)).card := hx.symm
        _ ≤ _ := Finset.le_sup' (f := fun r : ZMod q ↦ (residueClass {x} q r).card)
          (Finset.mem_univ (x : ZMod q))
    rw [Finset.card_singleton]
    omega
  · rw [residueExcess_def]
    split_ifs
    rfl

/-- The residue excess `residueExcess S q` never exceeds `S.card`. -/
theorem residueExcess_le_card (S : Finset ℤ) (q : ℕ) : residueExcess S q ≤ S.card := by
  by_cases hq : 0 < q
  · have : NeZero q := ⟨Nat.ne_of_gt hq⟩
    rw [residueExcess_eq_sub_sup']
    omega
  · rw [residueExcess_def]
    split_ifs
    omega

/-- When `0 < q` and `S.Nonempty`, `residueExcess S q < S.card`. -/
theorem residueExcess_lt_card {S : Finset ℤ} (hS : S.Nonempty) {q : ℕ} (hq : 0 < q) :
    residueExcess S q < S.card := by
  have : NeZero q := ⟨Nat.ne_of_gt hq⟩
  rw [residueExcess_eq_sub_sup']
  obtain ⟨x, hx⟩ := hS
  have h1 : 1 ≤ (residueClass S q (x : ZMod q)).card :=
    Finset.card_pos.mpr ⟨x, mem_residueClass_iff.mpr ⟨hx, rfl⟩⟩
  have hle : (residueClass S q (x : ZMod q)).card ≤ S.card :=
    card_residueClass_le S q (x : ZMod q)
  have hsup :
      1 ≤ Finset.univ.sup' Finset.univ_nonempty fun r : ZMod q ↦ (residueClass S q r).card :=
    h1.trans (Finset.le_sup' (f := fun r : ZMod q ↦ (residueClass S q r).card) (Finset.mem_univ _))
  omega

/-- Existence of a largest residue class modulo `q > 0`, realizing `residueExcess S q`. -/
theorem exists_max_residueClass (S : Finset ℤ) {q : ℕ} (hq : 0 < q) :
    ∃ r : ZMod q,
      (∀ s : ZMod q, (residueClass S q s).card ≤ (residueClass S q r).card) ∧
      residueExcess S q = S.card - (residueClass S q r).card := by
  have : NeZero q := ⟨Nat.ne_of_gt hq⟩
  obtain ⟨r, _, hr⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    fun s : ZMod q ↦ (residueClass S q s).card
  refine ⟨r, fun s ↦ ?_, ?_⟩
  · rw [← hr]
    exact Finset.le_sup' (f := fun t : ZMod q ↦ (residueClass S q t).card) (Finset.mem_univ s)
  · rw [residueExcess_eq_sub_sup', hr]

/-- For every `r : ZMod q` when `0 < q`,
`residueExcess S q ≤ S.card - (residueClass S q r).card`. -/
theorem residueExcess_le_card_sub_residueClass (S : Finset ℤ) {q : ℕ} (hq : 0 < q) (r : ZMod q) :
    residueExcess S q ≤ S.card - (residueClass S q r).card := by
  have : NeZero q := ⟨Nat.ne_of_gt hq⟩
  rw [residueExcess_eq_sub_sup']
  have hle :
      (residueClass S q r).card ≤
        Finset.univ.sup' Finset.univ_nonempty fun s : ZMod q ↦ (residueClass S q s).card :=
    Finset.le_sup' (f := fun s : ZMod q ↦ (residueClass S q s).card) (Finset.mem_univ r)
  omega

/-- Zero residue excess characterizes sets `S` contained in a single residue class modulo `q`. -/
theorem residueExcess_eq_zero_iff {S : Finset ℤ} {q : ℕ} (hq : 1 ≤ q) (hS : S.Nonempty) :
    residueExcess S q = 0 ↔ ∃ r : ZMod q, ∀ x ∈ S, (x : ZMod q) = r := by
  have hq0 : 0 < q := by omega
  constructor
  · intro hzero
    obtain ⟨r, _, hr_eq⟩ := exists_max_residueClass S hq0
    rw [hzero] at hr_eq
    have hcard_le : S.card ≤ (residueClass S q r).card := by omega
    have hsub : residueClass S q r = S :=
      Finset.eq_of_subset_of_card_le (residueClass_subset S q r) hcard_le
    obtain ⟨x₀, hx₀⟩ := hS
    have hx₀_mod : (x₀ : ZMod q) = r := by
      rw [← hsub, mem_residueClass_iff] at hx₀
      exact hx₀.2
    refine ⟨(x₀ : ZMod q), fun x hx ↦ ?_⟩
    rw [← hsub, mem_residueClass_iff] at hx
    exact hx.2.trans hx₀_mod.symm
  · rintro ⟨r, hr⟩
    have hle := residueExcess_le_card_sub_residueClass S hq0 r
    have hsub : S ⊆ residueClass S q r := fun x hx ↦ mem_residueClass_iff.mpr ⟨hx, hr x hx⟩
    have hcard_le : S.card ≤ (residueClass S q r).card := Finset.card_le_card hsub
    omega

end ResidueClasses

/-! ### 2. Spread loss function -/

section SpreadLoss

/-- Piecewise quadratic spread loss `G(s)`:
`s^2 / 4` for `s ≤ 1 / 2`, and `(1 + (2 * s - 1)^2) / 16` for `s > 1 / 2`. -/
noncomputable def spreadLoss (s : ℝ) : ℝ :=
  if s ≤ 1 / 2 then s ^ 2 / 4 else (1 + (2 * s - 1) ^ 2) / 16

/-- Definitional unfolding of `spreadLoss`. -/
theorem spreadLoss_def (s : ℝ) :
    spreadLoss s = if s ≤ 1 / 2 then s ^ 2 / 4 else (1 + (2 * s - 1) ^ 2) / 16 := rfl

/-- Evaluation of `spreadLoss` on the lower branch `s ≤ 1 / 2`. -/
theorem spreadLoss_of_le_half {s : ℝ} (hs : s ≤ 1 / 2) : spreadLoss s = s ^ 2 / 4 := by
  rw [spreadLoss_def]
  split_ifs
  rfl

/-- Evaluation of `spreadLoss` on the upper branch `1 / 2 ≤ s`. -/
theorem spreadLoss_of_half_le {s : ℝ} (hs : 1 / 2 ≤ s) :
    spreadLoss s = (1 + (2 * s - 1) ^ 2) / 16 := by
  rw [spreadLoss_def]
  split_ifs with h
  · have heq : s = 1 / 2 := le_antisymm h hs
    rw [heq]
    norm_num
  · rfl

/-- `spreadLoss s` is nonnegative for every `s : ℝ`. -/
theorem spreadLoss_nonneg (s : ℝ) : 0 ≤ spreadLoss s := by
  rw [spreadLoss_def]
  split_ifs <;> positivity

/-- Monotonicity of `spreadLoss` on `[0, ∞)`: if `0 ≤ s₁ ≤ s₂`, then
`spreadLoss s₁ ≤ spreadLoss s₂`. -/
theorem spreadLoss_le_of_le {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hle : s₁ ≤ s₂) :
    spreadLoss s₁ ≤ spreadLoss s₂ := by
  rcases le_or_gt s₂ (1 / 2) with hs₂ | hs₂
  · rw [spreadLoss_of_le_half (hle.trans hs₂), spreadLoss_of_le_half hs₂]
    nlinarith
  · rcases le_or_gt s₁ (1 / 2) with hs₁' | hs₁'
    · rw [spreadLoss_of_le_half hs₁', spreadLoss_of_half_le hs₂.le]
      have h1 : s₁ ^ 2 / 4 ≤ (1 / 2 : ℝ) ^ 2 / 4 := by nlinarith
      have h2 : (1 / 2 : ℝ) ^ 2 / 4 ≤ (1 + (2 * s₂ - 1) ^ 2) / 16 := by
        nlinarith [sq_nonneg (2 * s₂ - 1)]
      exact h1.trans h2
    · rw [spreadLoss_of_half_le hs₁'.le, spreadLoss_of_half_le hs₂.le]
      have hnonneg : 0 ≤ 2 * s₁ - 1 := by linarith
      nlinarith

/-- `spreadLoss` is monotone on `[0, 1]`. -/
theorem monotoneOn_spreadLoss : MonotoneOn spreadLoss (Set.Icc 0 1) :=
  fun _ hs₁ _ _ hle ↦ spreadLoss_le_of_le hs₁.1 hle

/-- Exact value of `spreadLoss` at `1 / 10`: `spreadLoss (1 / 10) = 1 / 400`. -/
theorem spreadLoss_one_tenth : spreadLoss (1 / 10 : ℝ) = 1 / 400 := by
  rw [spreadLoss_of_le_half (by norm_num)]
  norm_num

/-- Monotonicity of `X ↦ X^2 * spreadLoss (ν / X)` for `X ≥ ν ≥ 0` and `X > 0`. -/
theorem sq_mul_spreadLoss_div_mono {ν X₁ X₂ : ℝ} (hν : 0 ≤ ν) (hνX₁ : ν ≤ X₁) (hX : X₁ ≤ X₂)
    (hX₁ : 0 < X₁) :
    X₁ ^ 2 * spreadLoss (ν / X₁) ≤ X₂ ^ 2 * spreadLoss (ν / X₂) := by
  have hX₂ : 0 < X₂ := lt_of_lt_of_le hX₁ hX
  have hlower : ∀ {X : ℝ}, 0 < X → 2 * ν ≤ X → X ^ 2 * spreadLoss (ν / X) = ν ^ 2 / 4 := by
    intro X hXp h2
    rw [spreadLoss_of_le_half ((div_le_iff₀ hXp).mpr (by linarith))]
    field_simp [hXp.ne']
  have hupper : ∀ {X : ℝ}, 0 < X → X ≤ 2 * ν →
      X ^ 2 * spreadLoss (ν / X) = ((X - ν) ^ 2 + ν ^ 2) / 8 := by
    intro X hXp h2
    rw [spreadLoss_of_half_le ((le_div_iff₀ hXp).mpr (by linarith))]
    field_simp [hXp.ne']
    ring
  rcases le_or_gt (2 * ν) X₁ with h1 | h1
  · rw [hlower hX₁ h1, hlower hX₂ (h1.trans hX)]
  · rcases le_or_gt (2 * ν) X₂ with h2 | h2
    · rw [hupper hX₁ h1.le, hlower hX₂ h2]
      have hsq : (X₁ - ν) ^ 2 ≤ ν ^ 2 := by nlinarith
      linarith
    · rw [hupper hX₁ h1.le, hupper hX₂ h2.le]
      have hsq : (X₁ - ν) ^ 2 ≤ (X₂ - ν) ^ 2 := by nlinarith
      linarith

end SpreadLoss

/-! ### 3. Residue spread bound (Lemma 2.1) -/

section ResidueSpread

private lemma card_filter_lt_orderEmbOfFin {A : Finset ℤ} {n : ℕ} (hn : A.card = n)
    (u : Fin n ↪o ℤ) (hu : u = A.orderEmbOfFin hn) (i : Fin n) :
    (A.filter (· < u i)).card = i.val := by
  subst hu
  rw [← Finset.card_range i.val]
  symm
  refine Finset.card_bij (fun k hk ↦ A.orderEmbOfFin hn ⟨k, by
    rw [Finset.mem_range] at hk; omega⟩) ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_range] at hk
    exact Finset.mem_filter.mpr
      ⟨Finset.orderEmbOfFin_mem A hn _,
        (A.orderEmbOfFin hn).strictMono (Fin.mk_lt_mk.mpr hk)⟩
  · intro k₁ hk₁ k₂ hk₂ heq
    have hfin := (A.orderEmbOfFin hn).injective heq
    simpa using congrArg Fin.val hfin
  · intro x hx
    rw [Finset.mem_filter] at hx
    have hmem : x ∈ Set.range (A.orderEmbOfFin hn) := by
      rw [Finset.range_orderEmbOfFin]
      exact hx.1
    obtain ⟨j, rfl⟩ := hmem
    have hj : j < i := (A.orderEmbOfFin hn).lt_iff_lt.mp hx.2
    exact ⟨j.val, Finset.mem_range.mpr hj, rfl⟩

private lemma card_filter_gt_orderEmbOfFin {A : Finset ℤ} {n : ℕ} (hn : A.card = n)
    (u : Fin n ↪o ℤ) (hu : u = A.orderEmbOfFin hn) (i : Fin n) :
    (A.filter (u i < ·)).card = n - 1 - i.val := by
  subst hu
  rw [← Finset.card_range (n - 1 - i.val)]
  symm
  refine Finset.card_bij (fun k hk ↦ A.orderEmbOfFin hn ⟨i.val + 1 + k, by
    rw [Finset.mem_range] at hk; omega⟩) ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_range] at hk
    exact Finset.mem_filter.mpr
      ⟨Finset.orderEmbOfFin_mem A hn _,
        (A.orderEmbOfFin hn).strictMono (Fin.mk_lt_mk.mpr (by omega))⟩
  · intro k₁ hk₁ k₂ hk₂ heq
    have hfin := (A.orderEmbOfFin hn).injective heq
    have hval := congrArg Fin.val hfin
    dsimp only at hval
    omega
  · intro x hx
    rw [Finset.mem_filter] at hx
    have hmem : x ∈ Set.range (A.orderEmbOfFin hn) := by
      rw [Finset.range_orderEmbOfFin]
      exact hx.1
    obtain ⟨j, rfl⟩ := hmem
    have hij : i < j := (A.orderEmbOfFin hn).lt_iff_lt.mp hx.2
    refine ⟨j.val - (i.val + 1), Finset.mem_range.mpr (by omega), ?_⟩
    congr 1
    exact Fin.ext (by dsimp only; omega)

private lemma card_filter_ne_eq_two_mul_lt (A : Finset ℤ) (P : ℤ → ℤ → Prop) [DecidableRel P]
    (hPsym : ∀ x y, P x y → P y x) :
    ((A ×ˢ A).filter fun p ↦ p.1 ≠ p.2 ∧ P p.1 p.2).card =
      ((A ×ˢ A).filter fun p ↦ p.1 < p.2 ∧ P p.1 p.2).card * 2 := by
  have hsplit :
      ((A ×ˢ A).filter fun p ↦ p.1 ≠ p.2 ∧ P p.1 p.2).card =
        ((A ×ˢ A).filter fun p ↦ p.1 < p.2 ∧ P p.1 p.2).card +
          ((A ×ˢ A).filter fun p ↦ p.2 < p.1 ∧ P p.1 p.2).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_union]
      constructor
      · rintro ⟨hxy, hne, hP⟩
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Or.inl ⟨hxy, hlt, hP⟩
        · exact Or.inr ⟨hxy, hgt, hP⟩
      · rintro (⟨hxy, hlt, hP⟩ | ⟨hxy, hgt, hP⟩)
        · exact ⟨hxy, hlt.ne, hP⟩
        · exact ⟨hxy, hgt.ne', hP⟩
    · rw [Finset.disjoint_left]
      rintro ⟨x, y⟩ h1 h2
      rw [Finset.mem_filter] at h1 h2
      omega
  have hswap :
      ((A ×ˢ A).filter fun p ↦ p.2 < p.1 ∧ P p.1 p.2).card =
        ((A ×ˢ A).filter fun p ↦ p.1 < p.2 ∧ P p.1 p.2).card := by
    refine Finset.card_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_
    · rintro ⟨x, y⟩ hp
      rw [Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.1, hPsym x y hp.2.2⟩
    · rintro ⟨x₁, y₁⟩ _ ⟨x₂, y₂⟩ _ heq
      rcases Prod.mk.inj heq with ⟨hy, hx⟩
      exact Prod.ext hx hy
    · rintro ⟨x, y⟩ hq
      rw [Finset.mem_filter, Finset.mem_product] at hq
      exact ⟨(y, x),
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hq.1.2, hq.1.1⟩, hq.2.1, hPsym x y hq.2.2⟩,
        rfl⟩
  omega

private lemma card_lt_pairs (A : Finset ℤ) :
    ((A ×ˢ A).filter fun p ↦ p.1 < p.2).card * 2 = A.card * (A.card - 1) := by
  have hdiag : ((A ×ˢ A).filter fun p ↦ p.1 = p.2).card = A.card := by
    symm
    refine Finset.card_bij (fun x _ ↦ (x, x)) ?_ ?_ ?_
    · intro x hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hx⟩, rfl⟩
    · intro _ _ _ _ heq
      exact (Prod.mk.inj heq).1
    · rintro ⟨x, y⟩ hxy
      rw [Finset.mem_filter, Finset.mem_product] at hxy
      exact ⟨x, hxy.1.1, Prod.ext rfl hxy.2⟩
  have hne : ((A ×ˢ A).filter fun p ↦ p.1 ≠ p.2).card = A.card * (A.card - 1) := by
    have hsum := Finset.card_filter_add_card_filter_not (s := A ×ˢ A) (p := fun p ↦ p.1 = p.2)
    rw [hdiag, Finset.card_product] at hsum
    have hmul : A.card * A.card = A.card * (A.card - 1) + A.card := by
      cases hc : A.card with
      | zero => simp
      | succ k => simp [Nat.mul_succ]
    linarith
  have hsym := card_filter_ne_eq_two_mul_lt A (fun _ _ ↦ True) (fun _ _ _ ↦ trivial)
  have heq1 : (A ×ˢ A).filter (fun p ↦ p.1 ≠ p.2 ∧ True) = (A ×ˢ A).filter (fun p ↦ p.1 ≠ p.2) := by
    ext p; simp
  have heq2 : (A ×ˢ A).filter (fun p ↦ p.1 < p.2 ∧ True) = (A ×ˢ A).filter (fun p ↦ p.1 < p.2) := by
    ext p; simp
  rw [heq1, heq2] at hsym
  linarith

private lemma sum_sq_le_sq_sum_nat {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    ∑ i ∈ s, f i ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_sq]
    have h1 : f a ^ 2 + ∑ x ∈ s, f x ^ 2 ≤ f a ^ 2 + (∑ x ∈ s, f x) ^ 2 :=
      Nat.add_le_add_left ih _
    omega

private lemma card_lt_ne_mod_pairs (U : Finset ℤ) {q : ℕ} [NeZero q] :
    ((U ×ˢ U).filter fun p ↦ p.1 < p.2 ∧ (p.1 : ZMod q) ≠ (p.2 : ZMod q)).card * 2 +
      ∑ r : ZMod q, (residueClass U q r).card ^ 2 = U.card ^ 2 := by
  have heq_mod :
      ((U ×ˢ U).filter fun p ↦ (p.1 : ZMod q) = (p.2 : ZMod q)).card =
        ∑ r : ZMod q, (residueClass U q r).card ^ 2 := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun p : ℤ × ℤ ↦ (p.1 : ZMod q))
      (s := (U ×ˢ U).filter fun p ↦ (p.1 : ZMod q) = (p.2 : ZMod q)) (t := Finset.univ)]
    · refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [sq, ← Finset.card_product]
      congr 1
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_product, mem_residueClass_iff]
      constructor
      · rintro ⟨⟨⟨hx, hy⟩, hxy⟩, hxr⟩
        exact ⟨⟨hx, hxr⟩, ⟨hy, hxy.symm.trans hxr⟩⟩
      · rintro ⟨⟨hx, hxr⟩, ⟨hy, hyr⟩⟩
        exact ⟨⟨⟨hx, hy⟩, hxr.trans hyr.symm⟩, hxr⟩
    · intro p _
      exact Finset.mem_univ _
  have hsum_mod :
      ((U ×ˢ U).filter fun p ↦ (p.1 : ZMod q) ≠ (p.2 : ZMod q)).card +
        ∑ r : ZMod q, (residueClass U q r).card ^ 2 = U.card ^ 2 := by
    have hsum := Finset.card_filter_add_card_filter_not (s := U ×ˢ U)
      (p := fun p ↦ (p.1 : ZMod q) = (p.2 : ZMod q))
    simp only [ne_eq]
    rw [heq_mod, Finset.card_product, ← sq, add_comm] at hsum
    exact hsum
  have hsym := card_filter_ne_eq_two_mul_lt U (fun x y ↦ (x : ZMod q) ≠ (y : ZMod q))
    (fun _ _ h ↦ h.symm)
  have heq :
      (U ×ˢ U).filter (fun p ↦ p.1 ≠ p.2 ∧ (p.1 : ZMod q) ≠ (p.2 : ZMod q)) =
        (U ×ˢ U).filter (fun p ↦ (p.1 : ZMod q) ≠ (p.2 : ZMod q)) := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_product]
    exact ⟨fun ⟨hxy, _, hmod⟩ ↦ ⟨hxy, hmod⟩, fun ⟨hxy, hmod⟩ ↦ ⟨hxy, fun h ↦ hmod (h ▸ rfl), hmod⟩⟩
  rw [heq] at hsym
  omega

private lemma upper_pair_loss_bound (U : Finset ℤ) {q : ℕ} [NeZero q] (r₀ : ZMod q)
    (hr₀ : ∀ s : ZMod q, (residueClass U q s).card ≤ (residueClass U q r₀).card) :
    let σ : ℝ := (U.filter fun x : ℤ ↦ (x : ZMod q) ≠ r₀).card
    let D_U : ℝ := ((U ×ˢ U).filter fun p ↦ p.1 < p.2 ∧ (p.1 : ZMod q) ≠ (p.2 : ZMod q)).card
    (σ ≤ (U.card : ℝ) / 2 → σ * ((U.card : ℝ) - σ) ≤ D_U) ∧
      ((U.card : ℝ) / 2 ≤ σ → (U.card : ℝ) * σ / 2 ≤ D_U) := by
  set mN := U.card
  set u₀ := (residueClass U q r₀).card
  set σN := (U.filter fun x : ℤ ↦ (x : ZMod q) ≠ r₀).card
  set DN := ((U ×ˢ U).filter fun p ↦ p.1 < p.2 ∧ (p.1 : ZMod q) ≠ (p.2 : ZMod q)).card
  have hpart : u₀ + σN = mN := by
    simpa [u₀, σN, mN, residueClass_def] using
      Finset.card_filter_add_card_filter_not (s := U) (p := fun x : ℤ ↦ (x : ZMod q) = r₀)
  have hsum_all : ∑ r : ZMod q, (residueClass U q r).card = mN :=
    sum_card_residueClass U
  have hsum_erase : ∑ r ∈ Finset.univ.erase r₀, (residueClass U q r).card = σN := by
    have hsplit := Finset.add_sum_erase Finset.univ (fun r : ZMod q ↦ (residueClass U q r).card)
      (Finset.mem_univ r₀)
    omega
  have hsum_sq_split :
      ∑ r : ZMod q, (residueClass U q r).card ^ 2 =
        u₀ ^ 2 + ∑ r ∈ Finset.univ.erase r₀, (residueClass U q r).card ^ 2 := by
    symm
    exact Finset.add_sum_erase Finset.univ (fun r : ZMod q ↦ (residueClass U q r).card ^ 2)
      (Finset.mem_univ r₀)
  have hDN_eq : DN * 2 + ∑ r : ZMod q, (residueClass U q r).card ^ 2 = mN ^ 2 :=
    card_lt_ne_mod_pairs U
  have hDN_real : (2 : ℝ) * (DN : ℝ) =
      (mN : ℝ) ^ 2 - ((∑ r : ZMod q, (residueClass U q r).card ^ 2 : ℕ) : ℝ) := by
    have h1 : ((DN * 2 + ∑ r : ZMod q, (residueClass U q r).card ^ 2 : ℕ) : ℝ) =
        ((mN ^ 2 : ℕ) : ℝ) := congrArg Nat.cast hDN_eq
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow] at h1
    linarith
  have hu₀_real : (u₀ : ℝ) = (mN : ℝ) - (σN : ℝ) := by
    have : (u₀ : ℝ) + (σN : ℝ) = (mN : ℝ) := by exact_mod_cast hpart
    linarith
  dsimp only
  constructor
  · intro _
    have hrest : ∑ r ∈ Finset.univ.erase r₀, (residueClass U q r).card ^ 2 ≤ σN ^ 2 := by
      calc
        ∑ r ∈ Finset.univ.erase r₀, (residueClass U q r).card ^ 2
            ≤ (∑ r ∈ Finset.univ.erase r₀, (residueClass U q r).card) ^ 2 :=
              sum_sq_le_sq_sum_nat _ _
        _ = σN ^ 2 := by rw [hsum_erase]
    have hsum_ub : ∑ r : ZMod q, (residueClass U q r).card ^ 2 ≤ u₀ ^ 2 + σN ^ 2 := by
      rw [hsum_sq_split]
      omega
    have hsum_ubR :
        ((∑ r : ZMod q, (residueClass U q r).card ^ 2 : ℕ) : ℝ) ≤ (u₀ : ℝ) ^ 2 + (σN : ℝ) ^ 2 := by
      exact_mod_cast hsum_ub
    rw [hu₀_real] at hsum_ubR
    nlinarith
  · intro _
    have hsum_ub : ∑ r : ZMod q, (residueClass U q r).card ^ 2 ≤ u₀ * mN := by
      calc
        ∑ r : ZMod q, (residueClass U q r).card ^ 2
            = ∑ r : ZMod q, (residueClass U q r).card * (residueClass U q r).card := by
              refine Finset.sum_congr rfl fun r _ ↦ sq _
        _ ≤ ∑ r : ZMod q, u₀ * (residueClass U q r).card := by
            refine Finset.sum_le_sum fun r _ ↦ Nat.mul_le_mul_right _ (hr₀ r)
        _ = u₀ * ∑ r : ZMod q, (residueClass U q r).card := by rw [← Finset.mul_sum]
        _ = u₀ * mN := by rw [hsum_all]
    have hsum_ubR :
        ((∑ r : ZMod q, (residueClass U q r).card ^ 2 : ℕ) : ℝ) ≤ (u₀ : ℝ) * (mN : ℝ) := by
      exact_mod_cast hsum_ub
    rw [hu₀_real] at hsum_ubR
    nlinarith

private lemma sum_sub_two_mul_aux : ∀ d : ℕ, ∑ k ∈ Finset.range d, ((d - 1) - 2 * k) = d ^ 2 / 4
  | 0 => by simp
  | 1 => by simp
  | d + 2 => by
    rw [Finset.sum_range_succ']
    have h0 : (d + 2 - 1) - 2 * 0 = d + 1 := by omega
    rw [h0, Finset.sum_range_succ]
    have hlast : (d + 2 - 1) - 2 * (d + 1) = 0 := by omega
    have hshift :
        ∑ k ∈ Finset.range d, ((d + 2 - 1) - 2 * (k + 1)) =
          ∑ k ∈ Finset.range d, ((d - 1) - 2 * k) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      omega
    rw [hlast, add_zero, hshift, sum_sub_two_mul_aux d]
    have hid : (d + 2) ^ 2 = d ^ 2 + 4 * (d + 1) := by ring
    have hdiv : (d + 2) ^ 2 / 4 = d ^ 2 / 4 + (d + 1) := by
      rw [hid, Nat.add_mul_div_left _ _ (by decide)]
    omega

private lemma sum_rank_deficit (ℓ σ : ℕ) :
    ∑ i ∈ Finset.range ℓ, (i - (ℓ - 1 - i + σ)) = (ℓ - σ) ^ 2 / 4 := by
  by_cases hle : ℓ ≤ σ
  · have hsub : ℓ - σ = 0 := Nat.sub_eq_zero_of_le hle
    rw [hsub, zero_pow (by decide), Nat.zero_div]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    omega
  · have hlt : σ < ℓ := Nat.lt_of_not_le hle
    set d := ℓ - σ
    have hd_pos : 1 ≤ d := by omega
    have hd_le : d ≤ ℓ := Nat.sub_le ℓ σ
    have href :
        ∑ i ∈ Finset.range ℓ, (i - (ℓ - 1 - i + σ)) =
          ∑ k ∈ Finset.range ℓ, ((ℓ - 1 - k) - (k + σ)) := by
      refine Finset.sum_bij (fun i _ ↦ ℓ - 1 - i) ?_ ?_ ?_ ?_
      · intro i hi
        rw [Finset.mem_range] at hi ⊢
        omega
      · intro i₁ hi₁ i₂ hi₂ heq
        rw [Finset.mem_range] at hi₁ hi₂
        omega
      · intro k hk
        rw [Finset.mem_range] at hk
        exact ⟨ℓ - 1 - k, Finset.mem_range.mpr (by omega), by omega⟩
      · intro i hi
        rw [Finset.mem_range] at hi
        have hsub : ℓ - 1 - (ℓ - 1 - i) = i := by omega
        rw [hsub]
    rw [href]
    have hcongr :
        ∑ k ∈ Finset.range ℓ, ((ℓ - 1 - k) - (k + σ)) =
          ∑ k ∈ Finset.range ℓ, ((d - 1) - 2 * k) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      omega
    rw [hcongr]
    have hsplit := Finset.sum_range_add (fun k ↦ (d - 1) - 2 * k) d (ℓ - d)
    rw [Nat.add_sub_cancel' hd_le] at hsplit
    have htail : ∑ x ∈ Finset.range (ℓ - d), ((d - 1) - 2 * (d + x)) = 0 := by
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      omega
    rw [hsplit, htail, add_zero]
    exact sum_sub_two_mul_aux d

private lemma lower_pair_copy_le_rank_tail {a g q ℓ : ℕ} (hg : 0 < g) (hqg : q ∣ g)
    {L U S : Finset ℤ} (hSU : L ∪ U = S) {C_L : Finset (ℤ × ℤ)}
    (hCL_sub : C_L ⊆ posCopyFinset a (a + g) S) (r₀ : ZMod q)
    (hℓ : (L.filter fun y : ℤ ↦ (y : ZMod q) ≠ r₀).card = ℓ)
    (v : Fin ℓ ↪o ℤ)
    (hv_mem : v = (L.filter fun y : ℤ ↦ (y : ZMod q) ≠ r₀).orderEmbOfFin hℓ)
    (i : Fin ℓ) :
    let U_ne := U.filter fun y : ℤ ↦ (y : ZMod q) ≠ r₀
    (C_L.filter fun p ↦ p.1 + (a : ℤ) * p.2 = v i).card ≤ ℓ - 1 - i.1 + U_ne.card := by
  have hb : 0 < a + g := by omega
  set L_ne := L.filter fun y : ℤ ↦ (y : ZMod q) ≠ r₀
  set U_ne := U.filter fun y : ℤ ↦ (y : ZMod q) ≠ r₀
  set S_ne := S.filter fun y : ℤ ↦ (y : ZMod q) ≠ r₀
  have hS_ne_sub : S_ne ⊆ L_ne ∪ U_ne := by
    intro w hw
    rw [Finset.mem_filter, ← hSU, Finset.mem_union] at hw
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    rcases hw with ⟨hwL | hwU, hwmod⟩
    · exact Or.inl ⟨hwL, hwmod⟩
    · exact Or.inr ⟨hwU, hwmod⟩
  have hvi_ne : v i ∈ L_ne := by
    rw [hv_mem]; exact Finset.orderEmbOfFin_mem L_ne hℓ i
  have hvi_mod : ((v i : ℤ) : ZMod q) ≠ r₀ := (Finset.mem_filter.mp hvi_ne).2
  have hinj : (C_L.filter fun p ↦ p.1 + (a : ℤ) * p.2 = v i).card ≤
      (S_ne.filter (v i < ·)).card := by
    refine Finset.card_le_card_of_injOn (fun p ↦ p.1 + ((a + g : ℕ) : ℤ) * p.2) ?_ ?_
    · rintro ⟨x, d⟩ hp
      simp only [Finset.mem_coe, Finset.mem_filter] at hp ⊢
      have hmem := (mem_posCopyFinset_iff hb).mp (hCL_sub hp.1)
      have hgZ : (0 : ℤ) < (g : ℤ) := Nat.cast_pos.mpr hg
      have hlt : v i < x + ((a + g : ℕ) : ℤ) * d := by
        have hsplit : x + ((a + g : ℕ) : ℤ) * d = (x + (a : ℤ) * d) + (g : ℤ) * d := by
          push_cast; ring
        rw [hsplit, hp.2]; nlinarith [hmem.1]
      have hmod : ((x + ((a + g : ℕ) : ℤ) * d : ℤ) : ZMod q) = ((v i : ℤ) : ZMod q) := by
        obtain ⟨t, ht⟩ := hqg
        have hsplit : x + ((a + g : ℕ) : ℤ) * d =
            (x + (a : ℤ) * d) + (q : ℤ) * ((t : ℤ) * d) := by rw [ht]; push_cast; ring
        rw [hsplit, hp.2, ZMod.intCast_eq_intCast_iff_dvd_sub]
        exact ⟨-((t : ℤ) * d), by ring⟩
      simp only [S_ne, Finset.mem_filter]
      exact ⟨⟨hmem.2.2.2, hmod ▸ hvi_mod⟩, hlt⟩
    · rintro ⟨x₁, d₁⟩ hp₁ ⟨x₂, d₂⟩ hp₂ hzeq
      dsimp only at hzeq; simp only [Finset.mem_coe, Finset.mem_filter] at hp₁ hp₂
      have h1 : x₁ + ((a + g : ℕ) : ℤ) * d₁ = v i + (g : ℤ) * d₁ := by
        rw [← hp₁.2]; push_cast; ring
      have h2 : x₂ + ((a + g : ℕ) : ℤ) * d₂ = v i + (g : ℤ) * d₂ := by
        rw [← hp₂.2]; push_cast; ring
      have hd_eq : d₁ = d₂ := mul_left_cancel₀ (by positivity : (g : ℤ) ≠ 0) (by linarith)
      have hx_eq : x₁ = x₂ := by rw [hd_eq] at hp₁; linarith [hp₁.2, hp₂.2]
      exact Prod.ext hx_eq hd_eq
  have hSne_le : (S_ne.filter (v i < ·)).card ≤ ℓ - 1 - i.1 + U_ne.card := by
    have hsub : S_ne.filter (v i < ·) ⊆ L_ne.filter (v i < ·) ∪ U_ne := by
      intro w hw; rw [Finset.mem_filter] at hw
      rcases Finset.mem_union.mp (hS_ne_sub hw.1) with hwL | hwU
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hwL, hw.2⟩))
      · exact Finset.mem_union.mpr (Or.inr hwU)
    have hgt_ne : (L_ne.filter (v i < ·)).card = ℓ - 1 - i.1 :=
      card_filter_gt_orderEmbOfFin (A := L_ne) hℓ v hv_mem i
    calc (S_ne.filter (v i < ·)).card
        ≤ (L_ne.filter (v i < ·) ∪ U_ne).card := Finset.card_le_card hsub
      _ ≤ (L_ne.filter (v i < ·)).card + U_ne.card := Finset.card_union_le _ _
      _ = ℓ - 1 - i.1 + U_ne.card := by rw [hgt_ne]
  exact hinj.trans hSne_le

private lemma lower_pair_loss_bound {a g q : ℕ} (ha : 0 < a) (hg : 0 < g)
    (hqg : q ∣ g) {L U S : Finset ℤ} (hSU : L ∪ U = S)
    (hLU : ∀ x ∈ L, ∀ y ∈ U, x < y) {C_L : Finset (ℤ × ℤ)}
    (hCL_sub : C_L ⊆ posCopyFinset a (a + g) S)
    (hCL_mid : ∀ p ∈ C_L, p.1 + (a : ℤ) * p.2 ∈ L) (r₀ : ZMod q) :
    let ℓ := (L.filter fun y : ℤ ↦ (y : ZMod q) ≠ r₀).card
    let σ := (U.filter fun y : ℤ ↦ (y : ZMod q) ≠ r₀).card
    C_L.card + (ℓ - σ) ^ 2 / 4 ≤ ((L ×ˢ L).filter fun p ↦ p.1 < p.2).card := by
  have hb : 0 < a + g := by omega
  set L_eq := L.filter fun y : ℤ ↦ (y : ZMod q) = r₀
  set L_ne := L.filter fun y : ℤ ↦ (y : ZMod q) ≠ r₀
  set U_ne := U.filter fun y : ℤ ↦ (y : ZMod q) ≠ r₀
  set ℓ := L_ne.card
  set σ := U_ne.card
  let c : ℤ → ℕ := fun y ↦ (C_L.filter fun p ↦ p.1 + (a : ℤ) * p.2 = y).card
  let k : ℤ → ℕ := fun y ↦ (L.filter (· < y)).card
  have hc_sum : C_L.card = ∑ y ∈ L, c y :=
    Finset.card_eq_sum_card_fiberwise (f := fun p : ℤ × ℤ ↦ p.1 + (a : ℤ) * p.2)
      (s := C_L) (t := L) hCL_mid
  have hk_sum : ((L ×ˢ L).filter fun p ↦ p.1 < p.2).card = ∑ y ∈ L, k y := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.snd)
      (s := (L ×ˢ L).filter fun p ↦ p.1 < p.2) (t := L)]
    · refine Finset.sum_congr rfl fun y hy ↦ ?_
      refine Finset.card_bij (fun p _ ↦ p.1) ?_ ?_ ?_
      · rintro ⟨x, y'⟩ hp
        rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_product] at hp
        rcases hp with ⟨⟨⟨hxL, _⟩, hlt⟩, rfl⟩; exact Finset.mem_filter.mpr ⟨hxL, hlt⟩
      · rintro ⟨x₁, y₁⟩ hp₁ ⟨x₂, y₂⟩ hp₂ (rfl : x₁ = x₂)
        rw [Finset.mem_filter] at hp₁ hp₂; exact Prod.ext rfl (hp₁.2.trans hp₂.2.symm)
      · intro x hx; rw [Finset.mem_filter] at hx
        exact ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨hx.1, hy⟩, hx.2⟩, rfl⟩, rfl⟩
    · rintro ⟨x, y⟩ hp; rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp
      exact hp.1.2
  have hc_le_k : ∀ y ∈ L, c y ≤ k y := by
    intro y hy
    refine Finset.card_le_card_of_injOn (fun p ↦ p.1) ?_ ?_
    · rintro ⟨x, d⟩ hp
      simp only [Finset.mem_coe, Finset.mem_filter] at hp ⊢
      have hmem := (mem_posCopyFinset_iff hb).mp (hCL_sub hp.1)
      have haZ : (0 : ℤ) < (a : ℤ) := Nat.cast_pos.mpr ha
      have hlt : x < y := by nlinarith [hmem.1, hp.2]
      rcases Finset.mem_union.mp (hSU ▸ hmem.2.1) with hxL | hxU
      · exact ⟨hxL, hlt⟩
      · exact False.elim (lt_asymm hlt (hLU y hy x hxU))
    · rintro ⟨x₁, d₁⟩ hp₁ ⟨x₂, d₂⟩ hp₂ (rfl : x₁ = x₂)
      simp only [Finset.mem_coe, Finset.mem_filter] at hp₁ hp₂
      exact Prod.ext rfl (mul_left_cancel₀ (by positivity : (a : ℤ) ≠ 0)
        (by linarith [hp₁.2, hp₂.2]))
  have hL_split : L_eq ∪ L_ne = L := by
    ext y; simp only [L_eq, L_ne, Finset.mem_union, Finset.mem_filter]; tauto
  have hL_disj : Disjoint L_eq L_ne := by
    rw [Finset.disjoint_left]; intro y hy₁ hy₂
    rw [Finset.mem_filter] at hy₁ hy₂; exact hy₂.2 hy₁.2
  have hsum_c_split : ∑ y ∈ L, c y = ∑ y ∈ L_eq, c y + ∑ y ∈ L_ne, c y := by
    rw [← hL_split, Finset.sum_union hL_disj]
  have hsum_k_split : ∑ y ∈ L, k y = ∑ y ∈ L_eq, k y + ∑ y ∈ L_ne, k y := by
    rw [← hL_split, Finset.sum_union hL_disj]
  have hsum_eq_le : ∑ y ∈ L_eq, c y ≤ ∑ y ∈ L_eq, k y :=
    Finset.sum_le_sum fun y hy ↦ hc_le_k y (Finset.filter_subset _ _ hy)
  let v : Fin ℓ ↪o ℤ := L_ne.orderEmbOfFin rfl
  have hne_bound : ∑ y ∈ L_ne, c y + (ℓ - σ) ^ 2 / 4 ≤ ∑ y ∈ L_ne, k y := by
    rw [← Finset.map_orderEmbOfFin_univ L_ne rfl, Finset.sum_map, Finset.sum_map]
    have hterm : ∀ i : Fin ℓ, c (v i) + (i.1 - (ℓ - 1 - i.1 + σ)) ≤ k (v i) := fun i ↦ by
      have hvi_L : v i ∈ L := (Finset.filter_subset _ _) (Finset.orderEmbOfFin_mem L_ne rfl i)
      have hck : c (v i) ≤ k (v i) := hc_le_k (v i) hvi_L
      have hik : i.1 ≤ k (v i) := by
        rw [← card_filter_lt_orderEmbOfFin (A := L_ne) rfl v rfl i]
        exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))
      have hc_upper : c (v i) ≤ ℓ - 1 - i.1 + σ :=
        lower_pair_copy_le_rank_tail hg hqg hSU hCL_sub r₀ rfl v rfl i
      omega
    calc ∑ i : Fin ℓ, c (v i) + (ℓ - σ) ^ 2 / 4
        = ∑ i : Fin ℓ, c (v i) + ∑ i ∈ Finset.range ℓ, (i - (ℓ - 1 - i + σ)) := by
          rw [sum_rank_deficit ℓ σ]
      _ = ∑ i : Fin ℓ, c (v i) + ∑ i : Fin ℓ, (i.1 - (ℓ - 1 - i.1 + σ)) := by
          rw [Fin.sum_univ_eq_sum_range (fun i ↦ i - (ℓ - 1 - i + σ)) ℓ]
      _ = ∑ i : Fin ℓ, (c (v i) + (i.1 - (ℓ - 1 - i.1 + σ))) := by rw [← Finset.sum_add_distrib]
      _ ≤ ∑ i : Fin ℓ, k (v i) := Finset.sum_le_sum fun i _ ↦ hterm i
  dsimp only
  omega

private lemma defect_minimization_real (m σ ℓ D_U D_L : ℝ) (hm : 0 ≤ m) (hσ0 : 0 ≤ σ)
    (hσm : σ ≤ m) (hℓ0 : 0 ≤ ℓ) (hℓm : ℓ ≤ m)
    (h1 : σ ≤ m / 2 → σ * (m - σ) ≤ D_U) (h2 : m / 2 ≤ σ → m * σ / 2 ≤ D_U)
    (hDL : (max (ℓ - σ) 0) ^ 2 / 4 - 1 ≤ D_L) :
    (σ + ℓ ≤ m → (σ + ℓ) ^ 2 / 4 - 1 ≤ D_U + D_L) ∧
      (m ≤ σ + ℓ → (m ^ 2 + (σ + ℓ - m) ^ 2) / 4 - 1 ≤ D_U + D_L) := by
  set t := σ + ℓ
  have hmax_eq : ℓ - σ = t - 2 * σ := by ring
  rw [hmax_eq] at hDL
  have hnonneg_sq : 0 ≤ (max (t - 2 * σ) 0) ^ 2 / 4 := by positivity
  constructor
  · intro htm
    by_cases hσ_half : σ ≤ m / 2
    · have hDU := h1 hσ_half
      by_cases hσ_t : σ ≤ t / 2
      · have hmax : max (t - 2 * σ) 0 = t - 2 * σ := max_eq_left (by linarith)
        rw [hmax] at hDL
        nlinarith
      · have hle : t ^ 2 / 4 ≤ σ * (m - σ) := by nlinarith
        linarith
    · have hDU := h2 (le_of_not_ge hσ_half)
      have hle : t ^ 2 / 4 ≤ m * σ / 2 := by nlinarith
      linarith
  · intro hmt
    have ht2m : t ≤ 2 * m := by linarith
    by_cases hσ_half : σ ≤ m / 2
    · have hDU := h1 hσ_half
      have hmax : max (t - 2 * σ) 0 = t - 2 * σ := max_eq_left (by linarith)
      rw [hmax] at hDL
      nlinarith
    · have hDU := h2 (le_of_not_ge hσ_half)
      by_cases hσ_t : σ ≤ t / 2
      · have hmax : max (t - 2 * σ) 0 = t - 2 * σ := max_eq_left (by linarith)
        rw [hmax] at hDL
        nlinarith
      · have hle : (m ^ 2 + (t - m) ^ 2) / 4 ≤ m * σ / 2 := by nlinarith
        linarith

private lemma split_even_halves {S : Finset ℤ} {m : ℕ} (hm_eq : S.card = 2 * m) :
    ∃ L U : Finset ℤ, L.card = m ∧ U.card = m ∧ Disjoint L U ∧ L ∪ U = S ∧
      ∀ x ∈ L, ∀ y ∈ U, x < y := by
  let u : Fin (2 * m) ↪o ℤ := S.orderEmbOfFin hm_eq
  let L : Finset ℤ := Finset.univ.image fun i : Fin m ↦ u ⟨i.1, by omega⟩
  let U : Finset ℤ := Finset.univ.image fun i : Fin m ↦ u ⟨m + i.1, by omega⟩
  have hL_card : L.card = m := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro i₁ i₂ h
      have hfin := u.injective h
      exact Fin.ext (by simpa using congrArg Fin.val hfin)
  have hU_card : U.card = m := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro i₁ i₂ h
      have hfin := u.injective h
      have hval : m + i₁.1 = m + i₂.1 := by simpa using congrArg Fin.val hfin
      exact Fin.ext (by omega)
  have hLU : ∀ x ∈ L, ∀ y ∈ U, x < y := by
    intro x hx y hy
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
    exact u.strictMono (Fin.mk_lt_mk.mpr (by omega))
  have hdisj : Disjoint L U := by
    rw [Finset.disjoint_left]
    intro x hxL hxU
    exact lt_irrefl x (hLU x hxL x hxU)
  have hSU : L ∪ U = S := by
    ext x
    rw [Finset.mem_union]
    constructor
    · rintro (hx | hx) <;> rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩ <;>
        exact Finset.orderEmbOfFin_mem S hm_eq _
    · intro hx
      have hrange : x ∈ Set.range u := by rw [Finset.range_orderEmbOfFin]; exact hx
      obtain ⟨k, rfl⟩ := hrange
      by_cases hk : k.1 < m
      · exact Or.inl (Finset.mem_image.mpr ⟨⟨k.1, hk⟩, Finset.mem_univ _, rfl⟩)
      · refine Or.inr (Finset.mem_image.mpr ⟨⟨k.1 - m, by omega⟩, Finset.mem_univ _, ?_⟩)
        congr 1
        exact Fin.ext (by dsimp only; omega)
  exact ⟨L, U, hL_card, hU_card, hdisj, hSU, hLU⟩

private lemma upper_copy_pair_bound {a g q : ℕ} (hg : 0 < g) (hqg : q ∣ g)
    {L U S : Finset ℤ} (hSU : L ∪ U = S) (hLU : ∀ x ∈ L, ∀ y ∈ U, x < y)
    {C_U : Finset (ℤ × ℤ)} (hCU_sub : C_U ⊆ posCopyFinset a (a + g) S)
    (hCU_mid : ∀ p ∈ C_U, p.1 + (a : ℤ) * p.2 ∈ U) :
    C_U.card +
        ((U ×ˢ U).filter fun p ↦ p.1 < p.2 ∧ (p.1 : ZMod q) ≠ (p.2 : ZMod q)).card ≤
      ((U ×ˢ U).filter fun p ↦ p.1 < p.2).card := by
  have hb : 0 < a + g := by omega
  set D_U := ((U ×ˢ U).filter fun p ↦ p.1 < p.2 ∧ (p.1 : ZMod q) ≠ (p.2 : ZMod q)).card
  set G_U := (U ×ˢ U).filter fun p ↦ p.1 < p.2 ∧ (p.1 : ZMod q) = (p.2 : ZMod q)
  have hCU_le : C_U.card ≤ G_U.card := by
    refine Finset.card_le_card_of_injOn
      (fun p ↦ (p.1 + (a : ℤ) * p.2, p.1 + ((a + g : ℕ) : ℤ) * p.2)) ?_ ?_
    · rintro ⟨x, d⟩ hp
      have hmem := (mem_posCopyFinset_iff hb).mp (hCU_sub hp)
      have hyU : x + (a : ℤ) * d ∈ U := hCU_mid (x, d) hp
      have hgZ : (0 : ℤ) < (g : ℤ) := Nat.cast_pos.mpr hg
      have hlt : x + (a : ℤ) * d < x + ((a + g : ℕ) : ℤ) * d := by
        have hsplit : x + ((a + g : ℕ) : ℤ) * d = (x + (a : ℤ) * d) + (g : ℤ) * d := by
          push_cast; ring
        rw [hsplit]
        nlinarith [hmem.1]
      have hzU : x + ((a + g : ℕ) : ℤ) * d ∈ U := by
        have hzS : x + ((a + g : ℕ) : ℤ) * d ∈ L ∪ U := hSU ▸ hmem.2.2.2
        rcases Finset.mem_union.mp hzS with hzL | hzU
        · exact False.elim (lt_asymm hlt (hLU _ hzL _ hyU))
        · exact hzU
      have hmod : ((x + (a : ℤ) * d : ℤ) : ZMod q) =
          ((x + ((a + g : ℕ) : ℤ) * d : ℤ) : ZMod q) := by
        obtain ⟨t, ht⟩ := hqg
        rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
        refine ⟨(t : ℤ) * d, ?_⟩
        rw [ht]
        push_cast
        ring
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hyU, hzU⟩, hlt, hmod⟩)
    · rintro ⟨x₁, d₁⟩ _ ⟨x₂, d₂⟩ _ heq
      dsimp only at heq
      rcases Prod.mk.inj heq with ⟨hy_eq, hz_eq⟩
      have hgd : (g : ℤ) * d₁ = (g : ℤ) * d₂ := by
        have h1 : x₁ + ((a + g : ℕ) : ℤ) * d₁ - (x₁ + (a : ℤ) * d₁) = (g : ℤ) * d₁ := by
          push_cast; ring
        have h2 : x₂ + ((a + g : ℕ) : ℤ) * d₂ - (x₂ + (a : ℤ) * d₂) = (g : ℤ) * d₂ := by
          push_cast; ring
        linarith
      have hd_eq : d₁ = d₂ := mul_left_cancel₀ (by positivity : (g : ℤ) ≠ 0) hgd
      have hx_eq : x₁ = x₂ := by
        rw [hd_eq] at hy_eq
        linarith
      exact Prod.ext hx_eq hd_eq
  have hsplit_U :
      G_U.card + D_U = ((U ×ˢ U).filter fun p ↦ p.1 < p.2).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext p
      simp only [G_U, Finset.mem_union, Finset.mem_filter]
      tauto
    · rw [Finset.disjoint_left]
      intro p hp1 hp2
      rw [Finset.mem_filter] at hp1 hp2
      exact hp2.2.2 hp1.2.2
  omega

/-- Sharper residue-spread bound for even-cardinality sets:
if `0 < a`, `0 < g`, `2 ≤ q`, `q ∣ g`, and `S : Finset ℤ` is nonempty with `Even S.card`, then
`M_P^+(S) ≤ (1 / 4) |S|^2 - |S| / 2 - G(ν_q(S) / |S|) |S|^2 + 1`. -/
theorem posCopyCount_le_sub_spreadLoss_even {a g q : ℕ} (ha : 0 < a) (hg : 0 < g) (hq : 2 ≤ q)
    (hqg : q ∣ g) {S : Finset ℤ} (hS : S.Nonempty) (hSe : Even S.card) :
    (posCopyCount a (a + g) S : ℝ) ≤
      (1 / 4 : ℝ) * (S.card : ℝ) ^ 2 - (S.card : ℝ) / 2 -
        spreadLoss ((residueExcess S q : ℝ) / S.card) * (S.card : ℝ) ^ 2 + 1 := by
  have hb : 0 < a + g := by omega
  have hq0 : 0 < q := by omega
  have : NeZero q := ⟨Nat.ne_of_gt hq0⟩
  rcases hSe with ⟨m, hm_add⟩
  have hm_eq : S.card = 2 * m := by rw [hm_add, two_mul]
  have hScard_pos : 0 < S.card := Finset.card_pos.mpr hS
  have hm_pos : 1 ≤ m := by omega
  obtain ⟨L, U, hL_card, hU_card, hdisj, hSU, hLU⟩ := split_even_halves hm_eq
  set C := posCopyFinset a (a + g) S
  set C_L := C.filter fun p ↦ p.1 + (a : ℤ) * p.2 ∈ L
  set C_U := C.filter fun p ↦ p.1 + (a : ℤ) * p.2 ∈ U
  have hC_split : C.card = C_L.card + C_U.card := by
    have hCU_eq : C_U = C.filter fun p ↦ ¬ (p.1 + (a : ℤ) * p.2 ∈ L) := by
      ext p
      simp only [C_U, Finset.mem_filter]
      constructor
      · rintro ⟨hp, hpU⟩
        exact ⟨hp, fun hpL ↦ Finset.disjoint_left.mp hdisj hpL hpU⟩
      · rintro ⟨hp, hnotL⟩
        have hmid : p.1 + (a : ℤ) * p.2 ∈ L ∪ U := by
          rw [hSU]
          exact ((mem_posCopyFinset_iff hb).mp hp).2.2.1
        rcases Finset.mem_union.mp hmid with hL | hU
        · exact False.elim (hnotL hL)
        · exact ⟨hp, hU⟩
    rw [hCU_eq]
    exact (Finset.card_filter_add_card_filter_not (s := C)
      (p := fun p ↦ p.1 + (a : ℤ) * p.2 ∈ L)).symm
  obtain ⟨r₀, hr₀, _⟩ := exists_max_residueClass U hq0
  set D_U := ((U ×ˢ U).filter fun p ↦ p.1 < p.2 ∧ (p.1 : ZMod q) ≠ (p.2 : ZMod q)).card
  have hCU_bound : C_U.card + D_U ≤ ((U ×ˢ U).filter fun p ↦ p.1 < p.2).card :=
    upper_copy_pair_bound hg hqg hSU hLU (Finset.filter_subset _ _)
      (fun _ hp ↦ (Finset.mem_filter.mp hp).2)
  set ℓN := (L.filter fun y : ℤ ↦ (y : ZMod q) ≠ r₀).card
  set σN := (U.filter fun y : ℤ ↦ (y : ZMod q) ≠ r₀).card
  have hCL_bound : C_L.card + (ℓN - σN) ^ 2 / 4 ≤ ((L ×ˢ L).filter fun p ↦ p.1 < p.2).card :=
    lower_pair_loss_bound ha hg hqg hSU hLU (Finset.filter_subset _ _)
      (fun _ hp ↦ (Finset.mem_filter.mp hp).2) r₀
  have hU_pairs : ((U ×ˢ U).filter fun p ↦ p.1 < p.2).card * 2 = m * (m - 1) := by
    have h := card_lt_pairs U
    rwa [hU_card] at h
  have hL_pairs : ((L ×ˢ L).filter fun p ↦ p.1 < p.2).card * 2 = m * (m - 1) := by
    have h := card_lt_pairs L
    rwa [hL_card] at h
  have htotal_nat : C.card + D_U + (ℓN - σN) ^ 2 / 4 ≤ m * (m - 1) := by
    have h2U : (((U ×ˢ U).filter fun p ↦ p.1 < p.2).card +
        ((L ×ˢ L).filter fun p ↦ p.1 < p.2).card) * 2 = 2 * (m * (m - 1)) := by omega
    have hpair_sum : ((U ×ˢ U).filter fun p ↦ p.1 < p.2).card +
        ((L ×ˢ L).filter fun p ↦ p.1 < p.2).card = m * (m - 1) := by omega
    omega
  have htotal_real :
      (C.card : ℝ) + (D_U : ℝ) + (((ℓN - σN) ^ 2 / 4 : ℕ) : ℝ) ≤ (m : ℝ) * ((m : ℝ) - 1) := by
    have h1 : ((C.card + D_U + (ℓN - σN) ^ 2 / 4 : ℕ) : ℝ) ≤ ((m * (m - 1) : ℕ) : ℝ) := by
      exact_mod_cast htotal_nat
    rw [Nat.cast_mul, Nat.cast_sub hm_pos, Nat.cast_one] at h1
    push_cast at h1
    exact h1
  have hDU_bounds := upper_pair_loss_bound U r₀ hr₀
  rw [hU_card] at hDU_bounds
  have hDL_real : (max ((ℓN : ℝ) - (σN : ℝ)) 0) ^ 2 / 4 - 1 ≤ (((ℓN - σN) ^ 2 / 4 : ℕ) : ℝ) := by
    have hmod : (ℓN - σN) ^ 2 < 4 * ((ℓN - σN) ^ 2 / 4) + 4 := by
      have hlt : (ℓN - σN) ^ 2 % 4 < 4 := Nat.mod_lt _ (by decide)
      have hdiv := Nat.div_add_mod ((ℓN - σN) ^ 2) 4
      omega
    have hmodR : (((ℓN - σN : ℕ) : ℝ) ^ 2) < 4 * (((ℓN - σN) ^ 2 / 4 : ℕ) : ℝ) + 4 := by
      exact_mod_cast hmod
    by_cases hle : σN ≤ ℓN
    · have hmax : max ((ℓN : ℝ) - (σN : ℝ)) 0 = (ℓN : ℝ) - (σN : ℝ) :=
        max_eq_left (by exact_mod_cast (by omega : 0 ≤ (ℓN : ℤ) - (σN : ℤ)))
      have hcast : ((ℓN - σN : ℕ) : ℝ) = (ℓN : ℝ) - (σN : ℝ) := by
        rw [Nat.cast_sub hle]
      rw [hmax, ← hcast]
      linarith
    · have hmax : max ((ℓN : ℝ) - (σN : ℝ)) 0 = 0 :=
        max_eq_right (by exact_mod_cast (by omega : (ℓN : ℤ) - (σN : ℤ) ≤ 0))
      rw [hmax]
      have h0 : (0 : ℝ) ≤ (((ℓN - σN) ^ 2 / 4 : ℕ) : ℝ) := by positivity
      linarith
  have hσ_le_m : (σN : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast (Finset.card_filter_le U _).trans_eq hU_card
  have hℓ_le_m : (ℓN : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast (Finset.card_filter_le L _).trans_eq hL_card
  have hmin := defect_minimization_real (m : ℝ) (σN : ℝ) (ℓN : ℝ)
    (D_U : ℝ) (((ℓN - σN) ^ 2 / 4 : ℕ) : ℝ)
    (by positivity) (by positivity) hσ_le_m (by positivity) hℓ_le_m
    hDU_bounds.1 hDU_bounds.2 hDL_real
  set tN := σN + ℓN
  have htR : (tN : ℝ) = (σN : ℝ) + (ℓN : ℝ) := by dsimp [tN]; push_cast; rfl
  have htarget_le :
      (S.card : ℝ) ^ 2 * spreadLoss ((tN : ℝ) / (S.card : ℝ)) - 1 ≤
        (D_U : ℝ) + (((ℓN - σN) ^ 2 / 4 : ℕ) : ℝ) := by
    have hm_cast : (S.card : ℝ) = 2 * (m : ℝ) := by exact_mod_cast hm_eq
    have hmR_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
    rw [hm_cast]
    by_cases htm : (tN : ℝ) ≤ (m : ℝ)
    · rw [spreadLoss_of_le_half ((div_le_iff₀ (by positivity)).mpr (by linarith))]
      have hid : (2 * (m : ℝ)) ^ 2 * (((tN : ℝ) / (2 * (m : ℝ))) ^ 2 / 4) = (tN : ℝ) ^ 2 / 4 := by
        field_simp [hmR_pos.ne']
      rw [hid, htR]
      exact hmin.1 (htR ▸ htm)
    · have hmt : (m : ℝ) ≤ (tN : ℝ) := le_of_not_ge htm
      rw [spreadLoss_of_half_le ((le_div_iff₀ (by positivity)).mpr (by linarith))]
      have hid :
          (2 * (m : ℝ)) ^ 2 * ((1 + (2 * ((tN : ℝ) / (2 * (m : ℝ))) - 1) ^ 2) / 16) =
            ((m : ℝ) ^ 2 + ((tN : ℝ) - (m : ℝ)) ^ 2) / 4 := by
        field_simp [hmR_pos.ne']
        ring
      rw [hid, htR]
      exact hmin.2 (htR ▸ hmt)
  have hS_ne_card : (S.filter fun x : ℤ ↦ (x : ZMod q) ≠ r₀).card = tN := by
    have hfilter : S.filter (fun x : ℤ ↦ (x : ZMod q) ≠ r₀) =
        L.filter (fun x : ℤ ↦ (x : ZMod q) ≠ r₀) ∪ U.filter (fun x : ℤ ↦ (x : ZMod q) ≠ r₀) := by
      rw [← hSU, Finset.filter_union]
    have hdisj_f : Disjoint (L.filter fun x : ℤ ↦ (x : ZMod q) ≠ r₀)
        (U.filter fun x : ℤ ↦ (x : ZMod q) ≠ r₀) :=
      Finset.disjoint_filter_filter hdisj
    rw [hfilter, Finset.card_union_of_disjoint hdisj_f]
    dsimp [tN, σN, ℓN]
    omega
  have hν_le_t : residueExcess S q ≤ tN := by
    have hsub := residueExcess_le_card_sub_residueClass S hq0 r₀
    have hpart : (residueClass S q r₀).card + (S.filter fun x : ℤ ↦ (x : ZMod q) ≠ r₀).card =
        S.card := by
      simpa [residueClass_def] using
        Finset.card_filter_add_card_filter_not (s := S) (p := fun x : ℤ ↦ (x : ZMod q) = r₀)
    omega
  have hspread_mono :
      spreadLoss ((residueExcess S q : ℝ) / (S.card : ℝ)) ≤
        spreadLoss ((tN : ℝ) / (S.card : ℝ)) := by
    have hS_pos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hScard_pos
    refine spreadLoss_le_of_le (by positivity) ?_
    exact div_le_div_of_nonneg_right (by exact_mod_cast hν_le_t) hS_pos.le
  have hspread_mul :
      spreadLoss ((residueExcess S q : ℝ) / (S.card : ℝ)) * (S.card : ℝ) ^ 2 ≤
        (S.card : ℝ) ^ 2 * spreadLoss ((tN : ℝ) / (S.card : ℝ)) := by
    have hsq := mul_le_mul_of_nonneg_right hspread_mono (sq_nonneg (S.card : ℝ))
    linarith
  have hm_id : (m : ℝ) * ((m : ℝ) - 1) = (1 / 4 : ℝ) * (S.card : ℝ) ^ 2 - (S.card : ℝ) / 2 := by
    have hm_cast : (S.card : ℝ) = 2 * (m : ℝ) := by exact_mod_cast hm_eq
    rw [hm_cast]
    ring
  rw [posCopyCount_def]
  dsimp [C] at htotal_real ⊢
  linarith

private lemma posCopyCount_insert_far {a g : ℕ} (ha : 0 < a) (hg : 0 < g) {S : Finset ℤ}
    (hS : S.Nonempty) {z : ℤ} (hz : S.max' hS + ((a : ℤ) + (g : ℤ)) * span S < z) :
    posCopyCount a (a + g) (insert z S) = posCopyCount a (a + g) S := by
  have hb : 0 < a + g := by omega
  have hspan : 0 ≤ span S := span_nonneg S
  have hz_max : S.max' hS < z := by
    have : 0 ≤ ((a : ℤ) + (g : ℤ)) * span S := by positivity
    linarith
  simp only [posCopyCount_def]
  congr 1
  ext ⟨x, d⟩
  simp only [mem_posCopyFinset_iff hb, Finset.mem_insert]
  constructor
  · rintro ⟨hd, hx_ins, hxa_ins, hxb_ins⟩
    have hxa_lt : x + (a : ℤ) * d < x + ((a + g : ℕ) : ℤ) * d := by
      have hgZ : (0 : ℤ) < (g : ℤ) := Nat.cast_pos.mpr hg
      push_cast; nlinarith
    have hx_lt : x < x + (a : ℤ) * d := by
      have haZ : (0 : ℤ) < (a : ℤ) := Nat.cast_pos.mpr ha
      nlinarith
    have hupper_le : ∀ w ∈ insert z S, w ≤ z := by
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hwS
      · exact le_rfl
      · exact (S.le_max' w hwS).trans hz_max.le
    have hxb_le : x + ((a + g : ℕ) : ℤ) * d ≤ z := hupper_le _ (Finset.mem_insert.mpr hxb_ins)
    have hxS : x ∈ S := by
      rcases hx_ins with rfl | hxS
      · linarith
      · exact hxS
    have hxaS : x + (a : ℤ) * d ∈ S := by
      rcases hxa_ins with hxa_eq | hxaS
      · linarith
      · exact hxaS
    have hxbS : x + ((a + g : ℕ) : ℤ) * d ∈ S := by
      rcases hxb_ins with hxb_eq | hxbS
      · have had_le : (a : ℤ) * d ≤ span S := by
          linarith [sub_le_span hxS hxaS]
        have hd_le : d ≤ span S := by
          have ha1 : (1 : ℤ) ≤ (a : ℤ) := by exact_mod_cast ha
          nlinarith
        have hxmax : x ≤ S.max' hS := S.le_max' x hxS
        have hsplit : x + ((a + g : ℕ) : ℤ) * d = x + ((a : ℤ) + (g : ℤ)) * d := by
          push_cast; ring
        have hle_z : x + ((a + g : ℕ) : ℤ) * d ≤ S.max' hS + ((a : ℤ) + (g : ℤ)) * span S := by
          rw [hsplit]
          nlinarith
        linarith
      · exact hxbS
    exact ⟨hd, hxS, hxaS, hxbS⟩
  · rintro ⟨hd, hxS, hxaS, hxbS⟩
    exact ⟨hd, Or.inr hxS, Or.inr hxaS, Or.inr hxbS⟩

/-- Residue-spread bound for all nonempty finite sets `S : Finset ℤ`:
if `0 < a`, `0 < g`, `2 ≤ q`, `q ∣ g`, and `S.Nonempty`, then
`M_P^+(S) ≤ (1 / 4) |S|^2 - G(ν_q(S) / |S|) |S|^2 + 1`. -/
theorem posCopyCount_le_sub_spreadLoss {a g q : ℕ} (ha : 0 < a) (hg : 0 < g) (hq : 2 ≤ q)
    (hqg : q ∣ g) {S : Finset ℤ} (hS : S.Nonempty) :
    (posCopyCount a (a + g) S : ℝ) ≤
      (1 / 4 : ℝ) * (S.card : ℝ) ^ 2 -
        spreadLoss ((residueExcess S q : ℝ) / S.card) * (S.card : ℝ) ^ 2 + 1 := by
  rcases Nat.even_or_odd S.card with hSe | hSo
  · have h := posCopyCount_le_sub_spreadLoss_even ha hg hq hqg hS hSe
    have hnonneg : (0 : ℝ) ≤ (S.card : ℝ) / 2 := by positivity
    linarith
  · have hq0 : 0 < q := by omega
    have : NeZero q := ⟨Nat.ne_of_gt hq0⟩
    obtain ⟨r₀, hr₀, hr₀_ex⟩ := exists_max_residueClass S hq0
    set M : ℤ := max 0 (S.max' hS + ((a : ℤ) + (g : ℤ)) * span S) + 1
    set z : ℤ := (r₀.val : ℤ) + (q : ℤ) * (M + 1)
    have hz_mod : (z : ZMod q) = r₀ := by
      dsimp [z]
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_self, zero_mul, add_zero]
    have hz_bound : S.max' hS + ((a : ℤ) + (g : ℤ)) * span S < z := by
      have hM : S.max' hS + ((a : ℤ) + (g : ℤ)) * span S < M := by
        have := le_max_right 0 (S.max' hS + ((a : ℤ) + (g : ℤ)) * span S)
        linarith
      have hq1 : (1 : ℤ) ≤ (q : ℤ) := by exact_mod_cast (by omega : 1 ≤ q)
      have hM0 : 0 ≤ M + 1 := by
        have := le_max_left 0 (S.max' hS + ((a : ℤ) + (g : ℤ)) * span S)
        linarith
      have hr0 : (0 : ℤ) ≤ (r₀.val : ℤ) := Int.natCast_nonneg _
      nlinarith
    have hz_not_mem : z ∉ S := by
      intro hmem
      have hspan : 0 ≤ span S := span_nonneg S
      have : 0 ≤ ((a : ℤ) + (g : ℤ)) * span S := by positivity
      linarith [S.le_max' z hmem]
    set S' := insert z S
    have hS'_ne : S'.Nonempty := ⟨z, Finset.mem_insert_self z S⟩
    have hS'_card : S'.card = S.card + 1 := Finset.card_insert_of_notMem hz_not_mem
    have hS'_even : Even S'.card := by
      rw [hS'_card]
      exact hSo.add_one
    have hS'_excess : residueExcess S' q = residueExcess S q := by
      have hres_r0 : residueClass S' q r₀ = insert z (residueClass S q r₀) := by
        ext w
        simp only [S', mem_residueClass_iff, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hwS, hw_mod⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hwS, hw_mod⟩
        · rintro (rfl | ⟨hwS, hw_mod⟩)
          · exact ⟨Or.inl rfl, hz_mod⟩
          · exact ⟨Or.inr hwS, hw_mod⟩
      have hz_not_r0 : z ∉ residueClass S q r₀ := fun h ↦
        hz_not_mem (residueClass_subset S q r₀ h)
      have hcard_r0 : (residueClass S' q r₀).card = (residueClass S q r₀).card + 1 := by
        rw [hres_r0, Finset.card_insert_of_notMem hz_not_r0]
      have hmax_S' : ∀ s : ZMod q, (residueClass S' q s).card ≤ (residueClass S' q r₀).card := by
        intro s
        by_cases hs : s = r₀
        · rw [hs]
        · have hres_s : residueClass S' q s = residueClass S q s := by
            ext w
            simp only [mem_residueClass_iff]
            constructor
            · rintro ⟨hwS', hw_mod⟩
              dsimp [S'] at hwS'
              rw [Finset.mem_insert] at hwS'
              rcases hwS' with rfl | hwS
              · exact False.elim (hs (hw_mod.symm.trans hz_mod))
              · exact ⟨hwS, hw_mod⟩
            · rintro ⟨hwS, hw_mod⟩
              dsimp [S']
              rw [Finset.mem_insert]
              exact ⟨Or.inr hwS, hw_mod⟩
          rw [hres_s, hcard_r0]
          exact (hr₀ s).trans (Nat.le_succ _)
      have hsup_eq :
          Finset.univ.sup' Finset.univ_nonempty (fun s : ZMod q ↦ (residueClass S' q s).card) =
            (residueClass S' q r₀).card := by
        refine le_antisymm ?_ ?_
        · exact Finset.sup'_le _ _ fun s _ ↦ hmax_S' s
        · exact Finset.le_sup' (f := fun s : ZMod q ↦ (residueClass S' q s).card)
            (Finset.mem_univ r₀)
      rw [residueExcess_eq_sub_sup', hsup_eq, hS'_card, hcard_r0, hr₀_ex]
      omega
    have hcopy_eq : posCopyCount a (a + g) S' = posCopyCount a (a + g) S :=
      posCopyCount_insert_far ha hg hS hz_bound
    have heven := posCopyCount_le_sub_spreadLoss_even ha hg hq hqg hS'_ne hS'_even
    rw [hcopy_eq, hS'_excess, hS'_card] at heven
    have hS_pos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hS
    have hmono := sq_mul_spreadLoss_div_mono
      (ν := (residueExcess S q : ℝ)) (X₁ := (S.card : ℝ)) (X₂ := (S.card : ℝ) + 1)
      (by positivity) (by exact_mod_cast residueExcess_le_card S q) (by linarith) hS_pos
    have hcast : ((S.card + 1 : ℕ) : ℝ) = (S.card : ℝ) + 1 := by push_cast; rfl
    rw [hcast] at heven
    have hquad : (1 / 4 : ℝ) * ((S.card : ℝ) + 1) ^ 2 - ((S.card : ℝ) + 1) / 2 ≤
        (1 / 4 : ℝ) * (S.card : ℝ) ^ 2 := by
      nlinarith
    linarith

/-- Residue-spread bound expressed in terms of `{0, a, b}` with `0 < a < b` and `q ∣ (b - a)`. -/
theorem posCopyCount_le_sub_spreadLoss_of_dvd_sub {a b q : ℕ} (ha : 0 < a) (hab : a < b)
    (hq : 2 ≤ q) (hqd : q ∣ b - a) {S : Finset ℤ} (hS : S.Nonempty) :
    (posCopyCount a b S : ℝ) ≤
      (1 / 4 : ℝ) * (S.card : ℝ) ^ 2 -
        spreadLoss ((residueExcess S q : ℝ) / S.card) * (S.card : ℝ) ^ 2 + 1 := by
  have hg : 0 < b - a := Nat.sub_pos_of_lt hab
  have hsum : a + (b - a) = b := Nat.add_sub_cancel' hab.le
  rw [← hsum]
  exact posCopyCount_le_sub_spreadLoss ha hg hq hqd hS

end ResidueSpread

end Papers.arxiv_2609_02308
