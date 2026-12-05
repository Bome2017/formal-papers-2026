module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seonbin Kim, "Polychromatic blocks and
   explicit lower bounds for multicolour van der Waerden numbers", arXiv:2610.32000v1,
   https://arxiv.org/abs/2610.32000v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_32000.Defs
public import Mathlib.NumberTheory.LegendreSymbol.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Base Colourings: Legendre and Cyclic Zipper Constructions

This module formalizes the two classical two-colour base constructions and their cyclic
`2`-polychromatic counterparts from Section 4 of Seonbin Kim, *Polychromatic blocks and explicit
lower bounds for multicolour van der Waerden numbers* (`main.tex`).

## Main declarations

- **Legendre base colouring**: `legendreBaseColoring`, `legendreBaseColoring_def`,
  `legendreBaseColoring_of_dvd`, `legendreBaseColoring_of_not_dvd`, `initialRunLen`,
  `initialRunLen_def`, `finalRunLen`, `finalRunLen_def`, `LegendreRunCondition`,
  `legendreRunCondition_def`, `legendreRunCondition_iff`, `LegendreRunCondition.three_le_k`,
  `not_hasMonoArithProg_legendreBaseColoring`, `lt_vanDerWaerden_of_legendre`,
  `legendreCyclicColoring`, `legendreCyclicColoring_def`, `isKPolychromatic_legendreCyclic`.
- **Cyclic zipper colouring**: `legendreBit`, `legendreBit_def`, `legendreBit_mul`,
  `zipperBaseColoring`, `zipperBaseColoring_def`, `zipperBaseColoring_of_dvd`,
  `zipperBaseColoring_of_not_dvd`, `IsValidZipperSpine`, `isValidZipperSpine_def`,
  `isValidZipperSpine_iff`, `exists_zipper_spine_of_three_le`, `ZipperWindowCondition`,
  `zipperWindowCondition_def`, `zipperWindowCondition_iff`, `ZipperWindowCondition.three_le_k`,
  `not_hasMonoArithProg_zipperBaseColoring`, `lt_vanDerWaerden_of_zipper`,
  `zipperCyclicColoring`, `zipperCyclicColoring_def`, `isKPolychromatic_zipperCyclic`.
- **Non-vacuity witnesses**: `nonvacuity_legendreRunCondition_five_four`,
  `nonvacuity_legendreRunCondition_seven_four`, `nonvacuity_zipperWindowCondition_eleven_five`.

## Source correspondence

Corresponds to `main.tex`, Section 4 (`\label{sec:base}`):
- `\label{lem:legendre}`: `legendreBaseColoring`, `initialRunLen`, `finalRunLen`,
  `LegendreRunCondition`, `not_hasMonoArithProg_legendreBaseColoring`,
  `lt_vanDerWaerden_of_legendre`, `legendreCyclicColoring`, `isKPolychromatic_legendreCyclic`.
- `\label{lem:zipper}`: `legendreBit`, `zipperBaseColoring`, `IsValidZipperSpine`,
  `exists_zipper_spine_of_three_le`, `ZipperWindowCondition`,
  `not_hasMonoArithProg_zipperBaseColoring`, `lt_vanDerWaerden_of_zipper`,
  `zipperCyclicColoring`, `isKPolychromatic_zipperCyclic`.
-/

@[expose] public section

namespace Papers.arxiv_2610_32000

/-! ### 1. Legendre symbol helpers on `ZMod p` -/

private lemma zmod_val_not_dvd {p : ℕ} [Fact p.Prime] {z : ZMod p} (hz : z ≠ 0) : ¬ p ∣ z.val :=
  fun hdv ↦ hz <| by
    have _ : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
    rw [← ZMod.natCast_zmod_val z, Nat.eq_zero_of_dvd_of_lt hdv (ZMod.val_lt z), Nat.cast_zero]

private lemma legendreSym_natCast_ne_zero {p : ℕ} [Fact p.Prime] {n : ℕ} (hn : ¬ p ∣ n) :
    legendreSym p n ≠ 0 := by
  have hmod : ((n : ℤ) : ZMod p) ≠ 0 := by
    rw [Int.cast_natCast, ne_eq, ZMod.natCast_eq_zero_iff]; exact hn
  rcases legendreSym.eq_one_or_neg_one p hmod with h | h <;> simp [h]

private lemma legendreSym_natCast_eq_of_zmod_eq {p : ℕ} [Fact p.Prime] {a b : ℕ}
    (hab : (a : ZMod p) = (b : ZMod p)) : legendreSym p (a : ℤ) = legendreSym p (b : ℤ) := by
  have _ : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hval := congrArg ZMod.val hab
  rw [ZMod.val_natCast, ZMod.val_natCast] at hval
  rw [legendreSym.mod p (a : ℤ), legendreSym.mod p (b : ℤ)]
  exact congrArg (fun m : ℕ ↦ legendreSym p (m : ℤ)) (by simpa [Int.natCast_emod] using hval)

private lemma legendreSym_zmod_mul {p : ℕ} [Fact p.Prime] (x y : ZMod p) :
    legendreSym p (x * y).val = legendreSym p x.val * legendreSym p y.val := by
  have hcast : ((x.val * y.val : ℕ) : ZMod p) = ((x * y).val : ZMod p) := by simp
  rw [← legendreSym_natCast_eq_of_zmod_eq hcast, Nat.cast_mul, legendreSym.mul]

private lemma zmod_add_sub_eq {p : ℕ} {u : ZMod p} {i₀ : ℕ} (m : ℕ)
    (hi₀ : u + (i₀ : ZMod p) = 0) (hm : m ≤ i₀) (hmp : m ≤ p) :
    u + ((i₀ - m : ℕ) : ZMod p) = ((p - m : ℕ) : ZMod p) := by
  apply add_right_cancel (b := (m : ZMod p))
  rw [add_assoc, ← Nat.cast_add, show i₀ - m + m = i₀ by omega, hi₀,
    ← Nat.cast_add, show p - m + m = p by omega, ZMod.natCast_self]

private lemma zmod_add_add_eq {p : ℕ} {u : ZMod p} {i₀ : ℕ} (m : ℕ)
    (hi₀ : u + (i₀ : ZMod p) = 0) : u + ((i₀ + m : ℕ) : ZMod p) = (m : ZMod p) := by
  rw [Nat.cast_add, ← add_assoc, hi₀, zero_add]

/-! ### 2. Legendre base colourings -/

/-- The Legendre base `2`-colouring on `ℕ`: multiples `j * p` receive `j % 2`, and non-multiples
`n` receive `1` when `legendreSym p n = -1` and `0` otherwise (defaulting to `0` if `¬ p.Prime`). -/
def legendreBaseColoring (p : ℕ) (n : ℕ) : Fin 2 :=
  if p ∣ n then ⟨(n / p) % 2, Nat.mod_lt _ (by decide)⟩
  else if hp : p.Prime then
    let _ : Fact p.Prime := ⟨hp⟩
    if legendreSym p n = -1 then 1 else 0
  else 0

/-- Definitional formula for `legendreBaseColoring` when `p` is prime. -/
theorem legendreBaseColoring_def (p : ℕ) [Fact p.Prime] (n : ℕ) :
    legendreBaseColoring p n = if p ∣ n then ⟨(n / p) % 2, Nat.mod_lt _ (by decide)⟩
      else if legendreSym p n = -1 then 1 else 0 := by
  have hp : p.Prime := Fact.out; simp [legendreBaseColoring, hp]

/-- Evaluation of `legendreBaseColoring` on multiples of `p`. -/
@[simp] theorem legendreBaseColoring_of_dvd {p n : ℕ} (h : p ∣ n) :
    legendreBaseColoring p n = ⟨(n / p) % 2, Nat.mod_lt _ (by decide)⟩ := by
  simp [legendreBaseColoring, h]

/-- Evaluation of `legendreBaseColoring` on non-multiples of a prime `p`. -/
theorem legendreBaseColoring_of_not_dvd {p n : ℕ} [Fact p.Prime] (h : ¬ p ∣ n) :
    legendreBaseColoring p n = if legendreSym p n = -1 then 1 else 0 := by
  have hp : p.Prime := Fact.out; simp [legendreBaseColoring, h, hp]

private lemma legendreBaseColoring_eq_iff_legendreSym {p a b : ℕ} [Fact p.Prime]
    (ha : ¬ p ∣ a) (hb : ¬ p ∣ b) : legendreBaseColoring p a = legendreBaseColoring p b ↔
      legendreSym p (a : ℤ) = legendreSym p (b : ℤ) := by
  rw [legendreBaseColoring_of_not_dvd ha, legendreBaseColoring_of_not_dvd hb]
  have ha0 : ((a : ℤ) : ZMod p) ≠ 0 := by
    rw [Int.cast_natCast, ne_eq, ZMod.natCast_eq_zero_iff]; exact ha
  have hb0 : ((b : ℤ) : ZMod p) ≠ 0 := by
    rw [Int.cast_natCast, ne_eq, ZMod.natCast_eq_zero_iff]; exact hb
  rcases legendreSym.eq_one_or_neg_one p ha0 with ha1 | ha1 <;>
    rcases legendreSym.eq_one_or_neg_one p hb0 with hb1 | hb1 <;> simp [ha1, hb1]

private lemma legendreBaseColoring_zmod_mul_eq_iff {p : ℕ} [Fact p.Prime] {d x y : ZMod p}
    (hd : d ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0) :
    legendreBaseColoring p (d * x).val = legendreBaseColoring p (d * y).val ↔
      legendreBaseColoring p x.val = legendreBaseColoring p y.val := by
  rw [legendreBaseColoring_eq_iff_legendreSym (zmod_val_not_dvd (mul_ne_zero hd hx))
    (zmod_val_not_dvd (mul_ne_zero hd hy)),
    legendreBaseColoring_eq_iff_legendreSym (zmod_val_not_dvd hx) (zmod_val_not_dvd hy),
    legendreSym_zmod_mul d x, legendreSym_zmod_mul d y]
  have hd_ne : legendreSym p d.val ≠ 0 := legendreSym_natCast_ne_zero (zmod_val_not_dvd hd)
  exact ⟨fun h ↦ mul_left_cancel₀ hd_ne h, fun h ↦ by rw [h]⟩

/-- Length `L` of the initial constant run of `legendreBaseColoring p` starting at `1`. -/
def initialRunLen (p : ℕ) : ℕ := ((Finset.range (p - 1)).filter
  (fun m ↦ ∀ i ≤ m, legendreBaseColoring p (1 + i) = legendreBaseColoring p 1)).card

/-- Definitional formula for `initialRunLen`. -/
theorem initialRunLen_def (p : ℕ) : initialRunLen p = ((Finset.range (p - 1)).filter
    (fun m ↦ ∀ i ≤ m, legendreBaseColoring p (1 + i) = legendreBaseColoring p 1)).card := rfl

/-- Length `R` of the final constant run of `legendreBaseColoring p` ending at `p - 1`. -/
def finalRunLen (p : ℕ) : ℕ := ((Finset.range (p - 1)).filter
  (fun m ↦ ∀ i ≤ m, legendreBaseColoring p (p - 1 - i) = legendreBaseColoring p (p - 1))).card

/-- Definitional formula for `finalRunLen`. -/
theorem finalRunLen_def (p : ℕ) : finalRunLen p = ((Finset.range (p - 1)).filter (fun m ↦
    ∀ i ≤ m, legendreBaseColoring p (p - 1 - i) = legendreBaseColoring p (p - 1))).card := rfl

private lemma le_initialRunLen {p t : ℕ} (ht : t ≤ p - 1)
    (h : ∀ i < t, legendreBaseColoring p (1 + i) = legendreBaseColoring p 1) :
    t ≤ initialRunLen p :=
  (Finset.card_range t).symm.trans_le <| Finset.card_le_card fun _ hm ↦ Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hm) ht),
      fun i hi ↦ h i (lt_of_le_of_lt hi (Finset.mem_range.mp hm))⟩

private lemma le_finalRunLen {p t : ℕ} (ht : t ≤ p - 1)
    (h : ∀ i < t, legendreBaseColoring p (p - 1 - i) = legendreBaseColoring p (p - 1)) :
    t ≤ finalRunLen p :=
  (Finset.card_range t).symm.trans_le <| Finset.card_le_card fun _ hm ↦ Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hm) ht),
      fun i hi ↦ h i (lt_of_le_of_lt hi (Finset.mem_range.mp hm))⟩

/-- Rabung's run-length criterion for the Legendre colouring modulo `p` at length `k`. -/
def LegendreRunCondition (p k : ℕ) : Prop :=
  (∀ u : ℕ, 1 ≤ u → u + k ≤ p →
    ¬ ∀ i : Fin k, legendreBaseColoring p (u + i.1) = legendreBaseColoring p u) ∧
  (if legendreBaseColoring p 1 = legendreBaseColoring p (p - 1)
    then initialRunLen p + finalRunLen p ≤ k - 2
    else initialRunLen p ≤ k - 2 ∧ finalRunLen p ≤ k - 2)

/-- Definitional equality for `LegendreRunCondition`. -/
theorem legendreRunCondition_def (p k : ℕ) : LegendreRunCondition p k =
    ((∀ u : ℕ, 1 ≤ u → u + k ≤ p →
      ¬ ∀ i : Fin k, legendreBaseColoring p (u + i.1) = legendreBaseColoring p u) ∧
    (if legendreBaseColoring p 1 = legendreBaseColoring p (p - 1)
      then initialRunLen p + finalRunLen p ≤ k - 2
      else initialRunLen p ≤ k - 2 ∧ finalRunLen p ≤ k - 2)) := rfl

/-- Unfolding equivalence for `LegendreRunCondition`. -/
@[simp, grind =] theorem legendreRunCondition_iff {p k : ℕ} : LegendreRunCondition p k ↔
    (∀ u : ℕ, 1 ≤ u → u + k ≤ p →
      ¬ ∀ i : Fin k, legendreBaseColoring p (u + i.1) = legendreBaseColoring p u) ∧
    (if legendreBaseColoring p 1 = legendreBaseColoring p (p - 1)
      then initialRunLen p + finalRunLen p ≤ k - 2
      else initialRunLen p ≤ k - 2 ∧ finalRunLen p ≤ k - 2) := Iff.rfl

/-- For `2 ≤ p`, `LegendreRunCondition p k` automatically forces `3 ≤ k`. -/
theorem LegendreRunCondition.three_le_k {p k : ℕ} (hp2 : 2 ≤ p)
    (hcond : LegendreRunCondition p k) : 3 ≤ k := by
  have h1 : 1 ≤ initialRunLen p := le_initialRunLen (by omega) fun i hi ↦ by
    obtain rfl : i = 0 := by omega
    simp
  have hle : initialRunLen p ≤ k - 2 := by have h2 := hcond.2; split_ifs at h2 <;> omega
  omega

private lemma not_const_nonzero_zmod_legendre {p k : ℕ} (hp : p.Prime) (hkp : k < p)
    (hcond : LegendreRunCondition p k) (a d : ZMod p) (hd : d ≠ 0) (c : Fin 2) :
    ¬ ∀ i : Fin k, a + (i.1 : ZMod p) * d ≠ 0 →
      legendreBaseColoring p (a + (i.1 : ZMod p) * d).val = c := by
  have _ : Fact p.Prime := ⟨hp⟩
  have _ : NeZero p := ⟨hp.ne_zero⟩
  have hk3 : 3 ≤ k := hcond.three_le_k hp.two_le
  intro hconst
  let u : ZMod p := a * d⁻¹
  have hfactor : ∀ i : Fin k, a + (i.1 : ZMod p) * d = d * (u + (i.1 : ZMod p)) := fun i ↦ by
    rw [mul_add, show d * u = a by simp [u, mul_left_comm, mul_inv_cancel₀ hd],
      mul_comm d (i.1 : ZMod p)]
  by_cases hhit : ∃ i₀ : Fin k, u + (i₀.1 : ZMod p) = 0
  · obtain ⟨i₀, hi₀⟩ := hhit
    have hne : ∀ j : Fin k, j.1 ≠ i₀.1 → u + (j.1 : ZMod p) ≠ 0 := fun j hj h0 ↦ hj <| by
      have hval := congrArg ZMod.val (neg_add_eq_zero.mp (eq_neg_of_add_eq_zero_left hi₀ ▸ h0))
      simpa [ZMod.val_natCast_of_lt (lt_trans i₀.2 hkp),
        ZMod.val_natCast_of_lt (lt_trans j.2 hkp)] using hval.symm
    have hcmp : ∀ (j₁ j₂ m₁ m₂ : ℕ), j₁ < k → j₂ < k → j₁ ≠ i₀.1 → j₂ ≠ i₀.1 →
        m₁ < p → m₂ < p → u + (j₁ : ZMod p) = m₁ → u + (j₂ : ZMod p) = m₂ →
        legendreBaseColoring p m₁ = legendreBaseColoring p m₂ := by
      intro j₁ j₂ m₁ m₂ hj₁k hj₂k hj₁ hj₂ hm₁ hm₂ hu₁ hu₂
      have hc₁ := hconst ⟨j₁, hj₁k⟩ (hfactor ⟨j₁, hj₁k⟩ ▸ mul_ne_zero hd (hne ⟨j₁, hj₁k⟩ hj₁))
      have hc₂ := hconst ⟨j₂, hj₂k⟩ (hfactor ⟨j₂, hj₂k⟩ ▸ mul_ne_zero hd (hne ⟨j₂, hj₂k⟩ hj₂))
      rw [hfactor ⟨j₁, hj₁k⟩] at hc₁; rw [hfactor ⟨j₂, hj₂k⟩] at hc₂
      have hEq := (legendreBaseColoring_zmod_mul_eq_iff hd (hne ⟨j₁, hj₁k⟩ hj₁)
        (hne ⟨j₂, hj₂k⟩ hj₂)).mp (hc₁.trans hc₂.symm)
      dsimp at hEq; rwa [hu₁, hu₂, ZMod.val_natCast_of_lt hm₁, ZMod.val_natCast_of_lt hm₂] at hEq
    have hi₀_le_R : i₀.1 ≤ finalRunLen p := le_finalRunLen (by omega) fun t ht ↦ by
      rw [show p - 1 - t = p - (t + 1) by omega]
      exact hcmp (i₀.1 - (t + 1)) (i₀.1 - 1) (p - (t + 1)) (p - 1) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega)
        (zmod_add_sub_eq (t + 1) hi₀ (by omega) (by omega))
        (zmod_add_sub_eq 1 hi₀ (by omega) (by omega))
    have hk_le_L : k - 1 - i₀.1 ≤ initialRunLen p := le_initialRunLen (by omega) fun t ht ↦
      hcmp (i₀.1 + (1 + t)) (i₀.1 + 1) (1 + t) 1 (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (zmod_add_add_eq (1 + t) hi₀) (zmod_add_add_eq 1 hi₀)
    have h2 := hcond.2
    split_ifs at h2 with hLR
    · omega
    · have hi₀_pos : 1 ≤ i₀.1 := by omega
      have hk_pos : 1 ≤ k - 1 - i₀.1 := by omega
      exact hLR <| hcmp (i₀.1 + 1) (i₀.1 - 1) 1 (p - 1) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (zmod_add_add_eq 1 hi₀)
        (zmod_add_sub_eq 1 hi₀ (by omega) (by omega))
  · push Not at hhit
    have hu_ne : u ≠ 0 := by simpa using hhit ⟨0, by omega⟩
    let u₀ : ℕ := u.val
    have hu₀_pos : 1 ≤ u₀ := Nat.pos_of_ne_zero fun h0 ↦ hu_ne <| by
      rw [← ZMod.natCast_zmod_val u]; simp [u₀, h0]
    have hu₀_lt : u₀ < p := ZMod.val_lt u
    have hu₀_add : u₀ + k ≤ p := by
      by_contra hgt; apply hhit ⟨p - u₀, by omega⟩
      rw [← ZMod.natCast_zmod_val u, ← Nat.cast_add]
      change ((u₀ + (p - u₀) : ℕ) : ZMod p) = 0
      rw [show u₀ + (p - u₀) = p by omega, ZMod.natCast_self]
    refine hcond.1 u₀ hu₀_pos hu₀_add fun i ↦ ?_
    have hc₀ := hconst ⟨0, by omega⟩ (hfactor ⟨0, by omega⟩ ▸ mul_ne_zero hd (hhit _))
    have hci := hconst i (hfactor i ▸ mul_ne_zero hd (hhit i))
    rw [hfactor ⟨0, by omega⟩] at hc₀; rw [hfactor i] at hci
    have hEq := (legendreBaseColoring_zmod_mul_eq_iff hd (hhit i) (hhit _)).mp
      (hci.trans hc₀.symm)
    have hux : u + (i.1 : ZMod p) = ((u₀ + i.1 : ℕ) : ZMod p) := by
      rw [Nat.cast_add, ZMod.natCast_zmod_val]
    have h0x : u + ((⟨0, by omega⟩ : Fin k).1 : ZMod p) = (u₀ : ZMod p) := by simp [u₀]
    rwa [hux, h0x, ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt hu₀_lt] at hEq

/-- Under `LegendreRunCondition p k` with `p` prime and `k < p`, `legendreBaseColoring p` avoids
monochromatic `k`-term arithmetic progressions on `{0, ..., (k - 1) * p}`. -/
theorem not_hasMonoArithProg_legendreBaseColoring {p k : ℕ} (hp : p.Prime) (hkp : k < p)
    (hcond : LegendreRunCondition p k) :
    ¬ Nat.HasMonoArithProg ((k - 1) * p + 1) (fun _ ↦ k) (fun x ↦ legendreBaseColoring p x.1) := by
  have _ : Fact p.Prime := ⟨hp⟩
  have _ : NeZero p := ⟨hp.ne_zero⟩
  have hk3 : 3 ≤ k := hcond.three_le_k hp.two_le
  rintro ⟨c, a, d, hd, hprog⟩; dsimp only at hprog
  have hlast : a + (k - 1) * d ≤ (k - 1) * p := Nat.lt_succ_iff.mp (hprog (k - 1) (by omega)).1
  have hd_le : d ≤ p :=
    Nat.le_of_mul_le_mul_left (Nat.le_trans (Nat.le_add_left _ a) hlast) (by omega)
  rcases eq_or_lt_of_le hd_le with hdp | hdp
  · rw [hdp] at hlast hprog; have ha0 : a = 0 := by omega
    obtain ⟨_, hc0⟩ := hprog 0 (by omega); obtain ⟨_, hc1⟩ := hprog 1 (by omega)
    simp only [ha0, zero_add, zero_mul, one_mul, legendreBaseColoring_of_dvd (dvd_zero p),
      Nat.zero_div, Nat.zero_mod, legendreBaseColoring_of_dvd dvd_rfl,
      Nat.div_self hp.pos] at hc0 hc1
    have hv := congrArg Fin.val (hc0.trans hc1.symm); simp at hv
  · have hd_zmod : (d : ZMod p) ≠ 0 := by
      rw [ne_eq, ZMod.natCast_eq_zero_iff]; exact Nat.not_dvd_of_pos_of_lt hd hdp
    refine not_const_nonzero_zmod_legendre hp hkp hcond (a : ZMod p) (d : ZMod p) hd_zmod c ?_
    intro i hi; obtain ⟨_, hci⟩ := hprog i.1 i.2
    have hnot_dvd : ¬ p ∣ (a + i.1 * d) := by
      rw [← ZMod.natCast_eq_zero_iff]; simpa [Nat.cast_add, Nat.cast_mul] using hi
    exact ((legendreBaseColoring_eq_iff_legendreSym (zmod_val_not_dvd hi) hnot_dvd).mpr
      (legendreSym_natCast_eq_of_zmod_eq (by simp))).trans hci

/-- Lower bound `(k - 1) * p + 1 < Nat.vanDerWaerden 2 k` from `LegendreRunCondition p k`. -/
theorem lt_vanDerWaerden_of_legendre {p k : ℕ} (hp : p.Prime) (hkp : k < p)
    (hcond : LegendreRunCondition p k) : (k - 1) * p + 1 < Nat.vanDerWaerden 2 k :=
  lt_vanDerWaerden_of_not_hasMonoArithProg (not_hasMonoArithProg_legendreBaseColoring hp hkp hcond)

/-- Cyclic Legendre `2`-colouring of `ZMod p` assigning `z` to `0` and
`legendreBaseColoring p y.val` to nonzero residues `y`. -/
def legendreCyclicColoring (p : ℕ) (z : Fin 2) (y : ZMod p) : Fin 2 :=
  if y = 0 then z else legendreBaseColoring p y.val

/-- Definitional formula for `legendreCyclicColoring`. -/
theorem legendreCyclicColoring_def (p : ℕ) (z : Fin 2) (y : ZMod p) :
    legendreCyclicColoring p z y = if y = 0 then z else legendreBaseColoring p y.val := rfl

/-- Under `LegendreRunCondition p k` with `p` prime and `k < p`, `legendreCyclicColoring p z` is
`k`-polychromatic on `ZMod p` for every choice of `z : Fin 2`. -/
theorem isKPolychromatic_legendreCyclic {p k : ℕ} (hp : p.Prime) (hkp : k < p)
    (hcond : LegendreRunCondition p k) (z : Fin 2) :
    IsKPolychromatic (k := k) (legendreCyclicColoring p z) := by
  have hk1 : 1 ≤ k := le_trans (by decide) (hcond.three_le_k hp.two_le)
  rw [isKPolychromatic_two_iff_avoidsMono hk1]
  intro a d hd hmono
  refine not_const_nonzero_zmod_legendre hp hkp hcond a d hd (legendreCyclicColoring p z a) ?_
  intro i hi; simpa [legendreCyclicColoring_def, hi] using hmono i

/-! ### 3. Cyclic zipper colourings -/

/-- The quadratic nonresidue bit on `ZMod p`: `1` if `legendreSym p y.val = -1` (for `p` prime),
and `0` otherwise. -/
def legendreBit (p : ℕ) (y : ZMod p) : Fin 2 :=
  if hp : p.Prime then
    let _ : Fact p.Prime := ⟨hp⟩
    if legendreSym p y.val = -1 then 1 else 0
  else 0

/-- Definitional formula for `legendreBit` when `p` is prime. -/
theorem legendreBit_def (p : ℕ) [Fact p.Prime] (y : ZMod p) :
    legendreBit p y = if legendreSym p y.val = -1 then 1 else 0 := by
  have hp : p.Prime := Fact.out; simp [legendreBit, hp]

/-- Multiplicativity of `legendreBit` on nonzero elements of `ZMod p` for prime `p`. -/
theorem legendreBit_mul {p : ℕ} [Fact p.Prime] {x y : ZMod p} (hx : x ≠ 0) (hy : y ≠ 0) :
    legendreBit p (x * y) = legendreBit p x + legendreBit p y := by
  have hx0 : ((x.val : ℤ) : ZMod p) ≠ 0 := by
    rw [Int.cast_natCast, ne_eq, ZMod.natCast_eq_zero_iff]; exact zmod_val_not_dvd hx
  have hy0 : ((y.val : ℤ) : ZMod p) ≠ 0 := by
    rw [Int.cast_natCast, ne_eq, ZMod.natCast_eq_zero_iff]; exact zmod_val_not_dvd hy
  rw [legendreBit_def, legendreBit_def, legendreBit_def, legendreSym_zmod_mul x y]
  rcases legendreSym.eq_one_or_neg_one p hx0 with hx1 | hx1 <;>
    rcases legendreSym.eq_one_or_neg_one p hy0 with hy1 | hy1 <;> · rw [hx1, hy1]; decide

/-- The cyclic zipper base `2`-colouring on `ℕ` built from a spine colouring `β : ℕ → Fin 2`. -/
def zipperBaseColoring (p : ℕ) (β : ℕ → Fin 2) (x : ℕ) : Fin 2 :=
  if p ∣ x then β (x / p) else legendreBit p (x : ZMod p) + ⟨x % 2, Nat.mod_lt _ (by decide)⟩

/-- Definitional formula for `zipperBaseColoring`. -/
theorem zipperBaseColoring_def (p : ℕ) (β : ℕ → Fin 2) (x : ℕ) :
    zipperBaseColoring p β x = if p ∣ x then β (x / p)
      else legendreBit p (x : ZMod p) + ⟨x % 2, Nat.mod_lt _ (by decide)⟩ := rfl

/-- Evaluation of `zipperBaseColoring` on multiples of `p`. -/
@[simp] theorem zipperBaseColoring_of_dvd {p : ℕ} {β : ℕ → Fin 2} {x : ℕ} (h : p ∣ x) :
    zipperBaseColoring p β x = β (x / p) := by simp [zipperBaseColoring, h]

/-- Evaluation of `zipperBaseColoring` on non-multiples of `p`. -/
theorem zipperBaseColoring_of_not_dvd {p : ℕ} {β : ℕ → Fin 2} {x : ℕ} (h : ¬ p ∣ x) :
    zipperBaseColoring p β x =
      legendreBit p (x : ZMod p) + ⟨x % 2, Nat.mod_lt _ (by decide)⟩ := by
  simp [zipperBaseColoring, h]

/-- Validity condition on the spine `β : ℕ → Fin 2` for a zipper colouring of length `k`. -/
def IsValidZipperSpine (k : ℕ) (β : ℕ → Fin 2) : Prop :=
  (∀ u : ℕ, u + k ≤ 2 * k - 1 → ¬ ∀ i : Fin k, β (u + i.1) = β u) ∧
    ¬ ∀ i : Fin k, β (2 * i.1) = β 0

/-- Definitional equality for `IsValidZipperSpine`. -/
theorem isValidZipperSpine_def (k : ℕ) (β : ℕ → Fin 2) : IsValidZipperSpine k β =
    ((∀ u : ℕ, u + k ≤ 2 * k - 1 → ¬ ∀ i : Fin k, β (u + i.1) = β u) ∧
      ¬ ∀ i : Fin k, β (2 * i.1) = β 0) := rfl

/-- Unfolding equivalence for `IsValidZipperSpine`. -/
@[simp, grind =] theorem isValidZipperSpine_iff {k : ℕ} {β : ℕ → Fin 2} :
    IsValidZipperSpine k β ↔ (∀ u : ℕ, u + k ≤ 2 * k - 1 → ¬ ∀ i : Fin k, β (u + i.1) = β u) ∧
      ¬ ∀ i : Fin k, β (2 * i.1) = β 0 := Iff.rfl

/-- Explicit construction of a valid zipper spine `β : ℕ → Fin 2` whenever `3 ≤ k`: the indicator
of `{k - 1}` for odd `k`, and of `{0, k - 1}` for even `k`. -/
theorem exists_zipper_spine_of_three_le {k : ℕ} (hk : 3 ≤ k) :
    ∃ β : ℕ → Fin 2, IsValidZipperSpine k β := by
  by_cases hodd : k % 2 = 1
  · refine ⟨fun n ↦ if n = k - 1 then 1 else 0, fun u hu hconst ↦ ?_, fun hev ↦ ?_⟩
    · by_cases huk : u = k - 1
      · have h1 := hconst ⟨1, by omega⟩; simp [huk] at h1
      · have hj := hconst ⟨k - 1 - u, by omega⟩
        simp [show u + (k - 1 - u) = k - 1 by omega, huk] at hj
    · have h0 := hev ⟨(k - 1) / 2, by omega⟩
      simp [show 2 * ((k - 1) / 2) = k - 1 by omega, show 0 ≠ k - 1 by omega] at h0
  · refine ⟨fun n ↦ if n = 0 ∨ n = k - 1 then 1 else 0, fun u hu hconst ↦ ?_, fun hev ↦ ?_⟩
    · by_cases hu0 : u = 0
      · have h1 := hconst ⟨1, by omega⟩; simp [hu0, show 1 ≠ k - 1 by omega] at h1
      · by_cases huk : u = k - 1
        · have h1 := hconst ⟨1, by omega⟩; simp [huk] at h1
        · have hj := hconst ⟨k - 1 - u, by omega⟩
          simp [show u + (k - 1 - u) = k - 1 by omega, hu0, huk] at hj
    · have h1 := hev ⟨1, by omega⟩; simp [show 2 ≠ k - 1 by omega] at h1

/-- Cyclic window conditions `(Z1)` and `(Z2)` on `ZMod p`. -/
def ZipperWindowCondition (p k : ℕ) : Prop :=
  (∀ u : ZMod p, ¬ ∃ c : Fin 2, ∀ i : Fin k, u + (i.1 : ZMod p) ≠ 0 →
    legendreBit p (u + (i.1 : ZMod p)) = c) ∧
  (∀ u : ZMod p, ¬ ∃ c : Fin 2, ∀ i : Fin k, u + (i.1 : ZMod p) ≠ 0 →
    legendreBit p (u + (i.1 : ZMod p)) + ⟨i.1 % 2, Nat.mod_lt _ (by decide)⟩ = c)

/-- Definitional equality for `ZipperWindowCondition`. -/
theorem zipperWindowCondition_def (p k : ℕ) : ZipperWindowCondition p k =
    ((∀ u : ZMod p, ¬ ∃ c : Fin 2, ∀ i : Fin k, u + (i.1 : ZMod p) ≠ 0 →
      legendreBit p (u + (i.1 : ZMod p)) = c) ∧
    (∀ u : ZMod p, ¬ ∃ c : Fin 2, ∀ i : Fin k, u + (i.1 : ZMod p) ≠ 0 →
      legendreBit p (u + (i.1 : ZMod p)) + ⟨i.1 % 2, Nat.mod_lt _ (by decide)⟩ = c)) := rfl

/-- Unfolding equivalence for `ZipperWindowCondition`. -/
@[simp, grind =] theorem zipperWindowCondition_iff {p k : ℕ} : ZipperWindowCondition p k ↔
    (∀ u : ZMod p, ¬ ∃ c : Fin 2, ∀ i : Fin k, u + (i.1 : ZMod p) ≠ 0 →
      legendreBit p (u + (i.1 : ZMod p)) = c) ∧
    (∀ u : ZMod p, ¬ ∃ c : Fin 2, ∀ i : Fin k, u + (i.1 : ZMod p) ≠ 0 →
      legendreBit p (u + (i.1 : ZMod p)) + ⟨i.1 % 2, Nat.mod_lt _ (by decide)⟩ = c) := Iff.rfl

/-- Condition `(Z1)` at `u = 0` automatically forces `3 ≤ k`. -/
theorem ZipperWindowCondition.three_le_k {p k : ℕ} (hZ : ZipperWindowCondition p k) : 3 ≤ k := by
  by_contra hlt
  refine hZ.1 0 ⟨legendreBit p (1 : ZMod p), fun i hi ↦ ?_⟩
  have hi_val : i.1 = 1 := by
    have hk2 : k ≤ 2 := by omega
    rcases Nat.eq_zero_or_pos i.1 with h0 | _
    · exfalso; simp [h0] at hi
    · omega
  simp [hi_val]

private lemma fin2_add_cancel_aux {x y z c : Fin 2} (h : x + y + z = c) : y = c + x + z := by
  revert x y z c; decide

private lemma fin2_add_cancel_odd {x y a z c : Fin 2} (h : (x + y) + (a + z) = c) :
    y + z = c + a + x := by revert x y a z c; decide

private lemma fin2_mod_ne_add_odd {a p : ℕ} (hp : p % 2 = 1) :
    (⟨a % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) ≠
      ⟨(a + p) % 2, Nat.mod_lt _ (by decide)⟩ := by
  intro heq; have hv := congrArg Fin.val heq; dsimp at hv; omega

private lemma fin2_mod_add_even {a d i : ℕ} (hd : d % 2 = 0) :
    (⟨(a + i * d) % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) =
      ⟨a % 2, Nat.mod_lt _ (by decide)⟩ := by
  ext; dsimp; obtain ⟨m, rfl⟩ := Nat.dvd_of_mod_eq_zero hd
  rw [show a + i * (2 * m) = a + 2 * (i * m) by ring, Nat.add_mul_mod_self_left]

private lemma fin2_mod_add_odd {a d i : ℕ} (hd : d % 2 = 1) :
    (⟨(a + i * d) % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) =
      ⟨a % 2, Nat.mod_lt _ (by decide)⟩ + ⟨i % 2, Nat.mod_lt _ (by decide)⟩ := by
  ext; dsimp
  have hd_eq : d = 2 * (d / 2) + 1 := by omega
  have h : a + i * d = a + i + 2 * (i * (d / 2)) := by nlinarith
  rw [h, Nat.add_mul_mod_self_left, Fin.val_add, Nat.add_mod a i 2]

private lemma not_const_nonzero_zmod_zipper {p k : ℕ} (hp : p.Prime)
    (hZ : ZipperWindowCondition p k) (a : ℕ) {d : ℕ} (hd : ¬ p ∣ d) (c : Fin 2) :
    ¬ ∀ i : Fin k, (a : ZMod p) + (i.1 : ZMod p) * (d : ZMod p) ≠ 0 →
      legendreBit p ((a + i.1 * d : ℕ) : ZMod p) +
        ⟨(a + i.1 * d) % 2, Nat.mod_lt _ (by decide)⟩ = c := by
  have _ : Fact p.Prime := ⟨hp⟩
  intro hconst
  have hd_z : (d : ZMod p) ≠ 0 := by rwa [ne_eq, ZMod.natCast_eq_zero_iff]
  let u : ZMod p := (a : ZMod p) * (d : ZMod p)⁻¹
  have hfactor : ∀ i : Fin k, ((a + i.1 * d : ℕ) : ZMod p) =
      (d : ZMod p) * (u + (i.1 : ZMod p)) := fun i ↦ by
    rw [Nat.cast_add, Nat.cast_mul, mul_add,
      show (d : ZMod p) * u = (a : ZMod p) by simp [u, mul_left_comm, mul_inv_cancel₀ hd_z],
      mul_comm (d : ZMod p) (i.1 : ZMod p)]
  rcases Nat.mod_two_eq_zero_or_one d with hd2 | hd2
  · refine hZ.1 u ⟨c + legendreBit p (d : ZMod p) + ⟨a % 2, Nat.mod_lt _ (by decide)⟩,
      fun i hi ↦ ?_⟩
    have hcol := hconst i (by
      simpa [← Nat.cast_mul, ← Nat.cast_add, hfactor i] using mul_ne_zero hd_z hi)
    rw [hfactor i, legendreBit_mul hd_z hi, fin2_mod_add_even hd2] at hcol
    exact fin2_add_cancel_aux hcol
  · refine hZ.2 u ⟨c + ⟨a % 2, Nat.mod_lt _ (by decide)⟩ + legendreBit p (d : ZMod p),
      fun i hi ↦ ?_⟩
    have hcol := hconst i (by
      simpa [← Nat.cast_mul, ← Nat.cast_add, hfactor i] using mul_ne_zero hd_z hi)
    rw [hfactor i, legendreBit_mul hd_z hi, fin2_mod_add_odd hd2] at hcol
    exact fin2_add_cancel_odd hcol

/-- Under `IsValidZipperSpine k β` and `ZipperWindowCondition p k` (for an odd prime `p > k`),
`zipperBaseColoring p β` avoids monochromatic `k`-term arithmetic progressions on
`{0, ..., 2 * (k - 1) * p}`. -/
theorem not_hasMonoArithProg_zipperBaseColoring {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hkp : k < p) {β : ℕ → Fin 2} (hβ : IsValidZipperSpine k β)
    (hZ : ZipperWindowCondition p k) :
    ¬ Nat.HasMonoArithProg (2 * (k - 1) * p + 1) (fun _ ↦ k)
      (fun x ↦ zipperBaseColoring p β x.1) := by
  have hk3 : 3 ≤ k := hZ.three_le_k
  have hp_pos : 0 < p := by omega
  rintro ⟨c, a, d, hd, hprog⟩; dsimp only at hprog
  have hlast : a + (k - 1) * d ≤ 2 * (k - 1) * p := Nat.lt_succ_iff.mp (hprog (k - 1) (by omega)).1
  have hd_le : d ≤ 2 * p := Nat.le_of_mul_le_mul_left (Nat.le_trans (Nat.le_add_left _ a)
    (by linarith [show 2 * (k - 1) * p = (k - 1) * (2 * p) by ring])) (by omega)
  by_cases hpd : p ∣ d
  · obtain ⟨m, rfl⟩ := hpd
    have hm12 : m = 1 ∨ m = 2 := by
      have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hd
      have hm_le : m ≤ 2 := Nat.le_of_mul_le_mul_left (by linarith : p * m ≤ p * 2) hp_pos
      omega
    rcases hm12 with rfl | rfl
    · rw [Nat.mul_one] at hlast hprog
      by_cases hpa : p ∣ a
      · obtain ⟨u, rfl⟩ := hpa
        refine hβ.1 u (by
          have hle := Nat.le_of_mul_le_mul_right
            (by nlinarith : (u + (k - 1)) * p ≤ (2 * (k - 1)) * p) hp_pos; omega) fun i ↦ ?_
        obtain ⟨_, hc0⟩ := hprog 0 (by omega); obtain ⟨_, hci⟩ := hprog i.1 i.2
        have h0' : (p * u + 0 * p) / p = u := by
          rw [Nat.zero_mul, Nat.add_zero, Nat.mul_div_cancel_left _ hp_pos]
        have hi' : (p * u + i.1 * p) / p = u + i.1 := by
          rw [show p * u + i.1 * p = (u + i.1) * p by ring, Nat.mul_div_cancel _ hp_pos]
        rw [zipperBaseColoring_of_dvd ⟨u, by ring⟩, h0'] at hc0
        rw [zipperBaseColoring_of_dvd ⟨u + i.1, by ring⟩, hi'] at hci
        exact hci.trans hc0.symm
      · obtain ⟨_, hc0⟩ := hprog 0 (by omega); obtain ⟨_, hc1⟩ := hprog 1 (by omega)
        rw [zipperBaseColoring_of_not_dvd (by simpa using hpa), Nat.zero_mul, Nat.add_zero] at hc0
        rw [zipperBaseColoring_of_not_dvd (by rwa [Nat.one_mul, Nat.dvd_add_self_right]),
          Nat.one_mul, show ((a + p : ℕ) : ZMod p) = (a : ZMod p) by simp] at hc1
        have hp_odd : p % 2 = 1 := Or.resolve_left hp.eq_two_or_odd hp2 |> fun ho ↦ by omega
        exact fin2_mod_ne_add_odd hp_odd (add_left_cancel (hc0.trans hc1.symm))
    · have ha0 : a = 0 := by nlinarith
      subst ha0; refine hβ.2 fun i ↦ ?_
      obtain ⟨_, hc0⟩ := hprog 0 (by omega); obtain ⟨_, hci⟩ := hprog i.1 i.2
      have hi' : (0 + i.1 * (p * 2)) / p = 2 * i.1 := by
        rw [Nat.zero_add, show i.1 * (p * 2) = p * (2 * i.1) by ring,
          Nat.mul_div_cancel_left _ hp_pos]
      rw [zipperBaseColoring_of_dvd (by simp), Nat.zero_mul, Nat.add_zero, Nat.zero_div] at hc0
      rw [zipperBaseColoring_of_dvd ⟨i.1 * 2, by ring⟩, hi'] at hci
      exact hci.trans hc0.symm
  · refine not_const_nonzero_zmod_zipper hp hZ a hpd c fun i hi ↦ ?_
    obtain ⟨_, hci⟩ := hprog i.1 i.2
    have hnd : ¬ p ∣ a + i.1 * d := by
      rw [← ZMod.natCast_eq_zero_iff]; simpa [Nat.cast_add, Nat.cast_mul] using hi
    simpa [zipperBaseColoring_of_not_dvd hnd] using hci

/-- Lower bound `2 * (k - 1) * p + 1 < Nat.vanDerWaerden 2 k` from `IsValidZipperSpine` and
`ZipperWindowCondition`. -/
theorem lt_vanDerWaerden_of_zipper {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hkp : k < p)
    {β : ℕ → Fin 2} (hβ : IsValidZipperSpine k β) (hZ : ZipperWindowCondition p k) :
    2 * (k - 1) * p + 1 < Nat.vanDerWaerden 2 k :=
  lt_vanDerWaerden_of_not_hasMonoArithProg
    (not_hasMonoArithProg_zipperBaseColoring hp hp2 hkp hβ hZ)

/-- Cyclic zipper `2`-colouring of `ZMod (2 * p)` assigning `z₀` to `0`, `z₁` to `p`, and
`legendreBit p (y.val : ZMod p) + (y.val % 2)` elsewhere. -/
def zipperCyclicColoring (p : ℕ) (z₀ z₁ : Fin 2) (y : ZMod (2 * p)) : Fin 2 :=
  if y.val = 0 then z₀ else if y.val = p then z₁
  else legendreBit p (y.val : ZMod p) + ⟨y.val % 2, Nat.mod_lt _ (by decide)⟩

/-- Definitional formula for `zipperCyclicColoring`. -/
theorem zipperCyclicColoring_def (p : ℕ) (z₀ z₁ : Fin 2) (y : ZMod (2 * p)) :
    zipperCyclicColoring p z₀ z₁ y = if y.val = 0 then z₀ else if y.val = p then z₁
      else legendreBit p (y.val : ZMod p) + ⟨y.val % 2, Nat.mod_lt _ (by decide)⟩ := rfl

private lemma zipperCyclicColoring_of_val_ne {p : ℕ} (z₀ z₁ : Fin 2) {y : ZMod (2 * p)}
    (h0 : y.val ≠ 0) (hp : y.val ≠ p) : zipperCyclicColoring p z₀ z₁ y =
      legendreBit p (y.val : ZMod p) + ⟨y.val % 2, Nat.mod_lt _ (by decide)⟩ := by
  simp [zipperCyclicColoring, h0, hp]

/-- Under `ZipperWindowCondition p k` (with `p > k` an odd prime) and `z₀ ≠ z₁`,
`zipperCyclicColoring p z₀ z₁` is `k`-polychromatic on `ZMod (2 * p)`. -/
theorem isKPolychromatic_zipperCyclic {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hkp : k < p)
    (hZ : ZipperWindowCondition p k) {z₀ z₁ : Fin 2} (hz : z₀ ≠ z₁) :
    IsKPolychromatic (k := k) (zipperCyclicColoring p z₀ z₁) := by
  have hk3 : 3 ≤ k := hZ.three_le_k
  have hp_pos : 0 < p := by omega
  have _ : NeZero (2 * p) := ⟨Nat.mul_ne_zero (by decide) hp_pos.ne'⟩
  rw [isKPolychromatic_two_iff_avoidsMono (by omega)]
  intro a d hd hmono
  let c := zipperCyclicColoring p z₀ z₁ a
  have hd_pos : 0 < d.val := Nat.pos_of_ne_zero fun h0 ↦ hd <| by
    rw [← ZMod.natCast_zmod_val d, h0, Nat.cast_zero]
  by_cases hpd : p ∣ d.val
  · obtain ⟨m, hm⟩ := hpd
    have hm1 : m = 1 := by
      have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, Nat.mul_zero] at hm; omega
      nlinarith [ZMod.val_lt d]
    have hd_eq : d = (p : ZMod (2 * p)) := by
      rw [← ZMod.natCast_zmod_val d, hm, hm1, Nat.mul_one]
    have h0 : zipperCyclicColoring p z₀ z₁ a = c := rfl
    have h1 : zipperCyclicColoring p z₀ z₁ (a + d) = c := by simpa using hmono ⟨1, by omega⟩
    have had_val : (a + d).val = (a.val + p) % (2 * p) := by
      nth_rw 1 [← ZMod.natCast_zmod_val a]; rw [hd_eq, ← Nat.cast_add, ZMod.val_natCast]
    have hlt_a : a.val < 2 * p := ZMod.val_lt a
    have hlt_ad : (a + d).val < 2 * p := ZMod.val_lt (a + d)
    have had_cases : (a + d).val = a.val + p ∨ (a + d).val + p = a.val := by
      rw [had_val]
      rcases lt_or_ge (a.val + p) (2 * p) with hsm | hlg
      · exact Or.inl (Nat.mod_eq_of_lt hsm)
      · exact Or.inr (by rw [Nat.mod_eq_sub_mod hlg, Nat.mod_eq_of_lt (by omega)]; omega)
    by_cases ha0 : a.val = 0
    · have hadp : (a + d).val = p := by omega
      simp only [zipperCyclicColoring_def, ha0, ↓reduceIte, hadp, hp_pos.ne'] at h0 h1
      exact hz (h0.trans h1.symm)
    · by_cases hap : a.val = p
      · have had0 : (a + d).val = 0 := by omega
        simp only [zipperCyclicColoring_def, hap, hp_pos.ne', ↓reduceIte, had0] at h0 h1
        exact hz (h1.trans h0.symm)
      · rw [zipperCyclicColoring_of_val_ne z₀ z₁ ha0 hap] at h0
        rw [zipperCyclicColoring_of_val_ne z₀ z₁ (by omega) (by omega)] at h1
        have hcast : (((a + d).val : ℕ) : ZMod p) = (a.val : ZMod p) := by
          rw [had_val, ← ZMod.natCast_mod, Nat.mod_mod_of_dvd _ (dvd_mul_left p 2),
            Nat.add_mod_right, ZMod.natCast_mod]
        rw [hcast] at h1
        have hp_odd : p % 2 = 1 := Or.resolve_left hp.eq_two_or_odd hp2 |> fun ho ↦ by omega
        have hmod2 : (a + d).val % 2 = (a.val + p) % 2 := by
          rw [had_val, Nat.mod_mod_of_dvd _ (dvd_mul_right 2 p)]
        exact fin2_mod_ne_add_odd hp_odd
          ((add_left_cancel (h0.trans h1.symm)).trans (by simp [hmod2]))
  · refine not_const_nonzero_zmod_zipper hp hZ a.val hpd c fun i hi ↦ ?_
    have hterm_val : (a + (i.1 : ZMod (2 * p)) * d).val = (a.val + i.1 * d.val) % (2 * p) := by
      nth_rw 1 [← ZMod.natCast_zmod_val a, ← ZMod.natCast_zmod_val d]
      rw [← Nat.cast_mul, ← Nat.cast_add, ZMod.val_natCast]
    have hnot_dvd : ¬ p ∣ (a + (i.1 : ZMod (2 * p)) * d).val := by
      rw [hterm_val, ← ZMod.natCast_eq_zero_iff, ← ZMod.natCast_mod,
        Nat.mod_mod_of_dvd _ (dvd_mul_left p 2), ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul]
      exact hi
    have hcast_p : (((a + (i.1 : ZMod (2 * p)) * d).val : ℕ) : ZMod p) =
        ((a.val + i.1 * d.val : ℕ) : ZMod p) := by
      rw [hterm_val, ← ZMod.natCast_mod, Nat.mod_mod_of_dvd _ (dvd_mul_left p 2), ZMod.natCast_mod]
    have hmod2 : (a + (i.1 : ZMod (2 * p)) * d).val % 2 = (a.val + i.1 * d.val) % 2 := by
      rw [hterm_val, Nat.mod_mod_of_dvd _ (dvd_mul_right 2 p)]
    have hcol := hmono i
    rw [zipperCyclicColoring_of_val_ne z₀ z₁ (fun h0 ↦ hnot_dvd (by rw [h0]; exact dvd_zero p))
      (fun hpeq ↦ hnot_dvd (by rw [hpeq])), hcast_p] at hcol
    simpa [hmod2] using hcol

/-! ### 4. Concrete non-vacuity checks -/

/-- Non-vacuity witness for `LegendreRunCondition` in the matching-endpoint regime (`p = 5, k = 4`),
yielding `16 < Nat.vanDerWaerden 2 4`. -/
theorem nonvacuity_legendreRunCondition_five_four : LegendreRunCondition 5 4 := by
  refine ⟨fun u hu1 hup h ↦ ?_, by decide⟩
  obtain rfl : u = 1 := by omega
  exact absurd (h ⟨1, by decide⟩) (by decide)

/-- Non-vacuity witness for `LegendreRunCondition` in the distinct-endpoint regime (`p = 7, k = 4`),
yielding `22 < Nat.vanDerWaerden 2 4`. -/
theorem nonvacuity_legendreRunCondition_seven_four : LegendreRunCondition 7 4 := by
  refine ⟨fun u hu1 hup h ↦ ?_, by decide⟩
  have hcases : u = 1 ∨ u = 2 ∨ u = 3 := by omega
  rcases hcases with rfl | rfl | rfl
  · exact absurd (h ⟨2, by decide⟩) (by decide)
  · exact absurd (h ⟨1, by decide⟩) (by decide)
  · exact absurd (h ⟨1, by decide⟩) (by decide)

/-- Non-vacuity witness for `ZipperWindowCondition` at `p = 11`, `k = 5`, yielding
`89 < Nat.vanDerWaerden 2 5` via `lt_vanDerWaerden_of_zipper`. -/
theorem nonvacuity_zipperWindowCondition_eleven_five : ZipperWindowCondition 11 5 := by
  have h1 : ∀ u : Fin 11, ¬ ∃ c : Fin 2, ∀ i : Fin 5, (u.1 : ZMod 11) + (i.1 : ZMod 11) ≠ 0 →
      legendreBit 11 ((u.1 : ZMod 11) + (i.1 : ZMod 11)) = c := by decide
  have h2 : ∀ u : Fin 11, ¬ ∃ c : Fin 2, ∀ i : Fin 5, (u.1 : ZMod 11) + (i.1 : ZMod 11) ≠ 0 →
      legendreBit 11 ((u.1 : ZMod 11) + (i.1 : ZMod 11)) +
        ⟨i.1 % 2, Nat.mod_lt _ (by decide)⟩ = c := by decide
  exact ⟨fun u ↦ by simpa [ZMod.natCast_zmod_val] using h1 ⟨u.val, ZMod.val_lt u⟩,
    fun u ↦ by simpa [ZMod.natCast_zmod_val] using h2 ⟨u.val, ZMod.val_lt u⟩⟩

end Papers.arxiv_2610_32000
