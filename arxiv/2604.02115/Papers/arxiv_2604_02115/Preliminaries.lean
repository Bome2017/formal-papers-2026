module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gang Yang, Yaping Mao, "Complete Resolution
   of the Butler-Costello-Graham Conjecture on Monochromatic Constellations", arXiv:2604.02115,
   https://arxiv.org/abs/2604.02115. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.GroupWithZero.Units.Fintype
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.Ring.Int.Units
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Data.Finset.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Rat.Cast.Defs
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import TauCeti.Combinatorics.Hypergraph.Basic

import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

/-!
# Preliminaries on Rational Constellations and Counting

This module formalizes Sections 1 and 2 of Gang Yang and Yaping Mao,
*Complete Resolution of the Butler--Costello--Graham Conjecture on Monochromatic Constellations*
(`arXiv:2604.02115`), under standard Lean axioms.

## Main declarations

* `ConstellationPattern`: strictly increasing rational pattern `0 = q_0 < q_1 < ... < q_k = 1`.
* `ConstellationPattern.lcd`, `ConstellationPattern.coeff`, `ConstellationPattern.IsSymmetric`:
  least common denominator `D`, cleared integer numerators `a_i = D * q_i`, Bézout relation,
  minimality of `D`, and symmetry `q_i + q_{k - i} = 1`.
* `endpointPairs`, `orderedCoord`, `orderedConstellation`, `constellation`, `orderedConstellations`,
  `constellations`, `constellationHypergraph`: endpoint parametrization of `Q`-constellations in
  `[n]` (`Finset.Icc 1 n`) and the associated `(k + 1)`-uniform hypergraph.
* `TwoColoring`, `monoOrderedCount`, `monoCount`, `gammaRand`, `ButlerCostelloGrahamConjecture`:
  two-colorings `[n] → {±1}`, ordered and unordered monochromatic counts, random-coloring
  coefficient, and the Butler--Costello--Graham conjecture statement.
* `uniformColoringPMF`, `expectedUniformMonoCount`: uniformly random two-coloring on `[n]` and
  the expectation formula `2⁻ᵏ * |C_Q(n)| = γ_rand(Q) n² + O_Q(n)`.

## Source correspondence

* Two-point pattern lower bound (`twoPoint_lower_bound`): Section 1.
* Butler--Costello--Graham problem (`con`, `ButlerCostelloGrahamConjecture`): Section 1.
* Endpoint parametrization (`pro-1`, `isHomotheticConstellation_iff_mem_constellations`): Section 2.
* Distinctness of coordinates (`lem:distinct`, `orderedConstellation_injective`,
  `card_constellation`): Section 2.1.
* Ordered versus unordered constellations (`lem:actual-ordered`, `endpoints_eq_of_constellation_eq`,
  `constellation_swap_eq_iff`, `card_constellations_of_not_isSymmetric`,
  `card_constellations_of_isSymmetric`): Section 2.1.
* Total counts and random-coloring coefficient (`subsec:total-counts`,
  `abs_card_orderedConstellations_sub_le`, `expectedUniformMonoCount_eq`,
  `abs_expectedUniformMonoCount_sub_le`): Section 2.2.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_02115

open Finset

/-! ### Rational Constellation Patterns and Arithmetic Invariants -/

/-- A rational constellation pattern of length `k + 1`: a strictly increasing rational sequence
`0 = q_0 < q_1 < ... < q_k = 1`. -/
structure ConstellationPattern (k : ℕ) where
  /-- The sequence of rational pattern coordinates. -/
  seq : Fin (k + 1) → ℚ
  /-- The sequence is strictly increasing. -/
  strictMono : StrictMono seq
  /-- The initial coordinate is `0`. -/
  zero_eq : seq 0 = 0
  /-- The final coordinate is `1`. -/
  last_eq : seq (Fin.last k) = 1

namespace ConstellationPattern

section PatternBasics

variable {k : ℕ}

/-- Function coercion for `ConstellationPattern k` via its coordinate sequence. -/
instance : DFunLike (ConstellationPattern k) (Fin (k + 1)) (fun _ ↦ ℚ) where
  coe := seq
  coe_injective P Q h := by cases P; cases Q; congr

@[ext]
theorem ext {P Q : ConstellationPattern k} (h : ∀ i, P i = Q i) : P = Q := DFunLike.ext P Q h

theorem seq_eq_apply (Q : ConstellationPattern k) (i : Fin (k + 1)) : Q.seq i = Q i := rfl

@[simp]
theorem apply_zero (Q : ConstellationPattern k) : Q 0 = 0 := Q.zero_eq

@[simp]
theorem apply_last (Q : ConstellationPattern k) : Q (Fin.last k) = 1 := Q.last_eq

/-- Every constellation pattern has `1 ≤ k`, since `Q 0 = 0 ≠ 1 = Q (Fin.last k)`. -/
theorem one_le_k (Q : ConstellationPattern k) : 1 ≤ k := by
  by_contra hk
  have hk0 : k = 0 := by omega
  subst hk0
  have h01 : (0 : ℚ) = 1 := Q.apply_zero.symm.trans Q.apply_last
  norm_num at h01

/-- Every coordinate of a constellation pattern is nonnegative. -/
theorem nonneg (Q : ConstellationPattern k) (i : Fin (k + 1)) : 0 ≤ Q i := by
  rw [← Q.apply_zero]
  exact Q.strictMono.monotone (Fin.zero_le i)

/-- Every coordinate of a constellation pattern is at most `1`. -/
theorem le_one (Q : ConstellationPattern k) (i : Fin (k + 1)) : Q i ≤ 1 := by
  rw [← Q.apply_last]
  exact Q.strictMono.monotone (Fin.le_last i)

end PatternBasics

section Witnesses

/-- The canonical two-point constellation pattern `[0, 1]`. -/
def twoPointPattern : ConstellationPattern 1 where
  seq i := (i : ℚ)
  strictMono _ _ hij := Nat.cast_lt.mpr hij
  zero_eq := by simp
  last_eq := by simp

/-- The symmetric three-term arithmetic progression pattern `[0, 1 / 2, 1]`. -/
def threeAPPattern : ConstellationPattern 2 where
  seq i := (i : ℚ) / 2
  strictMono _ _ hij := div_lt_div_of_pos_right (Nat.cast_lt.mpr hij) (by norm_num)
  zero_eq := by norm_num
  last_eq := by norm_num

/-- The symmetric four-term arithmetic progression pattern `[0, 1 / 3, 2 / 3, 1]`. -/
def fourAPPattern : ConstellationPattern 3 where
  seq i := (i : ℚ) / 3
  strictMono _ _ hij := div_lt_div_of_pos_right (Nat.cast_lt.mpr hij) (by norm_num)
  zero_eq := by norm_num
  last_eq := by norm_num

/-- A concrete nonsymmetric four-point constellation pattern `[0, 1 / 4, 1 / 2, 1]`. -/
def nonsymPattern : ConstellationPattern 3 where
  seq i := match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1 / 4 | ⟨2, _⟩ => 1 / 2 | ⟨3, _⟩ => 1
  strictMono i j hij := by fin_cases i <;> fin_cases j <;> simp_all <;> norm_num
  zero_eq := rfl
  last_eq := rfl

end Witnesses

section Denominators

variable {k : ℕ} (Q : ConstellationPattern k)

/-- The least common denominator `D` of the rational coordinates `q_0, ..., q_k` of `Q`. -/
def lcd : ℕ := Finset.univ.lcm (fun i : Fin (k + 1) ↦ (Q i).den)

theorem lcd_def : Q.lcd = Finset.univ.lcm (fun i : Fin (k + 1) ↦ (Q i).den) := rfl

/-- The least common denominator `D` is strictly positive. -/
theorem lcd_pos : 0 < Q.lcd := by
  rw [lcd_def, Nat.pos_iff_ne_zero, Finset.lcm_ne_zero_iff]
  exact fun i _ ↦ (Q i).den_nz

/-- The least common denominator `D` is nonzero. -/
theorem lcd_ne_zero : Q.lcd ≠ 0 := Q.lcd_pos.ne'

/-- Each coordinate denominator divides `Q.lcd`. -/
theorem den_dvd_lcd (i : Fin (k + 1)) : (Q i).den ∣ Q.lcd :=
  Finset.dvd_lcm (Finset.mem_univ i)

/-- The cleared integer numerator `a_i = D * q_i` for `0 ≤ i ≤ k`. -/
def coeff (i : Fin (k + 1)) : ℕ := (Q.lcd / (Q i).den) * (Q i).num.toNat

theorem coeff_def (i : Fin (k + 1)) : Q.coeff i = (Q.lcd / (Q i).den) * (Q i).num.toNat := rfl

/-- In `ℚ`, `a_i = D * q_i`. -/
theorem coeff_cast_rat (i : Fin (k + 1)) : (Q.coeff i : ℚ) = (Q.lcd : ℚ) * Q i := by
  have hdvd := Q.den_dvd_lcd i
  have hden0 : ((Q i).den : ℚ) ≠ 0 := by exact_mod_cast (Q i).den_nz
  have hnum : ((Q i).num.toNat : ℚ) = ((Q i).num : ℚ) := by
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr (Q.nonneg i))
  have hdiv : ((Q.lcd / (Q i).den : ℕ) : ℚ) * ((Q i).den : ℚ) = (Q.lcd : ℚ) := by
    exact_mod_cast Nat.div_mul_cancel hdvd
  rw [coeff_def]
  push_cast
  rw [hnum]
  calc
    ((Q.lcd / (Q i).den : ℕ) : ℚ) * ((Q i).num : ℚ)
        = (((Q.lcd / (Q i).den : ℕ) : ℚ) * ((Q i).den : ℚ)) *
            (((Q i).num : ℚ) / ((Q i).den : ℚ)) := by field_simp [hden0]
    _ = (Q.lcd : ℚ) * Q i := by rw [hdiv, Rat.num_div_den]

/-- In `ℚ`, `q_i = a_i / D`. -/
theorem coeff_div_lcd (i : Fin (k + 1)) : (Q.coeff i : ℚ) / (Q.lcd : ℚ) = Q i := by
  rw [coeff_cast_rat, mul_div_cancel_left₀ _ (by exact_mod_cast Q.lcd_ne_zero)]

@[simp]
theorem coeff_zero : Q.coeff 0 = 0 := by
  exact_mod_cast (by rw [Q.coeff_cast_rat, Q.apply_zero, mul_zero] : (Q.coeff 0 : ℚ) = 0)

@[simp]
theorem coeff_last : Q.coeff (Fin.last k) = Q.lcd := by
  exact_mod_cast (by rw [Q.coeff_cast_rat, Q.apply_last, mul_one] :
    (Q.coeff (Fin.last k) : ℚ) = (Q.lcd : ℚ))

/-- The integer sequence `a_0 < a_1 < ... < a_k` is strictly increasing. -/
theorem coeff_strictMono : StrictMono Q.coeff := by
  intro i j hij
  have hD : (0 : ℚ) < (Q.lcd : ℚ) := by exact_mod_cast Q.lcd_pos
  exact_mod_cast (by
    rw [Q.coeff_cast_rat, Q.coeff_cast_rat]
    exact mul_lt_mul_of_pos_left (Q.strictMono hij) hD : (Q.coeff i : ℚ) < (Q.coeff j : ℚ))

/-- Every cleared numerator satisfies `a_i ≤ D`. -/
theorem coeff_le_lcd (i : Fin (k + 1)) : Q.coeff i ≤ Q.lcd := by
  simpa using Q.coeff_strictMono.monotone (Fin.le_last i)

/-- Every cleared numerator at `0 < i` is strictly positive. -/
theorem coeff_pos {i : Fin (k + 1)} (hi : 0 < i) : 0 < Q.coeff i := by
  simpa using Q.coeff_strictMono hi

private theorem den_dvd_of_mul_eq_int (q : ℚ) {D' : ℕ} {z : ℤ}
    (h : (z : ℚ) = (D' : ℚ) * q) : q.den ∣ D' := by
  have hden0 : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_nz
  have hq : (z : ℚ) * (q.den : ℚ) = (D' : ℚ) * (q.num : ℚ) := by
    calc (z : ℚ) * (q.den : ℚ) = ((D' : ℚ) * q) * (q.den : ℚ) := by rw [h]
      _ = (D' : ℚ) * ((q.num : ℚ) / (q.den : ℚ)) * (q.den : ℚ) := by rw [Rat.num_div_den]
      _ = (D' : ℚ) * (q.num : ℚ) := by field_simp [hden0]
  have hz : z * (q.den : ℤ) = (D' : ℤ) * q.num := by exact_mod_cast hq
  have hdvd_int : (q.den : ℤ) ∣ (D' : ℤ) * q.num := ⟨z, by linarith⟩
  have hdvd_natAbs : (q.den : ℤ) ∣ ((D' * q.num.natAbs : ℕ) : ℤ) := by
    rw [Nat.cast_mul]
    exact hdvd_int.trans (mul_dvd_mul_left (D' : ℤ) (Int.dvd_natAbs.mpr dvd_rfl))
  exact q.reduced.symm.dvd_of_dvd_mul_right (Int.natCast_dvd_natCast.mp hdvd_natAbs)

/-- Minimality of `D`: any positive `D'` clearing all denominators of `Q` is a multiple of
`Q.lcd`. -/
theorem lcd_minimal {D' : ℕ} (_hD' : 0 < D')
    (h : ∀ i : Fin (k + 1), ∃ z : ℤ, (z : ℚ) = (D' : ℚ) * Q i) : Q.lcd ∣ D' := by
  rw [lcd_def, Finset.lcm_dvd_iff]
  exact fun i _ ↦ let ⟨_, hz⟩ := h i; den_dvd_of_mul_eq_int (Q i) hz

/-- The cleared numerators `a_0, ..., a_k` (note `a_k = D`) are coprime overall: their `gcd` is
`1`. -/
theorem gcd_coeff_eq_one : Finset.univ.gcd Q.coeff = 1 := by
  set g : ℕ := Finset.univ.gcd Q.coeff
  have hg_dvd_D : g ∣ Q.lcd := by
    simpa using Finset.gcd_dvd (f := Q.coeff) (Finset.mem_univ (Fin.last k))
  have hg_pos : 0 < g := Nat.pos_of_dvd_of_pos hg_dvd_D Q.lcd_pos
  have hg0 : (g : ℚ) ≠ 0 := by exact_mod_cast hg_pos.ne'
  set D' : ℕ := Q.lcd / g
  have hD'_mul : g * D' = Q.lcd := Nat.mul_div_cancel' hg_dvd_D
  have hD'_pos : 0 < D' := Nat.div_pos (Nat.le_of_dvd Q.lcd_pos hg_dvd_D) hg_pos
  have hD'_dvd : Q.lcd ∣ D' := by
    apply Q.lcd_minimal hD'_pos
    intro i
    obtain ⟨m, hm⟩ := Finset.gcd_dvd (f := Q.coeff) (Finset.mem_univ i)
    refine ⟨(m : ℤ), ?_⟩
    have hm_rat : (g : ℚ) * ((m : ℤ) : ℚ) = (Q.coeff i : ℚ) := by exact_mod_cast hm.symm
    exact mul_left_cancel₀ hg0 (by
      rw [hm_rat, Q.coeff_cast_rat i, ← hD'_mul]
      push_cast
      ring)
  have hle : g * D' ≤ 1 * D' := by
    calc g * D' = Q.lcd := hD'_mul
      _ ≤ D' := Nat.le_of_dvd hD'_pos hD'_dvd
      _ = 1 * D' := (one_mul D').symm
  have hg_le : g ≤ 1 := Nat.le_of_mul_le_mul_right hle hD'_pos
  omega

/-- Any common divisor of `Q.lcd` and all `Q.coeff i` equals `1`. -/
theorem dvd_one_of_dvd_coeff {d : ℕ} (_hd : d ∣ Q.lcd) (hcoeff : ∀ i, d ∣ Q.coeff i) :
    d = 1 := by
  have hd_gcd : d ∣ Finset.univ.gcd Q.coeff := Finset.dvd_gcd fun i _ ↦ hcoeff i
  rw [Q.gcd_coeff_eq_one] at hd_gcd
  exact Nat.eq_one_of_dvd_one hd_gcd

private theorem exists_finset_bezout {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    ∃ c : ι → ℤ, ∑ i ∈ s, c i * (f i : ℤ) = ((s.gcd f : ℕ) : ℤ) := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨fun _ ↦ 0, by simp⟩
  | insert a s ha ih =>
      obtain ⟨c, hc⟩ := ih
      let gA : ℤ := Nat.gcdA (f a) (s.gcd f)
      let gB : ℤ := Nat.gcdB (f a) (s.gcd f)
      have hbez := Nat.gcd_eq_gcd_ab (f a) (s.gcd f)
      refine ⟨fun i ↦ if i = a then gA else gB * c i, ?_⟩
      rw [Finset.sum_insert ha]
      simp only [↓reduceIte]
      have hrest : ∑ i ∈ s, (if i = a then gA else gB * c i) * (f i : ℤ) =
          gB * ∑ i ∈ s, c i * (f i : ℤ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hne : i ≠ a := fun heq ↦ ha (heq ▸ hi)
        simp [hne, mul_assoc]
      rw [hrest, hc, Finset.gcd_insert]
      change gA * (f a : ℤ) + gB * ((s.gcd f : ℕ) : ℤ) =
        ((GCDMonoid.gcd (f a) (s.gcd f) : ℕ) : ℤ)
      rw [gcd_eq_nat_gcd, hbez]
      ring

/-- Bézout identity for the cleared numerators `Q.coeff`: there exist integers `c_i` such that
`∑ i, c_i * a_i = 1`. -/
theorem exists_bezout_coeff :
    ∃ c : Fin (k + 1) → ℤ, ∑ i : Fin (k + 1), c i * (Q.coeff i : ℤ) = 1 := by
  obtain ⟨c, hc⟩ := exists_finset_bezout (Finset.univ : Finset (Fin (k + 1))) Q.coeff
  exact ⟨c, by simpa [Q.gcd_coeff_eq_one] using hc⟩

end Denominators

section Symmetry

variable {k : ℕ} (Q : ConstellationPattern k)

/-- A constellation pattern `Q` is symmetric when `q_i + q_{k - i} = 1` for all `0 ≤ i ≤ k`. -/
def IsSymmetric : Prop := ∀ i : Fin (k + 1), Q i + Q (Fin.rev i) = 1

theorem isSymmetric_def : Q.IsSymmetric ↔ ∀ i : Fin (k + 1), Q i + Q (Fin.rev i) = 1 := Iff.rfl

@[simp, grind =]
theorem isSymmetric_iff : Q.IsSymmetric ↔ ∀ i : Fin (k + 1), Q i + Q (Fin.rev i) = 1 := Iff.rfl

/-- Symmetry in terms of cleared integer numerators: `a_i + a_{k - i} = D` for all `i`. -/
theorem isSymmetric_iff_coeff :
    Q.IsSymmetric ↔ ∀ i : Fin (k + 1), Q.coeff i + Q.coeff (Fin.rev i) = Q.lcd := by
  rw [isSymmetric_iff]
  have hD : (Q.lcd : ℚ) ≠ 0 := by exact_mod_cast Q.lcd_ne_zero
  refine forall_congr' fun i ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · exact_mod_cast (by
      push_cast
      rw [Q.coeff_cast_rat, Q.coeff_cast_rat, ← mul_add, h, mul_one] :
      ((Q.coeff i + Q.coeff (Fin.rev i) : ℕ) : ℚ) = (Q.lcd : ℚ))
  · exact mul_left_cancel₀ hD (by
      rw [mul_add, ← Q.coeff_cast_rat, ← Q.coeff_cast_rat, mul_one]
      exact_mod_cast h)

/-- The two-point pattern `[0, 1]` has least common denominator `1`. -/
theorem lcd_twoPointPattern : twoPointPattern.lcd = 1 := by decide

/-- The three-term AP pattern `[0, 1 / 2, 1]` has least common denominator `2`. -/
theorem lcd_threeAPPattern : threeAPPattern.lcd = 2 := by
  rw [ConstellationPattern.lcd_def]
  apply Nat.dvd_antisymm
  · rw [Finset.lcm_dvd_iff]; intro i _; rw [← ConstellationPattern.seq_eq_apply]
    fin_cases i <;> dsimp [threeAPPattern] <;> norm_num
  · have h1 := ConstellationPattern.den_dvd_lcd threeAPPattern ⟨1, by omega⟩
    have hden : (threeAPPattern ⟨1, by omega⟩).den = 2 := by
      rw [← ConstellationPattern.seq_eq_apply]; dsimp [threeAPPattern]; norm_num
    rwa [hden] at h1

/-- The nonsymmetric pattern `[0, 1 / 4, 1 / 2, 1]` has least common denominator `4`. -/
theorem lcd_nonsymPattern : nonsymPattern.lcd = 4 := by
  rw [ConstellationPattern.lcd_def]
  apply Nat.dvd_antisymm
  · rw [Finset.lcm_dvd_iff]; intro i _; rw [← ConstellationPattern.seq_eq_apply]
    fin_cases i <;> dsimp [nonsymPattern] <;> norm_num
  · have h1 := ConstellationPattern.den_dvd_lcd nonsymPattern ⟨1, by omega⟩
    have hden : (nonsymPattern ⟨1, by omega⟩).den = 4 := by
      rw [← ConstellationPattern.seq_eq_apply]; dsimp [nonsymPattern]; norm_num
    rwa [hden] at h1

/-- The two-point pattern `[0, 1]` is symmetric. -/
theorem isSymmetric_twoPointPattern : twoPointPattern.IsSymmetric := by
  intro i
  rw [← ConstellationPattern.seq_eq_apply, ← ConstellationPattern.seq_eq_apply]
  fin_cases i <;> dsimp [twoPointPattern] <;> norm_num

/-- The three-term arithmetic progression pattern `[0, 1 / 2, 1]` is symmetric. -/
theorem isSymmetric_threeAPPattern : threeAPPattern.IsSymmetric := by
  intro i
  rw [← ConstellationPattern.seq_eq_apply, ← ConstellationPattern.seq_eq_apply]
  fin_cases i <;> dsimp [threeAPPattern] <;> norm_num

/-- The four-term arithmetic progression pattern `[0, 1 / 3, 2 / 3, 1]` is symmetric. -/
theorem isSymmetric_fourAPPattern : fourAPPattern.IsSymmetric := by
  intro i
  rw [← ConstellationPattern.seq_eq_apply, ← ConstellationPattern.seq_eq_apply]
  fin_cases i <;> dsimp [fourAPPattern] <;> norm_num

/-- The pattern `[0, 1 / 4, 1 / 2, 1]` is nonsymmetric. -/
theorem not_isSymmetric_nonsymPattern : ¬ nonsymPattern.IsSymmetric := by
  intro h
  have h1 := h ⟨1, by omega⟩
  have hrev : Fin.rev (⟨1, by omega⟩ : Fin 4) = ⟨2, by omega⟩ := rfl
  rw [hrev, ← ConstellationPattern.seq_eq_apply, ← ConstellationPattern.seq_eq_apply] at h1
  dsimp [nonsymPattern] at h1
  norm_num at h1

end Symmetry

end ConstellationPattern

/-! ### Constellations in `[n]` and Endpoint Parametrization -/

section Constellations

variable {k : ℕ} (Q : ConstellationPattern k)

/-- Valid endpoint pairs `(p, q)` in `[n] × [n]` with `p ≠ q` and `p ≡ q (mod D)`. -/
def endpointPairs (n : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 n) ×ˢ (Finset.Icc 1 n)).filter
    (fun pq ↦ pq.1 ≠ pq.2 ∧ (pq.1 : ℤ) ≡ (pq.2 : ℤ) [ZMOD (Q.lcd : ℤ)])

@[simp]
theorem mem_endpointPairs {n p q : ℕ} :
    (p, q) ∈ endpointPairs Q n ↔
      p ∈ Finset.Icc 1 n ∧ q ∈ Finset.Icc 1 n ∧ p ≠ q ∧
        (p : ℤ) ≡ (q : ℤ) [ZMOD (Q.lcd : ℤ)] := by
  simp [endpointPairs, and_assoc]

/-- Endpoint congruence is symmetric under swapping `(p, q)` to `(q, p)`. -/
theorem endpointPairs_swap {n p q : ℕ} (hpq : (p, q) ∈ endpointPairs Q n) :
    (q, p) ∈ endpointPairs Q n := by
  rw [mem_endpointPairs] at hpq ⊢
  exact ⟨hpq.2.1, hpq.1, hpq.2.2.1.symm, hpq.2.2.2.symm⟩

/-- Integer formula `x_i(p, q) = ((D - a_i) p + a_i q) / D`. -/
def endpointCoord (p q : ℤ) (i : Fin (k + 1)) : ℤ :=
  (((Q.lcd : ℤ) - (Q.coeff i : ℤ)) * p + (Q.coeff i : ℤ) * q) / (Q.lcd : ℤ)

theorem endpointCoord_def (p q : ℤ) (i : Fin (k + 1)) :
    endpointCoord Q p q i =
      (((Q.lcd : ℤ) - (Q.coeff i : ℤ)) * p + (Q.coeff i : ℤ) * q) / (Q.lcd : ℤ) := rfl

private theorem dvd_numerator_endpointCoord {p q : ℤ}
    (hdvd : (Q.lcd : ℤ) ∣ q - p) (i : Fin (k + 1)) :
    (Q.lcd : ℤ) ∣ ((Q.lcd : ℤ) - (Q.coeff i : ℤ)) * p + (Q.coeff i : ℤ) * q := by
  have heq : ((Q.lcd : ℤ) - (Q.coeff i : ℤ)) * p + (Q.coeff i : ℤ) * q =
      (Q.lcd : ℤ) * p + (Q.coeff i : ℤ) * (q - p) := by ring
  rw [heq]
  exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_right hdvd _)

/-- Cleared numerator of `endpointCoord Q p q i` when `D ∣ q - p`. -/
theorem endpointCoord_mul_lcd {p q : ℤ} (hdvd : (Q.lcd : ℤ) ∣ q - p) (i : Fin (k + 1)) :
    endpointCoord Q p q i * (Q.lcd : ℤ) =
      ((Q.lcd : ℤ) - (Q.coeff i : ℤ)) * p + (Q.coeff i : ℤ) * q :=
  Int.ediv_mul_cancel (dvd_numerator_endpointCoord Q hdvd i)

/-- Rational value `x_i(p, q) = p + q_i (q - p)` when `D ∣ q - p`. -/
theorem endpointCoord_cast_rat {p q : ℤ} (hdvd : (Q.lcd : ℤ) ∣ q - p) (i : Fin (k + 1)) :
    (endpointCoord Q p q i : ℚ) = (p : ℚ) + Q i * ((q : ℚ) - (p : ℚ)) := by
  have hD : (Q.lcd : ℚ) ≠ 0 := by exact_mod_cast Q.lcd_ne_zero
  have hmul : (endpointCoord Q p q i : ℚ) * (Q.lcd : ℚ) =
      (((Q.lcd : ℤ) - (Q.coeff i : ℤ)) * p + (Q.coeff i : ℤ) * q : ℤ) := by
    exact_mod_cast endpointCoord_mul_lcd Q hdvd i
  rw [← mul_left_inj' hD, hmul]; push_cast; rw [Q.coeff_cast_rat]; ring

@[simp]
theorem endpointCoord_zero (p q : ℤ) : endpointCoord Q p q 0 = p := by
  have hD0 : (Q.lcd : ℤ) ≠ 0 := by exact_mod_cast Q.lcd_ne_zero
  simp [endpointCoord_def, Int.mul_ediv_cancel_left _ hD0]

@[simp]
theorem endpointCoord_last (p q : ℤ) : endpointCoord Q p q (Fin.last k) = q := by
  have hD0 : (Q.lcd : ℤ) ≠ 0 := by exact_mod_cast Q.lcd_ne_zero
  simp [endpointCoord_def, Int.mul_ediv_cancel_left _ hD0]

/-- The `i`-th coordinate `x_i(p, q)` as a natural number. -/
def orderedCoord (p q : ℕ) (i : Fin (k + 1)) : ℕ :=
  (endpointCoord Q (p : ℤ) (q : ℤ) i).toNat

theorem orderedCoord_def (p q : ℕ) (i : Fin (k + 1)) :
    orderedCoord Q p q i = (endpointCoord Q (p : ℤ) (q : ℤ) i).toNat := rfl

@[simp]
theorem orderedCoord_zero (p q : ℕ) : orderedCoord Q p q 0 = p := by simp [orderedCoord_def]

@[simp]
theorem orderedCoord_last (p q : ℕ) : orderedCoord Q p q (Fin.last k) = q := by
  simp [orderedCoord_def]

/-- Integer interval bounds `1 ≤ x_i(p, q) ≤ n` for `(p, q) ∈ endpointPairs Q n`. -/
theorem endpointCoord_mem_Icc_int {n p q : ℕ} (hpq : (p, q) ∈ endpointPairs Q n)
    (i : Fin (k + 1)) :
    1 ≤ endpointCoord Q (p : ℤ) (q : ℤ) i ∧ endpointCoord Q (p : ℤ) (q : ℤ) i ≤ n := by
  rcases (mem_endpointPairs Q).mp hpq with ⟨hp, hq, _, hmod⟩
  rw [Finset.mem_Icc] at hp hq
  have hdvd : (Q.lcd : ℤ) ∣ (q : ℤ) - (p : ℤ) := Int.modEq_iff_dvd.mp hmod
  have hDpos : (0 : ℤ) < (Q.lcd : ℤ) := by exact_mod_cast Q.lcd_pos
  have ha0 : (0 : ℤ) ≤ (Q.coeff i : ℤ) := by positivity
  have haD : (0 : ℤ) ≤ (Q.lcd : ℤ) - (Q.coeff i : ℤ) := by have := Q.coeff_le_lcd i; omega
  have hp1 : (1 : ℤ) ≤ p := by exact_mod_cast hp.1
  have hpn : (p : ℤ) ≤ n := by exact_mod_cast hp.2
  have hq1 : (1 : ℤ) ≤ q := by exact_mod_cast hq.1
  have hqn : (q : ℤ) ≤ n := by exact_mod_cast hq.2
  have hmul := endpointCoord_mul_lcd Q hdvd i
  exact ⟨Int.le_of_mul_le_mul_right (by rw [hmul]; nlinarith) hDpos,
    Int.le_of_mul_le_mul_right (by rw [hmul]; nlinarith) hDpos⟩

/-- Compatibility of natural and integer coordinates for valid endpoint pairs. -/
theorem orderedCoord_cast_int {n p q : ℕ} (hpq : (p, q) ∈ endpointPairs Q n)
    (i : Fin (k + 1)) :
    (orderedCoord Q p q i : ℤ) = endpointCoord Q (p : ℤ) (q : ℤ) i :=
  Int.toNat_of_nonneg (by have := endpointCoord_mem_Icc_int Q hpq i; omega)

/-- Rational formula `(orderedCoord Q p q i : ℚ) = p + q_i (q - p)`. -/
theorem orderedCoord_cast_rat {n p q : ℕ} (hpq : (p, q) ∈ endpointPairs Q n)
    (i : Fin (k + 1)) :
    (orderedCoord Q p q i : ℚ) = (p : ℚ) + Q i * ((q : ℚ) - (p : ℚ)) := by
  have hdvd : (Q.lcd : ℤ) ∣ (q : ℤ) - (p : ℤ) :=
    Int.modEq_iff_dvd.mp ((mem_endpointPairs Q).mp hpq).2.2.2
  rw [show (orderedCoord Q p q i : ℚ) = (endpointCoord Q (p : ℤ) (q : ℤ) i : ℚ) from
    by exact_mod_cast orderedCoord_cast_int Q hpq i]
  exact_mod_cast endpointCoord_cast_rat Q hdvd i

/-- Every coordinate `x_i(p, q)` for `(p, q) ∈ endpointPairs Q n` lies in `[n]`. -/
theorem orderedCoord_mem_Icc {n p q : ℕ} (hpq : (p, q) ∈ endpointPairs Q n)
    (i : Fin (k + 1)) : orderedCoord Q p q i ∈ Finset.Icc 1 n := by
  have hbounds := endpointCoord_mem_Icc_int Q hpq i
  have hcast := orderedCoord_cast_int Q hpq i
  rw [Finset.mem_Icc]; omega

/-- Every coordinate `x_i(p, q)` lies between `min p q` and `max p q`. -/
theorem orderedCoord_between {n p q : ℕ} (hpq : (p, q) ∈ endpointPairs Q n)
    (i : Fin (k + 1)) : min p q ≤ orderedCoord Q p q i ∧ orderedCoord Q p q i ≤ max p q := by
  have hq := orderedCoord_cast_rat Q hpq i
  have h0 := Q.nonneg i
  have h1 := Q.le_one i
  rcases le_total p q with hpq_le | hqp_le
  · have hpq_q : (p : ℚ) ≤ (q : ℚ) := by exact_mod_cast hpq_le
    rw [min_eq_left hpq_le, max_eq_right hpq_le]
    exact ⟨by exact_mod_cast (by rw [hq]; nlinarith : (p : ℚ) ≤ orderedCoord Q p q i),
      by exact_mod_cast (by rw [hq]; nlinarith : (orderedCoord Q p q i : ℚ) ≤ q)⟩
  · have hqp_q : (q : ℚ) ≤ (p : ℚ) := by exact_mod_cast hqp_le
    rw [min_eq_right hqp_le, max_eq_left hqp_le]
    exact ⟨by exact_mod_cast (by rw [hq]; nlinarith : (q : ℚ) ≤ orderedCoord Q p q i),
      by exact_mod_cast (by rw [hq]; nlinarith : (orderedCoord Q p q i : ℚ) ≤ p)⟩

/-- **Distinctness of coordinates**: for valid endpoints `(p, q)`, the `k + 1` coordinates
`x_0(p, q), ..., x_k(p, q)` are pairwise distinct. -/
theorem orderedCoord_injective {n p q : ℕ} (hpq : (p, q) ∈ endpointPairs Q n) :
    Function.Injective (orderedCoord Q p q) := by
  intro i j hij
  have hne : p ≠ q := ((mem_endpointPairs Q).mp hpq).2.2.1
  have hdiff0 : (q : ℚ) - (p : ℚ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne.symm)
  have hrat : (orderedCoord Q p q i : ℚ) = (orderedCoord Q p q j : ℚ) := by exact_mod_cast hij
  rw [orderedCoord_cast_rat Q hpq i, orderedCoord_cast_rat Q hpq j] at hrat
  have hmul : Q i * ((q : ℚ) - (p : ℚ)) = Q j * ((q : ℚ) - (p : ℚ)) := by linarith
  exact Q.strictMono.injective (mul_right_cancel₀ hdiff0 hmul)

/-- The `ℕ`-valued `Q`-constellation associated to endpoints `(p, q)`. -/
def constellationSet (p q : ℕ) : Finset ℕ := Finset.univ.image (orderedCoord Q p q)

theorem mem_constellationSet {p q x : ℕ} :
    x ∈ constellationSet Q p q ↔ ∃ i : Fin (k + 1), orderedCoord Q p q i = x := by
  simp [constellationSet]

/-- Every `ℕ`-valued `Q`-constellation has cardinality `k + 1`. -/
theorem card_constellationSet {n p q : ℕ} (hpq : (p, q) ∈ endpointPairs Q n) :
    (constellationSet Q p q).card = k + 1 := by
  rw [constellationSet, Finset.card_image_of_injective _ (orderedCoord_injective Q hpq),
    Finset.card_fin]

/-- The ordered `Q`-constellation tuple in `[n]` associated to `(p, q) ∈ endpointPairs Q n`. -/
def orderedConstellation {n : ℕ} (p q : ℕ) (hpq : (p, q) ∈ endpointPairs Q n) :
    Fin (k + 1) → Finset.Icc 1 n :=
  fun i ↦ ⟨orderedCoord Q p q i, orderedCoord_mem_Icc Q hpq i⟩

@[simp]
theorem val_orderedConstellation {n p q : ℕ} (hpq : (p, q) ∈ endpointPairs Q n)
    (i : Fin (k + 1)) : (orderedConstellation Q p q hpq i).1 = orderedCoord Q p q i := rfl

/-- Every ordered `Q`-constellation in `[n]` consists of `k + 1` distinct elements of `[n]`. -/
theorem orderedConstellation_injective {n p q : ℕ} (hpq : (p, q) ∈ endpointPairs Q n) :
    Function.Injective (orderedConstellation Q p q hpq) :=
  fun _ _ hij ↦ orderedCoord_injective Q hpq (congrArg Subtype.val hij)

/-- The underlying unordered `Q`-constellation in `[n]` associated to `(p, q)`. -/
def constellation {n : ℕ} (p q : ℕ) (hpq : (p, q) ∈ endpointPairs Q n) :
    Finset (Finset.Icc 1 n) :=
  Finset.univ.image (orderedConstellation Q p q hpq)

/-- Coercing `constellation Q p q hpq` to `Finset ℕ` recovers `constellationSet Q p q`. -/
theorem image_val_constellation {n p q : ℕ} (hpq : (p, q) ∈ endpointPairs Q n) :
    (constellation Q p q hpq).image Subtype.val = constellationSet Q p q := by
  rw [constellation, Finset.image_image, constellationSet]; rfl

/-- Every `Q`-constellation in `[n]` has exactly `k + 1` distinct points. -/
theorem card_constellation {n p q : ℕ} (hpq : (p, q) ∈ endpointPairs Q n) :
    (constellation Q p q hpq).card = k + 1 := by
  rw [constellation, Finset.card_image_of_injective _ (orderedConstellation_injective Q hpq),
    Finset.card_fin]

/-- The finite set of all ordered `Q`-constellations in `[n]`. -/
def orderedConstellations (n : ℕ) : Finset (Fin (k + 1) → Finset.Icc 1 n) :=
  (endpointPairs Q n).attach.image (fun pq ↦ orderedConstellation Q pq.1.1 pq.1.2 pq.2)

theorem mem_orderedConstellations_iff {n : ℕ} (t : Fin (k + 1) → Finset.Icc 1 n) :
    t ∈ orderedConstellations Q n ↔
      ∃ p q, ∃ hpq : (p, q) ∈ endpointPairs Q n, orderedConstellation Q p q hpq = t := by
  simp only [orderedConstellations, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
    Prod.exists]

/-- The finite set of all `Q`-constellations in `[n]`. -/
def constellations (n : ℕ) : Finset (Finset (Finset.Icc 1 n)) :=
  (endpointPairs Q n).attach.image (fun pq ↦ constellation Q pq.1.1 pq.1.2 pq.2)

theorem mem_constellations_iff {n : ℕ} (S : Finset (Finset.Icc 1 n)) :
    S ∈ constellations Q n ↔
      ∃ p q, ∃ hpq : (p, q) ∈ endpointPairs Q n, constellation Q p q hpq = S := by
  simp only [constellations, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
    Prod.exists]

/-- The `(k + 1)`-uniform hypergraph on `[n]` whose edges are the `Q`-constellations in `[n]`. -/
def constellationHypergraph (n : ℕ) : TauCeti.UniformHypergraph (k + 1) (Finset.Icc 1 n) where
  edges := constellations Q n
  edge_card e he := by
    rcases (mem_constellations_iff Q e).mp he with ⟨p, q, hpq, rfl⟩
    exact card_constellation Q hpq

@[simp]
theorem constellationHypergraph_edges (n : ℕ) :
    (constellationHypergraph Q n).edges = constellations Q n := rfl

/-! ### Homothetic Characterization (`pro-1`) -/

/-- Homothetic description of a `Q`-constellation in `[n]`: a subset `X ⊆ [n]` of the form
`{s + q_0 d, ..., s + q_k d}` with `s, d ∈ ℤ` and `d ≠ 0`. -/
def IsHomotheticConstellation (n : ℕ) (X : Finset ℕ) : Prop :=
  ∃ s d : ℤ, d ≠ 0 ∧
    (∀ i : Fin (k + 1), ∃ x ∈ Finset.Icc 1 n, (x : ℚ) = (s : ℚ) + Q i * (d : ℚ)) ∧
    ∀ x : ℕ, x ∈ X ↔ ∃ i : Fin (k + 1), (x : ℚ) = (s : ℚ) + Q i * (d : ℚ)

theorem isHomotheticConstellation_def (n : ℕ) (X : Finset ℕ) :
    IsHomotheticConstellation Q n X ↔
      ∃ s d : ℤ, d ≠ 0 ∧
        (∀ i : Fin (k + 1), ∃ x ∈ Finset.Icc 1 n, (x : ℚ) = (s : ℚ) + Q i * (d : ℚ)) ∧
        ∀ x : ℕ, x ∈ X ↔ ∃ i : Fin (k + 1), (x : ℚ) = (s : ℚ) + Q i * (d : ℚ) := Iff.rfl

/-- Equivalence between homothetic `Q`-constellations in `[n]` and endpoint pairs in
`endpointPairs Q n`. -/
theorem isHomotheticConstellation_iff_exists_endpointPair {n : ℕ} {X : Finset ℕ} :
    IsHomotheticConstellation Q n X ↔
      ∃ p q, (p, q) ∈ endpointPairs Q n ∧ constellationSet Q p q = X := by
  constructor
  · rintro ⟨s, d, hd, hin, hX⟩
    obtain ⟨p, hp_mem, hp_eq⟩ := hin 0
    obtain ⟨q, hq_mem, hq_eq⟩ := hin (Fin.last k)
    rw [Q.apply_zero, zero_mul, add_zero] at hp_eq
    rw [Q.apply_last, one_mul] at hq_eq
    have hsp : s = (p : ℤ) := by exact_mod_cast hp_eq.symm
    have hsq : s + d = (q : ℤ) := by exact_mod_cast hq_eq.symm
    have hne : p ≠ q := fun heq ↦ hd (by
      have hpqZ : (p : ℤ) = (q : ℤ) := by exact_mod_cast heq
      omega)
    have hdvd_coeff : ∀ i : Fin (k + 1), (Q.lcd : ℤ) ∣ (Q.coeff i : ℤ) * d := by
      intro i
      obtain ⟨x, _, hx_eq⟩ := hin i
      have hZ : (x : ℤ) * (Q.lcd : ℤ) = s * (Q.lcd : ℤ) + (Q.coeff i : ℤ) * d := by
        exact_mod_cast (by push_cast; rw [Q.coeff_cast_rat, hx_eq]; ring :
          ((x : ℤ) * (Q.lcd : ℤ) : ℚ) = (s * (Q.lcd : ℤ) + (Q.coeff i : ℤ) * d : ℤ))
      exact (dvd_add_right (dvd_mul_left (Q.lcd : ℤ) s)).mp ⟨(x : ℤ), by linarith⟩
    obtain ⟨c, hc⟩ := Q.exists_bezout_coeff
    have hdvd_d : (Q.lcd : ℤ) ∣ d := by
      have hsum : d = ∑ i : Fin (k + 1), c i * ((Q.coeff i : ℤ) * d) := by
        calc d = (∑ i : Fin (k + 1), c i * (Q.coeff i : ℤ)) * d := by rw [hc, one_mul]
          _ = ∑ i : Fin (k + 1), c i * ((Q.coeff i : ℤ) * d) := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hsum]
      exact Finset.dvd_sum fun i _ ↦ dvd_mul_of_dvd_right (hdvd_coeff i) (c i)
    have hmod : (p : ℤ) ≡ (q : ℤ) [ZMOD (Q.lcd : ℤ)] := by
      rw [Int.modEq_iff_dvd, show (q : ℤ) - (p : ℤ) = d by omega]; exact hdvd_d
    have hpq : (p, q) ∈ endpointPairs Q n :=
      (mem_endpointPairs Q).mpr ⟨hp_mem, hq_mem, hne, hmod⟩
    refine ⟨p, q, hpq, ?_⟩
    ext x
    rw [mem_constellationSet, hX]
    refine exists_congr fun i ↦ ?_
    have hcoord := orderedCoord_cast_rat Q hpq i
    have hdpq : (d : ℚ) = (q : ℚ) - (p : ℚ) := by exact_mod_cast (by omega : d = (q : ℤ) - p)
    constructor
    · rintro rfl; rw [hcoord, hsp, hdpq]; push_cast; rfl
    · intro hx; exact Nat.cast_injective (R := ℚ) (by rw [hcoord, hx, hsp, hdpq]; push_cast; rfl)
  · rintro ⟨p, q, hpq, rfl⟩
    have hne : p ≠ q := ((mem_endpointPairs Q).mp hpq).2.2.1
    refine ⟨(p : ℤ), (q : ℤ) - (p : ℤ), fun h ↦ hne (by exact_mod_cast (by omega : (p : ℤ) = q)),
      fun i ↦ ⟨orderedCoord Q p q i, orderedCoord_mem_Icc Q hpq i,
        by rw [orderedCoord_cast_rat Q hpq i]; push_cast; rfl⟩, fun x ↦ ?_⟩
    rw [mem_constellationSet]
    refine exists_congr fun i ↦ ?_
    have hcoord := orderedCoord_cast_rat Q hpq i
    exact ⟨by rintro rfl; rw [hcoord]; push_cast; rfl,
      fun hx ↦ Nat.cast_injective (R := ℚ) (by rw [hcoord, hx]; push_cast; rfl)⟩

/-- Equivalence of homothetic constellations and `constellations Q n` (`pro-1`). -/
theorem isHomotheticConstellation_iff_mem_constellations {n : ℕ}
    (S : Finset (Finset.Icc 1 n)) :
    IsHomotheticConstellation Q n (S.image Subtype.val) ↔ S ∈ constellations Q n := by
  rw [isHomotheticConstellation_iff_exists_endpointPair, mem_constellations_iff]
  constructor
  · rintro ⟨p, q, hpq, hX⟩
    exact ⟨p, q, hpq, Finset.image_injective Subtype.val_injective
      (by rw [image_val_constellation, hX])⟩
  · rintro ⟨p, q, hpq, rfl⟩
    exact ⟨p, q, hpq, (image_val_constellation Q hpq).symm⟩

/-! ### Ordered Versus Unordered Constellations (`lem:actual-ordered`) -/

/-- Distinct endpoint pairs in `endpointPairs Q n` yield distinct ordered constellations. -/
theorem orderedConstellation_inj {n p q p' q' : ℕ}
    (hpq : (p, q) ∈ endpointPairs Q n) (hpq' : (p', q') ∈ endpointPairs Q n)
    (heq : orderedConstellation Q p q hpq = orderedConstellation Q p' q' hpq') :
    p = p' ∧ q = q' := by
  have h0 := congrArg (fun f ↦ (f 0).1) heq
  have hl := congrArg (fun f ↦ (f (Fin.last k)).1) heq
  simp only [val_orderedConstellation, orderedCoord_zero, orderedCoord_last] at h0 hl
  exact ⟨h0, hl⟩

/-- Ordered `Q`-constellations in `[n]` are in bijection with `endpointPairs Q n`. -/
theorem card_orderedConstellations (n : ℕ) :
    (orderedConstellations Q n).card = (endpointPairs Q n).card := by
  rw [orderedConstellations, Finset.card_image_of_injOn, Finset.card_attach]
  rintro ⟨⟨p, q⟩, hpq⟩ _ ⟨⟨p', q'⟩, hpq'⟩ _ h
  obtain ⟨rfl, rfl⟩ := orderedConstellation_inj Q hpq hpq' h
  rfl

private theorem min_endpoint_mem_constellationSet (p q : ℕ) :
    min p q ∈ constellationSet Q p q := by
  rcases le_total p q with h | h
  · rw [min_eq_left h, mem_constellationSet]; exact ⟨0, orderedCoord_zero Q p q⟩
  · rw [min_eq_right h, mem_constellationSet]; exact ⟨Fin.last k, orderedCoord_last Q p q⟩

private theorem max_endpoint_mem_constellationSet (p q : ℕ) :
    max p q ∈ constellationSet Q p q := by
  rcases le_total p q with h | h
  · rw [max_eq_right h, mem_constellationSet]; exact ⟨Fin.last k, orderedCoord_last Q p q⟩
  · rw [max_eq_left h, mem_constellationSet]; exact ⟨0, orderedCoord_zero Q p q⟩

/-- Equal underlying `Q`-constellations share the same endpoint pair `{p, q} = {p', q'}`. -/
theorem endpoints_eq_of_constellation_eq {n p q p' q' : ℕ}
    (hpq : (p, q) ∈ endpointPairs Q n) (hpq' : (p', q') ∈ endpointPairs Q n)
    (heq : constellation Q p q hpq = constellation Q p' q' hpq') :
    ({p, q} : Finset ℕ) = {p', q'} ∧ ((p' = p ∧ q' = q) ∨ (p' = q ∧ q' = p)) := by
  have hset : constellationSet Q p q = constellationSet Q p' q' := by
    rw [← image_val_constellation Q hpq, ← image_val_constellation Q hpq', heq]
  rcases (mem_constellationSet Q).mp (hset ▸ min_endpoint_mem_constellationSet Q p q) with ⟨i1, hi1⟩
  rcases (mem_constellationSet Q).mp (hset.symm ▸ min_endpoint_mem_constellationSet Q p' q')
    with ⟨i2, hi2⟩
  rcases (mem_constellationSet Q).mp (hset ▸ max_endpoint_mem_constellationSet Q p q) with ⟨j1, hj1⟩
  rcases (mem_constellationSet Q).mp (hset.symm ▸ max_endpoint_mem_constellationSet Q p' q')
    with ⟨j2, hj2⟩
  have hmin : min p q = min p' q' :=
    le_antisymm (hi2 ▸ (orderedCoord_between Q hpq i2).1) (hi1 ▸ (orderedCoord_between Q hpq' i1).1)
  have hmax : max p q = max p' q' :=
    le_antisymm (hj1 ▸ (orderedCoord_between Q hpq' j1).2) (hj2 ▸ (orderedCoord_between Q hpq j2).2)
  have hcases : (p' = p ∧ q' = q) ∨ (p' = q ∧ q' = p) := by
    rcases le_total p q with hpq_le | hqp_le <;> rcases le_total p' q' with hpq'_le | hqp'_le
    · rw [min_eq_left hpq_le, min_eq_left hpq'_le] at hmin
      rw [max_eq_right hpq_le, max_eq_right hpq'_le] at hmax
      exact Or.inl ⟨hmin.symm, hmax.symm⟩
    · rw [min_eq_left hpq_le, min_eq_right hqp'_le] at hmin
      rw [max_eq_right hpq_le, max_eq_left hqp'_le] at hmax
      exact Or.inr ⟨hmax.symm, hmin.symm⟩
    · rw [min_eq_right hqp_le, min_eq_left hpq'_le] at hmin
      rw [max_eq_left hqp_le, max_eq_right hpq'_le] at hmax
      exact Or.inr ⟨hmin.symm, hmax.symm⟩
    · rw [min_eq_right hqp_le, min_eq_right hqp'_le] at hmin
      rw [max_eq_left hqp_le, max_eq_left hqp'_le] at hmax
      exact Or.inl ⟨hmax.symm, hmin.symm⟩
  refine ⟨?_, hcases⟩
  rcases hcases with ⟨hp, hq⟩ | ⟨hp, hq⟩
  · rw [hp, hq]
  · rw [hp, hq, Finset.pair_comm]

private theorem strictAnti_fin_eq_rev {m : ℕ} {f : Fin (m + 1) → Fin (m + 1)}
    (hf : StrictAnti f) (i : Fin (m + 1)) : f i = Fin.rev i := by
  have hlt_le : (Finset.Iio i).card ≤ (Finset.Ioi (f i)).card := by
    rw [← Finset.card_image_of_injective _ hf.injective]
    refine Finset.card_le_card fun y hy ↦ ?_
    rcases Finset.mem_image.mp hy with ⟨j, hj, rfl⟩
    exact Finset.mem_Ioi.mpr (hf (Finset.mem_Iio.mp hj))
  have hgt_le : (Finset.Ioi i).card ≤ (Finset.Iio (f i)).card := by
    rw [← Finset.card_image_of_injective _ hf.injective]
    refine Finset.card_le_card fun y hy ↦ ?_
    rcases Finset.mem_image.mp hy with ⟨j, hj, rfl⟩
    exact Finset.mem_Iio.mpr (hf (Finset.mem_Ioi.mp hj))
  simp only [Fin.card_Iio, Fin.card_Ioi] at hlt_le hgt_le
  ext; rw [Fin.val_rev]; omega

/-- Reversing the endpoint pair `(p, q) ↦ (q, p)` gives the same unordered `Q`-constellation
if and only if `Q` is symmetric (`lem:actual-ordered` part (ii)). -/
theorem constellation_swap_eq_iff {n p q : ℕ} (hpq : (p, q) ∈ endpointPairs Q n) :
    constellation Q p q hpq = constellation Q q p (endpointPairs_swap Q hpq) ↔ Q.IsSymmetric := by
  have hqp := endpointPairs_swap Q hpq
  have hne : p ≠ q := ((mem_endpointPairs Q).mp hpq).2.2.1
  have hdiff0 : (q : ℚ) - (p : ℚ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne.symm)
  constructor
  · intro heq i
    have hset : constellationSet Q p q = constellationSet Q q p := by
      rw [← image_val_constellation Q hpq, ← image_val_constellation Q hqp, heq]
    have hmem : ∀ a : Fin (k + 1), ∃ b : Fin (k + 1), Q b = 1 - Q a := by
      intro a
      have ha : orderedCoord Q q p a ∈ constellationSet Q p q := by
        rw [hset, mem_constellationSet]
        exact ⟨a, rfl⟩
      obtain ⟨b, hb⟩ := (mem_constellationSet Q).mp ha
      have hrat : (orderedCoord Q p q b : ℚ) = (orderedCoord Q q p a : ℚ) := by exact_mod_cast hb
      rw [orderedCoord_cast_rat Q hpq b, orderedCoord_cast_rat Q hqp a] at hrat
      exact ⟨b, mul_right_cancel₀ hdiff0 (by linarith)⟩
    choose f hf using hmem
    have hf_anti : StrictAnti f := fun a b hab ↦ by
      have hQ : Q a < Q b := Q.strictMono hab
      have hlt : Q (f b) < Q (f a) := by rw [hf a, hf b]; linarith
      exact Q.strictMono.lt_iff_lt.mp hlt
    have hfi := hf i
    rw [strictAnti_fin_eq_rev hf_anti i] at hfi
    linarith
  · intro hsym
    apply Finset.image_injective Subtype.val_injective
    rw [image_val_constellation Q hpq, image_val_constellation Q hqp]
    ext x
    rw [mem_constellationSet, mem_constellationSet]
    refine ⟨?_, ?_⟩ <;> rintro ⟨i, rfl⟩ <;> refine ⟨Fin.rev i, Nat.cast_injective (R := ℚ) ?_⟩
    · rw [orderedCoord_cast_rat Q hqp, orderedCoord_cast_rat Q hpq,
        show Q (Fin.rev i) = 1 - Q i by linarith [hsym i]]
      ring
    · rw [orderedCoord_cast_rat Q hpq, orderedCoord_cast_rat Q hqp,
        show Q (Fin.rev i) = 1 - Q i by linarith [hsym i]]
      ring

/-- Swapping `(p, q)` to `(q, p)` always yields a distinct ordered constellation. -/
theorem orderedConstellation_swap_ne {n p q : ℕ} (hpq : (p, q) ∈ endpointPairs Q n) :
    orderedConstellation Q p q hpq ≠ orderedConstellation Q q p (endpointPairs_swap Q hpq) := by
  intro h
  have h0 := congrArg (fun f ↦ (f 0).1) h
  simp only [val_orderedConstellation, orderedCoord_zero] at h0
  exact ((mem_endpointPairs Q).mp hpq).2.2.1 h0

/-- Underlying set map from ordered tuples to unordered constellations. -/
def orderedToUnordered {n : ℕ} (t : Fin (k + 1) → Finset.Icc 1 n) : Finset (Finset.Icc 1 n) :=
  Finset.univ.image t

theorem orderedToUnordered_orderedConstellation {n p q : ℕ}
    (hpq : (p, q) ∈ endpointPairs Q n) :
    orderedToUnordered (orderedConstellation Q p q hpq) = constellation Q p q hpq := rfl

/-- Projecting any ordered constellation tuple yields an element of `constellations Q n`. -/
theorem orderedToUnordered_mem_constellations {n : ℕ} {t : Fin (k + 1) → Finset.Icc 1 n}
    (ht : t ∈ orderedConstellations Q n) :
    orderedToUnordered t ∈ constellations Q n := by
  rcases (mem_orderedConstellations_iff Q t).mp ht with ⟨p, q, hpq, rfl⟩
  exact (mem_constellations_iff Q _).mpr ⟨p, q, hpq, rfl⟩

/-- Fiber cardinality over `S ∈ constellations Q n` when `Q` is nonsymmetric. -/
theorem card_fiber_orderedToUnordered_of_not_isSymmetric {n : ℕ}
    (hns : ¬ Q.IsSymmetric) {S : Finset (Finset.Icc 1 n)} (hS : S ∈ constellations Q n) :
    ((orderedConstellations Q n).filter (fun t ↦ orderedToUnordered t = S)).card = 1 := by
  rcases (mem_constellations_iff Q S).mp hS with ⟨p, q, hpq, rfl⟩
  have hfiber : (orderedConstellations Q n).filter
      (fun t ↦ orderedToUnordered t = constellation Q p q hpq) =
        {orderedConstellation Q p q hpq} := by
    ext t
    rw [Finset.mem_filter, Finset.mem_singleton, mem_orderedConstellations_iff]
    constructor
    · rintro ⟨⟨p', q', hpq', rfl⟩, htu⟩
      rcases (endpoints_eq_of_constellation_eq Q hpq' hpq htu).2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact absurd ((constellation_swap_eq_iff Q hpq').mp htu) hns
    · rintro rfl
      exact ⟨⟨p, q, hpq, rfl⟩, rfl⟩
  rw [hfiber, Finset.card_singleton]

/-- Fiber cardinality over `S ∈ constellations Q n` when `Q` is symmetric. -/
theorem card_fiber_orderedToUnordered_of_isSymmetric {n : ℕ}
    (hsym : Q.IsSymmetric) {S : Finset (Finset.Icc 1 n)} (hS : S ∈ constellations Q n) :
    ((orderedConstellations Q n).filter (fun t ↦ orderedToUnordered t = S)).card = 2 := by
  rcases (mem_constellations_iff Q S).mp hS with ⟨p, q, hpq, rfl⟩
  have hqp := endpointPairs_swap Q hpq
  have hfiber : (orderedConstellations Q n).filter
      (fun t ↦ orderedToUnordered t = constellation Q p q hpq) =
        {orderedConstellation Q p q hpq, orderedConstellation Q q p hqp} := by
    ext t
    rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, mem_orderedConstellations_iff]
    constructor
    · rintro ⟨⟨p', q', hpq', rfl⟩, htu⟩
      rcases (endpoints_eq_of_constellation_eq Q hpq' hpq htu).2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨⟨p, q, hpq, rfl⟩, rfl⟩
      · exact ⟨⟨q, p, hqp, rfl⟩,
          by rw [orderedToUnordered_orderedConstellation,
            ← (constellation_swap_eq_iff Q hpq).mpr hsym]⟩
  rw [hfiber, Finset.card_pair (orderedConstellation_swap_ne Q hpq)]

/-- For nonsymmetric `Q`, ordered and unordered constellations have the same count. -/
theorem card_constellations_of_not_isSymmetric {n : ℕ} (hns : ¬ Q.IsSymmetric) :
    (constellations Q n).card = (orderedConstellations Q n).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := orderedToUnordered (k := k) (n := n))
    (s := orderedConstellations Q n) (t := constellations Q n)
    (fun _ ht ↦ orderedToUnordered_mem_constellations Q ht)]
  symm
  rw [Finset.sum_congr rfl fun S hS ↦ card_fiber_orderedToUnordered_of_not_isSymmetric Q hns hS]
  simp

/-- For symmetric `Q`, there are twice as many ordered constellations as unordered ones. -/
theorem card_constellations_of_isSymmetric {n : ℕ} (hsym : Q.IsSymmetric) :
    2 * (constellations Q n).card = (orderedConstellations Q n).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := orderedToUnordered (k := k) (n := n))
    (s := orderedConstellations Q n) (t := constellations Q n)
    (fun _ ht ↦ orderedToUnordered_mem_constellations Q ht)]
  symm
  rw [Finset.sum_congr rfl fun S hS ↦ card_fiber_orderedToUnordered_of_isSymmetric Q hsym hS,
    Finset.sum_const, smul_eq_mul, mul_comm]

end Constellations

/-! ### Two-Colorings, Monochromatic Counts, and the Conjecture -/

section ColoringsAndConjecture

/-- A two-coloring `[n] → {±1}` modeled via `ℤˣ`. -/
abbrev TwoColoring (n : ℕ) := Finset.Icc 1 n → ℤˣ

/-- A coloring `χ` is monochromatic on a finite subset `S ⊆ [n]`. -/
def IsMonoSet {n : ℕ} (χ : TwoColoring n) (S : Finset (Finset.Icc 1 n)) : Prop :=
  ∃ c : ℤˣ, ∀ x ∈ S, χ x = c

theorem isMonoSet_iff {n : ℕ} (χ : TwoColoring n) (S : Finset (Finset.Icc 1 n)) :
    IsMonoSet χ S ↔ (∀ x ∈ S, χ x = 1) ∨ (∀ x ∈ S, χ x = -1) :=
  ⟨fun ⟨c, hc⟩ ↦ (Int.units_eq_one_or c).elim (fun h ↦ Or.inl (h ▸ hc)) (fun h ↦ Or.inr (h ▸ hc)),
    fun h ↦ h.elim (fun h1 ↦ ⟨1, h1⟩) (fun hm1 ↦ ⟨-1, hm1⟩)⟩

/-- Decidability of `IsMonoSet χ`. -/
instance {n : ℕ} (χ : TwoColoring n) : DecidablePred (IsMonoSet χ) :=
  fun S ↦ decidable_of_iff' _ (isMonoSet_iff χ S)

/-- A coloring `χ` is monochromatic on a tuple `t : Fin (k + 1) → [n]`. -/
def IsMonoTuple {k n : ℕ} (χ : TwoColoring n) (t : Fin (k + 1) → Finset.Icc 1 n) : Prop :=
  ∃ c : ℤˣ, ∀ i : Fin (k + 1), χ (t i) = c

theorem isMonoTuple_iff {k n : ℕ} (χ : TwoColoring n)
    (t : Fin (k + 1) → Finset.Icc 1 n) :
    IsMonoTuple χ t ↔ (∀ i, χ (t i) = 1) ∨ (∀ i, χ (t i) = -1) :=
  ⟨fun ⟨c, hc⟩ ↦ (Int.units_eq_one_or c).elim (fun h ↦ Or.inl (h ▸ hc)) (fun h ↦ Or.inr (h ▸ hc)),
    fun h ↦ h.elim (fun h1 ↦ ⟨1, h1⟩) (fun hm1 ↦ ⟨-1, hm1⟩)⟩

/-- Decidability of `IsMonoTuple χ`. -/
instance {k n : ℕ} (χ : TwoColoring n) : DecidablePred (IsMonoTuple (k := k) χ) :=
  fun t ↦ decidable_of_iff' _ (isMonoTuple_iff χ t)

theorem isMonoTuple_iff_isMonoSet {k n : ℕ} (χ : TwoColoring n)
    (t : Fin (k + 1) → Finset.Icc 1 n) :
    IsMonoTuple χ t ↔ IsMonoSet χ (orderedToUnordered t) := by
  simp only [IsMonoTuple, IsMonoSet, orderedToUnordered, Finset.mem_image, Finset.mem_univ,
    true_and, forall_exists_index, forall_apply_eq_imp_iff]

variable {k : ℕ} (Q : ConstellationPattern k)

/-- The number `M_Q^ord(χ)` of monochromatic ordered `Q`-constellations in `[n]`. -/
def monoOrderedCount {n : ℕ} (χ : TwoColoring n) : ℕ :=
  ((orderedConstellations Q n).filter (IsMonoTuple χ)).card

theorem monoOrderedCount_def {n : ℕ} (χ : TwoColoring n) :
    monoOrderedCount Q χ = ((orderedConstellations Q n).filter (IsMonoTuple χ)).card := rfl

/-- The number `M_Q(χ)` of monochromatic (unordered) `Q`-constellations in `[n]`. -/
def monoCount {n : ℕ} (χ : TwoColoring n) : ℕ :=
  ((constellations Q n).filter (IsMonoSet χ)).card

theorem monoCount_def {n : ℕ} (χ : TwoColoring n) :
    monoCount Q χ = ((constellations Q n).filter (IsMonoSet χ)).card := rfl

/-- Expansion of `M_Q^ord(χ)` as a sum over endpoint pairs in `endpointPairs Q n`. -/
theorem monoOrderedCount_eq_sum_attach {n : ℕ} (χ : TwoColoring n) :
    monoOrderedCount Q χ =
      ∑ pq ∈ (endpointPairs Q n).attach,
        if IsMonoTuple χ (orderedConstellation Q pq.1.1 pq.1.2 pq.2) then 1 else 0 := by
  rw [monoOrderedCount_def, Finset.card_filter, orderedConstellations, Finset.sum_image]
  rintro ⟨⟨p, q⟩, hpq⟩ _ ⟨⟨p', q'⟩, hpq'⟩ _ h
  obtain ⟨rfl, rfl⟩ := orderedConstellation_inj Q hpq hpq' h
  rfl

private theorem monoOrderedCount_eq_sum_fiber {n : ℕ} (χ : TwoColoring n) :
    monoOrderedCount Q χ = ∑ S ∈ (constellations Q n).filter (IsMonoSet χ),
      ((orderedConstellations Q n).filter (fun t ↦ orderedToUnordered t = S)).card := by
  rw [monoOrderedCount_def]
  have hmaps : ∀ t ∈ (orderedConstellations Q n).filter (IsMonoTuple χ),
      orderedToUnordered t ∈ (constellations Q n).filter (IsMonoSet χ) := fun t ht ↦ by
    rw [Finset.mem_filter] at ht ⊢
    exact ⟨orderedToUnordered_mem_constellations Q ht.1, (isMonoTuple_iff_isMonoSet χ t).mp ht.2⟩
  rw [Finset.card_eq_sum_card_fiberwise (f := orderedToUnordered) hmaps]
  refine Finset.sum_congr rfl fun S hS ↦ congrArg Finset.card ?_
  ext t; simp only [Finset.mem_filter]
  exact ⟨fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦
    ⟨⟨h1, (isMonoTuple_iff_isMonoSet χ t).mpr (h2 ▸ (Finset.mem_filter.mp hS).2)⟩, h2⟩⟩

/-- For nonsymmetric `Q`, `M_Q(χ) = M_Q^ord(χ)`. -/
theorem monoCount_of_not_isSymmetric {n : ℕ} (hns : ¬ Q.IsSymmetric) (χ : TwoColoring n) :
    monoCount Q χ = monoOrderedCount Q χ := by
  rw [monoOrderedCount_eq_sum_fiber, monoCount_def]
  symm
  rw [Finset.sum_congr rfl fun S hS ↦
    card_fiber_orderedToUnordered_of_not_isSymmetric Q hns (Finset.mem_filter.mp hS).1]
  simp

/-- For symmetric `Q`, `2 * M_Q(χ) = M_Q^ord(χ)`. -/
theorem two_mul_monoCount_of_isSymmetric {n : ℕ} (hsym : Q.IsSymmetric) (χ : TwoColoring n) :
    2 * monoCount Q χ = monoOrderedCount Q χ := by
  rw [monoOrderedCount_eq_sum_fiber, monoCount_def]
  symm
  rw [Finset.sum_congr rfl fun S hS ↦
    card_fiber_orderedToUnordered_of_isSymmetric Q hsym (Finset.mem_filter.mp hS).1,
    Finset.sum_const, smul_eq_mul, mul_comm]

/-- The random-coloring coefficient `γ_rand(Q)`: `1 / (2^{k + 1} D)` when `Q` is symmetric, and
`1 / (2^k D)` when `Q` is nonsymmetric. -/
noncomputable def gammaRand : ℝ := by
  classical
  exact if Q.IsSymmetric then 1 / ((2 : ℝ) ^ (k + 1) * (Q.lcd : ℝ))
  else 1 / ((2 : ℝ) ^ k * (Q.lcd : ℝ))

/-- Formula for `γ_rand(Q)` when `Q` is symmetric. -/
theorem gammaRand_of_isSymmetric (hsym : Q.IsSymmetric) :
    gammaRand Q = 1 / ((2 : ℝ) ^ (k + 1) * (Q.lcd : ℝ)) := by
  classical
  change (if Q.IsSymmetric then _ else _) = _
  split_ifs; rfl

/-- Formula for `γ_rand(Q)` when `Q` is nonsymmetric. -/
theorem gammaRand_of_not_isSymmetric (hns : ¬ Q.IsSymmetric) :
    gammaRand Q = 1 / ((2 : ℝ) ^ k * (Q.lcd : ℝ)) := by
  classical
  change (if Q.IsSymmetric then _ else _) = _
  split_ifs; rfl

/-- Positivity of the random-coloring coefficient `γ_rand(Q)`. -/
theorem gammaRand_pos : 0 < gammaRand Q := by
  have hD : (0 : ℝ) < (Q.lcd : ℝ) := by exact_mod_cast Q.lcd_pos
  classical
  by_cases hsym : Q.IsSymmetric
  · rw [gammaRand_of_isSymmetric Q hsym]; positivity
  · rw [gammaRand_of_not_isSymmetric Q hsym]; positivity

/-- For the two-point pattern `[0, 1]`, `γ_rand([0, 1]) = 1 / 4`. -/
theorem gammaRand_twoPointPattern : gammaRand ConstellationPattern.twoPointPattern = 1 / 4 := by
  rw [gammaRand_of_isSymmetric _ ConstellationPattern.isSymmetric_twoPointPattern,
    ConstellationPattern.lcd_twoPointPattern]
  norm_num

/-- For the two-point pattern `[0, 1]`, every two-coloring of `[n]` has at least
`n^2 / 4 - n / 2` monochromatic copies, so `γ_rand([0, 1]) = 1 / 4` cannot be improved. -/
theorem twoPoint_lower_bound (n : ℕ) (χ : TwoColoring n) :
    (n : ℝ) ^ 2 / 4 - (n : ℝ) / 2 ≤ (monoCount ConstellationPattern.twoPointPattern χ : ℝ) := by
  let Q := ConstellationPattern.twoPointPattern
  have hconst : constellations Q n = (Finset.univ : Finset (Finset.Icc 1 n)).powersetCard 2 := by
    ext S
    rw [mem_constellations_iff, Finset.mem_powersetCard]
    constructor
    · rintro ⟨p, q, hpq, rfl⟩; exact ⟨Finset.subset_univ _, card_constellation Q hpq⟩
    · rintro ⟨_, hcard⟩
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hcard
      have hpq : (a.1, b.1) ∈ endpointPairs Q n := (mem_endpointPairs Q).mpr ⟨a.2, b.2,
        fun h ↦ hab (Subtype.ext h),
        by simp [Q, ConstellationPattern.lcd_twoPointPattern, Int.ModEq]⟩
      refine ⟨a.1, b.1, hpq, ?_⟩
      ext x; rw [constellation, Finset.mem_image]
      constructor
      · rintro ⟨i, _, rfl⟩
        fin_cases i
        · exact Finset.mem_insert.mpr (Or.inl (Subtype.ext (orderedCoord_zero Q a.1 b.1)))
        · exact Finset.mem_insert_of_mem
            (Finset.mem_singleton.mpr (Subtype.ext (orderedCoord_last Q a.1 b.1)))
      · intro hx
        rcases Finset.mem_insert.mp hx with hxa | hx'
        · rw [hxa]; exact ⟨0, Finset.mem_univ _, Subtype.ext (orderedCoord_zero Q a.1 b.1)⟩
        · rw [Finset.mem_singleton] at hx'
          rw [hx']; exact ⟨Fin.last 1, Finset.mem_univ _, Subtype.ext (orderedCoord_last Q a.1 b.1)⟩
  let A : Finset (Finset.Icc 1 n) := Finset.univ.filter (fun x ↦ χ x = 1)
  let B : Finset (Finset.Icc 1 n) := Finset.univ.filter (fun x ↦ χ x = -1)
  have hAB_disj : Disjoint A B := Finset.disjoint_left.mpr fun x hxA hxB ↦ by
    rw [Finset.mem_filter] at hxA hxB; exact absurd (hxA.2.symm.trans hxB.2) (by decide)
  have hAB_card : A.card + B.card = n := by
    have hunion : A ∪ B = Finset.univ := by
      ext x; simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]; exact Int.units_eq_one_or (χ x)
    rw [← Finset.card_union_of_disjoint hAB_disj, hunion, Finset.card_univ, Fintype.card_coe,
      Nat.card_Icc]; omega
  have hpow_disj : Disjoint (A.powersetCard 2) (B.powersetCard 2) :=
    Finset.disjoint_left.mpr fun S hSA hSB ↦ by
      rw [Finset.mem_powersetCard] at hSA hSB
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
      exact Finset.disjoint_left.mp hAB_disj (hSA.1 hx) (hSB.1 hx)
  have hfilt_eq : (constellations Q n).filter (IsMonoSet χ) =
      A.powersetCard 2 ∪ B.powersetCard 2 := by
    rw [hconst]; ext S
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_union,
      Finset.subset_univ, true_and, isMonoSet_iff]
    constructor
    · rintro ⟨hc, h1 | hm1⟩
      · exact Or.inl ⟨fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1 x hx⟩, hc⟩
      · exact Or.inr ⟨fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm1 x hx⟩, hc⟩
    · rintro (⟨hA, hc⟩ | ⟨hB, hc⟩)
      · exact ⟨hc, Or.inl fun x hx ↦ (Finset.mem_filter.mp (hA hx)).2⟩
      · exact ⟨hc, Or.inr fun x hx ↦ (Finset.mem_filter.mp (hB hx)).2⟩
  have hcount : monoCount Q χ = A.card.choose 2 + B.card.choose 2 := by
    rw [monoCount_def, hfilt_eq, Finset.card_union_of_disjoint hpow_disj,
      Finset.card_powersetCard, Finset.card_powersetCard]
  have hchoose_real : ∀ m : ℕ, ((m.choose 2 : ℕ) : ℝ) = (m : ℝ) * ((m : ℝ) - 1) / 2 := by
    intro m
    have hmul : 2 * m.choose 2 = m * (m - 1) := by
      rw [Nat.choose_two_right]
      exact Nat.mul_div_cancel' (by rcases Nat.even_or_odd m with ⟨t, rfl⟩ | ⟨t, rfl⟩ <;>
        [exact ⟨t * (t + t - 1), by ring⟩; exact ⟨(2 * t + 1) * t, by simp; ring⟩])
    rcases m with _ | m
    · simp
    · have h2 : (2 : ℝ) * (((m + 1).choose 2 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) * (m : ℝ) := by
        exact_mod_cast hmul
      push_cast at h2 ⊢; linarith
  rw [hcount]; push_cast; rw [hchoose_real A.card, hchoose_real B.card]
  have hB_cast : (B.card : ℝ) = (n : ℝ) - (A.card : ℝ) := by
    have : (A.card : ℝ) + (B.card : ℝ) = (n : ℝ) := by exact_mod_cast hAB_card
    linarith
  rw [hB_cast]; nlinarith [sq_nonneg (2 * (A.card : ℝ) - (n : ℝ))]

/-- **The Butler--Costello--Graham Conjecture** (`con`): for every rational constellation pattern
`Q` with `k ≥ 2`, there exists a sequence of two-colorings `χ_n : [n] → {±1}` achieving at most
`γ n^2 + o(n^2)` monochromatic `Q`-constellations for some `γ < γ_rand(Q)`. -/
def ButlerCostelloGrahamConjecture : Prop :=
  ∀ (k : ℕ), 2 ≤ k → ∀ Q : ConstellationPattern k,
    ∃ γ < gammaRand Q, ∃ χ : ∀ n, TwoColoring n,
      ∃ err : ℕ → ℝ, err =o[Filter.atTop] (fun n ↦ (n : ℝ) ^ 2) ∧
        ∀ n : ℕ, (monoCount Q (χ n) : ℝ) ≤ γ * (n : ℝ) ^ 2 + err n

theorem butlerCostelloGrahamConjecture_def :
    ButlerCostelloGrahamConjecture ↔
      ∀ (k : ℕ), 2 ≤ k → ∀ Q : ConstellationPattern k,
        ∃ γ < gammaRand Q, ∃ χ : ∀ n, TwoColoring n,
          ∃ err : ℕ → ℝ, err =o[Filter.atTop] (fun n ↦ (n : ℝ) ^ 2) ∧
            ∀ n : ℕ, (monoCount Q (χ n) : ℝ) ≤ γ * (n : ℝ) ^ 2 + err n := Iff.rfl

end ColoringsAndConjecture

/-! ### Total Counts and the Uniform Random Coloring (`subsec:total-counts`) -/

section TotalCounts

/-- The residue class `A_r = {m ∈ [n] : m ≡ r (mod D)}` inside `[n]`. -/
def residueClass (D n r : ℕ) : Finset (Finset.Icc 1 n) :=
  Finset.univ.filter (fun m ↦ m.1 % D = r)

theorem mem_residueClass {D n r : ℕ} {m : Finset.Icc 1 n} :
    m ∈ residueClass D n r ↔ m.1 % D = r := by simp [residueClass]

/-- Exact size of `A_0` modulo `D > 0`: `|A_0| = ⌊n / D⌋`. -/
theorem card_residueClass_zero {D n : ℕ} (hD : 0 < D) :
    (residueClass D n 0).card = n / D := by
  symm
  rw [← Finset.card_range (n / D)]
  refine Finset.card_bij
    (fun q hq ↦ (⟨D * (q + 1), Finset.mem_Icc.mpr ⟨Nat.mul_pos hD (Nat.succ_pos q),
      (Nat.mul_le_mul_left D (by have := Finset.mem_range.mp hq; omega)).trans
        (Nat.mul_div_le n D)⟩⟩ : Finset.Icc 1 n))
    (fun q _ ↦ (mem_residueClass).mpr (Nat.mul_mod_right D (q + 1)))
    (fun q₁ _ q₂ _ heq ↦ by
      have := Nat.eq_of_mul_eq_mul_left hD (congrArg Subtype.val heq); omega)
    (fun m hm ↦ by
      have hm0 := (mem_residueClass).mp hm
      have hdiv : m.1 = D * (m.1 / D) := by have := Nat.div_add_mod m.1 D; omega
      have hpos : 0 < m.1 / D := Nat.pos_of_ne_zero fun h0 ↦ by
        rw [h0, mul_zero] at hdiv; have := (Finset.mem_Icc.mp m.2).1; omega
      refine ⟨m.1 / D - 1, Finset.mem_range.mpr ?_, by ext; simp [Nat.sub_add_cancel hpos, ← hdiv]⟩
      have hle : m.1 / D ≤ n / D := Nat.div_le_div_right (Finset.mem_Icc.mp m.2).2
      omega)

/-- Exact size of `A_r` for `0 < r < D`: `|A_r| = ⌊(n + D - r) / D⌋`. -/
theorem card_residueClass_pos {D n r : ℕ} (hr0 : 0 < r) (hrD : r < D) :
    (residueClass D n r).card = (n + D - r) / D := by
  have hD : 0 < D := hr0.trans hrD
  symm
  rw [← Finset.card_range ((n + D - r) / D)]
  refine Finset.card_bij
    (fun q hq ↦ (⟨q * D + r, by
      rw [Finset.mem_Icc]
      have hq' := Finset.mem_range.mp hq
      have hmul : (q + 1) * D ≤ n + D - r :=
        (Nat.mul_le_mul_right D (by omega)).trans (Nat.div_mul_le_self (n + D - r) D)
      have hrn : r ≤ n := by
        by_contra hlt
        have h1 : D ≤ (q + 1) * D := Nat.le_mul_of_pos_left D (Nat.succ_pos q)
        omega
      have h2 : q * D + r ≤ n := by
        have : q * D + D ≤ n + D - r := by linarith
        omega
      exact ⟨by omega, h2⟩⟩ : Finset.Icc 1 n))
    (fun q _ ↦ (mem_residueClass).mpr (by
      dsimp only
      rw [mul_comm q D, Nat.mul_add_mod, Nat.mod_eq_of_lt hrD]))
    (fun q₁ _ q₂ _ heq ↦
      Nat.eq_of_mul_eq_mul_right hD (by
        have hval : q₁ * D + r = q₂ * D + r := congrArg Subtype.val heq
        omega))
    (fun m hm ↦ by
      have hmr := (mem_residueClass).mp hm
      have hdiv : m.1 = (m.1 / D) * D + r := by
        have := Nat.div_add_mod m.1 D; rw [hmr, mul_comm] at this; exact this.symm
      have hrn : r ≤ n := by have := (Finset.mem_Icc.mp m.2).2; omega
      have hle : (m.1 / D + 1) * D ≤ n + D - r := by
        have h1 : (m.1 / D) * D + r ≤ n := hdiv ▸ (Finset.mem_Icc.mp m.2).2
        calc (m.1 / D + 1) * D = (m.1 / D) * D + D := by ring
          _ ≤ n + D - r := by omega
      refine ⟨m.1 / D, Finset.mem_range.mpr ?_, by ext; exact hdiv.symm⟩
      have := (Nat.le_div_iff_mul_le hD).mpr hle; omega)

/-- Uniform residue-class count estimate: `||A_r| - n / D| ≤ 1` for all `r < D`. -/
theorem abs_card_residueClass_sub_le {D n r : ℕ} (hD : 0 < D) (hrD : r < D) :
    |((residueClass D n r).card : ℝ) - (n : ℝ) / (D : ℝ)| ≤ 1 := by
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hdiv_bounds : ∀ m : ℕ, (m : ℝ) - (D : ℝ) < ((m / D : ℕ) : ℝ) * (D : ℝ) ∧
      ((m / D : ℕ) : ℝ) * (D : ℝ) ≤ (m : ℝ) := fun m ↦
    ⟨by have h2 : (m : ℝ) < (((m / D : ℕ) : ℝ) + 1) * (D : ℝ) :=
        by exact_mod_cast (by rw [mul_comm]; exact Nat.lt_mul_div_succ m hD)
        linarith,
      by exact_mod_cast Nat.div_mul_le_self m D⟩
  have hmul_le : ∀ N : ℕ, -((D : ℝ)) ≤ (N : ℝ) * (D : ℝ) - (n : ℝ) →
      (N : ℝ) * (D : ℝ) - (n : ℝ) ≤ (D : ℝ) → |(N : ℝ) - (n : ℝ) / (D : ℝ)| ≤ 1 := by
    intro N hl hr
    have hsub : (N : ℝ) - (n : ℝ) / (D : ℝ) = ((N : ℝ) * (D : ℝ) - (n : ℝ)) / (D : ℝ) := by
      field_simp [hD_pos.ne']
    rw [hsub, abs_div, abs_of_pos hD_pos, div_le_one hD_pos, abs_le]
    exact ⟨hl, hr⟩
  rcases Nat.eq_zero_or_pos r with rfl | hr0
  · rw [card_residueClass_zero hD]
    obtain ⟨hl, hr⟩ := hdiv_bounds n
    exact hmul_le _ (by linarith) (by linarith)
  · rw [card_residueClass_pos hr0 hrD]
    obtain ⟨hl, hr⟩ := hdiv_bounds (n + D - r)
    have hcast_eq : ((n + D - r : ℕ) : ℝ) = (n : ℝ) + (D : ℝ) - (r : ℝ) := by
      rw [Nat.cast_sub (by omega : r ≤ n + D), Nat.cast_add]
    rw [hcast_eq] at hl hr
    have hr0_r : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr0
    have hr_le : (r : ℝ) ≤ (D : ℝ) := by exact_mod_cast hrD.le
    exact hmul_le _ (by linarith) (by linarith)

/-- Sum of residue-class sizes over `0 ≤ r < D` equals `n`. -/
theorem sum_card_residueClass {D n : ℕ} (hD : 0 < D) :
    ∑ r ∈ Finset.range D, (residueClass D n r).card = n := by
  have h := Finset.card_eq_sum_card_fiberwise
    (f := fun m : Finset.Icc 1 n ↦ m.1 % D)
    (s := (Finset.univ : Finset (Finset.Icc 1 n))) (t := Finset.range D)
    (fun m _ ↦ Finset.mem_range.mpr (Nat.mod_lt m.1 hD))
  have hcard : (Finset.univ : Finset (Finset.Icc 1 n)).card = n := by
    rw [Finset.card_univ, Fintype.card_coe, Nat.card_Icc]; omega
  rw [hcard] at h
  exact h.symm

/-- Ordered `Q`-constellations in `[n]` are counted by `∑_{r=0}^{D-1} N_r (N_r - 1)`. -/
theorem card_orderedConstellations_eq_sum_residueClass {k : ℕ} (Q : ConstellationPattern k)
    (n : ℕ) :
    (orderedConstellations Q n).card =
      ∑ r ∈ Finset.range Q.lcd,
        (residueClass Q.lcd n r).card * ((residueClass Q.lcd n r).card - 1) := by
  rw [card_orderedConstellations]
  rw [Finset.card_eq_sum_card_fiberwise (f := fun pq : ℕ × ℕ ↦ pq.1 % Q.lcd)
    (s := endpointPairs Q n) (t := Finset.range Q.lcd)
    (fun pq _ ↦ Finset.mem_range.mpr (Nat.mod_lt pq.1 Q.lcd_pos))]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Nat.mul_sub_one, ← Finset.offDiag_card]
  refine Finset.card_bij
    (fun pq hpq ↦
      let hmem := (mem_endpointPairs Q).mp (Finset.mem_filter.mp hpq).1
      (⟨pq.1, hmem.1⟩, ⟨pq.2, hmem.2.1⟩))
    (fun pq hpq ↦ by
      have hpq' := Finset.mem_filter.mp hpq
      have hmem := (mem_endpointPairs Q).mp hpq'.1
      have hmod : pq.1 % Q.lcd = pq.2 % Q.lcd := Int.natCast_modEq_iff.mp hmem.2.2.2
      exact Finset.mem_offDiag.mpr ⟨(mem_residueClass).mpr hpq'.2,
        (mem_residueClass).mpr (hpq'.2 ▸ hmod.symm),
        fun heq ↦ hmem.2.2.1 (congrArg Subtype.val heq)⟩)
    (fun _ _ _ _ heq ↦ Prod.ext (congrArg (fun x ↦ x.1.1) heq) (congrArg (fun x ↦ x.2.1) heq))
    (fun ⟨a, b⟩ hab ↦ by
      rw [Finset.mem_offDiag, mem_residueClass, mem_residueClass] at hab
      refine ⟨(a.1, b.1), Finset.mem_filter.mpr ⟨(mem_endpointPairs Q).mpr ?_, hab.1⟩, rfl⟩
      exact ⟨a.2, b.2, fun h ↦ hab.2.2 (Subtype.ext h),
        Int.natCast_modEq_iff.mpr (hab.1.trans hab.2.1.symm)⟩)

/-- Asymptotic count of ordered `Q`-constellations: `|N_Q^ord(n) - n^2 / D| ≤ 3 n`. -/
theorem abs_card_orderedConstellations_sub_le {k : ℕ} (Q : ConstellationPattern k) (n : ℕ) :
    |((orderedConstellations Q n).card : ℝ) - (n : ℝ) ^ 2 / (Q.lcd : ℝ)| ≤ 3 * (n : ℝ) := by
  have hD_pos : (0 : ℝ) < (Q.lcd : ℝ) := by exact_mod_cast Q.lcd_pos
  have hD_ne : (Q.lcd : ℝ) ≠ 0 := hD_pos.ne'
  rw [card_orderedConstellations_eq_sum_residueClass, Nat.cast_sum]
  have hterm : ∀ r ∈ Finset.range Q.lcd,
      (((residueClass Q.lcd n r).card * ((residueClass Q.lcd n r).card - 1) : ℕ) : ℝ) =
        ((residueClass Q.lcd n r).card : ℝ) ^ 2 - ((residueClass Q.lcd n r).card : ℝ) := by
    intro r _; rcases (residueClass Q.lcd n r).card with _ | m <;> [simp; (push_cast; ring)]
  have hsum_N : ∑ r ∈ Finset.range Q.lcd, ((residueClass Q.lcd n r).card : ℝ) = (n : ℝ) := by
    exact_mod_cast sum_card_residueClass (n := n) Q.lcd_pos
  have hsum_target : ∑ r ∈ Finset.range Q.lcd, ((n : ℝ) / (Q.lcd : ℝ)) ^ 2 =
      (n : ℝ) ^ 2 / (Q.lcd : ℝ) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp [hD_ne]
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, hsum_N, ← hsum_target,
    sub_right_comm, ← Finset.sum_sub_distrib]
  have hn_abs : |(n : ℝ)| = (n : ℝ) := abs_of_nonneg (Nat.cast_nonneg n)
  have hsum_abs : |∑ r ∈ Finset.range Q.lcd,
      (((residueClass Q.lcd n r).card : ℝ) ^ 2 - ((n : ℝ) / (Q.lcd : ℝ)) ^ 2)| ≤
      2 * (n : ℝ) := by
    calc |∑ r ∈ Finset.range Q.lcd,
          (((residueClass Q.lcd n r).card : ℝ) ^ 2 - ((n : ℝ) / (Q.lcd : ℝ)) ^ 2)|
        ≤ ∑ r ∈ Finset.range Q.lcd,
            |((residueClass Q.lcd n r).card : ℝ) ^ 2 - ((n : ℝ) / (Q.lcd : ℝ)) ^ 2| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ r ∈ Finset.range Q.lcd,
            (((residueClass Q.lcd n r).card : ℝ) + (n : ℝ) / (Q.lcd : ℝ)) := by
          refine Finset.sum_le_sum fun r hr ↦ ?_
          have hnn : 0 ≤ ((residueClass Q.lcd n r).card : ℝ) + (n : ℝ) / (Q.lcd : ℝ) := by
            positivity
          rw [sq_sub_sq, mul_comm, abs_mul, abs_of_nonneg hnn]
          exact mul_le_of_le_one_left hnn
            (abs_card_residueClass_sub_le Q.lcd_pos (Finset.mem_range.mp hr))
      _ = 2 * (n : ℝ) := by
          rw [Finset.sum_add_distrib, hsum_N, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          have : (Q.lcd : ℝ) * ((n : ℝ) / (Q.lcd : ℝ)) = (n : ℝ) := mul_div_cancel₀ _ hD_ne
          linarith
  calc |∑ r ∈ Finset.range Q.lcd,
        (((residueClass Q.lcd n r).card : ℝ) ^ 2 - ((n : ℝ) / (Q.lcd : ℝ)) ^ 2) - (n : ℝ)|
      ≤ |∑ r ∈ Finset.range Q.lcd,
          (((residueClass Q.lcd n r).card : ℝ) ^ 2 - ((n : ℝ) / (Q.lcd : ℝ)) ^ 2)| + |(n : ℝ)| :=
        abs_sub _ _
    _ ≤ 3 * (n : ℝ) := by rw [hn_abs]; linarith

/-- Total count of `Q`-constellations when `Q` is nonsymmetric: `|N_Q(n) - n^2 / D| ≤ 3 n`. -/
theorem abs_card_constellations_sub_le_of_not_isSymmetric {k : ℕ} (Q : ConstellationPattern k)
    (hns : ¬ Q.IsSymmetric) (n : ℕ) :
    |((constellations Q n).card : ℝ) - (n : ℝ) ^ 2 / (Q.lcd : ℝ)| ≤ 3 * (n : ℝ) := by
  rw [card_constellations_of_not_isSymmetric Q hns]
  exact abs_card_orderedConstellations_sub_le Q n

/-- Total count of `Q`-constellations when `Q` is symmetric:
`|N_Q(n) - n^2 / (2 D)| ≤ (3 / 2) n`. -/
theorem abs_card_constellations_sub_le_of_isSymmetric {k : ℕ} (Q : ConstellationPattern k)
    (hsym : Q.IsSymmetric) (n : ℕ) :
    |((constellations Q n).card : ℝ) - (n : ℝ) ^ 2 / (2 * (Q.lcd : ℝ))| ≤
      (3 / 2 : ℝ) * (n : ℝ) := by
  have hord : (2 : ℝ) * ((constellations Q n).card : ℝ) =
      ((orderedConstellations Q n).card : ℝ) := by
    exact_mod_cast (card_constellations_of_isSymmetric Q hsym (n := n))
  have h2 : ((constellations Q n).card : ℝ) - (n : ℝ) ^ 2 / (2 * (Q.lcd : ℝ)) =
      (((orderedConstellations Q n).card : ℝ) - (n : ℝ) ^ 2 / (Q.lcd : ℝ)) / 2 := by
    rw [← hord]; ring
  rw [h2, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith [abs_card_orderedConstellations_sub_le Q n]

/-- Total number of two-colorings on `[n]`. -/
theorem fintype_card_twoColoring (n : ℕ) : Fintype.card (TwoColoring n) = 2 ^ n := by
  rw [Fintype.card_fun, Fintype.card_units_int, Fintype.card_coe, Nat.card_Icc]; simp

/-- The uniformly random two-coloring `χ_rand` on `[n]`, placing probability `2⁻ⁿ` on each
coloring `χ : [n] → {±1}`. -/
noncomputable def uniformColoringPMF (n : ℕ) : PMF (TwoColoring n) :=
  PMF.ofFintype (fun _ : TwoColoring n ↦ ((2 : ENNReal) ^ n)⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, fintype_card_twoColoring, nsmul_eq_mul]
    push_cast
    exact ENNReal.mul_inv_cancel (by positivity) (ENNReal.pow_ne_top (by simp)))

theorem uniformColoringPMF_apply (n : ℕ) (χ : TwoColoring n) :
    uniformColoringPMF n χ = ((2 : ENNReal) ^ n)⁻¹ := rfl

/-- Expected number of monochromatic `Q`-constellations under a coloring distribution `μ`. -/
noncomputable def expectedMonoCount {k n : ℕ} (Q : ConstellationPattern k)
    (μ : PMF (TwoColoring n)) : ℝ :=
  ∑ χ : TwoColoring n, (μ χ).toReal * (monoCount Q χ : ℝ)

/-- Expected number `E[M_Q(χ_rand)]` of monochromatic `Q`-constellations under `χ_rand`. -/
noncomputable def expectedUniformMonoCount {k : ℕ} (Q : ConstellationPattern k) (n : ℕ) : ℝ :=
  expectedMonoCount Q (uniformColoringPMF n)

private theorem card_colorings_eq_on_finset {n : ℕ} (S : Finset (Finset.Icc 1 n)) (c : ℤˣ) :
    (Finset.univ.filter (fun χ : TwoColoring n ↦ ∀ x ∈ S, χ x = c)).card = 2 ^ (n - S.card) := by
  rw [← Fintype.card_subtype]
  let e : {χ : TwoColoring n // ∀ x ∈ S, χ x = c} ≃ ({x : Finset.Icc 1 n // x ∉ S} → ℤˣ) :=
    { toFun := fun χ y ↦ χ.1 y.1
      invFun := fun ψ ↦ ⟨fun x ↦ if hx : x ∈ S then c else ψ ⟨x, hx⟩, fun x hx ↦ by simp [hx]⟩
      left_inv := fun χ ↦ by ext x; by_cases hx : x ∈ S <;> simp [hx, χ.2]
      right_inv := fun ψ ↦ by ext ⟨x, hx⟩; simp [hx] }
  rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_units_int,
    Fintype.card_subtype_compl, Fintype.card_coe, Nat.card_Icc]
  simp

/-- Exact expectation formula `E[M_Q(χ_rand)] = 2⁻ᵏ |C_Q(n)|`. -/
theorem expectedUniformMonoCount_eq {k : ℕ} (Q : ConstellationPattern k) (n : ℕ) :
    expectedUniformMonoCount Q n = ((constellations Q n).card : ℝ) / (2 : ℝ) ^ k := by
  rw [expectedUniformMonoCount, expectedMonoCount]
  have hwt : ∀ χ : TwoColoring n, (uniformColoringPMF n χ).toReal = (2 : ℝ)⁻¹ ^ n := fun χ ↦ by
    rw [uniformColoringPMF_apply, ENNReal.toReal_inv]; simp [inv_pow]
  rw [show ∑ χ : TwoColoring n, (uniformColoringPMF n χ).toReal * (monoCount Q χ : ℝ) =
      (2 : ℝ)⁻¹ ^ n * ∑ χ : TwoColoring n, (monoCount Q χ : ℝ) from by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun χ _ ↦ by rw [hwt χ]]
  have hswap : ∑ χ : TwoColoring n, (monoCount Q χ : ℝ) =
      ∑ S ∈ constellations Q n, ∑ χ : TwoColoring n, (if IsMonoSet χ S then (1 : ℝ) else 0) := by
    simp_rw [show ∀ χ : TwoColoring n, (monoCount Q χ : ℝ) =
        ∑ S ∈ constellations Q n, (if IsMonoSet χ S then (1 : ℝ) else 0) from
      fun χ ↦ by rw [monoCount_def, Finset.card_filter]; push_cast; rfl]
    exact Finset.sum_comm
  rw [hswap]
  have hperS : ∀ S ∈ constellations Q n,
      ∑ χ : TwoColoring n, (if IsMonoSet χ S then (1 : ℝ) else 0) =
        (2 : ℝ) * (2 : ℝ) ^ (n - (k + 1)) := by
    intro S hS
    rcases (mem_constellations_iff Q S).mp hS with ⟨p, q, hpq, rfl⟩
    have hcardS : (constellation Q p q hpq).card = k + 1 := card_constellation Q hpq
    obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (by omega : 0 < (constellation Q p q hpq).card)
    have hdisj : Disjoint
        (Finset.univ.filter (fun χ : TwoColoring n ↦ ∀ x ∈ constellation Q p q hpq, χ x = 1))
        (Finset.univ.filter (fun χ : TwoColoring n ↦ ∀ x ∈ constellation Q p q hpq, χ x = -1)) :=
      Finset.disjoint_left.mpr fun χ h1 hm1 ↦ by
        rw [Finset.mem_filter] at h1 hm1
        exact absurd ((h1.2 x₀ hx₀).symm.trans (hm1.2 x₀ hx₀)) (by decide)
    have hunion : Finset.univ.filter (IsMonoSet · (constellation Q p q hpq)) =
        Finset.univ.filter (fun χ : TwoColoring n ↦ ∀ x ∈ constellation Q p q hpq, χ x = 1) ∪
          Finset.univ.filter
            (fun χ : TwoColoring n ↦ ∀ x ∈ constellation Q p q hpq, χ x = -1) := by
      ext χ
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and, isMonoSet_iff]
    rw [show ∑ χ : TwoColoring n, (if IsMonoSet χ (constellation Q p q hpq) then (1 : ℝ) else 0) =
        ((Finset.univ.filter (IsMonoSet · (constellation Q p q hpq))).card : ℝ) from by
      rw [Finset.card_filter]; push_cast; rfl,
      hunion, Finset.card_union_of_disjoint hdisj, card_colorings_eq_on_finset,
      card_colorings_eq_on_finset, hcardS, two_mul]
    push_cast; rfl
  by_cases hne : (constellations Q n).Nonempty
  · obtain ⟨S₀, hS₀⟩ := hne
    rcases (mem_constellations_iff Q S₀).mp hS₀ with ⟨p₀, q₀, hpq₀, rfl⟩
    have hle : k + 1 ≤ n := by
      calc k + 1 = (constellation Q p₀ q₀ hpq₀).card := (card_constellation Q hpq₀).symm
        _ ≤ (Finset.univ : Finset (Finset.Icc 1 n)).card := Finset.card_le_univ _
        _ = n := by rw [Finset.card_univ, Fintype.card_coe, Nat.card_Icc]; omega
    rw [Finset.sum_congr rfl hperS, Finset.sum_const, nsmul_eq_mul, inv_pow,
      show (2 : ℝ) ^ n = (2 : ℝ) ^ (n - (k + 1)) * (2 : ℝ) ^ (k + 1) from by
        rw [← pow_add, Nat.sub_add_cancel hle], pow_succ]
    have h1 : (2 : ℝ) ^ (n - (k + 1)) ≠ 0 := by positivity
    field_simp [h1]
  · rw [Finset.not_nonempty_iff_eq_empty] at hne; simp [hne]

/-- Random-coloring main term: `|E[M_Q(χ_rand)] - γ_rand(Q) n²| ≤ (3 / 2^k) n`. -/
theorem abs_expectedUniformMonoCount_sub_le {k : ℕ} (Q : ConstellationPattern k) (n : ℕ) :
    |expectedUniformMonoCount Q n - gammaRand Q * (n : ℝ) ^ 2| ≤
      (3 / (2 : ℝ) ^ k) * (n : ℝ) := by
  rw [expectedUniformMonoCount_eq]
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  classical
  by_cases hsym : Q.IsSymmetric
  · rw [gammaRand_of_isSymmetric Q hsym,
      show ((constellations Q n).card : ℝ) / (2 : ℝ) ^ k -
          1 / ((2 : ℝ) ^ (k + 1) * (Q.lcd : ℝ)) * (n : ℝ) ^ 2 =
        (((constellations Q n).card : ℝ) - (n : ℝ) ^ 2 / (2 * (Q.lcd : ℝ))) / (2 : ℝ) ^ k from by
      rw [pow_succ]; ring, abs_div, abs_of_pos h2k_pos, div_le_iff₀ h2k_pos]
    calc |((constellations Q n).card : ℝ) - (n : ℝ) ^ 2 / (2 * (Q.lcd : ℝ))|
        ≤ (3 / 2 : ℝ) * (n : ℝ) := abs_card_constellations_sub_le_of_isSymmetric Q hsym n
      _ ≤ 3 * (n : ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
      _ = 3 / (2 : ℝ) ^ k * (n : ℝ) * (2 : ℝ) ^ k := by field_simp [h2k_pos.ne']
  · rw [gammaRand_of_not_isSymmetric Q hsym,
      show ((constellations Q n).card : ℝ) / (2 : ℝ) ^ k -
          1 / ((2 : ℝ) ^ k * (Q.lcd : ℝ)) * (n : ℝ) ^ 2 =
        (((constellations Q n).card : ℝ) - (n : ℝ) ^ 2 / (Q.lcd : ℝ)) / (2 : ℝ) ^ k from by ring,
      abs_div, abs_of_pos h2k_pos, div_le_iff₀ h2k_pos]
    calc |((constellations Q n).card : ℝ) - (n : ℝ) ^ 2 / (Q.lcd : ℝ)|
        ≤ 3 * (n : ℝ) := abs_card_constellations_sub_le_of_not_isSymmetric Q hsym n
      _ = 3 / (2 : ℝ) ^ k * (n : ℝ) * (2 : ℝ) ^ k := by field_simp [h2k_pos.ne']

end TotalCounts

end Papers.arxiv_2604_02115
