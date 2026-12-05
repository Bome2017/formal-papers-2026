module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chek-Manh Loi, Michael Perk, Malte
   Hoffmann, Sándor Fekete, "Drone Air Traffic Control: Tracking a Set of Moving Objects with
   Minimal Power", arXiv:2603.05286, https://arxiv.org/abs/2603.05286. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimePrimitives
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time Rational Area Threshold for `π · K`

Constructs a polynomial-time computable rational threshold `piAreaThreshold K : ℚ` satisfying
`π * K < piAreaThreshold K < π * (K + 1)` for every `K : ℕ`.

On integer grid instances where every optimal disk cover has an integer squared-radius sum
`∑ rᵢ² ∈ ℕ`, this threshold separates YES instances (`totalArea ≤ π * K`) from NO instances
(`totalArea ≥ π * (K + 1)`) using a purely rational budget encoded in binary (`encRat`).

## Main definitions

- `piAreaThreshold`: polynomial-time rational upper approximation strictly in `(π * K, π * (K + 1))`
  derived from Euler's identity `π / 4 = arctan(1 / 2) + arctan(1 / 3)`.

## Main results

- `piAreaThreshold_bounds`: `Real.pi * K < (piAreaThreshold K : ℝ) < Real.pi * (K + 1)`.
- `computableInPolyTime_piAreaThreshold`: `ComputableInPolyTime piAreaThreshold encNat encRat`.
-/

namespace Papers.arxiv_2603_05286

public section

/-- Product of odd integers `∏_{j=0}^{k-1} (2 j + 1)`. -/
def oddProdPrefix (k : ℕ) : ℤ :=
  ∏ j ∈ Finset.range k, (2 * (j : ℤ) + 1)

/-- Suffix product `∏_{j=0}^{2 m - k - 1} (2 (k + 1 + j) + 1)` of odd integers above `2 k + 1`. -/
def oddProdSuffix (m k : ℕ) : ℤ :=
  ∏ j ∈ Finset.range (2 * m - k), (2 * ((k + 1 + j : ℕ) : ℤ) + 1)

/-- Integer numerator term `k` in the common-denominator expansion of the `(2 m + 1)`-term
alternating Taylor upper bound for `arctan (1 / d)`. -/
def atanUpperTerm (d : ℤ) (m k : ℕ) : ℤ :=
  (-1 : ℤ) ^ k * oddProdPrefix k * oddProdSuffix m k * d ^ (4 * m - 2 * k)

/-- Integer numerator for the `(2 m + 1)`-term alternating Taylor upper bound for
`arctan (1 / d)`. -/
def atanUpperNum (d : ℤ) (m : ℕ) : ℤ :=
  ((List.range (2 * m + 1)).map (atanUpperTerm d m)).sum

/-- Common integer denominator `(∏_{j=0}^{2 m} (2 j + 1)) · d^(4 m + 1)` for `atanUpper`. -/
def atanUpperDen (d : ℤ) (m : ℕ) : ℤ :=
  oddProdPrefix (2 * m + 1) * d ^ (4 * m + 1)

/-- Rational `(2 m + 1)`-term Taylor upper bound for `arctan (1 / d)`. -/
def atanUpper (d : ℤ) (m : ℕ) : ℚ :=
  Rat.divInt (atanUpperNum d m) (atanUpperDen d m)

/-- Rational upper bound for `π = 4 * (arctan (1 / 2) + arctan (1 / 3))` of accuracy
`< 2 ^ (-4 m)`. -/
def piUpper (m : ℕ) : ℚ :=
  4 * (atanUpper 2 m + atanUpper 3 m)

/-- Polynomial-time rational threshold strictly between `π * K` and `π * (K + 1)`. -/
def piAreaThreshold (K : ℕ) : ℚ :=
  (K : ℚ) * piUpper (K.size + 1) + 1

/-! ### Analytic bounds on the alternating Taylor approximation of `arctan` -/

private lemma geom_alt_sum_odd (t : ℝ) (m : ℕ) :
    (1 + t ^ 2) * (∑ k ∈ Finset.range (2 * m + 1), (-1 : ℝ) ^ k * t ^ (2 * k)) =
      1 + t ^ (4 * m + 2) := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    have hsplit : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by omega
    rw [hsplit, Finset.sum_range_succ, Finset.sum_range_succ]
    have hpow1 : (-1 : ℝ) ^ (2 * m + 1) = -1 := by
      rw [pow_succ, pow_mul]
      norm_num
    have hpow2 : (-1 : ℝ) ^ (2 * m + 1 + 1) = 1 := by
      have : 2 * m + 1 + 1 = 2 * (m + 1) := by omega
      rw [this, pow_mul]
      norm_num
    rw [hpow1, hpow2]
    have hmul : (1 + t ^ 2) * ((∑ k ∈ Finset.range (2 * m + 1), (-1 : ℝ) ^ k * t ^ (2 * k)) +
        -1 * t ^ (2 * (2 * m + 1)) + 1 * t ^ (2 * (2 * m + 1 + 1))) =
        (1 + t ^ 2) * (∑ k ∈ Finset.range (2 * m + 1), (-1 : ℝ) ^ k * t ^ (2 * k)) +
        (1 + t ^ 2) * (-1 * t ^ (2 * (2 * m + 1)) + 1 * t ^ (2 * (2 * m + 1 + 1))) := by ring
    rw [hmul, ih]
    have h1 : 2 * (2 * m + 1) = 4 * m + 2 := by omega
    have h2 : 2 * (2 * m + 1 + 1) = 4 * m + 4 := by omega
    have h3 : 4 * (m + 1) + 2 = 4 * m + 6 := by omega
    rw [h1, h2, h3]
    ring

private lemma hasDerivAt_arctanTaylor (m : ℕ) (t : ℝ) :
    HasDerivAt
      (fun x : ℝ => ∑ k ∈ Finset.range (2 * m + 1),
        (-1 : ℝ) ^ k * x ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ))
      (∑ k ∈ Finset.range (2 * m + 1), (-1 : ℝ) ^ k * t ^ (2 * k)) t := by
  have hterm : ∀ k ∈ Finset.range (2 * m + 1),
      HasDerivAt (fun x : ℝ => (-1 : ℝ) ^ k * x ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ))
        ((-1 : ℝ) ^ k * t ^ (2 * k)) t := by
    intro k _
    have hp := (hasDerivAt_pow (2 * k + 1) t).const_mul ((-1 : ℝ) ^ k)
    have hd := hp.div_const ((2 * k + 1 : ℕ) : ℝ)
    have hne : ((2 * k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    convert hd using 1
    have hsub : 2 * k + 1 - 1 = 2 * k := by omega
    rw [hsub]
    field_simp [hne]
  exact HasDerivAt.fun_sum hterm

private lemma arctan_taylor_upper_bounds {x : ℝ} (hx : 0 < x) (m : ℕ) :
    Real.arctan x <
      ∑ k ∈ Finset.range (2 * m + 1),
        (-1 : ℝ) ^ k * x ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ) ∧
    (∑ k ∈ Finset.range (2 * m + 1),
      (-1 : ℝ) ^ k * x ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ)) <
      Real.arctan x + x ^ (4 * m + 3) / ((4 * m + 3 : ℕ) : ℝ) := by
  let S : ℝ → ℝ := fun t =>
    ∑ k ∈ Finset.range (2 * m + 1),
      (-1 : ℝ) ^ k * t ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ)
  have hS0 : S 0 = 0 := by
    simp [S]
  have h1_deriv : ∀ t : ℝ, HasDerivAt (fun u => S u - Real.arctan u)
      (t ^ (4 * m + 2) / (1 + t ^ 2)) t := by
    intro t
    have hd := (hasDerivAt_arctanTaylor m t).sub (Real.hasDerivAt_arctan t)
    have hpos : 0 < 1 + t ^ 2 := by positivity
    have hne : 1 + t ^ 2 ≠ 0 := hpos.ne'
    convert hd using 1
    field_simp [hne]
    linarith [geom_alt_sum_odd t m]
  have h1_cont : Continuous (fun u => S u - Real.arctan u) :=
    continuous_iff_continuousAt.mpr fun t => (h1_deriv t).continuousAt
  have h1_mono : StrictMonoOn (fun u => S u - Real.arctan u) (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) h1_cont.continuousOn fun t ht => ?_
    rw [interior_Ici] at ht
    rw [(h1_deriv t).deriv]
    have ht_pos : 0 < t := ht
    positivity
  have hlower : Real.arctan x < S x := by
    have hlt := h1_mono (le_rfl : (0 : ℝ) ≤ 0) (le_of_lt hx) hx
    simp only [hS0, Real.arctan_zero, sub_self] at hlt
    linarith
  have h2_deriv : ∀ t : ℝ,
      HasDerivAt (fun u => u ^ (4 * m + 3) / ((4 * m + 3 : ℕ) : ℝ) - (S u - Real.arctan u))
        (t ^ (4 * m + 4) / (1 + t ^ 2)) t := by
    intro t
    have hpow : HasDerivAt (fun u : ℝ => u ^ (4 * m + 3) / ((4 * m + 3 : ℕ) : ℝ))
        (t ^ (4 * m + 2)) t := by
      have hp := (hasDerivAt_pow (4 * m + 3) t).div_const ((4 * m + 3 : ℕ) : ℝ)
      have hne : ((4 * m + 3 : ℕ) : ℝ) ≠ 0 := by positivity
      convert hp using 1
      have hsub : 4 * m + 3 - 1 = 4 * m + 2 := by omega
      rw [hsub]
      field_simp [hne]
    have hd := hpow.sub (h1_deriv t)
    have hpos : 0 < 1 + t ^ 2 := by positivity
    have hne : 1 + t ^ 2 ≠ 0 := hpos.ne'
    convert hd using 1
    field_simp [hne]
    ring
  have h2_cont :
      Continuous (fun u => u ^ (4 * m + 3) / ((4 * m + 3 : ℕ) : ℝ) - (S u - Real.arctan u)) :=
    continuous_iff_continuousAt.mpr fun t => (h2_deriv t).continuousAt
  have h2_mono :
      StrictMonoOn (fun u => u ^ (4 * m + 3) / ((4 * m + 3 : ℕ) : ℝ) - (S u - Real.arctan u))
        (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) h2_cont.continuousOn fun t ht => ?_
    rw [interior_Ici] at ht
    rw [(h2_deriv t).deriv]
    have ht_pos : 0 < t := ht
    positivity
  have hupper : S x < Real.arctan x + x ^ (4 * m + 3) / ((4 * m + 3 : ℕ) : ℝ) := by
    have hlt := h2_mono (le_rfl : (0 : ℝ) ≤ 0) (le_of_lt hx) hx
    simp only [zero_pow (Nat.succ_ne_zero _), zero_div, hS0, Real.arctan_zero, sub_self] at hlt
    linarith
  exact ⟨hlower, hupper⟩

private lemma oddProdPrefix_pos (k : ℕ) : (0 : ℤ) < oddProdPrefix k := by
  unfold oddProdPrefix
  refine Finset.prod_pos fun j _ => ?_
  omega

private lemma oddProdSuffix_pos (m k : ℕ) : (0 : ℤ) < oddProdSuffix m k := by
  unfold oddProdSuffix
  refine Finset.prod_pos fun j _ => ?_
  omega

private lemma oddProdPrefix_split {m k : ℕ} (hk : k ≤ 2 * m) :
    oddProdPrefix (2 * m + 1) =
      oddProdPrefix k * (2 * (k : ℤ) + 1) * oddProdSuffix m k := by
  unfold oddProdPrefix oddProdSuffix
  have hlen : 2 * m + 1 = (k + 1) + (2 * m - k) := by omega
  rw [hlen, Finset.prod_range_add, Finset.prod_range_succ]

private lemma list_sum_map_range_eq_finset_sum (n : ℕ) (f : ℕ → ℤ) :
    ((List.range n).map f).sum = ∑ k ∈ Finset.range n, f k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      ih, Finset.sum_range_succ]

private lemma atanUpper_cast_eq {d : ℤ} (hd : 0 < d) (m : ℕ) :
    (atanUpper d m : ℝ) =
      ∑ k ∈ Finset.range (2 * m + 1),
        (-1 : ℝ) ^ k * ((1 : ℝ) / (d : ℝ)) ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ) := by
  unfold atanUpper atanUpperNum atanUpperDen
  rw [Rat.cast_divInt, list_sum_map_range_eq_finset_sum, Int.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk_le : k ≤ 2 * m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hsplit := oddProdPrefix_split hk_le
  have hpref_ne : (oddProdPrefix k : ℝ) ≠ 0 := by
    exact_mod_cast (oddProdPrefix_pos k).ne'
  have hsuff_ne : (oddProdSuffix m k : ℝ) ≠ 0 := by
    exact_mod_cast (oddProdSuffix_pos m k).ne'
  have hd_ne : (d : ℝ) ≠ 0 := by
    exact_mod_cast hd.ne'
  have hodd_ne : ((2 * k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hpow_split : (d : ℝ) ^ (4 * m + 1) = (d : ℝ) ^ (2 * k + 1) * (d : ℝ) ^ (4 * m - 2 * k) := by
    rw [← pow_add]
    congr 1
    omega
  unfold atanUpperTerm
  rw [hsplit]
  push_cast
  rw [hpow_split]
  have hodd_cast : ((2 * k + 1 : ℕ) : ℝ) = 2 * (k : ℝ) + 1 := by push_cast; ring
  rw [hodd_cast] at hodd_ne
  rw [one_div_pow]
  field_simp [hpref_ne, hsuff_ne, hd_ne, hodd_ne]

private lemma pi_eq_euler_arctan :
    Real.pi = 4 * (Real.arctan (1 / 2) + Real.arctan (1 / 3)) := by
  have hmul : (1 / 2 : ℝ) * (1 / 3 : ℝ) < 1 := by norm_num
  have hadd := Real.arctan_add hmul
  have hfrac : ((1 / 2 : ℝ) + 1 / 3) / (1 - (1 / 2 : ℝ) * (1 / 3)) = 1 := by norm_num
  rw [hfrac, Real.arctan_one] at hadd
  linarith

private lemma piUpper_bounds (m : ℕ) :
    Real.pi < (piUpper m : ℝ) ∧ (piUpper m : ℝ) < Real.pi + (1 : ℝ) / (2 : ℝ) ^ (4 * m) := by
  have h2 := atanUpper_cast_eq (by decide : (0 : ℤ) < 2) m
  have h3 := atanUpper_cast_eq (by decide : (0 : ℤ) < 3) m
  have hb2 := arctan_taylor_upper_bounds (by norm_num : (0 : ℝ) < 1 / 2) m
  have hb3 := arctan_taylor_upper_bounds (by norm_num : (0 : ℝ) < 1 / 3) m
  have hcast : (piUpper m : ℝ) = 4 * ((atanUpper 2 m : ℝ) + (atanUpper 3 m : ℝ)) := by
    unfold piUpper
    push_cast
    rfl
  rw [hcast, h2, h3]
  have h2_cast : ((2 : ℤ) : ℝ) = (2 : ℝ) := by norm_num
  have h3_cast : ((3 : ℤ) : ℝ) = (3 : ℝ) := by norm_num
  rw [h2_cast, h3_cast]
  constructor
  · rw [pi_eq_euler_arctan]
    linarith [hb2.1, hb3.1]
  · have hden_ge : (1 : ℝ) ≤ ((4 * m + 3 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 1 ≤ 4 * m + 3)
    have herr2 : (1 / 2 : ℝ) ^ (4 * m + 3) / ((4 * m + 3 : ℕ) : ℝ) ≤
        (1 / 2 : ℝ) ^ (4 * m + 3) :=
      div_le_self (by positivity) hden_ge
    have herr3 : (1 / 3 : ℝ) ^ (4 * m + 3) / ((4 * m + 3 : ℕ) : ℝ) ≤
        (1 / 2 : ℝ) ^ (4 * m + 3) := by
      have h3le2 : (1 / 3 : ℝ) ^ (4 * m + 3) ≤ (1 / 2 : ℝ) ^ (4 * m + 3) :=
        pow_le_pow_left₀ (by norm_num) (by norm_num) _
      exact (div_le_self (by positivity) hden_ge).trans h3le2
    have hpow8 : 4 * ((1 / 2 : ℝ) ^ (4 * m + 3) + (1 / 2 : ℝ) ^ (4 * m + 3)) =
        (1 : ℝ) / (2 : ℝ) ^ (4 * m) := by
      rw [one_div_pow, pow_add]
      have h23 : (2 : ℝ) ^ 3 = 8 := by norm_num
      rw [h23]
      have hne : (2 : ℝ) ^ (4 * m) ≠ 0 := by positivity
      field_simp [hne]
      ring
    rw [pi_eq_euler_arctan]
    linarith [hb2.2, hb3.2, herr2, herr3, hpow8]

/-- Strict separation of `π · K` and `π · (K + 1)` by `piAreaThreshold K` for every `K : ℕ`. -/
theorem piAreaThreshold_bounds (K : ℕ) :
    Real.pi * (K : ℝ) < (piAreaThreshold K : ℝ) ∧
    (piAreaThreshold K : ℝ) < Real.pi * ((K : ℝ) + 1) := by
  have hm := piUpper_bounds (K.size + 1)
  have hcast : (piAreaThreshold K : ℝ) = (K : ℝ) * (piUpper (K.size + 1) : ℝ) + 1 := by
    unfold piAreaThreshold
    push_cast
    rfl
  rw [hcast]
  constructor
  · have hKnn : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
    have hmul : Real.pi * (K : ℝ) ≤ (K : ℝ) * (piUpper (K.size + 1) : ℝ) := by
      nlinarith [hm.1, hKnn]
    linarith
  · have hKlt : (K : ℝ) < (2 : ℝ) ^ K.size := by
      exact_mod_cast Nat.lt_size_self K
    have hexp : K.size + 4 ≤ 4 * (K.size + 1) := by omega
    have hpow_le : (2 : ℝ) ^ (K.size + 4) ≤ (2 : ℝ) ^ (4 * (K.size + 1)) :=
      pow_le_pow_right₀ (by norm_num) hexp
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (4 * (K.size + 1)) := by positivity
    have hfrac_lt : (K : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ (4 * (K.size + 1))) < 1 := by
      rw [mul_one_div, div_lt_one hpow_pos]
      have h16 : (2 : ℝ) ^ K.size < (2 : ℝ) ^ (K.size + 4) := by
        rw [pow_add]
        have hpos : (0 : ℝ) < (2 : ℝ) ^ K.size := by positivity
        nlinarith
      linarith
    have hKnn : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
    have hmul : (K : ℝ) * (piUpper (K.size + 1) : ℝ) ≤
        (K : ℝ) * (Real.pi + (1 : ℝ) / (2 : ℝ) ^ (4 * (K.size + 1))) :=
      mul_le_mul_of_nonneg_left hm.2.le hKnn
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    linarith

/-! ### Polynomial-time computability of `piAreaThreshold` -/

open Turing.MultiTapeTM in
private lemma computableInPolyTime_oddProdPrefix :
    ComputableInPolyTime oddProdPrefix encUnary encIntBin := by
  have h1 : ComputableInPolyTime (fun p : ℕ × ℕ => (p.2 : ℤ))
      (encPair encUnary encUnary) encIntBin :=
    ComputableInPolyTime.intBin_natCast_unary.comp'
      (ComputableInPolyTime.snd encUnary encUnary)
  have hf : ComputableInPolyTime (fun p : ℕ × ℕ => 2 * (p.2 : ℤ) + 1)
      (encPair encUnary encUnary) encIntBin :=
    ComputableInPolyTime.intBin_add'
      (ComputableInPolyTime.intBin_mul' (ComputableInPolyTime.const (2 : ℤ)) h1)
      (ComputableInPolyTime.const (1 : ℤ))
  exact ComputableInPolyTime.intBin_prod_range
    (f := fun p : ℕ × ℕ => 2 * (p.2 : ℤ) + 1) (r := fun k : ℕ => k)
    hf ComputableInPolyTime.id'

open Turing.MultiTapeTM in
private lemma computableInPolyTime_oddProdSuffix :
    ComputableInPolyTime (fun p : ℕ × ℕ => oddProdSuffix p.1 p.2)
      (encPair encUnary encUnary) encIntBin := by
  have hrange : ComputableInPolyTime (fun p : ℕ × ℕ => 2 * p.1 - p.2)
      (encPair encUnary encUnary) encUnary :=
    ComputableInPolyTime.unary_sub'
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2)
        (ComputableInPolyTime.fst encUnary encUnary))
      (ComputableInPolyTime.snd encUnary encUnary)
  have hidx : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => q.1.2 + 1 + q.2)
      (encPair (encPair encUnary encUnary) encUnary) encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add'
        ((ComputableInPolyTime.snd encUnary encUnary).comp'
          (ComputableInPolyTime.fst (encPair encUnary encUnary) encUnary))
        (ComputableInPolyTime.const 1))
      (ComputableInPolyTime.snd (encPair encUnary encUnary) encUnary)
  have hidxZ : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => ((q.1.2 + 1 + q.2 : ℕ) : ℤ))
      (encPair (encPair encUnary encUnary) encUnary) encIntBin :=
    ComputableInPolyTime.intBin_natCast_unary.comp' hidx
  have hf : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => 2 * ((q.1.2 + 1 + q.2 : ℕ) : ℤ) + 1)
      (encPair (encPair encUnary encUnary) encUnary) encIntBin :=
    ComputableInPolyTime.intBin_add'
      (ComputableInPolyTime.intBin_mul' (ComputableInPolyTime.const (2 : ℤ)) hidxZ)
      (ComputableInPolyTime.const (1 : ℤ))
  exact ComputableInPolyTime.intBin_prod_range
    (f := fun q : (ℕ × ℕ) × ℕ => 2 * ((q.1.2 + 1 + q.2 : ℕ) : ℤ) + 1)
    (r := fun p : ℕ × ℕ => 2 * p.1 - p.2)
    hf hrange

open Turing.MultiTapeTM in
private lemma computableInPolyTime_atanUpperTerm (d : ℤ) :
    ComputableInPolyTime (fun p : ℕ × ℕ => atanUpperTerm d p.1 p.2)
      (encPair encUnary encUnary) encIntBin := by
  unfold atanUpperTerm
  have hsign : ComputableInPolyTime (fun p : ℕ × ℕ => (-1 : ℤ) ^ p.2)
      (encPair encUnary encUnary) encIntBin :=
    ComputableInPolyTime.intBin_pow' (ComputableInPolyTime.const (-1 : ℤ))
      (ComputableInPolyTime.snd encUnary encUnary)
  have hpref : ComputableInPolyTime (fun p : ℕ × ℕ => oddProdPrefix p.2)
      (encPair encUnary encUnary) encIntBin :=
    computableInPolyTime_oddProdPrefix.comp' (ComputableInPolyTime.snd encUnary encUnary)
  have hsuff : ComputableInPolyTime (fun p : ℕ × ℕ => oddProdSuffix p.1 p.2)
      (encPair encUnary encUnary) encIntBin :=
    computableInPolyTime_oddProdSuffix
  have hexp : ComputableInPolyTime (fun p : ℕ × ℕ => 4 * p.1 - 2 * p.2)
      (encPair encUnary encUnary) encUnary :=
    ComputableInPolyTime.unary_sub'
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 4)
        (ComputableInPolyTime.fst encUnary encUnary))
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2)
        (ComputableInPolyTime.snd encUnary encUnary))
  have hdpow : ComputableInPolyTime (fun p : ℕ × ℕ => d ^ (4 * p.1 - 2 * p.2))
      (encPair encUnary encUnary) encIntBin :=
    ComputableInPolyTime.intBin_pow' (ComputableInPolyTime.const d) hexp
  exact ComputableInPolyTime.intBin_mul'
    (ComputableInPolyTime.intBin_mul'
      (ComputableInPolyTime.intBin_mul' hsign hpref) hsuff)
    hdpow

open Turing.MultiTapeTM in
private lemma computableInPolyTime_atanUpper (d : ℤ) :
    ComputableInPolyTime (atanUpper d) encUnary encRat := by
  unfold atanUpper
  have hlen : ComputableInPolyTime (fun m : ℕ => 2 * m + 1) encUnary encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) ComputableInPolyTime.id')
      (ComputableInPolyTime.const 1)
  have hnum : ComputableInPolyTime (atanUpperNum d) encUnary encIntBin := by
    unfold atanUpperNum
    have hmap : ComputableInPolyTime
        (fun m : ℕ => (List.range (2 * m + 1)).map (fun k => atanUpperTerm d m k))
        encUnary (encList encIntBin) :=
      ComputableInPolyTime.mapWith (computableInPolyTime_atanUpperTerm d)
        ComputableInPolyTime.id' (ComputableInPolyTime.unary_range' hlen)
    exact ComputableInPolyTime.intBin_sum.comp' hmap
  have hden : ComputableInPolyTime (atanUpperDen d) encUnary encIntBin := by
    unfold atanUpperDen
    have hpref : ComputableInPolyTime (fun m : ℕ => oddProdPrefix (2 * m + 1)) encUnary encIntBin :=
      computableInPolyTime_oddProdPrefix.comp' hlen
    have hexp : ComputableInPolyTime (fun m : ℕ => 4 * m + 1) encUnary encUnary :=
      ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 4) ComputableInPolyTime.id')
        (ComputableInPolyTime.const 1)
    have hdpow : ComputableInPolyTime (fun m : ℕ => d ^ (4 * m + 1)) encUnary encIntBin :=
      ComputableInPolyTime.intBin_pow' (ComputableInPolyTime.const d) hexp
    exact ComputableInPolyTime.intBin_mul' hpref hdpow
  exact ComputableInPolyTime.rat_divInt' hnum hden

open Turing.MultiTapeTM in
private lemma computableInPolyTime_piUpper :
    ComputableInPolyTime piUpper encUnary encRat := by
  unfold piUpper
  exact ComputableInPolyTime.rat_mul' (ComputableInPolyTime.const (4 : ℚ))
    (ComputableInPolyTime.rat_add'
      (computableInPolyTime_atanUpper 2) (computableInPolyTime_atanUpper 3))

/-- `piAreaThreshold` is computable in deterministic polynomial time from binary `K : ℕ`
to binary rational `ℚ`. -/
theorem computableInPolyTime_piAreaThreshold :
    Turing.MultiTapeTM.ComputableInPolyTime piAreaThreshold
      Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encRat := by
  unfold piAreaThreshold
  have hm : Turing.MultiTapeTM.ComputableInPolyTime (fun K : ℕ => K.size + 1)
      Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encUnary :=
    Turing.MultiTapeTM.ComputableInPolyTime.unary_add'
      Turing.MultiTapeTM.ComputableInPolyTime.binary_size
      (Turing.MultiTapeTM.ComputableInPolyTime.const 1)
  have hpi : Turing.MultiTapeTM.ComputableInPolyTime (fun K : ℕ => piUpper (K.size + 1))
      Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encRat :=
    computableInPolyTime_piUpper.comp' hm
  exact Turing.MultiTapeTM.ComputableInPolyTime.rat_add'
    (Turing.MultiTapeTM.ComputableInPolyTime.rat_mul'
      Turing.MultiTapeTM.ComputableInPolyTime.rat_natCast hpi)
    (Turing.MultiTapeTM.ComputableInPolyTime.const (1 : ℚ))

end

end Papers.arxiv_2603_05286
