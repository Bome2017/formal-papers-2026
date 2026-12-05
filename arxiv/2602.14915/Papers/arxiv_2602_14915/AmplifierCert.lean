module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Jerrum, "The antiferromagnetic Ising
   model beyond line graphs", arXiv:2602.14915, https://arxiv.org/abs/2602.14915. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2602_14915.Combinatorics
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Verified numeric tilt-exponent certificate for the bipartite `(2, 3)`-amplifier

This module proves `exists_large_tilt_bound`: for every `y ∈ [1 / 200000, 1]`, there exist
parameters `θ ≥ 1`, `β > 0`, `γ ∈ (0, 1]` such that for every `z ∈ [0, 1]` there exists `x > 0`
making the generating-function tilt exponent of the 3-permutation 2-star-matching bipartite
`(2, 3)`-amplifier strictly negative (`≤ -1 / 2000000`).

The proof uses elementary derivative bounds for `Real.log`, convexity of `-binEnt`, and a
111-rectangle exact integer certificate checked in the Lean kernel by `decide`.
-/

public section

namespace Papers.arxiv_2602_14915

/-! ### Elementary `Real.log` and `binEnt` convexity inequalities -/

private theorem log_unit_lo {t : ℝ} (ht : 1 ≤ t) :
    2 * (((t - 1) / (t + 1)) + ((t - 1) / (t + 1)) ^ 3 / 3 +
      ((t - 1) / (t + 1)) ^ 5 / 5) ≤ Real.log t := by
  let g : ℝ → ℝ := fun u =>
    Real.log u - 2 * (((u - 1) / (u + 1)) + ((u - 1) / (u + 1)) ^ 3 / 3 +
      ((u - 1) / (u + 1)) ^ 5 / 5)
  have hderiv : ∀ u ∈ Set.Ici (1 : ℝ), HasDerivAt g (((u - 1) / (u + 1)) ^ 6 / u) u := by
    intro u hu
    have hu0 : (0 : ℝ) < u := lt_of_lt_of_le zero_lt_one hu
    have hu1 : u + 1 ≠ 0 := by linarith
    have hv : HasDerivAt (fun x : ℝ => (x - 1) / (x + 1)) (2 / (u + 1) ^ 2) u := by
      have h1 : HasDerivAt (fun x : ℝ => x - 1) 1 u := (hasDerivAt_id u).sub_const 1
      have h2 : HasDerivAt (fun x : ℝ => x + 1) 1 u := (hasDerivAt_id u).add_const 1
      convert h1.div h2 hu1 using 1
      field_simp [hu1]; ring
    have hv3 : HasDerivAt (fun x : ℝ => ((x - 1) / (x + 1)) ^ 3 / 3)
        (((u - 1) / (u + 1)) ^ 2 * (2 / (u + 1) ^ 2)) u := by
      convert (hv.pow 3).div_const 3 using 1; ring
    have hv5 : HasDerivAt (fun x : ℝ => ((x - 1) / (x + 1)) ^ 5 / 5)
        (((u - 1) / (u + 1)) ^ 4 * (2 / (u + 1) ^ 2)) u := by
      convert (hv.pow 5).div_const 5 using 1; ring
    have hsum := ((hv.add hv3).add hv5).const_mul 2
    convert (Real.hasDerivAt_log hu0.ne').sub hsum using 1
    field_simp [hu0.ne', hu1]; ring
  have hmono : MonotoneOn g (Set.Ici 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 1)
      (fun u hu => (hderiv u hu).continuousAt.continuousWithinAt)
      (fun u hu => (hderiv u (interior_subset hu)).differentiableAt.differentiableWithinAt) ?_
    intro u hu
    rw [(hderiv u (interior_subset hu)).deriv]
    have hu0 : (0 : ℝ) < u := lt_of_lt_of_le zero_lt_one (interior_subset hu)
    positivity
  have h1 : g 1 ≤ g t := hmono le_rfl ht ht
  have hg1 : g 1 = 0 := by simp [g]
  rw [hg1] at h1
  dsimp only [g] at h1
  linarith

private theorem log_unit_hi {t : ℝ} (ht : 1 ≤ t) :
    Real.log t ≤
      2 * (((t - 1) / (t + 1)) + ((t - 1) / (t + 1)) ^ 3 / 3 +
        ((t - 1) / (t + 1)) ^ 5 / 5) +
      (t - 1) ^ 7 / (14 * t * (t + 1) ^ 5) := by
  let h : ℝ → ℝ := fun u =>
    2 * (((u - 1) / (u + 1)) + ((u - 1) / (u + 1)) ^ 3 / 3 +
      ((u - 1) / (u + 1)) ^ 5 / 5) +
    (u - 1) ^ 7 / (14 * u * (u + 1) ^ 5) - Real.log u
  have hderiv : ∀ u ∈ Set.Ici (1 : ℝ),
      HasDerivAt h ((u - 1) ^ 8 / (14 * u ^ 2 * (u + 1) ^ 6)) u := by
    intro u hu
    have hu0 : (0 : ℝ) < u := lt_of_lt_of_le zero_lt_one hu
    have hu1 : u + 1 ≠ 0 := by linarith
    have hsub1 : HasDerivAt (fun x : ℝ => x - 1) 1 u := (hasDerivAt_id u).sub_const 1
    have hadd1 : HasDerivAt (fun x : ℝ => x + 1) 1 u := (hasDerivAt_id u).add_const 1
    have hv : HasDerivAt (fun x : ℝ => (x - 1) / (x + 1)) (2 / (u + 1) ^ 2) u := by
      convert hsub1.div hadd1 hu1 using 1
      field_simp [hu1]; ring
    have hv3 : HasDerivAt (fun x : ℝ => ((x - 1) / (x + 1)) ^ 3 / 3)
        (((u - 1) / (u + 1)) ^ 2 * (2 / (u + 1) ^ 2)) u := by
      convert (hv.pow 3).div_const 3 using 1; ring
    have hv5 : HasDerivAt (fun x : ℝ => ((x - 1) / (x + 1)) ^ 5 / 5)
        (((u - 1) / (u + 1)) ^ 4 * (2 / (u + 1) ^ 2)) u := by
      convert (hv.pow 5).div_const 5 using 1; ring
    have hbase := ((hv.add hv3).add hv5).const_mul 2
    have hnum : HasDerivAt (fun x : ℝ => (x - 1) ^ 7) (7 * (u - 1) ^ 6) u := by
      simpa only [Pi.pow_def, Nat.cast_ofNat, Nat.add_one_sub_one, mul_one] using hsub1.pow 7
    have hden : HasDerivAt (fun x : ℝ => 14 * x * (x + 1) ^ 5)
        (14 * (u + 1) ^ 5 + 14 * u * (5 * (u + 1) ^ 4)) u := by
      have ha : HasDerivAt (fun x : ℝ => 14 * x) 14 u := by
        simpa using (hasDerivAt_id u).const_mul (14 : ℝ)
      have hb : HasDerivAt (fun x : ℝ => (x + 1) ^ 5) (5 * (u + 1) ^ 4) u := by
        simpa only [Pi.pow_def, Nat.cast_ofNat, Nat.add_one_sub_one, mul_one] using hadd1.pow 5
      convert ha.mul hb using 1
    have hden0 : 14 * u * (u + 1) ^ 5 ≠ 0 := by positivity
    have hextra := hnum.div hden hden0
    convert (hbase.add hextra).sub (Real.hasDerivAt_log hu0.ne') using 1
    field_simp [hu0.ne', hu1]; ring
  have hmono : MonotoneOn h (Set.Ici 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 1)
      (fun u hu => (hderiv u hu).continuousAt.continuousWithinAt)
      (fun u hu => (hderiv u (interior_subset hu)).differentiableAt.differentiableWithinAt) ?_
    intro u hu
    rw [(hderiv u (interior_subset hu)).deriv]
    have hu0 : (0 : ℝ) < u := lt_of_lt_of_le zero_lt_one (interior_subset hu)
    positivity
  have h1 : h 1 ≤ h t := hmono le_rfl ht ht
  have hh1 : h 1 = 0 := by simp [h]
  rw [hh1] at h1
  dsimp only [h] at h1
  linarith

private theorem binEnt_le_tangent {y ym : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (hym0 : 0 < ym) (hym1 : ym < 1) :
    binEnt y ≤ binEnt ym + Real.log ((1 - ym) / ym) * (y - ym) := by
  let f : ℝ → ℝ := fun u => binEnt ym + Real.log ((1 - ym) / ym) * (u - ym) - binEnt u
  have hcont : Continuous f := by
    have h1 : Continuous (fun u : ℝ => binEnt ym + Real.log ((1 - ym) / ym) * (u - ym)) :=
      by fun_prop
    exact h1.sub continuous_binEnt
  have hderiv : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt f (Real.log ((1 - ym) / ym) - Real.log ((1 - u) / u)) u := by
    intro u hu
    have hlin : HasDerivAt (fun x : ℝ => binEnt ym + Real.log ((1 - ym) / ym) * (x - ym))
        (Real.log ((1 - ym) / ym)) u := by
      have := ((hasDerivAt_id u).sub_const ym).const_mul (Real.log ((1 - ym) / ym))
      simpa using this.const_add (binEnt ym)
    have hbe := hasDerivAt_binEnt hu.1 hu.2
    rw [← Real.log_div (by linarith [hu.2]) hu.1.ne'] at hbe
    exact hlin.sub hbe
  have hf_nonneg : 0 ≤ f y := by
    rcases le_total y ym with hle | hge
    · have hanti : AntitoneOn f (Set.Icc 0 ym) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc 0 ym) hcont.continuousOn ?_ ?_
        · intro u hu
          rw [interior_Icc] at hu
          exact (hderiv u ⟨hu.1, hu.2.trans hym1⟩).differentiableAt.differentiableWithinAt
        · intro u hu
          rw [interior_Icc] at hu
          rw [(hderiv u ⟨hu.1, hu.2.trans hym1⟩).deriv]
          have hrat : (1 - ym) / ym ≤ (1 - u) / u := by
            rw [div_le_div_iff₀ hym0 hu.1]; nlinarith [hu.2]
          have hlog := Real.log_le_log (div_pos (by linarith) hym0) hrat
          linarith
      have := hanti ⟨hy0, hle⟩ ⟨hym0.le, le_rfl⟩ hle
      simpa [f] using this
    · have hmono : MonotoneOn f (Set.Icc ym 1) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc ym 1) hcont.continuousOn ?_ ?_
        · intro u hu
          rw [interior_Icc] at hu
          exact (hderiv u ⟨hym0.trans hu.1, hu.2⟩).differentiableAt.differentiableWithinAt
        · intro u hu
          rw [interior_Icc] at hu
          rw [(hderiv u ⟨hym0.trans hu.1, hu.2⟩).deriv]
          have hrat : (1 - u) / u ≤ (1 - ym) / ym := by
            rw [div_le_div_iff₀ (hym0.trans hu.1) hym0]; nlinarith [hu.1]
          have hlog := Real.log_le_log (div_pos (by linarith [hu.2]) (hym0.trans hu.1)) hrat
          linarith
      have := hmono ⟨le_rfl, hym1.le⟩ ⟨hge, hy1⟩ hge
      simpa [f] using this
  dsimp only [f] at hf_nonneg
  linarith

private theorem convexOn_neg_binEnt : ConvexOn ℝ (Set.Icc 0 1) (fun z : ℝ => -binEnt z) := by
  have h1 : ConvexOn ℝ (Set.Icc 0 1) (fun z : ℝ => z * Real.log z) :=
    Real.convexOn_mul_log.subset (fun z hz => hz.1) (convex_Icc 0 1)
  have h2 : ConvexOn ℝ (Set.Icc 0 1) (fun z : ℝ => (1 - z) * Real.log (1 - z)) := by
    refine ⟨convex_Icc 0 1, ?_⟩
    intro x hx y hy a b ha hb hab
    have hx' : 1 - x ∈ Set.Ici (0 : ℝ) := by simp; linarith [hx.2]
    have hy' : 1 - y ∈ Set.Ici (0 : ℝ) := by simp; linarith [hy.2]
    have hcomb : 1 - (a * x + b * y) = a * (1 - x) + b * (1 - y) := by nlinarith
    simpa [smul_eq_mul, hcomb] using Real.convexOn_mul_log.2 hx' hy' ha hb hab
  have hadd := h1.add h2
  convert hadd using 1
  ext z; simp [binEnt_eq]; ring

private theorem linear_sub_binEnt_le_endpoints {z₀ z₁ z a b : ℝ}
    (hz0 : 0 ≤ z₀) (hz1 : z₁ ≤ 1) (hlo : z₀ ≤ z) (hhi : z ≤ z₁) :
    a * z + b - binEnt z ≤ max (a * z₀ + b - binEnt z₀) (a * z₁ + b - binEnt z₁) := by
  by_cases heq : z₀ = z₁
  · have hzz : z = z₀ := by linarith
    subst hzz; exact le_max_left _ _
  · have hlt : z₀ < z₁ := lt_of_le_of_ne (hlo.trans hhi) heq
    have hden : 0 < z₁ - z₀ := sub_pos.2 hlt
    let s : ℝ := (z₁ - z) / (z₁ - z₀)
    let t : ℝ := (z - z₀) / (z₁ - z₀)
    have hs : 0 ≤ s := div_nonneg (by linarith) hden.le
    have ht : 0 ≤ t := div_nonneg (by linarith) hden.le
    have hst : s + t = 1 := by dsimp only [s, t]; field_simp [hden.ne']; ring
    have hz_eq : z = s * z₀ + t * z₁ := by dsimp only [s, t]; field_simp [hden.ne']; ring
    have hconv := convexOn_neg_binEnt.2 ⟨hz0, hlt.le.trans hz1⟩ ⟨hz0.trans hlt.le, hz1⟩ hs ht hst
    simp only [smul_eq_mul] at hconv
    rw [← hz_eq] at hconv
    have hlin : a * z + b = s * (a * z₀ + b) + t * (a * z₁ + b) := by
      rw [hz_eq]; linear_combination -b * hst
    have h1 : a * z + b - binEnt z ≤
        s * (a * z₀ + b - binEnt z₀) + t * (a * z₁ + b - binEnt z₁) := by
      linarith
    have h2 : s * (a * z₀ + b - binEnt z₀) + t * (a * z₁ + b - binEnt z₁) ≤
        s * max (a * z₀ + b - binEnt z₀) (a * z₁ + b - binEnt z₁) +
        t * max (a * z₀ + b - binEnt z₀) (a * z₁ + b - binEnt z₁) :=
      add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hs)
        (mul_le_mul_of_nonneg_left (le_max_right _ _) ht)
    have h3 : s * max (a * z₀ + b - binEnt z₀) (a * z₁ + b - binEnt z₁) +
        t * max (a * z₀ + b - binEnt z₀) (a * z₁ + b - binEnt z₁) =
        max (a * z₀ + b - binEnt z₀) (a * z₁ + b - binEnt z₁) := by
      rw [← add_mul, hst, one_mul]
    linarith

/-! ### Exact integer-scaled `Real.log` and `binEnt` interval arithmetic -/

private def scaleD : ℕ := 1000000000

private def log2Lo : ℤ := 693147180
private def log2Hi : ℤ := 693147181

private theorem log2_bounds :
    (log2Lo : ℝ) / scaleD ≤ Real.log 2 ∧ Real.log 2 ≤ (log2Hi : ℝ) / scaleD := by
  have h1 := Real.log_two_gt_d9
  have h2 := Real.log_two_lt_d9
  constructor <;> dsimp only [log2Lo, log2Hi, scaleD] <;> norm_num <;> linarith

private def divCeilNat (a b : ℕ) : ℕ := (a + b - 1) / b

private def divCeilInt (a : ℤ) (b : ℕ) : ℤ := -((-a) / (b : ℤ))

private theorem div_le_divCeilNat {a b : ℕ} (hb : 0 < b) :
    (a : ℝ) / b ≤ (divCeilNat a b : ℝ) := by
  rw [div_le_iff₀ (Nat.cast_pos.2 hb)]
  have hnat : a ≤ divCeilNat a b * b := by
    dsimp only [divCeilNat]
    have hmod := Nat.div_add_mod (a + b - 1) b
    have hlt := Nat.mod_lt (a + b - 1) hb
    have hmul : (a + b - 1) / b * b = b * ((a + b - 1) / b) := mul_comm _ _
    omega
  exact_mod_cast hnat

private theorem divFloorNat_le_div {a b : ℕ} (hb : 0 < b) :
    ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / b := by
  rw [le_div_iff₀ (Nat.cast_pos.2 hb)]
  exact_mod_cast Nat.div_mul_le_self a b

private theorem divFloorInt_le_div {a : ℤ} {b : ℕ} (hb : 0 < b) :
    ((a / (b : ℤ) : ℤ) : ℝ) ≤ (a : ℝ) / b := by
  have hb' : (0 : ℝ) < b := Nat.cast_pos.2 hb
  rw [le_div_iff₀ hb']
  have h1 : (a / (b : ℤ)) * (b : ℤ) ≤ a := by
    have hmod := Int.emod_add_mul_ediv a (b : ℤ)
    have h0 : 0 ≤ a % (b : ℤ) := Int.emod_nonneg a (by omega)
    linarith [mul_comm (b : ℤ) (a / (b : ℤ))]
  exact_mod_cast h1

private theorem div_le_divCeilInt {a : ℤ} {b : ℕ} (hb : 0 < b) :
    (a : ℝ) / b ≤ (divCeilInt a b : ℝ) := by
  have h := divFloorInt_le_div (a := -a) hb
  dsimp only [divCeilInt]
  push_cast at h ⊢
  rw [neg_div] at h
  linarith

private def logUnitBounds (num den : ℕ) : ℕ × ℕ :=
  let A := num - den
  let B := num + den
  let B2 := B * B
  let B4 := B2 * B2
  let B5 := B4 * B
  let A2 := A * A
  let A3 := A2 * A
  let A5 := A3 * A2
  let A7 := A5 * A2
  let baseNum := 2 * (15 * A * B4 + 5 * A3 * B2 + 3 * A5)
  let baseDen := 15 * B5
  let lo := (baseNum * scaleD) / baseDen
  let hiNum := baseNum * 14 * num * den + 15 * A7
  let hiDen := 210 * num * den * B5
  let hi := divCeilNat (hiNum * scaleD) hiDen
  (lo, hi)

private theorem logUnitBounds_sound {num den : ℕ} (hden : 0 < den) (hle : den ≤ num) :
    ((logUnitBounds num den).1 : ℝ) / scaleD ≤ Real.log ((num : ℝ) / den) ∧
    Real.log ((num : ℝ) / den) ≤ ((logUnitBounds num den).2 : ℝ) / scaleD := by
  have hdenR : (0 : ℝ) < den := Nat.cast_pos.2 hden
  have hnumR : (0 : ℝ) < num := Nat.cast_pos.2 (lt_of_lt_of_le hden hle)
  have ht1 : (1 : ℝ) ≤ (num : ℝ) / den := by rw [one_le_div hdenR]; exact_mod_cast hle
  have hA : ((num - den : ℕ) : ℝ) = (num : ℝ) - den := Nat.cast_sub hle
  have hB : ((num + den : ℕ) : ℝ) = (num : ℝ) + den := Nat.cast_add num den
  have hBpos : (0 : ℝ) < (num : ℝ) + den := by linarith
  have hv_eq : ((num : ℝ) / den - 1) / ((num : ℝ) / den + 1) =
      ((num : ℝ) - den) / ((num : ℝ) + den) := by
    field_simp [hdenR.ne', hBpos.ne']
  have hDpos : (0 : ℝ) < scaleD := by norm_num [scaleD]
  have hbase_eq :
      2 * (((num : ℝ) / den - 1) / ((num : ℝ) / den + 1) +
        (((num : ℝ) / den - 1) / ((num : ℝ) / den + 1)) ^ 3 / 3 +
        (((num : ℝ) / den - 1) / ((num : ℝ) / den + 1)) ^ 5 / 5) =
      ((2 * (15 * (num - den) * ((num + den) * (num + den) * ((num + den) * (num + den))) +
        5 * ((num - den) * (num - den) * (num - den)) * ((num + den) * (num + den)) +
        3 * ((num - den) * (num - den) * (num - den) * ((num - den) * (num - den)))) : ℕ) : ℝ) /
      ((15 * ((num + den) * (num + den) * ((num + den) * (num + den)) * (num + den)) : ℕ) : ℝ) := by
    rw [hv_eq]
    push_cast [hA, hB]
    field_simp [hBpos.ne']
    ring
  have hhi_eq :
      2 * (((num : ℝ) / den - 1) / ((num : ℝ) / den + 1) +
        (((num : ℝ) / den - 1) / ((num : ℝ) / den + 1)) ^ 3 / 3 +
        (((num : ℝ) / den - 1) / ((num : ℝ) / den + 1)) ^ 5 / 5) +
      ((num : ℝ) / den - 1) ^ 7 / (14 * ((num : ℝ) / den) * ((num : ℝ) / den + 1) ^ 5) =
      (((2 * (15 * (num - den) * ((num + den) * (num + den) * ((num + den) * (num + den))) +
        5 * ((num - den) * (num - den) * (num - den)) * ((num + den) * (num + den)) +
        3 * ((num - den) * (num - den) * (num - den) * ((num - den) * (num - den)))) *
        14 * num * den +
        15 * ((num - den) * (num - den) * (num - den) * ((num - den) * (num - den)) *
          ((num - den) * (num - den)))) : ℕ) : ℝ) /
      ((210 * num * den * ((num + den) * (num + den) * ((num + den) * (num + den)) *
        (num + den)) : ℕ) : ℝ) := by
    rw [hv_eq]
    push_cast [hA, hB]
    have htd : (num : ℝ) / den + 1 ≠ 0 := by positivity
    field_simp [hdenR.ne', hnumR.ne', hBpos.ne', htd]
    ring
  constructor
  · have hlo := log_unit_lo ht1
    dsimp only [logUnitBounds]
    have hbd : 0 < 15 * ((num + den) * (num + den) * ((num + den) * (num + den)) * (num + den)) :=
      by positivity
    have hfl := divFloorNat_le_div (a := (2 * (15 * (num - den) *
      ((num + den) * (num + den) * ((num + den) * (num + den))) +
      5 * ((num - den) * (num - den) * (num - den)) * ((num + den) * (num + den)) +
      3 * ((num - den) * (num - den) * (num - den) * ((num - den) * (num - den))))) * scaleD) hbd
    rw [div_le_iff₀ hDpos]
    calc (((2 * (15 * (num - den) *
            ((num + den) * (num + den) * ((num + den) * (num + den))) +
            5 * ((num - den) * (num - den) * (num - den)) * ((num + den) * (num + den)) +
            3 * ((num - den) * (num - den) * (num - den) * ((num - den) * (num - den)))) *
            scaleD / (15 * ((num + den) * (num + den) * ((num + den) * (num + den)) *
              (num + den))) : ℕ) : ℝ))
        ≤ _ := hfl
      _ = (2 * (((num : ℝ) / den - 1) / ((num : ℝ) / den + 1) +
            (((num : ℝ) / den - 1) / ((num : ℝ) / den + 1)) ^ 3 / 3 +
            (((num : ℝ) / den - 1) / ((num : ℝ) / den + 1)) ^ 5 / 5)) * scaleD := by
          rw [hbase_eq, Nat.cast_mul, mul_div_right_comm]
      _ ≤ Real.log ((num : ℝ) / den) * scaleD := mul_le_mul_of_nonneg_right hlo hDpos.le
  · have hhi := log_unit_hi ht1
    dsimp only [logUnitBounds]
    have hhd : 0 < 210 * num * den *
        ((num + den) * (num + den) * ((num + den) * (num + den)) * (num + den)) := by
      have hnum0 : 0 < num := lt_of_lt_of_le hden hle
      positivity
    have hcl := div_le_divCeilNat (a := (2 * (15 * (num - den) *
      ((num + den) * (num + den) * ((num + den) * (num + den))) +
      5 * ((num - den) * (num - den) * (num - den)) * ((num + den) * (num + den)) +
      3 * ((num - den) * (num - den) * (num - den) * ((num - den) * (num - den)))) *
      14 * num * den +
      15 * ((num - den) * (num - den) * (num - den) * ((num - den) * (num - den)) *
        ((num - den) * (num - den)))) * scaleD) hhd
    rw [le_div_iff₀ hDpos]
    calc Real.log ((num : ℝ) / den) * scaleD
        ≤ (2 * (((num : ℝ) / den - 1) / ((num : ℝ) / den + 1) +
            (((num : ℝ) / den - 1) / ((num : ℝ) / den + 1)) ^ 3 / 3 +
            (((num : ℝ) / den - 1) / ((num : ℝ) / den + 1)) ^ 5 / 5) +
          ((num : ℝ) / den - 1) ^ 7 / (14 * ((num : ℝ) / den) * ((num : ℝ) / den + 1) ^ 5)) *
            scaleD := mul_le_mul_of_nonneg_right hhi hDpos.le
      _ = _ := by rw [hhi_eq]; push_cast; ring
      _ ≤ _ := hcl

private def shiftLog2 (k : ℤ) : ℤ × ℤ :=
  if 0 ≤ k then (k * log2Lo, k * log2Hi) else (k * log2Hi, k * log2Lo)

private theorem shiftLog2_sound (k : ℤ) :
    ((shiftLog2 k).1 : ℝ) / scaleD ≤ (k : ℝ) * Real.log 2 ∧
    (k : ℝ) * Real.log 2 ≤ ((shiftLog2 k).2 : ℝ) / scaleD := by
  obtain ⟨hlo, hhi⟩ := log2_bounds
  dsimp only [shiftLog2]
  split_ifs with hk
  · have hkR : (0 : ℝ) ≤ k := by exact_mod_cast hk
    push_cast
    rw [mul_div_assoc, mul_div_assoc]
    exact ⟨mul_le_mul_of_nonneg_left hlo hkR, mul_le_mul_of_nonneg_left hhi hkR⟩
  · have hkR : (k : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge hk)
    push_cast
    rw [mul_div_assoc, mul_div_assoc]
    exact ⟨mul_le_mul_of_nonpos_left hhi hkR, mul_le_mul_of_nonpos_left hlo hkR⟩

private def logBoundsAux : ℕ → ℤ → ℕ → ℕ → Option (ℤ × ℤ)
  | 0, _, _, _ => none
  | fuel + 1, k, num, den =>
    if num ≥ 2 * den then
      logBoundsAux fuel (k + 1) num (2 * den)
    else if num < den then
      logBoundsAux fuel (k - 1) (2 * num) den
    else if 2 * num ≤ 3 * den then
      let (ulo, uhi) := logUnitBounds num den
      let (klo, khi) := shiftLog2 k
      some (klo + ulo, khi + uhi)
    else
      let (ulo, uhi) := logUnitBounds (2 * den) num
      let (klo, khi) := shiftLog2 (k + 1)
      some (klo - uhi, khi - ulo)

private def logBounds (num den : ℕ) : Option (ℤ × ℤ) :=
  logBoundsAux 120 0 num den

private theorem logBoundsAux_sound (fuel : ℕ) :
    ∀ (k : ℤ) (num den : ℕ) (p : ℤ × ℤ),
      0 < num → 0 < den → logBoundsAux fuel k num den = some p →
      (p.1 : ℝ) / scaleD ≤ (k : ℝ) * Real.log 2 + Real.log ((num : ℝ) / den) ∧
      (k : ℝ) * Real.log 2 + Real.log ((num : ℝ) / den) ≤ (p.2 : ℝ) / scaleD := by
  induction fuel with
  | zero => intro k num den p _ _ h; simp [logBoundsAux] at h
  | succ fuel ih =>
    intro k num den p hnum hden h
    have hnumR : (0 : ℝ) < num := Nat.cast_pos.2 hnum
    have hdenR : (0 : ℝ) < den := Nat.cast_pos.2 hden
    dsimp only [logBoundsAux] at h
    split_ifs at h with h1 h2 h3
    · have hrec := ih (k + 1) num (2 * den) p hnum (by omega) h
      have hlog : ((k + 1 : ℤ) : ℝ) * Real.log 2 + Real.log ((num : ℝ) / ((2 * den : ℕ) : ℝ)) =
          (k : ℝ) * Real.log 2 + Real.log ((num : ℝ) / den) := by
        have hrew : (num : ℝ) / ((2 * den : ℕ) : ℝ) = ((num : ℝ) / den) / 2 := by
          push_cast; field_simp [hdenR.ne']
        rw [hrew, Real.log_div (by positivity) (by norm_num)]
        push_cast; ring
      rw [hlog] at hrec; exact hrec
    · have hrec := ih (k - 1) (2 * num) den p (by omega) hden h
      have hlog : ((k - 1 : ℤ) : ℝ) * Real.log 2 + Real.log (((2 * num : ℕ) : ℝ) / den) =
          (k : ℝ) * Real.log 2 + Real.log ((num : ℝ) / den) := by
        have hrew : ((2 * num : ℕ) : ℝ) / den = 2 * ((num : ℝ) / den) := by
          push_cast; ring
        rw [hrew, Real.log_mul (by norm_num) (by positivity)]
        push_cast; ring
      rw [hlog] at hrec; exact hrec
    · have hle : den ≤ num := by omega
      obtain ⟨ulo, uhi⟩ := logUnitBounds_sound hden hle
      obtain ⟨klo, khi⟩ := shiftLog2_sound k
      cases h
      push_cast
      rw [add_div, add_div]
      exact ⟨add_le_add klo ulo, add_le_add khi uhi⟩
    · have hle : num ≤ 2 * den := by omega
      obtain ⟨ulo, uhi⟩ := logUnitBounds_sound hnum hle
      obtain ⟨klo, khi⟩ := shiftLog2_sound (k + 1)
      have hlog : ((k + 1 : ℤ) : ℝ) * Real.log 2 - Real.log (((2 * den : ℕ) : ℝ) / num) =
          (k : ℝ) * Real.log 2 + Real.log ((num : ℝ) / den) := by
        have hrew : ((2 * den : ℕ) : ℝ) / num = 2 / ((num : ℝ) / den) := by
          push_cast; field_simp [hnumR.ne', hdenR.ne']
        rw [hrew, Real.log_div (by norm_num) (by positivity)]
        push_cast; ring
      cases h
      push_cast
      rw [sub_div, sub_div, ← hlog]
      exact ⟨sub_le_sub klo uhi, sub_le_sub khi ulo⟩

private theorem logBounds_sound {num den : ℕ} {p : ℤ × ℤ} (hnum : 0 < num) (hden : 0 < den)
    (h : logBounds num den = some p) :
    (p.1 : ℝ) / scaleD ≤ Real.log ((num : ℝ) / den) ∧
    Real.log ((num : ℝ) / den) ≤ (p.2 : ℝ) / scaleD := by
  have := logBoundsAux_sound 120 0 num den p hnum hden h
  simpa using this

private def binEntBounds (pNum pDen : ℕ) : Option (ℤ × ℤ) :=
  if pNum = 0 ∨ pNum = pDen then
    some (0, 0)
  else if pNum < pDen then
    match logBounds pNum pDen, logBounds (pDen - pNum) pDen with
    | some (l1Lo, l1Hi), some (l2Lo, l2Hi) =>
      let numLo : ℤ := -((pNum : ℤ) * l1Hi + ((pDen - pNum : ℕ) : ℤ) * l2Hi)
      let numHi : ℤ := -((pNum : ℤ) * l1Lo + ((pDen - pNum : ℕ) : ℤ) * l2Lo)
      some (numLo / (pDen : ℤ), divCeilInt numHi pDen)
    | _, _ => none
  else none

private theorem binEntBounds_sound {pNum pDen : ℕ} {b : ℤ × ℤ} (hden : 0 < pDen)
    (h : binEntBounds pNum pDen = some b) :
    (b.1 : ℝ) / scaleD ≤ binEnt ((pNum : ℝ) / pDen) ∧
    binEnt ((pNum : ℝ) / pDen) ≤ (b.2 : ℝ) / scaleD := by
  have hdenR : (0 : ℝ) < pDen := Nat.cast_pos.2 hden
  have hDpos : (0 : ℝ) < scaleD := by norm_num [scaleD]
  dsimp only [binEntBounds] at h
  split_ifs at h with h0 hlt
  · cases h
    rcases h0 with rfl | rfl
    · simp [binEnt_zero]
    · rw [div_self hdenR.ne']; simp [binEnt_one]
  · have hp0 : 0 < pNum := by omega
    have hq0 : 0 < pDen - pNum := by omega
    cases hl1 : logBounds pNum pDen with
    | none => simp [hl1] at h
    | some r1 =>
      cases hl2 : logBounds (pDen - pNum) pDen with
      | none => simp [hl1, hl2] at h
      | some r2 =>
        simp only [hl1, hl2, Option.some.injEq] at h
        obtain ⟨h1lo, h1hi⟩ := logBounds_sound hp0 hden hl1
        obtain ⟨h2lo, h2hi⟩ := logBounds_sound hq0 hden hl2
        have hsub : 1 - (pNum : ℝ) / pDen = ((pDen - pNum : ℕ) : ℝ) / pDen := by
          rw [Nat.cast_sub hlt.le]; field_simp [hdenR.ne']
        have hH : binEnt ((pNum : ℝ) / pDen) =
            -((pNum : ℝ) / pDen) * Real.log ((pNum : ℝ) / pDen) -
              (((pDen - pNum : ℕ) : ℝ) / pDen) * Real.log (((pDen - pNum : ℕ) : ℝ) / pDen) := by
          simp [binEnt_eq, hsub]
        have hpR : (0 : ℝ) ≤ pNum := Nat.cast_nonneg _
        have hqR : (0 : ℝ) ≤ ((pDen - pNum : ℕ) : ℝ) := Nat.cast_nonneg _
        have hmid_lo :
            ((-((pNum : ℤ) * r1.2 + ((pDen - pNum : ℕ) : ℤ) * r2.2) : ℤ) : ℝ) / pDen / scaleD ≤
              binEnt ((pNum : ℝ) / pDen) := by
          rw [hH]
          have ha := mul_le_mul_of_nonneg_left h1hi (div_nonneg hpR hdenR.le)
          have hb := mul_le_mul_of_nonneg_left h2hi (div_nonneg hqR hdenR.le)
          push_cast
          have hrew : -((pNum : ℝ) * r1.2 + ((pDen - pNum : ℕ) : ℝ) * r2.2) / pDen / scaleD =
              -((pNum : ℝ) / pDen * (r1.2 / scaleD)) -
                (((pDen - pNum : ℕ) : ℝ) / pDen * (r2.2 / scaleD)) := by
            field_simp [hdenR.ne', hDpos.ne']; ring
          linarith
        have hmid_hi :
            binEnt ((pNum : ℝ) / pDen) ≤
              ((-((pNum : ℤ) * r1.1 + ((pDen - pNum : ℕ) : ℤ) * r2.1) : ℤ) : ℝ) /
                pDen / scaleD := by
          rw [hH]
          have ha := mul_le_mul_of_nonneg_left h1lo (div_nonneg hpR hdenR.le)
          have hb := mul_le_mul_of_nonneg_left h2lo (div_nonneg hqR hdenR.le)
          push_cast
          have hrew : -((pNum : ℝ) * r1.1 + ((pDen - pNum : ℕ) : ℝ) * r2.1) / pDen / scaleD =
              -((pNum : ℝ) / pDen * (r1.1 / scaleD)) -
                (((pDen - pNum : ℕ) : ℝ) / pDen * (r2.1 / scaleD)) := by
            field_simp [hdenR.ne', hDpos.ne']; ring
          linarith
        rw [← h]
        constructor
        · exact (div_le_div_of_nonneg_right (divFloorInt_le_div hden) hDpos.le).trans hmid_lo
        · exact hmid_hi.trans (div_le_div_of_nonneg_right (div_le_divCeilInt hden) hDpos.le)

/-! ### Rectangle certificate checker and soundness -/

private structure ZPiece where
  z0 : ℕ
  z1 : ℕ
  xNum : ℕ
  xDen : ℕ

private structure YBand where
  y0 : ℕ
  y1 : ℕ
  yDen : ℕ
  th : ℕ
  beNum : ℕ
  beDen : ℕ
  gaNum : ℕ
  gaDen : ℕ
  zDen : ℕ
  pieces : List ZPiece

private def checkCorner (b : YBand) (RHi HymHi HpmLo HpmHi lthLo l1txHi l1xHi lbxLo : ℤ)
    (yn zn : ℕ) : Bool :=
  let ymNum := b.y0 + b.y1
  let ymDen := 2 * b.yDen
  let dyNum : ℤ := 2 * (yn : ℤ) - (ymNum : ℤ)
  let Hpm : ℤ := if 0 ≤ dyNum then HpmHi else HpmLo
  let HyHi : ℤ := HymHi + divCeilInt (Hpm * dyNum) ymDen
  match binEntBounds zn b.zDen with
  | none => false
  | some (HzLo, _) =>
    let ty : ℤ := divCeilInt ((yn : ℤ) * l1txHi + ((b.yDen - yn : ℕ) : ℤ) * l1xHi) b.yDen
    let tz : ℤ := divCeilInt ((zn : ℤ) * (-lbxLo)) b.zDen - HzLo
    let tth : ℤ := -((3 * (yn : ℤ) * lthLo) / (b.yDen : ℤ))
    decide (HyHi + tth + RHi + 3 * (ty + tz) ≤ -500)

private def checkZPiece (b : YBand) (RHi HymHi HpmLo HpmHi lthLo : ℤ) (p : ZPiece) : Bool :=
  if p.z0 ≤ p.z1 ∧ p.z1 ≤ b.zDen ∧ 0 < p.xNum ∧ 0 < p.xDen then
    let T2 := b.th * b.th
    match logBounds (p.xDen + T2 * p.xNum) p.xDen,
          logBounds (p.xDen + p.xNum) p.xDen,
          logBounds (b.beNum * p.xNum) (b.beDen * p.xDen) with
    | some (_, l1txHi), some (_, l1xHi), some (lbxLo, _) =>
      checkCorner b RHi HymHi HpmLo HpmHi lthLo l1txHi l1xHi lbxLo b.y0 p.z0 &&
      checkCorner b RHi HymHi HpmLo HpmHi lthLo l1txHi l1xHi lbxLo b.y0 p.z1 &&
      checkCorner b RHi HymHi HpmLo HpmHi lthLo l1txHi l1xHi lbxLo b.y1 p.z0 &&
      checkCorner b RHi HymHi HpmLo HpmHi lthLo l1txHi l1xHi lbxLo b.y1 p.z1
    | _, _, _ => false
  else false

private def piecesCover : ℕ → ℕ → List ZPiece → Bool
  | cur, zDen, [] => decide (cur = zDen)
  | cur, zDen, p :: ps => decide (p.z0 = cur) && piecesCover p.z1 zDen ps

private def checkBand (b : YBand) : Bool :=
  if 0 < b.y0 ∧ b.y0 < b.y1 ∧ b.y1 ≤ b.yDen ∧ 1 ≤ b.th ∧
     0 < b.beNum ∧ 0 < b.beDen ∧ 0 < b.gaNum ∧ b.gaNum ≤ b.gaDen ∧ 0 < b.zDen then
    let B2 := b.beNum * b.beNum
    let D2 := b.beDen * b.beDen
    let T2 := b.th * b.th
    let T3 := T2 * b.th
    let wcNum := b.gaDen * (T3 * D2 + B2) * (T3 * D2 + B2) +
      b.gaNum * T3 * (2 * B2 * b.th * D2 + B2 * B2)
    let wcDen := T3 * T3 * D2 * D2 * b.gaDen
    let wrNum := T3 * b.beDen * b.beDen * b.beDen + b.beNum * b.beNum * b.beNum
    let wrDen := T3 * b.beDen * b.beDen * b.beDen
    let ymNum := b.y0 + b.y1
    let ymDen := 2 * b.yDen
    match logBounds wcNum wcDen, logBounds b.gaNum b.gaDen, logBounds wrNum wrDen,
          binEntBounds ymNum ymDen, logBounds (ymDen - ymNum) ymNum,
          logBounds b.th 1 with
    | some (_, lwcHi), some (lgLo, _), some (_, lwrHi),
      some (_, HymHi), some (HpmLo, HpmHi), some (lthLo, _) =>
      let RHi := divCeilInt (3 * (2 * lwcHi - lgLo + 4 * lwrHi)) 20
      piecesCover 0 b.zDen b.pieces &&
      b.pieces.all (checkZPiece b RHi HymHi HpmLo HpmHi lthLo)
    | _, _, _, _, _, _ => false
  else false

private def bandsCover : ℕ → ℕ → List YBand → Bool
  | curNum, curDen, [] => decide (curNum = curDen)
  | curNum, curDen, b :: bs =>
    decide (curNum * b.yDen = b.y0 * curDen) && bandsCover b.y1 b.yDen bs

/-- The exact 111-rectangle certificate table covering `y ∈ [1 / 200000, 1]`, `z ∈ [0, 1]`. -/
private def ampTable : List YBand := [
  ⟨1, 5, 200000, 2000, 7, 1, 1, 1, 200000, [
    ⟨0, 1, 143, 2928371869⟩, ⟨1, 9, 825, 79680076⟩,
    ⟨9, 41, 1, 9087⟩, ⟨41, 269, 67, 88089⟩,
    ⟨269, 2034, 458, 79297⟩, ⟨2034, 15597, 3770, 81789⟩,
    ⟨15597, 105372, 13829, 31900⟩, ⟨105372, 200000, 152683, 47314⟩
  ]⟩,
  ⟨5, 20, 200000, 1000, 10, 1, 1, 1, 200000, [
    ⟨0, 6, 21, 68330149⟩, ⟨6, 38, 4837, 99197279⟩,
    ⟨38, 194, 49, 94609⟩, ⟨194, 1466, 193, 47021⟩,
    ⟨1466, 12340, 1226, 34357⟩, ⟨12340, 94419, 7981, 21927⟩,
    ⟨94419, 200000, 278060, 99723⟩
  ]⟩,
  ⟨1, 5, 10000, 250, 4, 1, 1, 1, 20000, [
    ⟨0, 1, 53, 38738088⟩, ⟨1, 2, 295, 60444069⟩,
    ⟨2, 15, 11, 71706⟩, ⟨15, 46, 101, 82065⟩,
    ⟨46, 204, 347, 57947⟩, ⟨204, 1154, 2406, 69073⟩,
    ⟨1154, 6582, 15369, 64198⟩, ⟨6582, 20000, 14184, 7163⟩
  ]⟩,
  ⟨5, 20, 10000, 250, 92, 10, 1, 1, 20000, [
    ⟨0, 9, 262, 76010749⟩, ⟨9, 58, 43, 92039⟩,
    ⟨58, 204, 486, 91033⟩, ⟨204, 1272, 1533, 41414⟩,
    ⟨1272, 9037, 29407, 85108⟩, ⟨9037, 20000, 74399, 28138⟩
  ]⟩,
  ⟨2, 8, 1000, 100, 64, 10, 1, 1, 20000, [
    ⟨0, 32, 987, 53272493⟩, ⟨32, 223, 38, 22771⟩,
    ⟨223, 573, 1424, 93461⟩, ⟨573, 2627, 4492, 55097⟩,
    ⟨2627, 14253, 8467, 11736⟩, ⟨14253, 20000, 439300, 74139⟩
  ]⟩,
  ⟨8, 30, 1000, 32, 4, 1, 1, 1, 2000, [
    ⟨0, 8, 4, 36995⟩, ⟨8, 13, 28, 82149⟩,
    ⟨13, 15, 46, 90545⟩, ⟨15, 79, 625, 89216⟩,
    ⟨79, 133, 2323, 63739⟩, ⟨133, 334, 10902, 98323⟩,
    ⟨334, 1223, 15893, 26213⟩, ⟨1223, 2000, 380863, 94033⟩
  ]⟩,
  ⟨3, 8, 100, 25, 51, 10, 1, 1, 2000, [
    ⟨0, 40, 29, 84887⟩, ⟨40, 59, 113, 93871⟩,
    ⟨59, 202, 1220, 74809⟩, ⟨202, 295, 3546, 44105⟩,
    ⟨295, 643, 18440, 78439⟩, ⟨643, 1956, 34783, 20479⟩,
    ⟨1956, 2000, 4764958, 56113⟩
  ]⟩,
  ⟨8, 16, 100, 20, 61, 10, 1, 1, 2000, [
    ⟨0, 110, 61, 84586⟩, ⟨110, 158, 45, 15512⟩,
    ⟨158, 388, 2636, 87605⟩, ⟨388, 503, 4464, 32975⟩,
    ⟨503, 909, 35953, 99357⟩, ⟨909, 2000, 117395, 52691⟩
  ]⟩,
  ⟨16, 26, 100, 16, 71, 10, 1, 1, 2000, [
    ⟨0, 212, 105, 81703⟩, ⟨212, 296, 209, 38077⟩,
    ⟨296, 344, 953, 93103⟩, ⟨344, 589, 4927, 96886⟩,
    ⟨589, 678, 6109, 37128⟩, ⟨678, 941, 18773, 56438⟩,
    ⟨941, 1849, 136635, 84554⟩, ⟨1849, 2000, 1703807, 85404⟩
  ]⟩,
  ⟨26, 38, 100, 16, 108, 10, 3, 10, 2000, [
    ⟨0, 329, 120, 90127⟩, ⟨329, 445, 371, 65273⟩,
    ⟨445, 867, 877, 17945⟩, ⟨867, 1069, 6399, 19537⟩,
    ⟨1069, 1777, 79477, 58246⟩, ⟨1777, 2000, 1031321, 91904⟩
  ]⟩,
  ⟨38, 50, 100, 16, 143, 10, 1, 10, 2000, [
    ⟨0, 505, 120, 77087⟩, ⟨505, 674, 729, 96013⟩,
    ⟨674, 747, 233, 15946⟩, ⟨747, 1074, 5791, 80032⟩,
    ⟨1074, 1243, 12765, 36824⟩, ⟨1243, 1796, 110344, 82141⟩,
    ⟨1796, 2000, 934958, 93333⟩
  ]⟩,
  ⟨50, 62, 100, 16, 189, 10, 3, 100, 2000, [
    ⟨0, 673, 148, 88769⟩, ⟨673, 886, 658, 75951⟩,
    ⟨886, 969, 1443, 83939⟩, ⟨969, 1310, 3721, 43868⟩,
    ⟨1310, 1472, 34558, 73943⟩, ⟨1472, 1965, 210361, 97895⟩,
    ⟨1965, 2000, 3461362, 69869⟩
  ]⟩,
  ⟨62, 72, 100, 16, 25, 1, 1, 100, 2000, [
    ⟨0, 845, 172, 96011⟩, ⟨845, 1103, 233, 22976⟩,
    ⟨1103, 1560, 143, 1704⟩, ⟨1560, 1832, 88841, 73881⟩,
    ⟨1832, 2000, 501707, 72413⟩
  ]⟩,
  ⟨72, 80, 100, 16, 287, 10, 1, 100, 2000, [
    ⟨0, 1021, 76, 38581⟩, ⟨1021, 1319, 409, 32029⟩,
    ⟨1319, 1436, 2863, 85098⟩, ⟨1436, 1647, 7787, 53361⟩,
    ⟨1647, 1757, 10840, 16411⟩, ⟨1757, 2000, 224723, 74520⟩
  ]⟩,
  ⟨80, 86, 100, 20, 507, 10, 2, 1000, 2000, [
    ⟨0, 1161, 131, 97561⟩, ⟨1161, 1482, 208, 21569⟩,
    ⟨1482, 1609, 1488, 48325⟩, ⟨1609, 1761, 15318, 90577⟩,
    ⟨1761, 1916, 59916, 51959⟩, ⟨1916, 2000, 156530, 21717⟩
  ]⟩,
  ⟨86, 92, 100, 32, 1325, 10, 3, 10000, 2000, [
    ⟨0, 1288, 13, 23489⟩, ⟨1288, 1618, 284, 65681⟩,
    ⟨1618, 1738, 1397, 90004⟩, ⟨1738, 1863, 12473, 75973⟩,
    ⟨1863, 2000, 180988, 80499⟩
  ]⟩,
  ⟨92, 100, 100, 50, 4465, 10, 2, 100000, 2000, [
    ⟨0, 1389, 8, 35293⟩, ⟨1389, 1755, 144, 79735⟩,
    ⟨1755, 1885, 235, 32476⟩, ⟨1885, 1987, 27139, 89952⟩,
    ⟨1987, 2000, 761226, 66563⟩
  ]⟩
]

private theorem ampTable_cover_ok : bandsCover 1 200000 ampTable = true := by decide

private theorem ampTable_bands_ok : ampTable.all checkBand = true := by decide

/-! ### Soundness of the certificate -/

private theorem piecesCover_mem' {zDen : ℕ} (hzDen : 0 < zDen) :
    ∀ {cur : ℕ} {ps : List ZPiece},
      piecesCover cur zDen ps = true → cur < zDen →
      ∀ z : ℝ, (cur : ℝ) / zDen ≤ z → z ≤ 1 →
        ∃ p ∈ ps, (p.z0 : ℝ) / zDen ≤ z ∧ z ≤ (p.z1 : ℝ) / zDen := by
  intro cur ps
  induction ps generalizing cur with
  | nil =>
    intro hcov hlt
    simp only [piecesCover, decide_eq_true_eq] at hcov
    omega
  | cons p ps ih =>
    intro hcov _ z hlo hhi
    simp only [piecesCover, Bool.and_eq_true, decide_eq_true_eq] at hcov
    by_cases hle : z ≤ (p.z1 : ℝ) / zDen
    · exact ⟨p, List.mem_cons_self .., by rwa [hcov.1], hle⟩
    · push Not at hle
      have hlt' : p.z1 < zDen := by
        by_contra hge
        have hge' : (1 : ℝ) ≤ (p.z1 : ℝ) / zDen := by
          rw [one_le_div (Nat.cast_pos.2 hzDen)]; exact_mod_cast (Nat.le_of_not_lt hge)
        linarith
      obtain ⟨q, hq, hq0, hq1⟩ := ih hcov.2 hlt' z hle.le hhi
      exact ⟨q, List.mem_cons_of_mem _ hq, hq0, hq1⟩

private theorem bandsCover_mem :
    ∀ {curNum curDen : ℕ} {bs : List YBand},
      0 < curDen → curNum < curDen →
      bandsCover curNum curDen bs = true →
      (∀ b ∈ bs, 0 < b.yDen) →
      ∀ y : ℝ, (curNum : ℝ) / curDen ≤ y → y ≤ 1 →
        ∃ b ∈ bs, (b.y0 : ℝ) / b.yDen ≤ y ∧ y ≤ (b.y1 : ℝ) / b.yDen := by
  intro curNum curDen bs
  induction bs generalizing curNum curDen with
  | nil =>
    intro _ hlt hcov
    simp only [bandsCover, decide_eq_true_eq] at hcov
    omega
  | cons b bs ih =>
    intro hcd _ hcov hpos y hlo hhi
    simp only [bandsCover, Bool.and_eq_true, decide_eq_true_eq] at hcov
    have hbpos : 0 < b.yDen := hpos b (List.mem_cons_self ..)
    have heq : (curNum : ℝ) / curDen = (b.y0 : ℝ) / b.yDen := by
      rw [div_eq_div_iff (Nat.cast_ne_zero.2 hcd.ne') (Nat.cast_ne_zero.2 hbpos.ne')]
      exact_mod_cast hcov.1
    by_cases hle : y ≤ (b.y1 : ℝ) / b.yDen
    · exact ⟨b, List.mem_cons_self .., by rwa [← heq], hle⟩
    · push Not at hle
      have hlt' : b.y1 < b.yDen := by
        by_contra hge
        have hge' : (1 : ℝ) ≤ (b.y1 : ℝ) / b.yDen := by
          rw [one_le_div (Nat.cast_pos.2 hbpos)]; exact_mod_cast (Nat.le_of_not_lt hge)
        linarith
      obtain ⟨b', hb', hb0, hb1⟩ :=
        ih hbpos hlt' hcov.2 (fun x hx => hpos x (List.mem_cons_of_mem _ hx)) y hle.le hhi
      exact ⟨b', List.mem_cons_of_mem _ hb', hb0, hb1⟩

/-- The generating-function tilt exponent for the 3-permutation 2-star-matching `(2, 3)`-amplifier
at left density `y`, color density `z`, and tilt parameters `(θ, β, γ, x)`. -/
@[expose] noncomputable def ampTiltExponent (θ β γ x y z : ℝ) : ℝ :=
  binEnt y - 3 * y * Real.log θ +
    (3 / 10 : ℝ) * (Real.log ((1 + β ^ 2 / θ ^ 3) ^ 2 +
      γ * (2 * β ^ 2 / θ ^ 2 + β ^ 4 / θ ^ 3)) -
      (1 / 2 : ℝ) * Real.log γ + 2 * Real.log (1 + β ^ 3 / θ ^ 3)) +
    3 * (y * Real.log (1 + θ ^ 2 * x) + (1 - y) * Real.log (1 + x) -
      z * Real.log (β * x) - binEnt z)

/-- Explicit formula for the amplifier tilt exponent `ampTiltExponent`. -/
theorem ampTiltExponent_eq (θ β γ x y z : ℝ) :
    ampTiltExponent θ β γ x y z =
      binEnt y - 3 * y * Real.log θ +
        (3 / 10 : ℝ) * (Real.log ((1 + β ^ 2 / θ ^ 3) ^ 2 +
          γ * (2 * β ^ 2 / θ ^ 2 + β ^ 4 / θ ^ 3)) -
          (1 / 2 : ℝ) * Real.log γ + 2 * Real.log (1 + β ^ 3 / θ ^ 3)) +
        3 * (y * Real.log (1 + θ ^ 2 * x) + (1 - y) * Real.log (1 + x) -
          z * Real.log (β * x) - binEnt z) := rfl

private theorem checkCorner_sound {b : YBand}
    {RHi HymHi HpmLo HpmHi lthLo l1txHi l1xHi lbxLo : ℤ} {yn zn : ℕ}
    (hyDen : 0 < b.yDen) (hzDen : 0 < b.zDen) (hyn : yn ≤ b.yDen)
    {θ β x Rval : ℝ}
    (hR : Rval ≤ (RHi : ℝ) / scaleD)
    (hHym : binEnt (((b.y0 + b.y1 : ℕ) : ℝ) / ((2 * b.yDen : ℕ) : ℝ)) ≤ (HymHi : ℝ) / scaleD)
    (hHpm : (HpmLo : ℝ) / scaleD ≤
      Real.log ((1 - ((b.y0 + b.y1 : ℕ) : ℝ) / ((2 * b.yDen : ℕ) : ℝ)) /
        (((b.y0 + b.y1 : ℕ) : ℝ) / ((2 * b.yDen : ℕ) : ℝ))) ∧
      Real.log ((1 - ((b.y0 + b.y1 : ℕ) : ℝ) / ((2 * b.yDen : ℕ) : ℝ)) /
        (((b.y0 + b.y1 : ℕ) : ℝ) / ((2 * b.yDen : ℕ) : ℝ))) ≤ (HpmHi : ℝ) / scaleD)
    (hlth : (lthLo : ℝ) / scaleD ≤ Real.log θ)
    (hl1tx : Real.log (1 + θ ^ 2 * x) ≤ (l1txHi : ℝ) / scaleD)
    (hl1x : Real.log (1 + x) ≤ (l1xHi : ℝ) / scaleD)
    (hlbx : (lbxLo : ℝ) / scaleD ≤ Real.log (β * x))
    (hchk : checkCorner b RHi HymHi HpmLo HpmHi lthLo l1txHi l1xHi lbxLo yn zn = true) :
    let ym : ℝ := ((b.y0 + b.y1 : ℕ) : ℝ) / ((2 * b.yDen : ℕ) : ℝ)
    let y : ℝ := (yn : ℝ) / b.yDen
    let z : ℝ := (zn : ℝ) / b.zDen
    binEnt ym + Real.log ((1 - ym) / ym) * (y - ym) - 3 * y * Real.log θ + Rval +
      3 * (y * Real.log (1 + θ ^ 2 * x) + (1 - y) * Real.log (1 + x) -
        z * Real.log (β * x) - binEnt z) ≤ -(1 / 2000000 : ℝ) := by
  dsimp only
  set ym : ℝ := ((b.y0 + b.y1 : ℕ) : ℝ) / ((2 * b.yDen : ℕ) : ℝ)
  set y : ℝ := (yn : ℝ) / b.yDen
  set z : ℝ := (zn : ℝ) / b.zDen
  have hDpos : (0 : ℝ) < scaleD := by norm_num [scaleD]
  have hyDenR : (0 : ℝ) < b.yDen := Nat.cast_pos.2 hyDen
  have hzDenR : (0 : ℝ) < b.zDen := Nat.cast_pos.2 hzDen
  have hymDen : 0 < 2 * b.yDen := by omega
  have hymDenR : (0 : ℝ) < ((2 * b.yDen : ℕ) : ℝ) := Nat.cast_pos.2 hymDen
  dsimp only [checkCorner] at hchk
  cases hHz : binEntBounds zn b.zDen with
  | none => simp [hHz] at hchk
  | some Hzp =>
    simp only [hHz, decide_eq_true_eq] at hchk
    obtain ⟨hHzLo, _⟩ := binEntBounds_sound hzDen hHz
    have hdy : y - ym = ((2 * (yn : ℤ) - ((b.y0 + b.y1 : ℕ) : ℤ) : ℤ) : ℝ) /
        ((2 * b.yDen : ℕ) : ℝ) := by
      dsimp only [y, ym]; push_cast; field_simp [hyDenR.ne']
    have hHterm : Real.log ((1 - ym) / ym) * (y - ym) ≤
        ((divCeilInt ((if 0 ≤ (2 * (yn : ℤ) - ((b.y0 + b.y1 : ℕ) : ℤ)) then HpmHi else HpmLo) *
          (2 * (yn : ℤ) - ((b.y0 + b.y1 : ℕ) : ℤ))) (2 * b.yDen) : ℤ) : ℝ) / scaleD := by
      have hceil := div_le_divCeilInt (a :=
        (if 0 ≤ (2 * (yn : ℤ) - ((b.y0 + b.y1 : ℕ) : ℤ)) then HpmHi else HpmLo) *
          (2 * (yn : ℤ) - ((b.y0 + b.y1 : ℕ) : ℤ))) hymDen
      have hmul : Real.log ((1 - ym) / ym) * (y - ym) ≤
          (((if 0 ≤ (2 * (yn : ℤ) - ((b.y0 + b.y1 : ℕ) : ℤ)) then HpmHi else HpmLo) *
            (2 * (yn : ℤ) - ((b.y0 + b.y1 : ℕ) : ℤ)) : ℤ) : ℝ) /
          ((2 * b.yDen : ℕ) : ℝ) / scaleD := by
        rw [hdy]
        split_ifs with hpos
        · have hposR : (0 : ℝ) ≤ ((2 * (yn : ℤ) - ((b.y0 + b.y1 : ℕ) : ℤ) : ℤ) : ℝ) /
              ((2 * b.yDen : ℕ) : ℝ) :=
            div_nonneg (by exact_mod_cast hpos) hymDenR.le
          have hle := mul_le_mul_of_nonneg_right hHpm.2 hposR
          have hrew : (HpmHi : ℝ) / scaleD *
              (((2 * (yn : ℤ) - ((b.y0 + b.y1 : ℕ) : ℤ) : ℤ) : ℝ) / ((2 * b.yDen : ℕ) : ℝ)) =
              ((HpmHi * (2 * (yn : ℤ) - ((b.y0 + b.y1 : ℕ) : ℤ)) : ℤ) : ℝ) /
              ((2 * b.yDen : ℕ) : ℝ) / scaleD := by
            push_cast; ring
          exact hle.trans_eq hrew
        · have hnegR : ((2 * (yn : ℤ) - ((b.y0 + b.y1 : ℕ) : ℤ) : ℤ) : ℝ) /
              ((2 * b.yDen : ℕ) : ℝ) ≤ 0 :=
            div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast (le_of_not_ge hpos)) hymDenR.le
          have hle := mul_le_mul_of_nonpos_right hHpm.1 hnegR
          have hrew : (HpmLo : ℝ) / scaleD *
              (((2 * (yn : ℤ) - ((b.y0 + b.y1 : ℕ) : ℤ) : ℤ) : ℝ) / ((2 * b.yDen : ℕ) : ℝ)) =
              ((HpmLo * (2 * (yn : ℤ) - ((b.y0 + b.y1 : ℕ) : ℤ)) : ℤ) : ℝ) /
              ((2 * b.yDen : ℕ) : ℝ) / scaleD := by
            push_cast; ring
          exact hle.trans_eq hrew
      exact hmul.trans (div_le_div_of_nonneg_right hceil hDpos.le)
    have h1y : 1 - y = ((b.yDen - yn : ℕ) : ℝ) / b.yDen := by
      dsimp only [y]; rw [Nat.cast_sub hyn]; field_simp [hyDenR.ne']
    have hty : y * Real.log (1 + θ ^ 2 * x) + (1 - y) * Real.log (1 + x) ≤
        ((divCeilInt ((yn : ℤ) * l1txHi + ((b.yDen - yn : ℕ) : ℤ) * l1xHi) b.yDen : ℤ) : ℝ) /
          scaleD := by
      have hy0 : 0 ≤ y := div_nonneg (Nat.cast_nonneg _) hyDenR.le
      have h1y0 : 0 ≤ 1 - y := by rw [h1y]; positivity
      have ha := mul_le_mul_of_nonneg_left hl1tx hy0
      have hb := mul_le_mul_of_nonneg_left hl1x h1y0
      have hceil := div_le_divCeilInt
        (a := (yn : ℤ) * l1txHi + ((b.yDen - yn : ℕ) : ℤ) * l1xHi) hyDen
      have hcomb : y * ((l1txHi : ℝ) / scaleD) + (1 - y) * ((l1xHi : ℝ) / scaleD) =
          (((yn : ℤ) * l1txHi + ((b.yDen - yn : ℕ) : ℤ) * l1xHi : ℤ) : ℝ) / b.yDen / scaleD := by
        rw [h1y]; dsimp only [y]; push_cast; field_simp [hyDenR.ne', hDpos.ne']
      calc y * Real.log (1 + θ ^ 2 * x) + (1 - y) * Real.log (1 + x)
          ≤ y * ((l1txHi : ℝ) / scaleD) + (1 - y) * ((l1xHi : ℝ) / scaleD) := add_le_add ha hb
        _ = _ := hcomb
        _ ≤ _ := div_le_div_of_nonneg_right hceil hDpos.le
    have htz : -z * Real.log (β * x) - binEnt z ≤
        (((divCeilInt ((zn : ℤ) * (-lbxLo)) b.zDen - Hzp.1 : ℤ) : ℝ)) / scaleD := by
      have hz0 : 0 ≤ z := div_nonneg (Nat.cast_nonneg _) hzDenR.le
      have ha := mul_le_mul_of_nonneg_left hlbx hz0
      have hceil := div_le_divCeilInt (a := (zn : ℤ) * (-lbxLo)) hzDen
      have hrew : -(z * ((lbxLo : ℝ) / scaleD)) =
          (((zn : ℤ) * (-lbxLo) : ℤ) : ℝ) / b.zDen / scaleD := by
        dsimp only [z]; push_cast; field_simp [hzDenR.ne', hDpos.ne']
      have hsub1 : -z * Real.log (β * x) ≤
          ((divCeilInt ((zn : ℤ) * (-lbxLo)) b.zDen : ℤ) : ℝ) / scaleD := by
        calc -z * Real.log (β * x) = -(z * Real.log (β * x)) := by ring
          _ ≤ -(z * ((lbxLo : ℝ) / scaleD)) := by linarith
          _ = _ := hrew
          _ ≤ _ := div_le_div_of_nonneg_right hceil hDpos.le
      push_cast; rw [sub_div]; linarith
    have htth : -3 * y * Real.log θ ≤
        ((-(3 * (yn : ℤ) * lthLo / (b.yDen : ℤ)) : ℤ) : ℝ) / scaleD := by
      have hy0 : 0 ≤ 3 * y := by dsimp only [y]; positivity
      have ha := mul_le_mul_of_nonneg_left hlth hy0
      have hfl := divFloorInt_le_div (a := 3 * (yn : ℤ) * lthLo) hyDen
      have hrew : 3 * y * ((lthLo : ℝ) / scaleD) =
          ((3 * (yn : ℤ) * lthLo : ℤ) : ℝ) / b.yDen / scaleD := by
        dsimp only [y]; push_cast; field_simp [hyDenR.ne', hDpos.ne']
      have hstep : ((3 * (yn : ℤ) * lthLo / (b.yDen : ℤ) : ℤ) : ℝ) / scaleD ≤
          3 * y * Real.log θ := by
        calc _ ≤ ((3 * (yn : ℤ) * lthLo : ℤ) : ℝ) / b.yDen / scaleD :=
              div_le_div_of_nonneg_right hfl hDpos.le
          _ = 3 * y * ((lthLo : ℝ) / scaleD) := hrew.symm
          _ ≤ 3 * y * Real.log θ := ha
      push_cast; rw [neg_div]; linarith
    have hchkR : (((HymHi + divCeilInt
        ((if 0 ≤ 2 * (yn : ℤ) - ((b.y0 + b.y1 : ℕ) : ℤ) then HpmHi else HpmLo) *
          (2 * (yn : ℤ) - ((b.y0 + b.y1 : ℕ) : ℤ))) (2 * b.yDen) +
        -(3 * (yn : ℤ) * lthLo / (b.yDen : ℤ)) + RHi +
        3 * (divCeilInt ((yn : ℤ) * l1txHi + ((b.yDen - yn : ℕ) : ℤ) * l1xHi) b.yDen +
          (divCeilInt ((zn : ℤ) * (-lbxLo)) b.zDen - Hzp.1)) : ℤ) : ℝ)) / scaleD ≤
        -(1 / 2000000 : ℝ) := by
      have h1 : (((HymHi + divCeilInt
          ((if 0 ≤ 2 * (yn : ℤ) - ((b.y0 + b.y1 : ℕ) : ℤ) then HpmHi else HpmLo) *
            (2 * (yn : ℤ) - ((b.y0 + b.y1 : ℕ) : ℤ))) (2 * b.yDen) +
          -(3 * (yn : ℤ) * lthLo / (b.yDen : ℤ)) + RHi +
          3 * (divCeilInt ((yn : ℤ) * l1txHi + ((b.yDen - yn : ℕ) : ℤ) * l1xHi) b.yDen +
            (divCeilInt ((zn : ℤ) * (-lbxLo)) b.zDen - Hzp.1)) : ℤ) : ℝ)) ≤ (-500 : ℝ) := by
        exact_mod_cast hchk
      have h2 : (-500 : ℝ) / scaleD = -(1 / 2000000 : ℝ) := by norm_num [scaleD]
      rw [← h2]
      exact div_le_div_of_nonneg_right h1 hDpos.le
    have hsum_cast :
        (HymHi : ℝ) / scaleD +
        ((divCeilInt ((if 0 ≤ 2 * (yn : ℤ) - ((b.y0 + b.y1 : ℕ) : ℤ) then HpmHi else HpmLo) *
          (2 * (yn : ℤ) - ((b.y0 + b.y1 : ℕ) : ℤ))) (2 * b.yDen) : ℤ) : ℝ) / scaleD +
        ((-(3 * (yn : ℤ) * lthLo / (b.yDen : ℤ)) : ℤ) : ℝ) / scaleD +
        (RHi : ℝ) / scaleD +
        3 * (((divCeilInt ((yn : ℤ) * l1txHi + ((b.yDen - yn : ℕ) : ℤ) * l1xHi) b.yDen : ℤ) : ℝ) /
            scaleD +
          (((divCeilInt ((zn : ℤ) * (-lbxLo)) b.zDen - Hzp.1 : ℤ) : ℝ)) / scaleD) =
        (((HymHi + divCeilInt
          ((if 0 ≤ 2 * (yn : ℤ) - ((b.y0 + b.y1 : ℕ) : ℤ) then HpmHi else HpmLo) *
            (2 * (yn : ℤ) - ((b.y0 + b.y1 : ℕ) : ℤ))) (2 * b.yDen) +
          -(3 * (yn : ℤ) * lthLo / (b.yDen : ℤ)) + RHi +
          3 * (divCeilInt ((yn : ℤ) * l1txHi + ((b.yDen - yn : ℕ) : ℤ) * l1xHi) b.yDen +
            (divCeilInt ((zn : ℤ) * (-lbxLo)) b.zDen - Hzp.1)) : ℤ) : ℝ)) / scaleD := by
      push_cast; ring
    linarith

private theorem checkBand_sound {b : YBand} (hchk : checkBand b = true) :
    0 < b.yDen ∧
    ∃ θ β γ : ℝ, 1 ≤ θ ∧ 0 < β ∧ 0 < γ ∧ γ ≤ 1 ∧
      ∀ y : ℝ, (b.y0 : ℝ) / b.yDen ≤ y → y ≤ (b.y1 : ℝ) / b.yDen →
        ∀ z : ℝ, 0 ≤ z → z ≤ 1 →
          ∃ x : ℝ, 0 < x ∧ ampTiltExponent θ β γ x y z ≤ -(1 / 2000000 : ℝ) := by
  dsimp only [checkBand] at hchk
  split_ifs at hchk with hcond
  · obtain ⟨hy0, hy01, hy1d, hth1, hbeN, hbeD, hgaN, hgaND, hzD⟩ := hcond
    have hyDen : 0 < b.yDen := by omega
    have hgaD : 0 < b.gaDen := lt_of_lt_of_le hgaN hgaND
    set B2 := b.beNum * b.beNum
    set D2 := b.beDen * b.beDen
    set T2 := b.th * b.th
    set T3 := T2 * b.th
    set wcNum := b.gaDen * (T3 * D2 + B2) * (T3 * D2 + B2) +
      b.gaNum * T3 * (2 * B2 * b.th * D2 + B2 * B2)
    set wcDen := T3 * T3 * D2 * D2 * b.gaDen
    set wrNum := T3 * b.beDen * b.beDen * b.beDen + b.beNum * b.beNum * b.beNum
    set wrDen := T3 * b.beDen * b.beDen * b.beDen
    set ymNum := b.y0 + b.y1
    set ymDen := 2 * b.yDen
    cases hwc : logBounds wcNum wcDen with
    | none => simp [hwc] at hchk
    | some rw_ =>
      cases hga : logBounds b.gaNum b.gaDen with
      | none => simp [hwc, hga] at hchk
      | some rga =>
        cases hwr : logBounds wrNum wrDen with
        | none => simp [hwc, hga, hwr] at hchk
        | some rwr =>
          cases hHym : binEntBounds ymNum ymDen with
          | none => simp [hwc, hga, hwr, hHym] at hchk
          | some rHym =>
            cases hHpm : logBounds (ymDen - ymNum) ymNum with
            | none => simp [hwc, hga, hwr, hHym, hHpm] at hchk
            | some rHpm =>
              cases hlth : logBounds b.th 1 with
              | none => simp [hwc, hga, hwr, hHym, hHpm, hlth] at hchk
              | some rlth =>
                simp only [hwc, hga, hwr, hHym, hHpm, hlth, Bool.and_eq_true,
                  List.all_eq_true] at hchk
                obtain ⟨hcov, hpieces⟩ := hchk
                refine ⟨hyDen, (b.th : ℝ), (b.beNum : ℝ) / b.beDen, (b.gaNum : ℝ) / b.gaDen,
                  by exact_mod_cast hth1, by positivity, by positivity,
                  by rw [div_le_one (Nat.cast_pos.2 hgaD)]; exact_mod_cast hgaND, ?_⟩
                set θ : ℝ := (b.th : ℝ)
                set β : ℝ := (b.beNum : ℝ) / b.beDen
                set γ : ℝ := (b.gaNum : ℝ) / b.gaDen
                have hθpos : 0 < θ := Nat.cast_pos.2 (by omega)
                have hbeDR : (0 : ℝ) < b.beDen := Nat.cast_pos.2 hbeD
                have hgaDR : (0 : ℝ) < b.gaDen := Nat.cast_pos.2 hgaD
                have hwc_eq : (wcNum : ℝ) / wcDen =
                    (1 + β ^ 2 / θ ^ 3) ^ 2 + γ * (2 * β ^ 2 / θ ^ 2 + β ^ 4 / θ ^ 3) := by
                  dsimp only [wcNum, wcDen, T3, T2, B2, D2, θ, β, γ]
                  push_cast
                  field_simp [hθpos.ne', hbeDR.ne', hgaDR.ne']
                have hwr_eq : (wrNum : ℝ) / wrDen = 1 + β ^ 3 / θ ^ 3 := by
                  dsimp only [wrNum, wrDen, T3, T2, θ, β]
                  push_cast
                  field_simp [hθpos.ne', hbeDR.ne']
                have hwc_pos : 0 < wcNum := by positivity
                have hwcD_pos : 0 < wcDen := by positivity
                have hwr_pos : 0 < wrNum := by positivity
                have hwrD_pos : 0 < wrDen := by positivity
                obtain ⟨_, hlwcHi⟩ := logBounds_sound hwc_pos hwcD_pos hwc
                rw [hwc_eq] at hlwcHi
                obtain ⟨hlgLo, _⟩ := logBounds_sound hgaN hgaD hga
                obtain ⟨_, hlwrHi⟩ := logBounds_sound hwr_pos hwrD_pos hwr
                rw [hwr_eq] at hlwrHi
                obtain ⟨_, hHymHi⟩ := binEntBounds_sound (by omega : 0 < ymDen) hHym
                have hym_lt : ymNum < ymDen := by omega
                obtain ⟨hHpmLo, hHpmHi⟩ := logBounds_sound (by omega) (by omega) hHpm
                have hHpm_eq : ((ymDen - ymNum : ℕ) : ℝ) / ymNum =
                    (1 - (ymNum : ℝ) / ymDen) / ((ymNum : ℝ) / ymDen) := by
                  have h1 : (0 : ℝ) < ymNum := Nat.cast_pos.2 (by omega)
                  have h2 : (0 : ℝ) < ymDen := Nat.cast_pos.2 (by omega)
                  rw [Nat.cast_sub hym_lt.le]; field_simp [h1.ne', h2.ne']
                rw [hHpm_eq] at hHpmLo hHpmHi
                obtain ⟨hlthLo, _⟩ := logBounds_sound (by omega : 0 < b.th) one_pos hlth
                simp only [Nat.cast_one, div_one] at hlthLo
                set Rval : ℝ := (3 / 10 : ℝ) *
                  (Real.log ((1 + β ^ 2 / θ ^ 3) ^ 2 +
                    γ * (2 * β ^ 2 / θ ^ 2 + β ^ 4 / θ ^ 3)) -
                    (1 / 2 : ℝ) * Real.log γ + 2 * Real.log (1 + β ^ 3 / θ ^ 3))
                set RHi : ℤ := divCeilInt (3 * (2 * rw_.2 - rga.1 + 4 * rwr.2)) 20
                have hDpos : (0 : ℝ) < scaleD := by norm_num [scaleD]
                have hR : Rval ≤ (RHi : ℝ) / scaleD := by
                  have h1 : Rval ≤ (3 / 10 : ℝ) *
                      ((rw_.2 : ℝ) / scaleD - (1 / 2 : ℝ) * ((rga.1 : ℝ) / scaleD) +
                        2 * ((rwr.2 : ℝ) / scaleD)) := by
                    dsimp only [Rval]; linarith
                  have h2 : (3 / 10 : ℝ) *
                      ((rw_.2 : ℝ) / scaleD - (1 / 2 : ℝ) * ((rga.1 : ℝ) / scaleD) +
                        2 * ((rwr.2 : ℝ) / scaleD)) =
                      ((3 * (2 * rw_.2 - rga.1 + 4 * rwr.2) : ℤ) : ℝ) / 20 / scaleD := by
                    push_cast; ring
                  have h3 := div_le_divCeilInt (a := 3 * (2 * rw_.2 - rga.1 + 4 * rwr.2))
                    (b := 20) (by norm_num)
                  exact h1.trans (h2.le.trans (div_le_div_of_nonneg_right h3 hDpos.le))
                intro y hy_lo hy_hi z hz0 hz1
                obtain ⟨p, hp_mem, hp_z0, hp_z1⟩ :=
                  piecesCover_mem' hzD hcov hzD z (by simpa using hz0) hz1
                have hp_ok := hpieces p hp_mem
                dsimp only [checkZPiece] at hp_ok
                split_ifs at hp_ok with hpcond
                obtain ⟨hpz01, hpz1d, hpxN, hpxD⟩ := hpcond
                cases h1tx : logBounds (p.xDen + b.th * b.th * p.xNum) p.xDen with
                | none => simp [h1tx] at hp_ok
                | some r1tx =>
                  cases h1x : logBounds (p.xDen + p.xNum) p.xDen with
                  | none => simp [h1tx, h1x] at hp_ok
                  | some r1x =>
                    cases hbx : logBounds (b.beNum * p.xNum) (b.beDen * p.xDen) with
                    | none => simp [h1tx, h1x, hbx] at hp_ok
                    | some rbx =>
                      simp only [h1tx, h1x, hbx, Bool.and_eq_true] at hp_ok
                      obtain ⟨⟨⟨hc00, hc01⟩, hc10⟩, hc11⟩ := hp_ok
                      set x : ℝ := (p.xNum : ℝ) / p.xDen
                      have hxpos : 0 < x := by positivity
                      have hxDR : (0 : ℝ) < p.xDen := Nat.cast_pos.2 hpxD
                      obtain ⟨_, hl1txHi⟩ := logBounds_sound (by positivity) hpxD h1tx
                      have h1tx_eq : ((p.xDen + b.th * b.th * p.xNum : ℕ) : ℝ) / p.xDen =
                          1 + θ ^ 2 * x := by
                        dsimp only [θ, x]; push_cast; field_simp [hxDR.ne']
                      rw [h1tx_eq] at hl1txHi
                      obtain ⟨_, hl1xHi⟩ := logBounds_sound (by positivity) hpxD h1x
                      have h1x_eq : ((p.xDen + p.xNum : ℕ) : ℝ) / p.xDen = 1 + x := by
                        dsimp only [x]; push_cast; field_simp [hxDR.ne']
                      rw [h1x_eq] at hl1xHi
                      obtain ⟨hlbxLo, _⟩ := logBounds_sound (by positivity) (by positivity) hbx
                      have hbx_eq : ((b.beNum * p.xNum : ℕ) : ℝ) / ((b.beDen * p.xDen : ℕ) : ℝ) =
                          β * x := by
                        dsimp only [β, x]; push_cast; field_simp [hbeDR.ne', hxDR.ne']
                      rw [hbx_eq] at hlbxLo
                      have h00 := checkCorner_sound hyDen hzD (by omega) hR hHymHi
                        ⟨hHpmLo, hHpmHi⟩ hlthLo hl1txHi hl1xHi hlbxLo hc00
                      have h01 := checkCorner_sound hyDen hzD (by omega) hR hHymHi
                        ⟨hHpmLo, hHpmHi⟩ hlthLo hl1txHi hl1xHi hlbxLo hc01
                      have h10 := checkCorner_sound hyDen hzD hy1d hR hHymHi
                        ⟨hHpmLo, hHpmHi⟩ hlthLo hl1txHi hl1xHi hlbxLo hc10
                      have h11 := checkCorner_sound hyDen hzD hy1d hR hHymHi
                        ⟨hHpmLo, hHpmHi⟩ hlthLo hl1txHi hl1xHi hlbxLo hc11
                      refine ⟨x, hxpos, ?_⟩
                      set ym : ℝ := (ymNum : ℝ) / ymDen
                      have hym0 : 0 < ym := by
                        dsimp only [ym]; exact div_pos (Nat.cast_pos.2 (by omega))
                          (Nat.cast_pos.2 (by omega))
                      have hym1 : ym < 1 := by
                        dsimp only [ym]; rw [div_lt_one (Nat.cast_pos.2 (by omega))]
                        exact_mod_cast hym_lt
                      have hy0R : 0 ≤ y := le_trans (by positivity) hy_lo
                      have hy1R : y ≤ 1 := hy_hi.trans (by
                        rw [div_le_one (Nat.cast_pos.2 hyDen)]; exact_mod_cast hy1d)
                      have htan := binEnt_le_tangent hy0R hy1R hym0 hym1
                      -- For fixed `z`, the tangent upper bound is affine in `y`.
                      let L : ℝ → ℝ → ℝ := fun u w =>
                        binEnt ym + Real.log ((1 - ym) / ym) * (u - ym) - 3 * u * Real.log θ +
                          Rval + 3 * (u * Real.log (1 + θ ^ 2 * x) +
                            (1 - u) * Real.log (1 + x) - w * Real.log (β * x) - binEnt w)
                      have hstep1 : ampTiltExponent θ β γ x y z ≤ L y z := by
                        dsimp only [ampTiltExponent, L, Rval]; linarith
                      -- Convexity in `z` at `y = y0` and `y = y1`:
                      have hz0_ge : (0 : ℝ) ≤ (p.z0 : ℝ) / b.zDen := by positivity
                      have hz1_le : (p.z1 : ℝ) / b.zDen ≤ 1 := by
                        rw [div_le_one (Nat.cast_pos.2 hzD)]; exact_mod_cast hpz1d
                      have hL_y0 : L ((b.y0 : ℝ) / b.yDen) z ≤ -(1 / 2000000 : ℝ) := by
                        have hsec := linear_sub_binEnt_le_endpoints hz0_ge hz1_le hp_z0 hp_z1
                          (a := -Real.log (β * x))
                          (b := ((b.y0 : ℝ) / b.yDen) * Real.log (1 + θ ^ 2 * x) +
                            (1 - (b.y0 : ℝ) / b.yDen) * Real.log (1 + x))
                        have hmax : max (-Real.log (β * x) * ((p.z0 : ℝ) / b.zDen) +
                            (((b.y0 : ℝ) / b.yDen) * Real.log (1 + θ ^ 2 * x) +
                              (1 - (b.y0 : ℝ) / b.yDen) * Real.log (1 + x)) -
                            binEnt ((p.z0 : ℝ) / b.zDen))
                          (-Real.log (β * x) * ((p.z1 : ℝ) / b.zDen) +
                            (((b.y0 : ℝ) / b.yDen) * Real.log (1 + θ ^ 2 * x) +
                              (1 - (b.y0 : ℝ) / b.yDen) * Real.log (1 + x)) -
                            binEnt ((p.z1 : ℝ) / b.zDen)) ≤
                            ((-(1 / 2000000 : ℝ)) - (binEnt ym +
                              Real.log ((1 - ym) / ym) * ((b.y0 : ℝ) / b.yDen - ym) -
                              3 * ((b.y0 : ℝ) / b.yDen) * Real.log θ + Rval)) / 3 := by
                          refine max_le ?_ ?_ <;> linarith
                        dsimp only [L]; linarith
                      have hL_y1 : L ((b.y1 : ℝ) / b.yDen) z ≤ -(1 / 2000000 : ℝ) := by
                        have hsec := linear_sub_binEnt_le_endpoints hz0_ge hz1_le hp_z0 hp_z1
                          (a := -Real.log (β * x))
                          (b := ((b.y1 : ℝ) / b.yDen) * Real.log (1 + θ ^ 2 * x) +
                            (1 - (b.y1 : ℝ) / b.yDen) * Real.log (1 + x))
                        have hmax : max (-Real.log (β * x) * ((p.z0 : ℝ) / b.zDen) +
                            (((b.y1 : ℝ) / b.yDen) * Real.log (1 + θ ^ 2 * x) +
                              (1 - (b.y1 : ℝ) / b.yDen) * Real.log (1 + x)) -
                            binEnt ((p.z0 : ℝ) / b.zDen))
                          (-Real.log (β * x) * ((p.z1 : ℝ) / b.zDen) +
                            (((b.y1 : ℝ) / b.yDen) * Real.log (1 + θ ^ 2 * x) +
                              (1 - (b.y1 : ℝ) / b.yDen) * Real.log (1 + x)) -
                            binEnt ((p.z1 : ℝ) / b.zDen)) ≤
                            ((-(1 / 2000000 : ℝ)) - (binEnt ym +
                              Real.log ((1 - ym) / ym) * ((b.y1 : ℝ) / b.yDen - ym) -
                              3 * ((b.y1 : ℝ) / b.yDen) * Real.log θ + Rval)) / 3 := by
                          refine max_le ?_ ?_ <;> linarith
                        dsimp only [L]; linarith
                      -- Affinity in `y`: `L y z` is a convex combination of `L y0 z` and `L y1 z`.
                      have hy01_lt : (b.y0 : ℝ) / b.yDen < (b.y1 : ℝ) / b.yDen :=
                        div_lt_div_of_pos_right (by exact_mod_cast hy01) (Nat.cast_pos.2 hyDen)
                      have hden_y : 0 < (b.y1 : ℝ) / b.yDen - (b.y0 : ℝ) / b.yDen :=
                        sub_pos.2 hy01_lt
                      let s : ℝ := ((b.y1 : ℝ) / b.yDen - y) /
                        ((b.y1 : ℝ) / b.yDen - (b.y0 : ℝ) / b.yDen)
                      let t : ℝ := (y - (b.y0 : ℝ) / b.yDen) /
                        ((b.y1 : ℝ) / b.yDen - (b.y0 : ℝ) / b.yDen)
                      have hs : 0 ≤ s := div_nonneg (by linarith) hden_y.le
                      have ht : 0 ≤ t := div_nonneg (by linarith) hden_y.le
                      have hst : s + t = 1 := by
                        dsimp only [s, t]
                        rw [← add_div, div_eq_iff hden_y.ne']; ring
                      have hy_comb : y = s * ((b.y0 : ℝ) / b.yDen) + t * ((b.y1 : ℝ) / b.yDen) := by
                        dsimp only [s, t]
                        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div,
                          eq_div_iff hden_y.ne']
                        ring
                      have hL_comb : L y z = s * L ((b.y0 : ℝ) / b.yDen) z +
                          t * L ((b.y1 : ℝ) / b.yDen) z := by
                        dsimp only [L]; rw [hy_comb]
                        have h1 : 1 = s + t := hst.symm
                        linear_combination
                          (binEnt ym - Real.log ((1 - ym) / ym) * ym + Rval +
                            3 * (Real.log (1 + x) - z * Real.log (β * x) - binEnt z)) * h1
                      have hL_le : L y z ≤ -(1 / 2000000 : ℝ) := by
                        rw [hL_comb]
                        have := add_le_add (mul_le_mul_of_nonneg_left hL_y0 hs)
                          (mul_le_mul_of_nonneg_left hL_y1 ht)
                        linarith [show s * (-(1 / 2000000 : ℝ)) + t * (-(1 / 2000000 : ℝ)) =
                          -(1 / 2000000 : ℝ) by rw [← add_mul, hst, one_mul]]
                      exact hstep1.trans hL_le

/-- **Large-set tilt-exponent certificate**: for every `y ∈ [1 / 200000, 1]`, there exist
`θ ≥ 1`, `β > 0`, and `γ ∈ (0, 1]` such that for every `z ∈ [0, 1]` there exists `x > 0` with
`ampTiltExponent θ β γ x y z ≤ -1 / 2000000`. -/
theorem exists_large_tilt_bound {y : ℝ} (hy0 : (1 / 200000 : ℝ) ≤ y) (hy1 : y ≤ 1) :
    ∃ θ β γ : ℝ, 1 ≤ θ ∧ 0 < β ∧ 0 < γ ∧ γ ≤ 1 ∧
      ∀ z : ℝ, 0 ≤ z → z ≤ 1 →
        ∃ x : ℝ, 0 < x ∧ ampTiltExponent θ β γ x y z ≤ -(1 / 2000000 : ℝ) := by
  have hall : ∀ b ∈ ampTable, checkBand b = true := List.all_eq_true.1 ampTable_bands_ok
  have hpos : ∀ b ∈ ampTable, 0 < b.yDen := fun b hb => (checkBand_sound (hall b hb)).1
  obtain ⟨b, hb_mem, hy_lo, hy_hi⟩ := bandsCover_mem (by norm_num : 0 < 200000)
    (by norm_num : 1 < 200000) ampTable_cover_ok hpos y (by simpa using hy0) hy1
  obtain ⟨_, θ, β, γ, hθ, hβ, hγ0, hγ1, hband⟩ := checkBand_sound (hall b hb_mem)
  exact ⟨θ, β, γ, hθ, hβ, hγ0, hγ1, fun z hz0 hz1 => hband y hy_lo hy_hi z hz0 hz1⟩

end Papers.arxiv_2602_14915
