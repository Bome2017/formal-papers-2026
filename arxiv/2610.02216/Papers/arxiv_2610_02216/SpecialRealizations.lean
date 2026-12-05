module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Enkai Zhang, "Exact diameter compression
   for four-point sumset cardinalities", arXiv:2610.02216, https://arxiv.org/abs/2610.02216.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_02216.Construction
public import Papers.arxiv_2610_02216.LargeRepresentatives
public import Papers.arxiv_2610_02216.ShortRealizations

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Special Defect Realizations and the Uniform Upper Bound

Realizes the three remaining exceptional defects `23`, `26`, and `29` at diameter strictly below
`rigidityDiam h = (h - 3) * (h - 1)` for all `h ≥ 17`, and proves the uniform upper bound
`universalDiameter h 4 ≤ rigidityDiam h` for every `h ≥ 17` under standard Lean axioms.

## Main declarations

* `evenDefect29Param`, `evenDefect29Param_def`, `evenDefect29Set`, `evenDefect29Set_def`:
  parameter `t` and primitive four-element set `{0, a, b, D}` realizing defect `29` for even
  `h ≥ 18`.
* `evenDefect29Set_spec`: primitivity, cardinality, normalization, exact diameter
  `(h - 4) ^ 2 + 2 * (h - 4) + 2 < rigidityDiam h`, and exact defect `29` for `evenDefect29Set h`.
* `lemma_special_three`: short representatives in `[0, rigidityDiam h]` with diameter strictly
  below `rigidityDiam h` for defects `23`, `26`, and `29` for all `h ≥ 17`
  (`\label{lem:special_three}`, Table 3 `\label{tab:special_params}`).
* `theorem_uniform_upper`: uniform upper bound `universalDiameter h 4 ≤ rigidityDiam h` for all
  `h ≥ 17`.

## Source correspondence

* `special_realizations.tex`: `\label{sec:special}`, Table 3 `\label{tab:special_params}`,
  `\label{thm:uniform_upper}`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Pointwise

namespace Papers.arxiv_2610_02216

/-! ### Even-Order Defect-Twenty-Nine Construction -/

section EvenDefect29

/-- Parameter `t` in the even-order defect-twenty-nine construction:
with `n = h - 4` and `k = n / 2`, `t = k + 1` when `k` is even and `t = k - 2` when `k` is odd. -/
def evenDefect29Param (h : ℕ) : ℕ :=
  let k := (h - 4) / 2
  if k % 2 = 0 then k + 1 else k - 2

/-- Definitional unfolding of `evenDefect29Param`. -/
theorem evenDefect29Param_def (h : ℕ) :
    evenDefect29Param h =
      let k := (h - 4) / 2
      if k % 2 = 0 then k + 1 else k - 2 := rfl

/-- Four-element set `A = {0, a, b, D}` realizing defect `29` for even `h ≥ 18`, with `n = h -
4`, `t = evenDefect29Param h`,
`D = n ^ 2 + 2 * n + 2`, `a = D - (n + 1) * t - n`, and `b = D - n * t + 2`. -/
def evenDefect29Set (h : ℕ) : Finset ℤ :=
  let n := h - 4
  let t := evenDefect29Param h
  let D := n ^ 2 + 2 * n + 2
  fourSet (D - (n + 1) * t - n) (D - n * t + 2) D

/-- Definitional unfolding of `evenDefect29Set`. -/
theorem evenDefect29Set_def (h : ℕ) :
    evenDefect29Set h =
      let n := h - 4
      let t := evenDefect29Param h
      let D := n ^ 2 + 2 * n + 2
      fourSet (D - (n + 1) * t - n) (D - n * t + 2) D := rfl

private lemma mem_relLattice_fourVec_iff' {a b D : ℕ} {z : Fin 4 → ℤ} :
    z ∈ relLattice (fourVec a b D) ↔
      z 0 + z 1 + z 2 + z 3 = 0 ∧ z 1 * a + z 2 * b + z 3 * D = 0 := by
  rw [mem_relLattice_iff, Fin.sum_univ_four, Fin.sum_univ_four,
    fourVec_zero, fourVec_one, fourVec_two, fourVec_three]; ring_nf

private lemma relDeg_four (z : Fin 4 → ℤ) :
    relDeg z = (z 0).toNat + (z 1).toNat + (z 2).toNat + (z 3).toNat := by
  simp [relDeg_def, posPart_def, Fin.sum_univ_four, add_assoc]

private lemma transHeight_triple_eq (u v : Fin 4 → ℤ) :
    transHeight {0, u, v} =
      -(min 0 (min (u 0) (v 0)) + min 0 (min (u 1) (v 1)) +
        min 0 (min (u 2) (v 2)) + min 0 (min (u 3) (v 3))) := by
  have hinf : ∀ i : Fin 4, ({0, u, v} : Finset (Fin 4 → ℤ)).inf' ⟨0, by simp⟩ (fun s ↦ s i) =
      min 0 (min (u i) (v i)) := fun i ↦ le_antisymm
    (le_min (by simp) (le_min (Finset.inf'_le _ (by simp)) (Finset.inf'_le _ (by simp))))
    (Finset.le_inf' ⟨0, by simp⟩ _ fun s hs ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl | rfl <;>
        first | exact min_le_left _ _ | exact min_le_of_right_le (min_le_left _ _) |
          exact min_le_of_right_le (min_le_right _ _))
  rw [transHeight_of_nonempty ⟨0, by simp⟩, Fin.sum_univ_four]; simp_rw [hinf]

private lemma linearIndependent_of_minor_ne_zero {u v : Fin 4 → ℤ}
    (h : u 1 * v 2 - u 2 * v 1 ≠ 0) : LinearIndependent ℤ ![u, v] := by
  rw [Fintype.linearIndependent_iff]; intro f hf i; rw [Fin.sum_univ_two] at hf
  have h1 : f 0 * u 1 + f 1 * v 1 = 0 := by simpa using congrFun hf 1
  have h2 : f 0 * u 2 + f 1 * v 2 = 0 := by simpa using congrFun hf 2
  fin_cases i
  · exact (mul_eq_zero.mp (by
      calc f 0 * (u 1 * v 2 - u 2 * v 1)
          = (f 0 * u 1 + f 1 * v 1) * v 2 - (f 0 * u 2 + f 1 * v 2) * v 1 := by ring
        _ = 0 := by rw [h1, h2]; ring)).resolve_right h
  · exact (mul_eq_zero.mp (by
      calc f 1 * (u 1 * v 2 - u 2 * v 1)
          = u 1 * (f 0 * u 2 + f 1 * v 2) - u 2 * (f 0 * u 1 + f 1 * v 1) := by ring
        _ = 0 := by rw [h1, h2]; ring)).resolve_right h

private lemma coprime_three_of_not_dvd {m : ℕ} (h3 : ¬ 3 ∣ m) : Nat.Coprime m 3 := by
  rw [Nat.coprime_iff_gcd_eq_one]
  have h1 := Nat.gcd_dvd_left m 3; have h2 := Nat.gcd_dvd_right m 3
  have hle := Nat.le_of_dvd (by decide : 0 < 3) h2
  have hpos := Nat.gcd_pos_of_pos_right m (by decide : 0 < 3)
  have hne2 : Nat.gcd m 3 ≠ 2 := fun h ↦ by rw [h] at h2; omega
  have hne3 : Nat.gcd m 3 ≠ 3 := fun h ↦ by rw [h] at h1; exact h3 h1
  omega

private lemma evenDefect29_params {h : ℕ} (hh : 18 ≤ h) (heven : Even h) :
    let n := h - 4; let t := evenDefect29Param h; let D := n ^ 2 + 2 * n + 2
    let a := D - (n + 1) * t - n; let b := D - n * t + 2
    1 ≤ t ∧ t ≤ n ∧ 2 ≤ a ∧ a < b ∧ b < D ∧ D < rigidityDiam h ∧
      (a : ℤ) = (D : ℤ) - ((n : ℤ) + 1) * (t : ℤ) - (n : ℤ) ∧
      (b : ℤ) = (D : ℤ) - (n : ℤ) * (t : ℤ) + 2 ∧ Nat.gcd (Nat.gcd a b) D = 1 := by
  dsimp only
  set n := h - 4; set k := n / 2; set t := evenDefect29Param h
  set D := n ^ 2 + 2 * n + 2; set a := D - (n + 1) * t - n; set b := D - n * t + 2
  obtain ⟨r, hr⟩ := heven
  have hn_eq : n = 2 * k := by omega
  have ht_bounds : 5 ≤ t ∧ t ≤ k + 1 := by dsimp only [t, evenDefect29Param]; split_ifs <;> omega
  have hD_k : D = 4 * k * (k + 1) + 2 := by dsimp only [D]; rw [hn_eq]; ring
  have hnt_le : (n + 1) * t + n + 2 ≤ D := by
    have hmul : (n + 1) * t ≤ (2 * k + 1) * (k + 1) := by
      rw [hn_eq]; exact Nat.mul_le_mul_left (2 * k + 1) ht_bounds.2
    nlinarith [show 7 ≤ k by omega]
  have ha_add : a + (n + 1) * t + n = D := by omega
  have hb_add : b + n * t = D + 2 := by
    have := Nat.mul_le_mul_right t (by omega : n ≤ n + 1); omega
  have hab_diff : a + (t + n + 2) = b := by
    have : (n + 1) * t = n * t + t := by ring
    omega
  have ha_cast : (a : ℤ) = (D : ℤ) - ((n : ℤ) + 1) * (t : ℤ) - (n : ℤ) := by
    have : (a : ℤ) + ((n : ℤ) + 1) * (t : ℤ) + (n : ℤ) = (D : ℤ) := by exact_mod_cast ha_add
    linarith
  have hb_cast : (b : ℤ) = (D : ℤ) - (n : ℤ) * (t : ℤ) + 2 := by
    have : (b : ℤ) + (n : ℤ) * (t : ℤ) = (D : ℤ) + 2 := by exact_mod_cast hb_add
    linarith
  have hbD : b < D := by
    have : 2 < n * t := by nlinarith
    omega
  have hD_rig : D < rigidityDiam h := by
    rw [rigidityDiam_def, show h - 3 = n + 1 by omega, show h - 1 = n + 3 by omega]
    dsimp only [D]; nlinarith
  have hD3 : ¬ 3 ∣ D := by
    let q := n / 3; let rem := n % 3
    have hD_rem : D = 3 * (3 * q ^ 2 + 2 * q * rem + 2 * q) + (rem ^ 2 + 2 * rem + 2) := by
      dsimp only [D]; rw [show n = 3 * q + rem by omega]; ring
    rcases (by omega : rem = 0 ∨ rem = 1 ∨ rem = 2) with hrem | hrem | hrem <;>
      · rw [hrem] at hD_rem; omega
  let m := if k % 2 = 0 then k + 1 else k
  have hm_odd : m % 2 = 1 := by dsimp only [m]; split_ifs <;> omega
  have hm_dvd : m ∣ 4 * k * (k + 1) := by
    dsimp only [m]; split_ifs <;> [exact ⟨4 * k, by ring⟩; exact ⟨4 * (k + 1), by ring⟩]
  have hdiff_eq : t + n + 2 = 3 * m := by
    dsimp only [t, m, evenDefect29Param]; split_ifs <;> omega
  have hcop_m : Nat.Coprime D m := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have hd2 : Nat.gcd D m ∣ 2 := (Nat.dvd_add_right
      (Nat.dvd_trans (Nat.gcd_dvd_right D m) hm_dvd)).mp (hD_k ▸ Nat.gcd_dvd_left D m)
    have hpos : 0 < Nat.gcd D m :=
      Nat.gcd_pos_of_pos_right D (by dsimp only [m]; split_ifs <;> omega)
    have hle : Nat.gcd D m ≤ 2 := Nat.le_of_dvd (by decide) hd2
    have hne2 : Nat.gcd D m ≠ 2 := fun h2 ↦ by
      have hdm := Nat.gcd_dvd_right D m; rw [h2] at hdm; omega
    omega
  have hgcd : Nat.gcd (Nat.gcd a b) D = 1 := by
    let g := Nat.gcd (Nat.gcd a b) D
    have hga : g ∣ a := Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
    have hgb : g ∣ b := Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
    have hg_diff : g ∣ t + n + 2 := (Nat.dvd_add_right hga).mp (hab_diff ▸ hgb)
    have hcop_diff : Nat.Coprime D (t + n + 2) :=
      hdiff_eq ▸ (coprime_three_of_not_dvd hD3).mul_right hcop_m
    exact Nat.dvd_one.mp (hcop_diff.gcd_eq_one ▸ Nat.dvd_gcd (Nat.gcd_dvd_right _ _) hg_diff)
  exact ⟨by omega, by omega, by omega, by omega, hbD, hD_rig, ha_cast, hb_cast, hgcd⟩

/-- Specification of the even-order defect-twenty-nine construction: for every even `h ≥ 18`,
`evenDefect29Set h` is a normalized, primitive
four-element set of diameter `(h - 4) ^ 2 + 2 * (h - 4) + 2 < rigidityDiam h` and defect `29`. -/
theorem evenDefect29Set_spec {h : ℕ} (hh : 18 ≤ h) (heven : Even h) :
    IsPrimitive (evenDefect29Set h) ∧
    (evenDefect29Set h).card = 4 ∧
    (evenDefect29Set h).IsNormalized ∧
    diam (evenDefect29Set h) = (h - 4) ^ 2 + 2 * (h - 4) + 2 ∧
    diam (evenDefect29Set h) < rigidityDiam h ∧
    defect h (evenDefect29Set h) = 29 := by
  rw [evenDefect29Set_def]; dsimp only
  have hparams := evenDefect29_params hh heven; dsimp only at hparams
  set n := h - 4; set t := evenDefect29Param h
  set D := n ^ 2 + 2 * n + 2; set a := D - (n + 1) * t - n; set b := D - n * t + 2
  obtain ⟨ht1, htn, ha2, hab, hbD, hD_rig, ha_cast, hb_cast, hgcd⟩ := hparams
  have hn14 : 14 ≤ n := by omega
  have hD_cast : (D : ℤ) = (n : ℤ) ^ 2 + 2 * (n : ℤ) + 2 := by dsimp only [D]; push_cast; ring
  have hnorm : (fourSet a b D).IsNormalized := fourSet_isNormalized hgcd
  have hdiam : diam (fourSet a b D) = D := fourSet_diam (by omega) (by omega)
  let w := fourVec a b D
  let u : Fin 4 → ℤ := ![-(t : ℤ), 2, (n : ℤ), (t : ℤ) - (n : ℤ) - 2]
  let v : Fin 4 → ℤ := ![-1 - (t : ℤ), (n : ℤ) + 2, -1, (t : ℤ) - (n : ℤ)]
  have huL : u ∈ relLattice w := mem_relLattice_fourVec_iff'.mpr
    (by dsimp [u]; rw [ha_cast, hb_cast, hD_cast]; exact ⟨by ring, by ring⟩)
  have hvL : v ∈ relLattice w := mem_relLattice_fourVec_iff'.mpr
    (by dsimp [v]; rw [ha_cast, hb_cast, hD_cast]; exact ⟨by ring, by ring⟩)
  have huvL : u - v ∈ relLattice w := (relLattice w).sub_mem huL hvL
  have huv_addL : u + v ∈ relLattice w := (relLattice w).add_mem huL hvL
  have hminorZ : u 1 * v 2 - u 2 * v 1 = -(D : ℤ) := by dsimp [u, v]; rw [hD_cast]; ring
  have hminor : (u 1 * v 2 - u 2 * v 1).natAbs = D := by
    rw [hminorZ, Int.natAbs_neg, Int.natAbs_natCast]
  have hli : LinearIndependent ℤ ![u, v] :=
    linearIndependent_of_minor_ne_zero (by rw [hminorZ]; omega)
  have hbasis := span_eq_relLattice_of_minor_eq (by omega) hab hbD hgcd huL hvL hminor
  have hdeg_u : relDeg u = h - 2 := by rw [relDeg_four]; dsimp [u]; omega
  have hdeg_v : relDeg v = h - 2 := by rw [relDeg_four]; dsimp [v]; omega
  have hdeg_sub : relDeg (u - v) = h - 2 := by
    rw [relDeg_four]; simp only [Pi.sub_apply]; dsimp [u, v]; omega
  have hdeg_add : relDeg (u + v) = 2 * n + 3 := by
    rw [relDeg_four]; simp only [Pi.add_apply]; dsimp [u, v]; omega
  have hact_pair : ∀ {x : Fin 4 → ℤ}, x ∈ relLattice w → x 1 ≠ 0 → relDeg x ≤ h →
      x ∈ activeRelFinset h w ∧ -x ∈ activeRelFinset h w := fun {x} hxL hx1 hdeg ↦ by
    have hx0 : x ≠ 0 := fun h0 ↦ hx1 (by simp [h0])
    exact ⟨mem_activeRelFinset.mpr ⟨hxL, hx0, hdeg⟩,
      mem_activeRelFinset.mpr ⟨(relLattice w).neg_mem hxL, neg_ne_zero.mpr hx0,
        by rwa [relDeg_neg (mem_relLattice_iff.mp hxL).1]⟩⟩
  have hact : activeRelFinset h w = {u, -u, v, -v, u - v, -(u - v)} := by
    ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor
    · intro hz
      obtain ⟨hzL, hz0, hzdeg⟩ := mem_activeRelFinset.mp hz
      obtain ⟨⟨i, j⟩, hz_eq, _⟩ := hbasis z hzL
      obtain ⟨hi_bnd, hj_bnd⟩ := cramer_coeff_bound huL hvL hminor hz_eq
      have hprod_lt : (n + 4) * (n + 2) < 2 * D := by dsimp only [D]; nlinarith [hn14]
      have hle_i : i.natAbs * D ≤ (n + 4) * (n + 2) :=
        hi_bnd.trans (Nat.mul_le_mul (by omega) (by omega))
      have hle_j : j.natAbs * D ≤ (n + 4) * (n + 2) :=
        hj_bnd.trans (Nat.mul_le_mul (by omega) (by omega))
      have hi_lt : i.natAbs < 2 := by
        by_contra hge; have := Nat.mul_le_mul_right D (by omega : 2 ≤ i.natAbs); omega
      have hj_lt : j.natAbs < 2 := by
        by_contra hge; have := Nat.mul_le_mul_right D (by omega : 2 ≤ j.natAbs); omega
      rcases (by omega : i = -1 ∨ i = 0 ∨ i = 1) with rfl | rfl | rfl <;>
        rcases (by omega : j = -1 ∨ j = 0 ∨ j = 1) with rfl | rfl | rfl
      · exfalso
        have hneg : z = -(u + v) := by
          rw [hz_eq]; ext c; simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
          ring
        rw [hneg, relDeg_neg (mem_relLattice_iff.mp huv_addL).1, hdeg_add] at hzdeg; omega
      · right; left; simpa using hz_eq
      · right; right; right; right; right
        rw [hz_eq]; ext c; simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply,
          Pi.smul_apply, smul_eq_mul]; ring
      · right; right; right; left; simpa using hz_eq
      · exfalso; exact hz0 (by simpa using hz_eq)
      · right; right; left; simpa using hz_eq
      · right; right; right; right; left
        rw [hz_eq]; ext c; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
      · left; simpa using hz_eq
      · exfalso; rw [show z = u + v by simpa using hz_eq, hdeg_add] at hzdeg; omega
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
      · exact (hact_pair huL (by dsimp [u]; omega) (by omega)).1
      · exact (hact_pair huL (by dsimp [u]; omega) (by omega)).2
      · exact (hact_pair hvL (by dsimp [v]; omega) (by omega)).1
      · exact (hact_pair hvL (by dsimp [v]; omega) (by omega)).2
      · exact (hact_pair huvL (by simp only [Pi.sub_apply]; dsimp [u, v]; omega) (by omega)).1
      · exact (hact_pair huvL (by simp only [Pi.sub_apply]; dsimp [u, v]; omega) (by omega)).2
  have hmin : ∀ z ∈ relLattice w, z ≠ 0 → h < 2 * relDeg z := fun z hzL hz0 ↦ by
    by_cases hle : relDeg z ≤ h
    · have hm := mem_activeRelFinset.mpr ⟨hzL, hz0, hle⟩
      rw [hact] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      · omega
      · rw [relDeg_neg (mem_relLattice_iff.mp huL).1]; omega
      · omega
      · rw [relDeg_neg (mem_relLattice_iff.mp hvL).1]; omega
      · omega
      · rw [relDeg_neg (mem_relLattice_iff.mp huvL).1]; omega
    · omega
  have hht1 : transHeight {0, u, v} = (h : ℤ) := by
    rw [transHeight_triple_eq]; dsimp [u, v]; omega
  have hht_sum := triangle_height_sum (mem_relLattice_iff.mp huL).1 (mem_relLattice_iff.mp hvL).1
  rw [hdeg_u, hdeg_v, hdeg_sub, hht1] at hht_sum
  have hht2 : transHeight {0, -u, -v} = 2 * (h : ℤ) - 6 := by omega
  have hdef := defect_of_three_dirs_eq hli hmin hact (by omega)
  rw [hht1, hht2, hdeg_u, hdeg_v, hdeg_sub] at hdef
  have hnot2 : ¬ 2 * (h : ℤ) - 6 ≤ (h : ℤ) := by omega
  have hsub2 : h - (h - 2) = 2 := by omega
  simp only [le_refl, ↓reduceIte, hnot2, Int.toNat_natCast, Nat.sub_self, multisetCount_zero,
    add_zero, hsub2, multisetCount_two] at hdef
  exact ⟨isPrimitive_of_isNormalized hnorm, fourSet_card (by omega) hab hbD, hnorm,
    hdiam, hdiam.trans_lt hD_rig, by omega⟩

end EvenDefect29

/-! ### The Three Special Defects (`\label{lem:special_three}`, Table 3) -/

section SpecialThree

private lemma coprime_two_of_odd {b : ℕ} (hb : b % 2 = 1) : Nat.Coprime 2 b := by
  rw [Nat.coprime_iff_gcd_eq_one]
  have hle := Nat.le_of_dvd (by decide) (Nat.gcd_dvd_left 2 b)
  have hpos := Nat.gcd_pos_of_pos_left b (by decide : 0 < 2)
  have hne2 : Nat.gcd 2 b ≠ 2 := fun h ↦ by have hd := Nat.gcd_dvd_right 2 b; rw [h] at hd; omega
  omega

private lemma fourSet_subset_Icc_of_le {a b D D₀ : ℕ} (haD : a ≤ D) (hbD : b ≤ D) (hDD₀ : D ≤ D₀) :
    fourSet a b D ⊆ Finset.Icc 0 (D₀ : ℤ) := fun x hx ↦
  Finset.mem_Icc.mpr (by rcases mem_fourSet.mp hx with rfl | rfl | rfl | rfl <;> omega)

private lemma table3_row (k c₂ cb α δ : ℕ)
    (htab : (c₂ = 15 ∧ cb = 16 ∧ α = 2) ∨ (c₂ = 16 ∧ cb = 15 ∧ α = 2) ∨
      (c₂ = 15 ∧ cb = 15 ∧ α = 1) ∨ (c₂ = 15 ∧ cb = 15 ∧ α = 2))
    (hcop : Nat.Coprime α (k + cb))
    (hδ : δ + multisetCount (k + 17 - (k + 15 + α)) =
      multisetCount (k + 17 - (k + 15)) + multisetCount (k + 17 - (k + c₂)) +
        multisetCount (k + 17 - (k + cb))) :
    ∃ A : Finset ℤ, A ⊆ Finset.Icc 0 (rigidityDiam (k + 17) : ℤ) ∧ A.card = 4 ∧
      diam A < rigidityDiam (k + 17) ∧ defect (k + 17) A = δ ∧
      ((k + 17) • A).card = multisetCount (k + 17) - δ := by
  have hrig : rigidityDiam (k + 17) = (k + 14) * (k + 16) := by
    rw [rigidityDiam_def, show k + 17 - 3 = k + 14 by omega, show k + 17 - 1 = k + 16 by omega]
  have hsub1 : (k + 15 + α - (k + c₂)) * (k + cb - α) ≤ (k + 15) * (k + cb) :=
    (Nat.mul_le_mul (by omega : k + 15 + α - (k + c₂) ≤ 2)
      (by omega : k + cb - α ≤ k + cb)).trans (by nlinarith)
  have hsub2 : k + c₂ ≤ k + 15 + α := by omega
  have hsub3 : α ≤ k + cb := by omega
  have hbounds : (k + cb) * (k + 17) <
      2 * ((k + 15) * (k + cb) - (k + 15 + α - (k + c₂)) * (k + cb - α)) ∧
      (k + 15) * (k + cb) - (k + 15 + α - (k + c₂)) * (k + cb - α) < rigidityDiam (k + 17) := by
    rw [hrig]; zify [hsub1, hsub2, hsub3]
    rcases htab with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      (norm_num; exact ⟨by nlinarith, by nlinarith⟩)
  have hmain := threeFamily_activeList_and_defect (h := k + 17) (r₁ := k + 15) (r₂ := k + c₂)
    (b := k + cb) (α := α) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hcop
    (by omega) (by omega) (by omega) hbounds.1 (by omega) (by omega)
  dsimp only at hmain
  obtain ⟨⟨_, hxb, hbD⟩, _, _, hcard, _, hdiam, _, _, _, _, _, _, _, hdef⟩ := hmain
  have hH1 : k + 15 + α ≤ k + 17 := by omega
  have hH2 : ¬ k + c₂ + (k + cb) - α ≤ k + 17 := by omega
  simp only [hH1, hH2, ↓reduceIte, add_zero] at hdef
  have hdef_eq : defect (k + 17) (threeFamilySet (k + 15) (k + c₂) (k + cb) α) = δ := by omega
  exact ⟨threeFamilySet (k + 15) (k + c₂) (k + cb) α,
    fourSet_subset_Icc_of_le (le_trans hxb.le hbD.le) hbD.le hbounds.2.le,
    hcard, hdiam.trans_lt hbounds.2, hdef_eq,
    by rw [card_nsmul_eq_sub_defect hcard (k + 17), hdef_eq]⟩

/-- Lemma: for every `h ≥ 17` and `δ ∈ {23, 26, 29}`, there exists
a four-element integer set `A ⊆ [0, rigidityDiam h]` of diameter strictly below `rigidityDiam h`
with `defect h A = δ` and `(h • A).card = multisetCount h - δ`. -/
theorem lemma_special_three {h δ : ℕ} (hh : 17 ≤ h) (hδ : δ = 23 ∨ δ = 26 ∨ δ = 29) :
    ∃ A : Finset ℤ, A ⊆ Finset.Icc 0 (rigidityDiam h : ℤ) ∧ A.card = 4 ∧
      diam A < rigidityDiam h ∧ defect h A = δ ∧ (h • A).card = multisetCount h - δ := by
  obtain ⟨k, rfl⟩ : ∃ k, h = k + 17 := ⟨h - 17, by omega⟩
  rcases hδ with rfl | rfl | rfl
  · by_cases hpar : (k + 17) % 2 = 0
    · exact table3_row k 15 16 2 23 (by simp) (coprime_two_of_odd (by omega))
        (by simp [show k + 17 - (k + 15) = 2 by omega, show k + 17 - (k + 16) = 1 by omega])
    · exact table3_row k 16 15 2 23 (by simp) (coprime_two_of_odd (by omega))
        (by simp [show k + 17 - (k + 15) = 2 by omega, show k + 17 - (k + 16) = 1 by omega])
  · exact table3_row k 15 15 1 26 (by simp) (Nat.coprime_one_left _)
      (by simp [show k + 17 - (k + 15 + 1) = 1 by omega, show k + 17 - (k + 15) = 2 by omega])
  · by_cases hpar : (k + 17) % 2 = 0
    · have heven : Even (k + 17) := ⟨(k + 17) / 2, by omega⟩
      have h18 : 18 ≤ k + 17 := by omega
      obtain ⟨_, hcard, _, _, hlt, hdef⟩ := evenDefect29Set_spec h18 heven
      obtain ⟨_, _, _, hab, hbD, hD_rig, _, _, _⟩ := evenDefect29_params h18 heven
      refine ⟨evenDefect29Set (k + 17), ?_, hcard, hlt, hdef, ?_⟩
      · rw [evenDefect29Set_def]; dsimp only
        exact fourSet_subset_Icc_of_le (le_trans hab.le hbD.le) hbD.le hD_rig.le
      · rw [card_nsmul_eq_sub_defect hcard (k + 17), hdef]
    · exact table3_row k 15 15 2 29 (by simp) (coprime_two_of_odd (by omega))
        (by simp [show k + 17 - (k + 15) = 2 by omega])

end SpecialThree

/-! ### Uniform Upper Bound -/

section UniformUpperBound

private lemma normDiam_le_diam (A : Finset ℤ) : normDiam A ≤ diam A := Nat.div_le_self _ _

private lemma card_nsmul_eq_of_defect_eq {h : ℕ} {A B : Finset ℤ}
    (hA : A.card = 4) (hB : B.card = 4) (hdef : defect h B = defect h A) :
    (h • B).card = (h • A).card := by
  rw [card_nsmul_eq_sub_defect hB h, card_nsmul_eq_sub_defect hA h, hdef]

/-- Theorem: for every integer `h ≥ 17`, the universal four-point
diameter satisfies `universalDiameter h 4 ≤ rigidityDiam h = (h - 3) * (h - 1)`. -/
theorem theorem_uniform_upper {h : ℕ} (hh : 17 ≤ h) :
    universalDiameter h 4 ≤ rigidityDiam h := by
  refine replacement_le_universalDiameter (by omega) fun A hA hnd_gt ↦ ?_
  obtain ⟨a, b, D, ha, hab, hbD, hgcd, _, hDnd, hcard_eq⟩ :=
    exists_normalized_fourSet_eq_card_nsmul A hA h
  have hD_gt : rigidityDiam h < D := hDnd ▸ hnd_gt
  have hfour : (fourSet a b D).card = 4 := fourSet_card ha hab hbD
  have hwrap : ∀ {B : Finset ℤ}, B.card = 4 → (h • B).card = (h • fourSet a b D).card →
      normDiam B ≤ rigidityDiam h →
      ∃ C : Finset ℤ, C.card = 4 ∧ (h • C).card = (h • A).card ∧ normDiam C ≤ rigidityDiam h :=
    fun {B} hc heq hnd ↦ ⟨B, hc, heq.trans hcard_eq, hnd⟩
  have htwo : ∀ {j₁ j₂ : ℤ}, -1 ≤ j₁ ∧ j₁ ≤ 3 → -1 ≤ j₂ ∧ j₂ ≤ 3 →
      defect h (fourSet a b D) = multisetCountInt j₁ + multisetCountInt j₂ →
      ∃ C : Finset ℤ, C.card = 4 ∧ (h • C).card = (h • A).card ∧ normDiam C ≤ rigidityDiam h :=
    fun hj₁ hj₂ hd ↦ by
      obtain ⟨_, hc, _, hdB, _, hdm⟩ := lemma_two_defects hh hj₁ hj₂
      exact hwrap hc (card_nsmul_eq_of_defect_eq hfour hc (hdB.trans hd.symm))
        ((normDiam_le_diam _).trans hdm.le)
  have hrank_le : activeRank h (fourVec a b D) ≤ 2 := activeRank_fourVec_le_two hab h
  rcases (by omega : activeRank h (fourVec a b D) = 0 ∨
      activeRank h (fourVec a b D) = 1 ∨ activeRank h (fourVec a b D) = 2) with
      hrank0 | hrank1 | hrank2
  · exact htwo (j₁ := -1) (j₂ := -1) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      (by simp [(defect_eq_zero_iff hfour h).mpr ((rank_le_one_card ha hab hbD).1 hrank0)])
  · obtain ⟨r, hr2, hrh, hrcard⟩ := (rank_le_one_card ha hab hbD).2 hrank1
    by_cases hr4 : r ≤ h - 4
    · obtain ⟨B, _, hBcard, hBdiam, hBnsmul⟩ := lemma_principal_representative hh hr2 hr4
      exact hwrap hBcard (hBnsmul.trans hrcard.symm) ((normDiam_le_diam B).trans hBdiam.le)
    · exact htwo (j₁ := ((h - r : ℕ) : ℤ)) (j₂ := -1) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
        (by rw [(defect_eq_iff hfour (multisetCount_mono (Nat.sub_le h r))).mpr hrcard,
          multisetCountInt_ofNat, multisetCountInt_neg_one, add_zero])
  · rcases prop_large_defects ha hab hbD hgcd hh hD_gt hrank2 with
        ⟨j₁, j₂, j₃, hj₁l, hj₁u, hj₂l, hj₂u, hj₃l, hj₃u, hdef⟩ | hspec
    · by_cases h1 : j₁ = -1
      · exact htwo ⟨hj₂l, hj₂u⟩ ⟨hj₃l, hj₃u⟩ (by simp [hdef, h1])
      · by_cases h2 : j₂ = -1
        · exact htwo ⟨hj₁l, hj₁u⟩ ⟨hj₃l, hj₃u⟩ (by simp [hdef, h2])
        · by_cases h3 : j₃ = -1
          · exact htwo ⟨hj₁l, hj₁u⟩ ⟨hj₂l, hj₂u⟩ (by simp [hdef, h3])
          · let r₁ := h - j₁.toNat; let r₂ := h - j₂.toNat; let r₃ := h - j₃.toNat
            obtain ⟨_, hcard, _, hdefB, _, hdiam⟩ := lemma_three_defects hh
              (r₁ := r₁) (r₂ := r₂) (r₃ := r₃) ⟨by omega, by omega⟩
              ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
            refine hwrap hcard (card_nsmul_eq_of_defect_eq hfour hcard ?_)
              ((normDiam_le_diam _).trans hdiam.le)
            rw [hdefB, hdef, multisetCountInt_of_nonneg (by omega),
              multisetCountInt_of_nonneg (by omega), multisetCountInt_of_nonneg (by omega),
              show h - r₁ = j₁.toNat by omega, show h - r₂ = j₂.toNat by omega,
              show h - r₃ = j₃.toNat by omega]
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hspec
      rcases hspec with h17 | h232629
      · obtain ⟨hcard, _, _, _, hnd, hdefB, _⟩ := prop_family (by omega : 9 ≤ h)
        exact hwrap hcard (card_nsmul_eq_of_defect_eq hfour hcard (hdefB.trans h17.symm)) hnd.le
      · obtain ⟨B, _, hBcard, hBdiam, hBdef, _⟩ := lemma_special_three hh h232629
        exact hwrap hBcard (card_nsmul_eq_of_defect_eq hfour hBcard hBdef)
          ((normDiam_le_diam B).trans hBdiam.le)

end UniformUpperBound

end Papers.arxiv_2610_02216

end
