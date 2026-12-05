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

public import Papers.arxiv_2610_02216.LatticeTools

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Explicit Defect-Seventeen Four-Point Constructions

Constructs the complementary primitive four-point families `familyA v s` and `familyB v` of
diameter `(v - 2) * v` and defect `17` at order `v + 1` (`v ≥ 8`), determines their complete
active-relation lists and unique triple fibers, and assembles `uniformFamily h` (`h ≥ 9`)
attaining `minDefectDiam h 17 ≤ rigidityDiam h` under standard Lean axioms.

## Main declarations

* `familyA`, `familyA_def`, `familyB`, `familyB_def`, `uniformFamily`, `uniformFamily_def`:
  the families `A(v, s)`, `B(v)`, and `A_h`.
* `relA_R`, `relA_R_def`, `relA_S`, `relA_S_def`, `relB_P`, `relB_P_def`, `relB_Q`, `relB_Q_def`:
  explicit `ℤ`-bases of the relation lattices of `familyA v s` and `familyB v`.
* `familyA_params`, `familyB_params`, `uniformFamily_eq_familyA`, `uniformFamily_eq_familyB`:
  ordering, primitivity, and branch identification for `uniformFamily h`.
* `lemma_Alist`, `lemma_Blist`: complete active-relation lists and degrees at `h = v + 1`.
* `tripleFibers_familyA`, `tripleFibers_familyB`: explicit unique triple fibers representing
  `2 * (v - 2) * v`.
* `prop_familyA`, `prop_familyB`, `prop_family`, `minDefectDiam_seventeen_le`: primitivity,
  diameter `(h - 3) * (h - 1)`, defect `17`, sumset size `multisetCount h - 17`, and upper bound
  `minDefectDiam h 17 ≤ rigidityDiam h`.

## Source correspondence

* `construction.tex`: `\label{sec:family}`, `\label{eq:tripleB}`.
* `main.tex`: `\label{eq:uniform}`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Pointwise

namespace Papers.arxiv_2610_02216

/-! ### Family Definitions and Parameter Properties -/

section FamilyDefs

/-- First defect-seventeen family `A(v, s) = {0, v - 2 - s, 2v - 2 - s, (v - 2)v}`. -/
def familyA (v s : ℕ) : Finset ℤ := fourSet (v - 2 - s) (2 * v - 2 - s) ((v - 2) * v)

/-- Definitional unfolding of `familyA`. -/
theorem familyA_def (v s : ℕ) :
    familyA v s = fourSet (v - 2 - s) (2 * v - 2 - s) ((v - 2) * v) := rfl

/-- Second defect-seventeen family `B(v) = {0, v - 2, 2v - 1, (v - 2)v}`. -/
def familyB (v : ℕ) : Finset ℤ := fourSet (v - 2) (2 * v - 1) ((v - 2) * v)

/-- Definitional unfolding of `familyB`. -/
theorem familyB_def (v : ℕ) : familyB v = fourSet (v - 2) (2 * v - 1) ((v - 2) * v) := rfl

/-- Uniform defect-seventeen family `A_h` of diameter `rigidityDiam h = (h - 3) * (h - 1)`. -/
def uniformFamily (h : ℕ) : Finset ℤ :=
  if ¬ (3 ∣ (h - 1)) then fourSet (h - 4) (2 * h - 5) (rigidityDiam h)
  else fourSet (h - 3) (2 * h - 3) (rigidityDiam h)

/-- Definitional unfolding of `uniformFamily`. -/
theorem uniformFamily_def (h : ℕ) :
    uniformFamily h =
      if ¬ (3 ∣ (h - 1)) then fourSet (h - 4) (2 * h - 5) (rigidityDiam h)
      else fourSet (h - 3) (2 * h - 3) (rigidityDiam h) := rfl

/-- First basis relation `R = (1, -(v - 2), v - 2, -1)` for `familyA v s`. -/
def relA_R (v : ℕ) : Fin 4 → ℤ := ![1, -((v : ℤ) - 2), (v : ℤ) - 2, -1]

/-- Definitional unfolding of `relA_R`. -/
theorem relA_R_def (v : ℕ) : relA_R v = ![1, -((v : ℤ) - 2), (v : ℤ) - 2, -1] := rfl

/-- Second basis relation `S = (1 - v, v - s, s, -1)` for `familyA v s`. -/
def relA_S (v s : ℕ) : Fin 4 → ℤ := ![1 - (v : ℤ), (v : ℤ) - (s : ℤ), (s : ℤ), -1]

/-- Definitional unfolding of `relA_S`. -/
theorem relA_S_def (v s : ℕ) :
    relA_S v s = ![1 - (v : ℤ), (v : ℤ) - (s : ℤ), (s : ℤ), -1] := rfl

/-- First basis relation `P = (1 - v, v, 0, -1)` for `familyB v`. -/
def relB_P (v : ℕ) : Fin 4 → ℤ := ![1 - (v : ℤ), (v : ℤ), 0, -1]

/-- Definitional unfolding of `relB_P`. -/
theorem relB_P_def (v : ℕ) : relB_P v = ![1 - (v : ℤ), (v : ℤ), 0, -1] := rfl

/-- Second basis relation `Q = (2, 1 - v, v - 2, -1)` for `familyB v`. -/
def relB_Q (v : ℕ) : Fin 4 → ℤ := ![2, 1 - (v : ℤ), (v : ℤ) - 2, -1]

/-- Definitional unfolding of `relB_Q`. -/
theorem relB_Q_def (v : ℕ) : relB_Q v = ![2, 1 - (v : ℤ), (v : ℤ) - 2, -1] := rfl

/-- Strict parameter ordering and primitivity for `familyA v s` when `8 ≤ v`, `s ∈ {1, 2}`, and
`Nat.Coprime v (s + 2)`. -/
theorem familyA_params {v s : ℕ} (hv : 8 ≤ v) (hs : s = 1 ∨ s = 2)
    (hcop : Nat.Coprime v (s + 2)) :
    0 < v - 2 - s ∧ v - 2 - s < 2 * v - 2 - s ∧ 2 * v - 2 - s < (v - 2) * v ∧
      Nat.gcd (Nat.gcd (v - 2 - s) (2 * v - 2 - s)) ((v - 2) * v) = 1 := by
  have h6 : 6 * v ≤ (v - 2) * v := Nat.mul_le_mul_right v (by omega)
  refine ⟨by omega, by omega, by omega, ?_⟩
  let g := Nat.gcd (Nat.gcd (v - 2 - s) (2 * v - 2 - s)) ((v - 2) * v)
  have hg1 : g ∣ v - 2 - s := Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
  have hg2 : g ∣ 2 * v - 2 - s := Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
  have hgv : g ∣ v :=
    (Nat.dvd_add_right hg1).mp ((by omega : v - 2 - s + v = 2 * v - 2 - s).symm ▸ hg2)
  have hgs : g ∣ s + 2 :=
    (Nat.dvd_add_right hg1).mp ((by omega : v - 2 - s + (s + 2) = v).symm ▸ hgv)
  have hg_one := Nat.dvd_gcd hgv hgs; rw [hcop.gcd_eq_one] at hg_one; exact Nat.dvd_one.mp hg_one

/-- Strict parameter ordering and primitivity for `familyB v` when `8 ≤ v` and
`Nat.Coprime (v - 2) 3`. -/
theorem familyB_params {v : ℕ} (hv : 8 ≤ v) (hcop : Nat.Coprime (v - 2) 3) :
    0 < v - 2 ∧ v - 2 < 2 * v - 1 ∧ 2 * v - 1 < (v - 2) * v ∧
      Nat.gcd (Nat.gcd (v - 2) (2 * v - 1)) ((v - 2) * v) = 1 := by
  have h6 : 6 * v ≤ (v - 2) * v := Nat.mul_le_mul_right v (by omega)
  refine ⟨by omega, by omega, by omega, ?_⟩
  let g := Nat.gcd (Nat.gcd (v - 2) (2 * v - 1)) ((v - 2) * v)
  have hg1 : g ∣ v - 2 := Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
  have hg2 : g ∣ 2 * v - 1 := Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
  have hg3 : g ∣ 3 := (Nat.dvd_add_right (dvd_mul_of_dvd_right hg1 2)).mp
    ((by omega : 2 * (v - 2) + 3 = 2 * v - 1).symm ▸ hg2)
  have hg_one := Nat.dvd_gcd hg1 hg3; rw [hcop.gcd_eq_one] at hg_one; exact Nat.dvd_one.mp hg_one

/-- When `9 ≤ h` and `¬ 3 ∣ (h - 1)`, `uniformFamily h` equals `familyA (h - 1) 1`. -/
theorem uniformFamily_eq_familyA {h : ℕ} (hh : 9 ≤ h) (h3 : ¬ 3 ∣ (h - 1)) :
    uniformFamily h = familyA (h - 1) 1 := by
  simp only [uniformFamily_def, h3, not_false_eq_true, ↓reduceIte, familyA_def, rigidityDiam_def]
  rw [show h - 1 - 2 - 1 = h - 4 by omega, show 2 * (h - 1) - 2 - 1 = 2 * h - 5 by omega,
    show h - 1 - 2 = h - 3 by omega]

/-- When `9 ≤ h` and `3 ∣ (h - 1)`, `uniformFamily h` equals `familyB (h - 1)`. -/
theorem uniformFamily_eq_familyB {h : ℕ} (hh : 9 ≤ h) (h3 : 3 ∣ (h - 1)) :
    uniformFamily h = familyB (h - 1) := by
  simp only [uniformFamily_def, h3, not_true_eq_false, ↓reduceIte, familyB_def, rigidityDiam_def]
  rw [show h - 1 - 2 = h - 3 by omega, show 2 * (h - 1) - 1 = 2 * h - 3 by omega]

end FamilyDefs

/-! ### Complete Short-Relation Lists -/

section ShortRelations

private lemma mem_relLattice_fourVec_iff' {a b D : ℕ} {z : Fin 4 → ℤ} :
    z ∈ relLattice (fourVec a b D) ↔
      z 0 + z 1 + z 2 + z 3 = 0 ∧ z 1 * a + z 2 * b + z 3 * D = 0 := by
  rw [mem_relLattice_iff, Fin.sum_univ_four, Fin.sum_univ_four,
    fourVec_zero, fourVec_one, fourVec_two, fourVec_three]; ring_nf

private lemma relDeg_four (z : Fin 4 → ℤ) :
    relDeg z = (z 0).toNat + (z 1).toNat + (z 2).toNat + (z 3).toNat := by
  simp [relDeg_def, posPart_def, Fin.sum_univ_four, add_assoc]

private lemma cast_diam_mul {v : ℕ} (hv : 2 ≤ v) :
    (((v - 2) * v : ℕ) : ℤ) = ((v : ℤ) - 2) * (v : ℤ) := by
  rw [Nat.cast_mul, Nat.cast_sub hv]; norm_cast

private lemma abs_coord_le {w z : Fin 4 → ℤ} {h : ℕ} (hzL : z ∈ relLattice w)
    (hdeg : relDeg z ≤ h) (i : Fin 4) : |z i| ≤ (h : ℤ) := by
  simpa using (abs_sum_subset_le_relDeg hzL {i}).trans (by exact_mod_cast hdeg)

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

private lemma transHeight_triple_eq (u v : Fin 4 → ℤ) :
    transHeight {0, u, v} =
      -(min 0 (min (u 0) (v 0)) + min 0 (min (u 1) (v 1)) +
        min 0 (min (u 2) (v 2)) + min 0 (min (u 3) (v 3))) := by
  have hinf : ∀ i : Fin 4, ({0, u, v} : Finset (Fin 4 → ℤ)).inf' ⟨0, by simp⟩ (fun s ↦ s i) =
      min 0 (min (u i) (v i)) := fun i ↦ le_antisymm
    (le_min (by simp) (le_min (Finset.inf'_le _ (by simp)) (Finset.inf'_le _ (by simp))))
    (Finset.le_inf' ⟨0, by simp⟩ _ fun s hs ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl | rfl
      · exact min_le_left _ _
      · exact min_le_of_right_le (min_le_left _ _)
      · exact min_le_of_right_le (min_le_right _ _))
  rw [transHeight_of_nonempty ⟨0, by simp⟩, Fin.sum_univ_four]; simp_rw [hinf]

private lemma relA_mem_relLattice {v s : ℕ} (hv : 8 ≤ v) (hs : s = 1 ∨ s = 2) :
    relA_R v ∈ relLattice (fourVec (v - 2 - s) (2 * v - 2 - s) ((v - 2) * v)) ∧
      relA_S v s ∈ relLattice (fourVec (v - 2 - s) (2 * v - 2 - s) ((v - 2) * v)) := by
  have haZ : ((v - 2 - s : ℕ) : ℤ) = (v : ℤ) - 2 - (s : ℤ) := by omega
  have hbZ : ((2 * v - 2 - s : ℕ) : ℤ) = 2 * (v : ℤ) - 2 - (s : ℤ) := by omega
  refine ⟨mem_relLattice_fourVec_iff'.mpr ?_, mem_relLattice_fourVec_iff'.mpr ?_⟩
  · rw [haZ, hbZ, cast_diam_mul (by omega)]; dsimp [relA_R]; exact ⟨by ring, by ring⟩
  · rw [haZ, hbZ, cast_diam_mul (by omega)]; dsimp [relA_S]; exact ⟨by ring, by ring⟩

private lemma relB_mem_relLattice {v : ℕ} (hv : 8 ≤ v) :
    relB_P v ∈ relLattice (fourVec (v - 2) (2 * v - 1) ((v - 2) * v)) ∧
      relB_Q v ∈ relLattice (fourVec (v - 2) (2 * v - 1) ((v - 2) * v)) := by
  have haZ : ((v - 2 : ℕ) : ℤ) = (v : ℤ) - 2 := by omega
  have hbZ : ((2 * v - 1 : ℕ) : ℤ) = 2 * (v : ℤ) - 1 := by omega
  refine ⟨mem_relLattice_fourVec_iff'.mpr ?_, mem_relLattice_fourVec_iff'.mpr ?_⟩
  · rw [haZ, hbZ, cast_diam_mul (by omega)]; dsimp [relB_P]; exact ⟨by ring, by ring⟩
  · rw [haZ, hbZ, cast_diam_mul (by omega)]; dsimp [relB_Q]; exact ⟨by ring, by ring⟩

private lemma activeRelFinset_eq_six_of_basis {h : ℕ} {w u v : Fin 4 → ℤ}
    (huL : u ∈ relLattice w) (hvL : v ∈ relLattice w)
    (hu0 : u 3 ≠ 0) (hv0 : v 3 ≠ 0) (huv0 : (u + v) 3 ≠ 0)
    (hdu : relDeg u ≤ h) (hdv : relDeg v ≤ h) (hduv : relDeg (u + v) ≤ h)
    (h2u : h < 2 * relDeg u)
    (hbasis : ∀ z ∈ relLattice w, ∃! p : ℤ × ℤ, z = p.1 • u + p.2 • v)
    (hn_bound : ∀ z ∈ relLattice w, relDeg z ≤ h → ∀ m n : ℤ, z = m • u + n • v →
      n = 0 ∨ n = 1 ∨ n = -1)
    (hcase1 : ∀ z' : Fin 4 → ℤ, ∀ m : ℤ, z' = m • u + v → relDeg z' ≤ h →
      z' = v ∨ z' = u + v) :
    activeRelFinset h w = {u, -u, v, -v, u + v, -(u + v)} := by
  have hact_neg : ∀ {x : Fin 4 → ℤ}, x ∈ relLattice w → x 3 ≠ 0 → relDeg x ≤ h →
      x ∈ activeRelFinset h w ∧ -x ∈ activeRelFinset h w := fun {x} hxL hx3 hxdeg ↦ by
    have hx0 : x ≠ 0 := fun h0 ↦ hx3 (by simp [h0])
    exact ⟨mem_activeRelFinset.mpr ⟨hxL, hx0, hxdeg⟩,
      mem_activeRelFinset.mpr ⟨(relLattice w).neg_mem hxL, neg_ne_zero.mpr hx0,
        by rwa [relDeg_neg (mem_relLattice_iff.mp hxL).1]⟩⟩
  refine Finset.Subset.antisymm (fun z hz ↦ ?_) (fun z hz ↦ ?_)
  · obtain ⟨hzL, hz0, hzdeg⟩ := mem_activeRelFinset.mp hz
    obtain ⟨⟨m, n⟩, hz', _⟩ := hbasis z hzL
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hn_bound z hzL hzdeg m n hz' with rfl | rfl | rfl
    · rw [zero_smul, add_zero] at hz'
      have hm0 : m ≠ 0 := fun h0 ↦ hz0 (by rw [hz', h0, zero_smul])
      have hdeg_m : m.natAbs * relDeg u ≤ h := by
        have hs' := relDeg_smul m (mem_relLattice_iff.mp huL).1; rw [← hz'] at hs'; omega
      have hm_le : m.natAbs ≤ 1 := by
        by_contra hgt; have := Nat.mul_le_mul_right (relDeg u) (by omega : 2 ≤ m.natAbs); omega
      have hm_abs : m.natAbs = 1 := by have := Int.natAbs_pos.mpr hm0; omega
      rcases Int.natAbs_eq_iff.mp hm_abs with rfl | rfl
      · left; simpa using hz'
      · right; left; simpa using hz'
    · rw [one_smul] at hz'
      rcases hcase1 z m hz' hzdeg with rfl | rfl
      · right; right; left; rfl
      · right; right; right; right; left; rfl
    · have hnegz : -z = (-m) • u + v := by
        rw [hz']; ext i; simp only [Pi.neg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      have hnegdeg : relDeg (-z) ≤ h := by rwa [relDeg_neg (mem_relLattice_iff.mp hzL).1]
      rcases hcase1 (-z) (-m) hnegz hnegdeg with h | h
      · right; right; right; left; exact neg_eq_iff_eq_neg.mp h
      · right; right; right; right; right; exact neg_eq_iff_eq_neg.mp h
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (hact_neg huL hu0 hdu).1
    · exact (hact_neg huL hu0 hdu).2
    · exact (hact_neg hvL hv0 hdv).1
    · exact (hact_neg hvL hv0 hdv).2
    · exact (hact_neg ((relLattice w).add_mem huL hvL) huv0 hduv).1
    · exact (hact_neg ((relLattice w).add_mem huL hvL) huv0 hduv).2

/-- Complete short-relation list for `familyA v s` at degree `v + 1`:
all active relations are `±R, ±S, ±(R + S)` of degrees `v - 1, v, v`. -/
theorem lemma_Alist {v s : ℕ} (hv : 8 ≤ v) (hs : s = 1 ∨ s = 2)
    (hcop : Nat.Coprime v (s + 2)) :
    activeRelFinset (v + 1) (fourVec (v - 2 - s) (2 * v - 2 - s) ((v - 2) * v)) =
      {relA_R v, -relA_R v, relA_S v s, -relA_S v s,
        relA_R v + relA_S v s, -(relA_R v + relA_S v s)} ∧
      relDeg (relA_R v) = v - 1 ∧ relDeg (relA_S v s) = v ∧
        relDeg (relA_R v + relA_S v s) = v := by
  let w := fourVec (v - 2 - s) (2 * v - 2 - s) ((v - 2) * v)
  obtain ⟨ha, hab, hbD, hgcd⟩ := familyA_params hv hs hcop
  obtain ⟨hRL, hSL⟩ := relA_mem_relLattice hv hs
  have hdegR : relDeg (relA_R v) = v - 1 := by rw [relDeg_four]; dsimp [relA_R]; omega
  have hdegS : relDeg (relA_S v s) = v := by rw [relDeg_four]; dsimp [relA_S]; omega
  have hdegRS : relDeg (relA_R v + relA_S v s) = v := by
    rw [relDeg_four]; simp only [Pi.add_apply]; dsimp [relA_R, relA_S]; omega
  refine ⟨?_, hdegR, hdegS, hdegRS⟩
  have hminor : (relA_R v 1 * relA_S v s 2 - relA_R v 2 * relA_S v s 1).natAbs = (v - 2) * v := by
    rw [show relA_R v 1 * relA_S v s 2 - relA_R v 2 * relA_S v s 1 = -(((v - 2) * v : ℕ) : ℤ)
      by rw [cast_diam_mul (by omega)]; dsimp [relA_R, relA_S]; ring,
      Int.natAbs_neg, Int.natAbs_natCast]
  refine activeRelFinset_eq_six_of_basis hRL hSL (by dsimp [relA_R]; omega)
    (by dsimp [relA_S]; omega) (by simp only [Pi.add_apply]; dsimp [relA_R, relA_S]; omega)
    (by omega) (by omega) (by omega) (by omega)
    (span_eq_relLattice_of_minor_eq ha hab hbD hgcd hRL hSL hminor) ?_ ?_
  · intro z hzL hzdeg m n hz
    have h12 : |z 1 + z 2| ≤ (v : ℤ) + 1 := by
      have hsub := abs_sum_subset_le_relDeg hzL {1, 2}
      rw [Finset.sum_pair (by decide : (1 : Fin 4) ≠ 2)] at hsub
      exact hsub.trans (by exact_mod_cast hzdeg)
    rw [show z 1 + z 2 = (v : ℤ) * n by
      rw [hz]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; dsimp [relA_R, relA_S]; ring,
      abs_le] at h12
    have hn_lo : -1 ≤ n := by nlinarith
    have hn_hi : n ≤ 1 := by nlinarith
    omega
  · intro z' m hz' hdeg'
    have hz'L : z' ∈ relLattice w :=
      hz' ▸ (relLattice w).add_mem ((relLattice w).smul_mem m hRL) hSL
    have h2 : |z' 2| ≤ (v : ℤ) + 1 := by simpa using abs_coord_le hz'L hdeg' 2
    rw [show z' 2 = m * ((v : ℤ) - 2) + (s : ℤ) by rw [hz']; dsimp [relA_R, relA_S], abs_le] at h2
    have hs_ge : (1 : ℤ) ≤ (s : ℤ) := by omega
    have hs_le : (s : ℤ) ≤ 2 := by omega
    have hm_lo : -1 ≤ m := by nlinarith
    have hm_hi : m ≤ 1 := by nlinarith
    rcases (by omega : m = -1 ∨ m = 0 ∨ m = 1) with rfl | rfl | rfl
    · have hdeg_neg : relDeg z' = 2 * v - 2 - s := by
        rw [relDeg_four, hz']; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        dsimp [relA_R, relA_S]; omega
      omega
    · left; rw [hz', zero_smul, zero_add]
    · right; rw [hz', one_smul]

/-- Complete short-relation list for `familyB v` at degree `v + 1`:
all active relations are `±P, ±Q, ±(P + Q)` of degrees `v, v, v - 1`. -/
theorem lemma_Blist {v : ℕ} (hv : 8 ≤ v) (hcop : Nat.Coprime (v - 2) 3) :
    activeRelFinset (v + 1) (fourVec (v - 2) (2 * v - 1) ((v - 2) * v)) =
      {relB_P v, -relB_P v, relB_Q v, -relB_Q v,
        relB_P v + relB_Q v, -(relB_P v + relB_Q v)} ∧
      relDeg (relB_P v) = v ∧ relDeg (relB_Q v) = v ∧
        relDeg (relB_P v + relB_Q v) = v - 1 := by
  let w := fourVec (v - 2) (2 * v - 1) ((v - 2) * v)
  obtain ⟨ha, hab, hbD, hgcd⟩ := familyB_params hv hcop
  obtain ⟨hPL, hQL⟩ := relB_mem_relLattice hv
  have hdegP : relDeg (relB_P v) = v := by rw [relDeg_four]; dsimp [relB_P]; omega
  have hdegQ : relDeg (relB_Q v) = v := by rw [relDeg_four]; dsimp [relB_Q]; omega
  have hdegPQ : relDeg (relB_P v + relB_Q v) = v - 1 := by
    rw [relDeg_four]; simp only [Pi.add_apply]; dsimp [relB_P, relB_Q]; omega
  refine ⟨?_, hdegP, hdegQ, hdegPQ⟩
  have hminor : (relB_P v 1 * relB_Q v 2 - relB_P v 2 * relB_Q v 1).natAbs = (v - 2) * v := by
    rw [show relB_P v 1 * relB_Q v 2 - relB_P v 2 * relB_Q v 1 = (((v - 2) * v : ℕ) : ℤ)
      by rw [cast_diam_mul (by omega)]; dsimp [relB_P, relB_Q]; ring, Int.natAbs_natCast]
  refine activeRelFinset_eq_six_of_basis hPL hQL (by dsimp [relB_P]; omega)
    (by dsimp [relB_Q]; omega) (by simp only [Pi.add_apply]; dsimp [relB_P, relB_Q]; omega)
    (by omega) (by omega) (by omega) (by omega)
    (span_eq_relLattice_of_minor_eq ha hab hbD hgcd hPL hQL hminor) ?_ ?_
  · intro z hzL hzdeg m n hz
    have h2 : |z 2| ≤ (v : ℤ) + 1 := by simpa using abs_coord_le hzL hzdeg 2
    rw [show z 2 = n * ((v : ℤ) - 2) by
      rw [hz]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; dsimp [relB_P, relB_Q]; ring,
      abs_le] at h2
    have hn_lo : -1 ≤ n := by nlinarith
    have hn_hi : n ≤ 1 := by nlinarith
    omega
  · intro z' m hz' hdeg'
    have hz'L : z' ∈ relLattice w :=
      hz' ▸ (relLattice w).add_mem ((relLattice w).smul_mem m hPL) hQL
    have h1 : |z' 1| ≤ (v : ℤ) + 1 := by simpa using abs_coord_le hz'L hdeg' 1
    rw [show z' 1 = (v : ℤ) * (m - 1) + 1 by
      rw [hz']; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; dsimp [relB_P, relB_Q]; ring,
      abs_le] at h1
    have hm_lo : 0 ≤ m := by nlinarith
    have hm_hi : m ≤ 2 := by nlinarith
    rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2) with rfl | rfl | rfl
    · left; rw [hz', zero_smul, zero_add]
    · right; rw [hz', one_smul]
    · have h0 : |z' 0| ≤ (v : ℤ) + 1 := by simpa using abs_coord_le hz'L hdeg' 0
      have hz'0 : z' 0 = 4 - 2 * (v : ℤ) := by
        rw [hz']; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; dsimp [relB_P, relB_Q]; ring
      rw [hz'0, abs_le] at h0
      omega

end ShortRelations

/-! ### Representation Fibers and Defect Seventeen -/

section FiberCounting

private lemma defect_and_triple_of_three_dirs {a b D v : ℕ} (hv : 8 ≤ v) {u w' : Fin 4 → ℤ}
    (huL : u ∈ relLattice (fourVec a b D)) (hwL : w' ∈ relLattice (fourVec a b D))
    (hminor : u 1 * w' 2 - u 2 * w' 1 ≠ 0)
    (hact : activeRelFinset (v + 1) (fourVec a b D) = {u, -u, w', -w', u + w', -(u + w')})
    (hdegs : (relDeg u = v - 1 ∧ relDeg w' = v ∧ relDeg (u + w') = v) ∨
      (relDeg u = v ∧ relDeg w' = v ∧ relDeg (u + w') = v - 1))
    (hhts : (transHeight {0, u, -w'} = (v : ℤ) + 1 ∧ transHeight {0, -u, w'} = 2 * (v : ℤ) - 2) ∨
      (transHeight {0, u, -w'} = 2 * (v : ℤ) - 2 ∧ transHeight {0, -u, w'} = (v : ℤ) + 1)) :
    defect (v + 1) (fourSet a b D) = 17 ∧ (tripleFibers (v + 1) (fourVec a b D)).card = 1 := by
  have hli : LinearIndependent ℤ ![u, -w'] := linearIndependent_of_minor_ne_zero (by
    rw [show u 1 * (-w') 2 - u 2 * (-w') 1 = -(u 1 * w' 2 - u 2 * w' 1) by
      simp only [Pi.neg_apply]; ring]
    exact neg_ne_zero.mpr hminor)
  have hmin : ∀ z ∈ relLattice (fourVec a b D), z ≠ 0 → v + 1 < 2 * relDeg z := fun z hzL hz0 ↦ by
    by_cases hle : relDeg z ≤ v + 1
    · have hm := mem_activeRelFinset.mpr ⟨hzL, hz0, hle⟩
      rw [hact] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      have hneg := fun {x : Fin 4 → ℤ} (hx : x ∈ relLattice (fourVec a b D)) ↦
        relDeg_neg (mem_relLattice_iff.mp hx).1
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | omega | (rw [hneg huL]; omega) | (rw [hneg hwL]; omega) |
          (rw [hneg ((relLattice _).add_mem huL hwL)]; omega)
    · omega
  have hact' : activeRelFinset (v + 1) (fourVec a b D) =
      {u, -u, -w', -(-w'), u - (-w'), -(u - (-w'))} := by
    rw [hact, neg_neg, sub_neg_eq_add]; congr 1; congr 1; exact Finset.insert_comm w' (-w') _
  have hsum_ht : 2 * ((v + 1 : ℕ) : ℤ) <
      transHeight {0, u, -w'} + transHeight {0, -u, -(-w')} := by
    rw [neg_neg]; rcases hhts with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> omega
  have htri_val : (if transHeight {0, u, -w'} ≤ ((v + 1 : ℕ) : ℤ) then
        multisetCount (v + 1 - (transHeight {0, u, -w'}).toNat) else 0) +
      (if transHeight {0, -u, -(-w')} ≤ ((v + 1 : ℕ) : ℤ) then
        multisetCount (v + 1 - (transHeight {0, -u, -(-w')}).toNat) else 0) = 1 := by
    rw [neg_neg]
    have hle1 : (v : ℤ) + 1 ≤ ((v + 1 : ℕ) : ℤ) := by omega
    have hgt2 : ¬ 2 * (v : ℤ) - 2 ≤ ((v + 1 : ℕ) : ℤ) := by omega
    have hto : ((v : ℤ) + 1).toNat = v + 1 := by omega
    rcases hhts with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    · simp only [hle1, hgt2, ↓reduceIte, hto, Nat.sub_self, multisetCount_zero, add_zero]
    · simp only [hle1, hgt2, ↓reduceIte, hto, Nat.sub_self, multisetCount_zero, zero_add]
  have hcard1 := (card_tripleFibers_of_three_dirs hli hact' hsum_ht).trans htri_val
  have hdef_eq := defect_of_three_dirs_eq hli hmin hact' hsum_ht
  rw [htri_val, sub_neg_eq_add, relDeg_neg (mem_relLattice_iff.mp hwL).1] at hdef_eq
  have hsub2 : v + 1 - (v - 1) = 2 := by omega
  have hsub1 : v + 1 - v = 1 := by omega
  rcases hdegs with ⟨hd1, hd2, hd3⟩ | ⟨hd1, hd2, hd3⟩ <;>
    rw [hd1, hd2, hd3, hsub2, hsub1, multisetCount_one, multisetCount_two] at hdef_eq <;>
    exact ⟨by omega, hcard1⟩

private lemma familyA_defect_and_triple {v s : ℕ} (hv : 8 ≤ v) (hs : s = 1 ∨ s = 2)
    (hcop : Nat.Coprime v (s + 2)) :
    defect (v + 1) (familyA v s) = 17 ∧
      (tripleFibers (v + 1) (fourVec (v - 2 - s) (2 * v - 2 - s) ((v - 2) * v))).card = 1 := by
  obtain ⟨hact, hdegR, hdegS, hdegRS⟩ := lemma_Alist hv hs hcop
  obtain ⟨hRL, hSL⟩ := relA_mem_relLattice hv hs
  refine defect_and_triple_of_three_dirs hv hRL hSL ?_ hact (Or.inl ⟨hdegR, hdegS, hdegRS⟩)
    (Or.inl ⟨by rw [transHeight_triple_eq]; dsimp [relA_R, relA_S]; omega,
      by rw [transHeight_triple_eq]; dsimp [relA_R, relA_S]; omega⟩)
  rw [show relA_R v 1 * relA_S v s 2 - relA_R v 2 * relA_S v s 1 = -(((v : ℤ) - 2) * (v : ℤ))
    by dsimp [relA_R, relA_S]; ring]; nlinarith

private lemma familyB_defect_and_triple {v : ℕ} (hv : 8 ≤ v) (hcop : Nat.Coprime (v - 2) 3) :
    defect (v + 1) (familyB v) = 17 ∧
      (tripleFibers (v + 1) (fourVec (v - 2) (2 * v - 1) ((v - 2) * v))).card = 1 := by
  obtain ⟨hact, hdegP, hdegQ, hdegPQ⟩ := lemma_Blist hv hcop
  obtain ⟨hPL, hQL⟩ := relB_mem_relLattice hv
  refine defect_and_triple_of_three_dirs hv hPL hQL ?_ hact (Or.inr ⟨hdegP, hdegQ, hdegPQ⟩)
    (Or.inr ⟨by rw [transHeight_triple_eq]; dsimp [relB_P, relB_Q]; omega,
      by rw [transHeight_triple_eq]; dsimp [relB_P, relB_Q]; omega⟩)
  rw [show relB_P v 1 * relB_Q v 2 - relB_P v 2 * relB_Q v 1 = ((v : ℤ) - 2) * (v : ℤ)
    by dsimp [relB_P, relB_Q]; ring]; nlinarith

private lemma repEval_fourVec (a b D t₀ t₁ t₂ t₃ : ℕ) :
    repEval (fourVec a b D) ![t₀, t₁, t₂, t₃] =
      (t₁ : ℤ) * (a : ℤ) + (t₂ : ℤ) * (b : ℤ) + (t₃ : ℤ) * (D : ℤ) := by
  simp [repEval_def, Fin.sum_univ_four, add_assoc]

private lemma tripleFibers_eq_singleton {h : ℕ} {w : Fin 4 → ℤ} {t₁ t₂ t₃ : Fin 4 → ℕ} {val : ℤ}
    (hcard1 : (tripleFibers h w).card = 1)
    (hs1 : ∑ i, t₁ i = h) (hs2 : ∑ i, t₂ i = h) (hs3 : ∑ i, t₃ i = h)
    (h12 : t₁ 0 ≠ t₂ 0) (h13 : t₁ 0 ≠ t₃ 0) (h23 : t₂ 0 ≠ t₃ 0)
    (he1 : repEval w t₁ = val) (he2 : repEval w t₂ = val) (he3 : repEval w t₃ = val) :
    tripleFibers h w = {{t₁, t₂, t₃}} ∧ ∀ t ∈ ({t₁, t₂, t₃} : Finset _), repEval w t = val := by
  have heval : ∀ t ∈ ({t₁, t₂, t₃} : Finset (Fin 4 → ℕ)), repEval w t = val := fun t ht ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht; rcases ht with rfl | rfl | rfl <;>
      assumption
  have hTmem : ({t₁, t₂, t₃} : Finset (Fin 4 → ℕ)) ∈ tripleFibers h w := mem_tripleFibers.mpr
    ⟨fun t ht ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl <;> exact mem_repSimplex.mpr ‹_›,
    by
      have hne12 : t₁ ≠ t₂ := fun h ↦ h12 (congrFun h 0)
      have hne13 : t₁ ≠ t₃ := fun h ↦ h13 (congrFun h 0)
      have hne23 : t₂ ≠ t₃ := fun h ↦ h23 (congrFun h 0)
      rw [Finset.card_insert_of_notMem (by simp [hne12, hne13]),
        Finset.card_insert_of_notMem (by simp [hne23]), Finset.card_singleton],
    fun t ht t' ht' ↦ (heval t ht).trans (heval t' ht').symm⟩
  obtain ⟨T', hT'⟩ := Finset.card_eq_one.mp hcard1
  exact ⟨(Finset.mem_singleton.mp (hT' ▸ hTmem)) ▸ hT', heval⟩

/-- Explicit unique triple representation fiber `\label{eq:tripleA}` of `familyA v s` at degree
`v + 1`: all three exponent vectors represent `2 * (v - 2) * v`. -/
theorem tripleFibers_familyA {v s : ℕ} (hv : 8 ≤ v) (hs : s = 1 ∨ s = 2)
    (hcop : Nat.Coprime v (s + 2)) :
    let w := fourVec (v - 2 - s) (2 * v - 2 - s) ((v - 2) * v)
    let T : Finset (Fin 4 → ℕ) :=
      {![0, v - s, s, 1], ![1, 2 - s, v - 2 + s, 0], ![v - 1, 0, 0, 2]}
    tripleFibers (v + 1) w = {T} ∧
      ∀ t ∈ T, repEval w t = 2 * (((v - 2) * v : ℕ) : ℤ) := by
  have haZ : ((v - 2 - s : ℕ) : ℤ) = (v : ℤ) - 2 - (s : ℤ) := by omega
  have hbZ : ((2 * v - 2 - s : ℕ) : ℤ) = 2 * (v : ℤ) - 2 - (s : ℤ) := by omega
  refine tripleFibers_eq_singleton (familyA_defect_and_triple hv hs hcop).2
    (by simp [Fin.sum_univ_four]; omega) (by simp [Fin.sum_univ_four]; omega)
    (by simp [Fin.sum_univ_four]; omega) (by simp) (by simp; omega) (by simp; omega) ?_ ?_ ?_
  · rw [repEval_fourVec, haZ, hbZ, cast_diam_mul (by omega),
      show ((v - s : ℕ) : ℤ) = (v : ℤ) - (s : ℤ) by omega]; ring
  · rw [repEval_fourVec, haZ, hbZ, cast_diam_mul (by omega),
      show ((2 - s : ℕ) : ℤ) = 2 - (s : ℤ) by omega,
      show ((v - 2 + s : ℕ) : ℤ) = (v : ℤ) - 2 + (s : ℤ) by omega]; ring
  · rw [repEval_fourVec, haZ, hbZ, cast_diam_mul (by omega)]; ring

/-- Explicit unique triple representation fiber `\label{eq:tripleB}` of `familyB v` at degree
`v + 1`: all three exponent vectors represent `2 * (v - 2) * v`. -/
theorem tripleFibers_familyB {v : ℕ} (hv : 8 ≤ v) (hcop : Nat.Coprime (v - 2) 3) :
    let w := fourVec (v - 2) (2 * v - 1) ((v - 2) * v)
    let T : Finset (Fin 4 → ℕ) :=
      {![v - 1, 0, 0, 2], ![0, v, 0, 1], ![2, 1, v - 2, 0]}
    tripleFibers (v + 1) w = {T} ∧
      ∀ t ∈ T, repEval w t = 2 * (((v - 2) * v : ℕ) : ℤ) := by
  have haZ : ((v - 2 : ℕ) : ℤ) = (v : ℤ) - 2 := by omega
  have hbZ : ((2 * v - 1 : ℕ) : ℤ) = 2 * (v : ℤ) - 1 := by omega
  refine tripleFibers_eq_singleton (familyB_defect_and_triple hv hcop).2
    (by simp [Fin.sum_univ_four]; omega) (by simp [Fin.sum_univ_four])
    (by simp [Fin.sum_univ_four]; omega) (by simp; omega) (by simp; omega) (by simp)
    (by rw [repEval_fourVec, haZ, hbZ, cast_diam_mul (by omega)]; ring)
    (by rw [repEval_fourVec, haZ, hbZ, cast_diam_mul (by omega)]; ring)
    (by rw [repEval_fourVec, haZ, hbZ, cast_diam_mul (by omega)]; ring)

/-- Family A is primitive with diameter `(v - 2) * v` and defect `17`
at order `v + 1` (18 collision edges minus 1 triple fiber). -/
theorem prop_familyA {v s : ℕ} (hv : 8 ≤ v) (hs : s = 1 ∨ s = 2)
    (hcop : Nat.Coprime v (s + 2)) :
    IsPrimitive (familyA v s) ∧ diam (familyA v s) = (v - 2) * v ∧
      defect (v + 1) (familyA v s) = 17 := by
  obtain ⟨_, hab, hbD, hgcd⟩ := familyA_params hv hs hcop
  exact ⟨isPrimitive_iff.mpr (fourSet_diffGcd_eq_one hgcd),
    fourSet_diam (by omega) (by omega), (familyA_defect_and_triple hv hs hcop).1⟩

/-- Family B is primitive with diameter `(v - 2) * v` and defect `17`
at order `v + 1` (18 collision edges minus 1 triple fiber). -/
theorem prop_familyB {v : ℕ} (hv : 8 ≤ v) (hcop : Nat.Coprime (v - 2) 3) :
    IsPrimitive (familyB v) ∧ diam (familyB v) = (v - 2) * v ∧
      defect (v + 1) (familyB v) = 17 := by
  obtain ⟨_, hab, hbD, hgcd⟩ := familyB_params hv hcop
  exact ⟨isPrimitive_iff.mpr (fourSet_diffGcd_eq_one hgcd),
    fourSet_diam (by omega) (by omega), (familyB_defect_and_triple hv hcop).1⟩

end FiberCounting

/-! ### Uniform Construction and Upper Bound for `minDefectDiam h 17` -/

section UniformConstruction

private lemma coprime_three_of_not_dvd {n : ℕ} (h3 : ¬ 3 ∣ n) : Nat.Coprime n 3 := by
  rw [Nat.coprime_iff_gcd_eq_one]
  have h1 := Nat.gcd_dvd_left n 3; have h2 := Nat.gcd_dvd_right n 3
  have hle := Nat.le_of_dvd (by decide : 0 < 3) h2
  have hpos := Nat.gcd_pos_of_pos_right n (by decide : 0 < 3)
  have hne2 : Nat.gcd n 3 ≠ 2 := fun h ↦ by rw [h] at h2; omega
  have hne3 : Nat.gcd n 3 ≠ 3 := fun h ↦ by rw [h] at h1; exact h3 h1
  omega

private lemma prop_family_of_fourSet {a b D h : ℕ} (ha : 0 < a) (hab : a < b) (hbD : b < D)
    (hgcd : Nat.gcd (Nat.gcd a b) D = 1) (hD : D = rigidityDiam h)
    (hdef : defect h (fourSet a b D) = 17) :
    (fourSet a b D).card = 4 ∧ (fourSet a b D).IsNormalized ∧ IsPrimitive (fourSet a b D) ∧
      diam (fourSet a b D) = rigidityDiam h ∧ normDiam (fourSet a b D) = rigidityDiam h ∧
      defect h (fourSet a b D) = 17 ∧ (h • fourSet a b D).card = multisetCount h - 17 := by
  have hcard := fourSet_card ha hab hbD; have hnorm := fourSet_isNormalized hgcd
  have hdiam : diam (fourSet a b D) = rigidityDiam h :=
    (fourSet_diam (by omega) (by omega)).trans hD
  exact ⟨hcard, hnorm, isPrimitive_of_isNormalized hnorm, hdiam,
    (normDiam_eq_diam_of_isNormalized hnorm).trans hdiam, hdef,
    by rw [card_nsmul_eq_sub_defect hcard h, hdef]⟩

/-- Proposition: for every `h ≥ 9`, the uniform four-element set
`uniformFamily h` is normalized and primitive with diameter and normalized
diameter `rigidityDiam h = (h - 3) * (h - 1)`, defect `17`, and `h`-fold sumset cardinality
`multisetCount h - 17`. -/
theorem prop_family {h : ℕ} (hh : 9 ≤ h) :
    (uniformFamily h).card = 4 ∧ (uniformFamily h).IsNormalized ∧ IsPrimitive (uniformFamily h) ∧
      diam (uniformFamily h) = rigidityDiam h ∧ normDiam (uniformFamily h) = rigidityDiam h ∧
      defect h (uniformFamily h) = 17 ∧ (h • uniformFamily h).card = multisetCount h - 17 := by
  let v := h - 1
  have hv : 8 ≤ v := by omega
  have hv1 : v + 1 = h := by omega
  have hD : (v - 2) * v = rigidityDiam h := by rw [rigidityDiam_def, show v - 2 = h - 3 by omega]
  by_cases h3 : 3 ∣ (h - 1)
  · rw [uniformFamily_eq_familyB hh h3, familyB_def]
    have hcop : Nat.Coprime (v - 2) 3 := coprime_three_of_not_dvd (by omega)
    obtain ⟨ha, hab, hbD, hgcd⟩ := familyB_params hv hcop
    exact prop_family_of_fourSet ha hab hbD hgcd hD (hv1 ▸ (prop_familyB hv hcop).2.2)
  · rw [uniformFamily_eq_familyA hh h3, familyA_def]
    have hcop : Nat.Coprime v (1 + 2) := coprime_three_of_not_dvd h3
    obtain ⟨ha, hab, hbD, hgcd⟩ := familyA_params hv (Or.inl rfl) hcop
    exact prop_family_of_fourSet ha hab hbD hgcd hD (hv1 ▸ (prop_familyA hv (Or.inl rfl) hcop).2.2)

/-- For every `h ≥ 9`, the minimum normalized diameter at defect seventeen satisfies
`minDefectDiam h 17 ≤ rigidityDiam h`. -/
theorem minDefectDiam_seventeen_le {h : ℕ} (hh : 9 ≤ h) :
    minDefectDiam h 17 ≤ rigidityDiam h := by
  obtain ⟨hcard, _, _, _, hnd, hdef, _⟩ := prop_family hh
  exact (minDefectDiam_le hcard hdef).trans_eq hnd

end UniformConstruction

end Papers.arxiv_2610_02216

end
