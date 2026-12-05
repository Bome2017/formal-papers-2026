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

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite-Order Short-Representative Certificates (`2 ≤ h ≤ 16`)

Verifies by explicit relation-lattice `ℤ`-bases and exact defect formulas that, for every order
`2 ≤ h ≤ 16`, every candidate defect arising from a normalized four-element set of diameter
strictly exceeding `targetDiam h = if h ≤ 10 then maxRulerDiam h else rigidityDiam h` admits a
four-element representative of normalized diameter at most `targetDiam h`.

## Main declarations

* `universalDiameter_le_target_of_le_sixteen`: upper bound
  `universalDiameter h 4 ≤ if h ≤ 10 then maxRulerDiam h else rigidityDiam h` for `2 ≤ h ≤ 16`,
  verified under standard Lean axioms.

## Source correspondence

* `computation.tex` and `computed_table.tex`: upper-bound half of
  `\label{thm:finite}` and `\label{tab:finite}` for `2 ≤ h ≤ 16`.

## Formalization Notes

None.
-/

public section

open scoped Pointwise

namespace Papers.arxiv_2610_02216

section BasisCertificates

private structure BasisCert where
  d : ℕ
  a : ℕ
  b : ℕ
  D : ℕ
  u0 : ℤ
  u1 : ℤ
  u2 : ℤ
  u3 : ℤ
  v0 : ℤ
  v1 : ℤ
  v2 : ℤ
  v3 : ℤ

private def certU (c : BasisCert) : Fin 4 → ℤ := ![c.u0, c.u1, c.u2, c.u3]
private def certV (c : BasisCert) : Fin 4 → ℤ := ![c.v0, c.v1, c.v2, c.v3]

private def rdeg4 (x0 x1 x2 x3 : ℤ) : ℕ :=
  x0.toNat + x1.toNat + x2.toNat + x3.toNat

private def th4 (u0 u1 u2 u3 v0 v1 v2 v3 : ℤ) : ℤ :=
  -(min 0 (min u0 v0) + min 0 (min u1 v1) + min 0 (min u2 v2) + min 0 (min u3 v3))

private def mCount (j : ℕ) : ℕ := (j + 3) * (j + 2) * (j + 1) / 6

private def checkCert (h D₀ : ℕ) (c : BasisCert) : Bool :=
  let du := rdeg4 c.u0 c.u1 c.u2 c.u3
  let dv := rdeg4 c.v0 c.v1 c.v2 c.v3
  let dsub := rdeg4 (c.u0 - c.v0) (c.u1 - c.v1) (c.u2 - c.v2) (c.u3 - c.v3)
  let dadd := rdeg4 (c.u0 + c.v0) (c.u1 + c.v1) (c.u2 + c.v2) (c.u3 + c.v3)
  let minor := c.u1 * c.v2 - c.u2 * c.v1
  let defectOk :=
    if du ≤ h ∧ dv ≤ h ∧ dsub ≤ h then
      let h1 := th4 c.u0 c.u1 c.u2 c.u3 c.v0 c.v1 c.v2 c.v3
      let h2 := th4 (-c.u0) (-c.u1) (-c.u2) (-c.u3) (-c.v0) (-c.v1) (-c.v2) (-c.v3)
      let t1 := if h1 ≤ (h : ℤ) then mCount (h - h1.toNat) else 0
      let t2 := if h2 ≤ (h : ℤ) then mCount (h - h2.toNat) else 0
      decide (2 * (h : ℤ) < h1 + h2) &&
        decide (c.d + (t1 + t2) = mCount (h - du) + mCount (h - dv) + mCount (h - dsub))
    else
      let s := (if du ≤ h then mCount (h - du) else 0) +
        (if dv ≤ h then mCount (h - dv) else 0) +
        (if dsub ≤ h then mCount (h - dsub) else 0)
      decide (c.d = s)
  decide (0 < c.a) && decide (c.a < c.b) && decide (c.b < c.D) && decide (c.D ≤ D₀) &&
    decide (Nat.gcd (Nat.gcd c.a c.b) c.D = 1) &&
    decide (c.u0 + c.u1 + c.u2 + c.u3 = 0) &&
    decide (c.u1 * (c.a : ℤ) + c.u2 * (c.b : ℤ) + c.u3 * (c.D : ℤ) = 0) &&
    decide (c.v0 + c.v1 + c.v2 + c.v3 = 0) &&
    decide (c.v1 * (c.a : ℤ) + c.v2 * (c.b : ℤ) + c.v3 * (c.D : ℤ) = 0) &&
    decide (minor.natAbs = c.D) &&
    decide (du * h < 2 * c.D) && decide (dv * h < 2 * c.D) &&
    decide (h < 2 * du) && decide (h < 2 * dv) &&
    decide (h < 2 * dsub) && decide (h < 2 * dadd) &&
    decide (h < dadd) && defectOk

private lemma mCount_eq_multisetCount (j : ℕ) : mCount j = multisetCount j := by
  have h6 : (j + 3) * (j + 2) * (j + 1) = 6 * Nat.choose (j + 3) 3 := by
    have h := Nat.descFactorial_eq_factorial_mul_choose (j + 3) 3
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.factorial_succ,
      Nat.factorial_zero, Nat.sub_zero, mul_one] at h
    have h1 : j + 3 - 2 = j + 1 := by omega
    have h2 : j + 3 - 1 = j + 2 := by omega
    rw [h1, h2] at h
    linarith
  rw [mCount, multisetCount_def, h6, Nat.mul_div_cancel_left _ (by decide)]

private lemma mem_relLattice_fourVec_iff' {a b D : ℕ} {z : Fin 4 → ℤ} :
    z ∈ relLattice (fourVec a b D) ↔
      z 0 + z 1 + z 2 + z 3 = 0 ∧ z 1 * a + z 2 * b + z 3 * D = 0 := by
  rw [mem_relLattice_iff, Fin.sum_univ_four, Fin.sum_univ_four,
    fourVec_zero, fourVec_one, fourVec_two, fourVec_three]
  ring_nf

private lemma relDeg_four (z : Fin 4 → ℤ) :
    relDeg z = rdeg4 (z 0) (z 1) (z 2) (z 3) := by
  simp [relDeg_def, posPart_def, rdeg4, Fin.sum_univ_four, add_assoc]

private lemma transHeight_triple_eq (u v : Fin 4 → ℤ) :
    transHeight {0, u, v} = th4 (u 0) (u 1) (u 2) (u 3) (v 0) (v 1) (v 2) (v 3) := by
  have hinf : ∀ i : Fin 4, ({0, u, v} : Finset (Fin 4 → ℤ)).inf' ⟨0, by simp⟩ (fun s ↦ s i) =
      min 0 (min (u i) (v i)) := fun i ↦ le_antisymm
    (le_min (by simp) (le_min (Finset.inf'_le _ (by simp)) (Finset.inf'_le _ (by simp))))
    (Finset.le_inf' ⟨0, by simp⟩ _ fun s hs ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl | rfl <;>
        first | exact min_le_left _ _ | exact min_le_of_right_le (min_le_left _ _) |
          exact min_le_of_right_le (min_le_right _ _))
  rw [transHeight_of_nonempty ⟨0, by simp⟩, Fin.sum_univ_four, th4]
  simp_rw [hinf]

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

private lemma unsignedDir_eq_iff' {x y : Fin 4 → ℤ} :
    unsignedDir x = unsignedDir y ↔ x = y ∨ x = -y := by
  rw [unsignedDir_def, unsignedDir_def]
  constructor
  · intro h
    have hx : x ∈ ({y, -y} : Finset (Fin 4 → ℤ)) := h ▸ by simp
    simpa using hx
  · rintro (rfl | rfl)
    · rfl
    · rw [neg_neg, Finset.pair_comm]

private lemma unsignedDir_neg' (z : Fin 4 → ℤ) : unsignedDir (-z) = unsignedDir z := by
  rw [unsignedDir_eq_iff']; right; rfl

private lemma sound_checkCert {h D₀ : ℕ} {c : BasisCert} (hc : checkCert h D₀ c = true) :
    ∃ B : Finset ℤ, B.card = 4 ∧ defect h B = c.d ∧ normDiam B ≤ D₀ := by
  dsimp only [checkCert] at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ha, hab⟩, hbD⟩, hDle⟩, hgcd⟩, hu0⟩, hu1⟩, hv0⟩, hv1⟩,
    hminor⟩, hduh⟩, hdvh⟩, h2u⟩, h2v⟩, h2sub⟩, h2add⟩, hadd⟩, hdefOk⟩ := hc
  let u := certU c
  let v := certV c
  let w := fourVec c.a c.b c.D
  have huL : u ∈ relLattice w := mem_relLattice_fourVec_iff'.mpr ⟨hu0, hu1⟩
  have hvL : v ∈ relLattice w := mem_relLattice_fourVec_iff'.mpr ⟨hv0, hv1⟩
  have huvL : u - v ∈ relLattice w := (relLattice w).sub_mem huL hvL
  have huv_addL : u + v ∈ relLattice w := (relLattice w).add_mem huL hvL
  have hminor' : (u 1 * v 2 - u 2 * v 1).natAbs = c.D := hminor
  have hli : LinearIndependent ℤ ![u, v] := linearIndependent_of_minor_ne_zero fun h0 ↦ by
    have : c.D = 0 := by rw [← hminor', h0]; rfl
    omega
  have hbasis := span_eq_relLattice_of_minor_eq ha hab hbD hgcd huL hvL hminor'
  have hdu : relDeg u = rdeg4 c.u0 c.u1 c.u2 c.u3 := relDeg_four u
  have hdv : relDeg v = rdeg4 c.v0 c.v1 c.v2 c.v3 := relDeg_four v
  have hdsub : relDeg (u - v) =
      rdeg4 (c.u0 - c.v0) (c.u1 - c.v1) (c.u2 - c.v2) (c.u3 - c.v3) := by
    rw [relDeg_four]; rfl
  have hdadd : relDeg (u + v) =
      rdeg4 (c.u0 + c.v0) (c.u1 + c.v1) (c.u2 + c.v2) (c.u3 + c.v3) := by
    rw [relDeg_four]; rfl
  have hnz : u ≠ 0 ∧ v ≠ 0 ∧ u - v ≠ 0 ∧ u ≠ v ∧ u ≠ -v ∧ u ≠ u - v ∧ u ≠ -(u - v) ∧
      v ≠ u - v ∧ v ≠ -(u - v) := by
    have hcoeff : ∀ p q : ℤ, p • u + q • v = 0 → p = 0 ∧ q = 0 := fun p q hpq ↦ by
      have h' : ∑ i : Fin 2, (![p, q] i) • ![u, v] i = 0 := by simpa [Fin.sum_univ_two] using hpq
      have hli' := Fintype.linearIndependent_iff.mp hli ![p, q] h'
      exact ⟨by simpa using hli' 0, by simpa using hli' 1⟩
    refine ⟨fun h0 ↦ one_ne_zero (hcoeff 1 0 (by simp [h0])).1,
      fun h0 ↦ one_ne_zero (hcoeff 0 1 (by simp [h0])).2,
      fun h0 ↦ one_ne_zero (hcoeff 1 (-1) (by
        ext i; have hi := congrFun h0 i
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
        linarith)).1,
      fun h0 ↦ one_ne_zero (hcoeff 1 (-1) (by
        ext i; have hi := congrFun h0 i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
        linarith)).1,
      fun h0 ↦ one_ne_zero (hcoeff 1 1 (by
        ext i; have hi := congrFun h0 i
        simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
        linarith)).1,
      fun h0 ↦ one_ne_zero (hcoeff 0 1 (by
        ext i; have hi := congrFun h0 i
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
        linarith)).2,
      fun h0 ↦ (by omega : (2 : ℤ) ≠ 0) (hcoeff 2 (-1) (by
        ext i; have hi := congrFun h0 i
        simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
          Pi.zero_apply] at hi ⊢
        linarith)).1,
      fun h0 ↦ one_ne_zero (hcoeff 1 (-2) (by
        ext i; have hi := congrFun h0 i
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
        linarith)).1,
      fun h0 ↦ one_ne_zero (hcoeff 1 0 (by
        ext i; have hi := congrFun h0 i
        simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
          Pi.zero_apply] at hi ⊢
        linarith)).1⟩
  have hact_sub : ∀ z ∈ activeRelFinset h w,
      z = u ∨ z = -u ∨ z = v ∨ z = -v ∨ z = u - v ∨ z = -(u - v) := by
    intro z hz
    obtain ⟨hzL, hz0, hzdeg⟩ := mem_activeRelFinset.mp hz
    obtain ⟨⟨i, j⟩, hz_eq, _⟩ := hbasis z hzL
    obtain ⟨hi_bnd, hj_bnd⟩ := cramer_coeff_bound huL hvL hminor' hz_eq
    have hi_lt : i.natAbs < 2 := by
      have : i.natAbs * c.D < 2 * c.D :=
        (hi_bnd.trans (Nat.mul_le_mul_right _ hzdeg)).trans_lt (by rw [mul_comm, hdv]; exact hdvh)
      by_contra hge; have := Nat.mul_le_mul_right c.D (by omega : 2 ≤ i.natAbs); omega
    have hj_lt : j.natAbs < 2 := by
      have : j.natAbs * c.D < 2 * c.D :=
        (hj_bnd.trans (Nat.mul_le_mul_right _ hzdeg)).trans_lt (by rw [mul_comm, hdu]; exact hduh)
      by_contra hge; have := Nat.mul_le_mul_right c.D (by omega : 2 ≤ j.natAbs); omega
    rcases (by omega : i = -1 ∨ i = 0 ∨ i = 1) with rfl | rfl | rfl <;>
      rcases (by omega : j = -1 ∨ j = 0 ∨ j = 1) with rfl | rfl | rfl
    · exfalso
      have hneg : z = -(u + v) := by
        rw [hz_eq]; ext k
        simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [hneg, relDeg_neg (mem_relLattice_iff.mp huv_addL).1, hdadd] at hzdeg; omega
    · right; left; simpa using hz_eq
    · right; right; right; right; right
      rw [hz_eq]; ext k; simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply,
        Pi.smul_apply, smul_eq_mul]; ring
    · right; right; right; left; simpa using hz_eq
    · exfalso; exact hz0 (by simpa using hz_eq)
    · right; right; left; simpa using hz_eq
    · right; right; right; right; left
      rw [hz_eq]; ext k; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    · left; simpa using hz_eq
    · exfalso; rw [show z = u + v by simpa using hz_eq, hdadd] at hzdeg; omega
  have hmin : ∀ z ∈ relLattice w, z ≠ 0 → h < 2 * relDeg z := fun z hzL hz0 ↦ by
    by_cases hle : relDeg z ≤ h
    · rcases hact_sub z (mem_activeRelFinset.mpr ⟨hzL, hz0, hle⟩) with
        rfl | rfl | rfl | rfl | rfl | rfl
      · omega
      · rw [relDeg_neg (mem_relLattice_iff.mp huL).1]; omega
      · omega
      · rw [relDeg_neg (mem_relLattice_iff.mp hvL).1]; omega
      · omega
      · rw [relDeg_neg (mem_relLattice_iff.mp huvL).1]; omega
    · omega
  refine ⟨fourSet c.a c.b c.D, fourSet_card ha hab hbD, ?_, ?_⟩
  · by_cases h3 : rdeg4 c.u0 c.u1 c.u2 c.u3 ≤ h ∧ rdeg4 c.v0 c.v1 c.v2 c.v3 ≤ h ∧
        rdeg4 (c.u0 - c.v0) (c.u1 - c.v1) (c.u2 - c.v2) (c.u3 - c.v3) ≤ h
    · rw [ite_eq_left_iff.mpr (fun hn ↦ (hn h3).elim)] at hdefOk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hdefOk
      obtain ⟨hht_sum, hdef_eq⟩ := hdefOk
      have hact : activeRelFinset h w = {u, -u, v, -v, u - v, -(u - v)} := by
        ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
        refine ⟨hact_sub z, ?_⟩
        rintro (rfl | rfl | rfl | rfl | rfl | rfl)
        · exact mem_activeRelFinset.mpr ⟨huL, hnz.1, by omega⟩
        · exact mem_activeRelFinset.mpr ⟨(relLattice w).neg_mem huL, neg_ne_zero.mpr hnz.1,
            by rw [relDeg_neg (mem_relLattice_iff.mp huL).1]; omega⟩
        · exact mem_activeRelFinset.mpr ⟨hvL, hnz.2.1, by omega⟩
        · exact mem_activeRelFinset.mpr ⟨(relLattice w).neg_mem hvL, neg_ne_zero.mpr hnz.2.1,
            by rw [relDeg_neg (mem_relLattice_iff.mp hvL).1]; omega⟩
        · exact mem_activeRelFinset.mpr ⟨huvL, hnz.2.2.1, by omega⟩
        · exact mem_activeRelFinset.mpr ⟨(relLattice w).neg_mem huvL, neg_ne_zero.mpr hnz.2.2.1,
            by rw [relDeg_neg (mem_relLattice_iff.mp huvL).1]; omega⟩
      have hht1 : transHeight {0, u, v} =
          th4 c.u0 c.u1 c.u2 c.u3 c.v0 c.v1 c.v2 c.v3 := transHeight_triple_eq u v
      have hht2 : transHeight {0, -u, -v} =
          th4 (-c.u0) (-c.u1) (-c.u2) (-c.u3) (-c.v0) (-c.v1) (-c.v2) (-c.v3) :=
        transHeight_triple_eq (-u) (-v)
      have hdef := defect_of_three_dirs_eq hli hmin hact (by rw [hht1, hht2]; exact hht_sum)
      rw [hht1, hht2, hdu, hdv, hdsub] at hdef
      simp only [mCount_eq_multisetCount] at hdef_eq
      omega
    · simp only [h3, ↓reduceIte, decide_eq_true_eq, mCount_eq_multisetCount] at hdefOk
      let su : Finset (Finset (Fin 4 → ℤ)) := if relDeg u ≤ h then {unsignedDir u} else ∅
      let sv : Finset (Finset (Fin 4 → ℤ)) := if relDeg v ≤ h then {unsignedDir v} else ∅
      let sw : Finset (Finset (Fin 4 → ℤ)) :=
        if relDeg (u - v) ≤ h then {unsignedDir (u - v)} else ∅
      have hdirs_eq : unsignedActiveDirs h w = su ∪ sv ∪ sw := by
        ext d
        simp only [mem_unsignedActiveDirs, Finset.mem_union]
        constructor
        · rintro ⟨z, hz, rfl⟩
          have hzdeg := (mem_activeRelFinset.mp hz).2.2
          rcases hact_sub z hz with rfl | rfl | rfl | rfl | rfl | rfl
          · left; left; simp [su, hzdeg]
          · left; left
            rw [relDeg_neg (mem_relLattice_iff.mp huL).1] at hzdeg
            simp [su, hzdeg, unsignedDir_neg']
          · left; right; simp [sv, hzdeg]
          · left; right
            rw [relDeg_neg (mem_relLattice_iff.mp hvL).1] at hzdeg
            simp [sv, hzdeg, unsignedDir_neg']
          · right; simp [sw, hzdeg]
          · right
            rw [relDeg_neg (mem_relLattice_iff.mp huvL).1] at hzdeg
            rw [unsignedDir_neg']
            simp only [sw, hzdeg, ↓reduceIte, Finset.mem_singleton]
        · rintro ((hd | hd) | hd)
          · dsimp only [su] at hd; split_ifs at hd with hle
            · rw [Finset.mem_singleton.mp hd]
              exact ⟨u, mem_activeRelFinset.mpr ⟨huL, hnz.1, hle⟩, rfl⟩
            · exact (Finset.notMem_empty _ hd).elim
          · dsimp only [sv] at hd; split_ifs at hd with hle
            · rw [Finset.mem_singleton.mp hd]
              exact ⟨v, mem_activeRelFinset.mpr ⟨hvL, hnz.2.1, hle⟩, rfl⟩
            · exact (Finset.notMem_empty _ hd).elim
          · dsimp only [sw] at hd; split_ifs at hd with hle
            · rw [Finset.mem_singleton.mp hd]
              exact ⟨u - v, mem_activeRelFinset.mpr ⟨huvL, hnz.2.2.1, hle⟩, rfl⟩
            · exact (Finset.notMem_empty _ hd).elim
      have hne_uv : unsignedDir u ≠ unsignedDir v := by
        rw [ne_eq, unsignedDir_eq_iff']; push Not; exact ⟨hnz.2.2.2.1, hnz.2.2.2.2.1⟩
      have hne_uw : unsignedDir u ≠ unsignedDir (u - v) := by
        rw [ne_eq, unsignedDir_eq_iff']; push Not; exact ⟨hnz.2.2.2.2.2.1, hnz.2.2.2.2.2.2.1⟩
      have hne_vw : unsignedDir v ≠ unsignedDir (u - v) := by
        rw [ne_eq, unsignedDir_eq_iff']; push Not
        exact ⟨hnz.2.2.2.2.2.2.2.1, hnz.2.2.2.2.2.2.2.2⟩
      have hdisj_uv : Disjoint su sv := by
        dsimp only [su, sv]; split_ifs <;> simp [hne_uv]
      have hdisj_w : Disjoint (su ∪ sv) sw := by
        rw [Finset.disjoint_union_left]
        exact ⟨by dsimp only [su, sw]; split_ifs <;> simp [hne_uw],
          by dsimp only [sv, sw]; split_ifs <;> simp [hne_vw]⟩
      have hcard_le : (unsignedActiveDirs h w).card ≤ 2 := by
        rw [hdirs_eq, Finset.card_union_of_disjoint hdisj_w,
          Finset.card_union_of_disjoint hdisj_uv]
        have hcu : su.card = if relDeg u ≤ h then 1 else 0 := by
          dsimp only [su]; split_ifs <;> simp
        have hcv : sv.card = if relDeg v ≤ h then 1 else 0 := by
          dsimp only [sv]; split_ifs <;> simp
        have hcw : sw.card = if relDeg (u - v) ≤ h then 1 else 0 := by
          dsimp only [sw]; split_ifs <;> simp
        rw [hcu, hcv, hcw]
        split_ifs <;> omega
      have hdef := defect_of_card_dirs_le_two hmin hcard_le
      rw [hdirs_eq, Finset.sum_union hdisj_w, Finset.sum_union hdisj_uv] at hdef
      have hsum_u : ∑ d ∈ su, multisetCount (h - dirDeg d) =
          if relDeg u ≤ h then multisetCount (h - relDeg u) else 0 := by
        dsimp only [su]; split_ifs <;> simp [dirDeg_unsignedDir huL]
      have hsum_v : ∑ d ∈ sv, multisetCount (h - dirDeg d) =
          if relDeg v ≤ h then multisetCount (h - relDeg v) else 0 := by
        dsimp only [sv]; split_ifs <;> simp [dirDeg_unsignedDir hvL]
      have hsum_w : ∑ d ∈ sw, multisetCount (h - dirDeg d) =
          if relDeg (u - v) ≤ h then multisetCount (h - relDeg (u - v)) else 0 := by
        dsimp only [sw]; split_ifs <;> simp [dirDeg_unsignedDir huvL]
      rw [hsum_u, hsum_v, hsum_w, hdu, hdv, hdsub] at hdef
      omega
  · rw [fourSet_normDiam (by omega) (by omega) hgcd]; exact hDle

private def checkCertList (h D₀ : ℕ) (cs : List BasisCert) : Bool :=
  cs.all (checkCert h D₀)

private def hasDefect (cs : List BasisCert) (d : ℕ) : Bool :=
  cs.any (fun c ↦ decide (c.d = d))

private def checkCandidates (h D₀ : ℕ) (cs : List BasisCert) : Bool :=
  let covered (d : ℕ) : Bool :=
    (decide (9 ≤ h) && decide (d = 17)) || hasDefect cs d
  let rank0Ok := covered 0
  let rank1Ok := (List.range (h + 1)).all fun r ↦
    if 2 ≤ r ∧ ¬ ((r - 1) * h + r ≤ D₀) then covered (mCount (h - r)) else true
  let rank2Ok := (List.range (h + 1)).all fun j₁ ↦
    (List.range (j₁ + 1)).all fun j₂ ↦
      if D₀ < (h - j₁) * (h - j₂) then
        covered (mCount j₁ + mCount j₂) &&
        (List.range (j₂ + 1)).all fun j₃ ↦
          let s := mCount j₁ + mCount j₂ + mCount j₃
          covered s &&
          (List.range (j₃ + 1)).all fun k ↦
            if mCount k ≤ s then covered (s - mCount k) else true
      else true
  let hsqOk := decide (h ^ 2 < 2 * D₀)
  let h3Ok := (List.range (h + 1)).all fun r ↦
    if D₀ < r * h then decide (2 * h < 3 * r) else true
  hsqOk && h3Ok && checkCertList h D₀ cs && rank0Ok && rank1Ok && rank2Ok

private lemma exists_of_covered {h D₀ d : ℕ} {cs : List BasisCert}
    (hcs : checkCertList h D₀ cs = true)
    (h17 : 9 ≤ h → rigidityDiam h ≤ D₀)
    (hcov : ((decide (9 ≤ h) && decide (d = 17)) || hasDefect cs d) = true) :
    ∃ B : Finset ℤ, B.card = 4 ∧ defect h B = d ∧ normDiam B ≤ D₀ := by
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hcov
  rcases hcov with ⟨h9, rfl⟩ | hmem
  · obtain ⟨hcard, _, _, _, hnd, hdef, _⟩ := prop_family h9
    exact ⟨uniformFamily h, hcard, hdef, hnd.le.trans (h17 h9)⟩
  · simp only [hasDefect, List.any_eq_true, decide_eq_true_eq] at hmem
    obtain ⟨c, hc_mem, rfl⟩ := hmem
    simp only [checkCertList, List.all_eq_true] at hcs
    exact sound_checkCert (hcs c hc_mem)

private lemma universalDiameter_le_of_checkCandidates {h D₀ : ℕ} {cs : List BasisCert}
    (hh : 2 ≤ h) (h17 : 9 ≤ h → rigidityDiam h ≤ D₀)
    (hok : checkCandidates h D₀ cs = true) :
    universalDiameter h 4 ≤ D₀ := by
  dsimp only [checkCandidates] at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨hsq, h3B⟩, hcs⟩, hrank0B⟩, hrank1B⟩, hrank2B⟩ := hok
  have h3 : ∀ r : ℕ, D₀ < r * h → 2 * h < 3 * r := fun r hr ↦ by
    by_cases hrh : r ≤ h
    · rw [List.all_eq_true] at h3B
      have h := h3B r (List.mem_range.mpr (by omega))
      simpa [hr] using h
    · omega
  refine replacement_le_universalDiameter hh fun A hA hnd_gt ↦ ?_
  obtain ⟨a, b, D, ha, hab, hbD, hgcd, _, hDnd, hcard_eq⟩ :=
    exists_normalized_fourSet_eq_card_nsmul A hA h
  have hD_gt : D₀ < D := hDnd ▸ hnd_gt
  have hfour : (fourSet a b D).card = 4 := fourSet_card ha hab hbD
  have hwrap : ∀ {B : Finset ℤ}, B.card = 4 → defect h B = defect h (fourSet a b D) →
      normDiam B ≤ D₀ →
      ∃ C : Finset ℤ, C.card = 4 ∧ (h • C).card = (h • A).card ∧ normDiam C ≤ D₀ :=
    fun {B} hc hdef hnd ↦ ⟨B, hc, by
      rw [card_nsmul_eq_sub_defect hc h, hdef, ← card_nsmul_eq_sub_defect hfour h, hcard_eq], hnd⟩
  have hrank_le : activeRank h (fourVec a b D) ≤ 2 := activeRank_fourVec_le_two hab h
  rcases (by omega : activeRank h (fourVec a b D) = 0 ∨
      activeRank h (fourVec a b D) = 1 ∨ activeRank h (fourVec a b D) = 2) with
      hrank0 | hrank1 | hrank2
  · have hdef0 : defect h (fourSet a b D) = 0 :=
      (defect_eq_zero_iff hfour h).mpr ((rank_le_one_card ha hab hbD).1 hrank0)
    obtain ⟨B, hBc, hBd, hBnd⟩ := exists_of_covered hcs h17 hrank0B
    exact hwrap hBc (hBd.trans hdef0.symm) hBnd
  · obtain ⟨r, hr2, hrh, hrcard⟩ := (rank_le_one_card ha hab hbD).2 hrank1
    have hdef_r : defect h (fourSet a b D) = multisetCount (h - r) :=
      (defect_eq_iff hfour (multisetCount_mono (Nat.sub_le h r))).mpr hrcard
    by_cases hprin : (r - 1) * h + r ≤ D₀
    · obtain ⟨hprim, hcardP, _, hdiamP, _, _, hdefP⟩ := principalSet_spec hh hr2 hrh
      exact hwrap hcardP (hdefP.trans hdef_r.symm)
        (by rw [normDiam_eq_diam_of_isPrimitive hprim, hdiamP]; exact hprin)
    · rw [List.all_eq_true] at hrank1B
      have hcov := hrank1B r (List.mem_range.mpr (by omega))
      simp only [hr2, hprin, not_false_eq_true, and_self, ↓reduceIte,
        mCount_eq_multisetCount] at hcov
      obtain ⟨B, hBc, hBd, hBnd⟩ := exists_of_covered hcs h17 hcov
      exact hwrap hBc (hBd.trans hdef_r.symm) hBnd
  · rcases large_defects_general ha hab hbD hgcd hrank2 hD_gt hsq h3 with
        ⟨_, j₁, j₂, hj₂₁, hj₁h, hprod, hdef2⟩ |
        ⟨_, j₁, j₂, j₃, hj₃₂, hj₂₁, hj₁h, hprod, T, hT, hdef3⟩
    · rw [List.all_eq_true] at hrank2B
      have h1 := hrank2B j₁ (List.mem_range.mpr (by omega))
      rw [List.all_eq_true] at h1
      have h2 := h1 j₂ (List.mem_range.mpr (by omega))
      simp only [hprod, ↓reduceIte, Bool.and_eq_true, mCount_eq_multisetCount] at h2
      obtain ⟨B, hBc, hBd, hBnd⟩ := exists_of_covered hcs h17 h2.1
      exact hwrap hBc (hBd.trans hdef2.symm) hBnd
    · rw [List.all_eq_true] at hrank2B
      have h1 := hrank2B j₁ (List.mem_range.mpr (by omega))
      rw [List.all_eq_true] at h1
      have h2 := h1 j₂ (List.mem_range.mpr (by omega))
      simp only [hprod, ↓reduceIte, Bool.and_eq_true] at h2
      have h3' := List.all_eq_true.mp h2.2 j₃ (List.mem_range.mpr (by omega))
      simp only [Bool.and_eq_true] at h3'
      rcases hT with rfl | ⟨k, hkj₃, rfl⟩
      · have hcov := h3'.1
        simp only [mCount_eq_multisetCount] at hcov
        obtain ⟨B, hBc, hBd, hBnd⟩ := exists_of_covered hcs h17 hcov
        exact hwrap hBc (hBd.trans (by omega)) hBnd
      · have hk := List.all_eq_true.mp h3'.2 k (List.mem_range.mpr (by omega))
        simp only [mCount_eq_multisetCount] at hk
        have hle_s : multisetCount k ≤
            multisetCount j₁ + multisetCount j₂ + multisetCount j₃ := by omega
        simp only [hle_s, ↓reduceIte] at hk
        obtain ⟨B, hBc, hBd, hBnd⟩ := exists_of_covered hcs h17 hk
        exact hwrap hBc (hBd.trans (by omega)) hBnd

private def certs2 : List BasisCert := [
  ⟨0, 1, 4, 6, -1, 2, -2, 1, -2, 2, 1, -1⟩
]
private def certs3 : List BasisCert := [
  ⟨0, 1, 7, 11, -2, 3, -2, 1, -2, 1, 3, -2⟩
]
private def certs4 : List BasisCert := [
  ⟨0, 1, 11, 15, 2, -3, 3, -2, 2, -1, -4, 3⟩,
  ⟨1, 1, 6, 15, -1, 3, -3, 1, -4, 3, 2, -1⟩,
  ⟨2, 1, 4, 15, 2, 1, -4, 1, -3, 4, -1, 0⟩,
  ⟨3, 1, 4, 13, 3, -1, -3, 1, 3, -4, 1, 0⟩
]
private def certs5 : List BasisCert := [
  ⟨0, 1, 16, 22, 3, -4, 3, -2, 3, -2, -4, 3⟩,
  ⟨1, 1, 9, 22, 2, 1, -5, 2, -3, 5, -3, 1⟩,
  ⟨2, 1, 5, 22, 1, 3, -5, 1, -4, 5, -1, 0⟩,
  ⟨3, 1, 5, 21, 4, -1, -4, 1, 4, -5, 1, 0⟩
]
private def certs6 : List BasisCert := [
  ⟨0, 1, 22, 28, 3, -4, 4, -3, 3, -2, -5, 4⟩,
  ⟨1, 1, 20, 28, 3, -4, 3, -2, 5, -4, -4, 3⟩,
  ⟨2, 1, 11, 28, -3, 5, -3, 1, -4, 1, 5, -2⟩,
  ⟨3, 2, 9, 26, 5, -4, -2, 1, 2, -5, 4, -1⟩,
  ⟨4, 1, 8, 28, -1, 4, -4, 1, -6, 4, 3, -1⟩,
  ⟨5, 1, 5, 28, 4, -5, 1, 0, 3, 2, -6, 1⟩,
  ⟨6, 1, 5, 26, 4, -5, 1, 0, 5, -1, -5, 1⟩
]
private def certs7 : List BasisCert := [
  ⟨0, 1, 29, 37, -4, 3, 5, -4, 4, -5, 4, -3⟩,
  ⟨1, 1, 23, 37, -2, 4, -5, 3, -6, 5, 3, -2⟩,
  ⟨2, 1, 11, 37, 6, -4, -3, 1, 2, 3, -7, 2⟩,
  ⟨3, 2, 14, 37, 5, -2, -5, 2, -1, 5, -6, 2⟩,
  ⟨4, 1, 14, 37, -3, 5, -3, 1, -4, -1, 8, -3⟩,
  ⟨5, 1, 31, 37, 0, -1, 6, -5, 6, -6, -1, 1⟩,
  ⟨6, 1, 6, 37, 5, -6, 1, 0, 6, -1, -6, 1⟩
]
private def certs8 : List BasisCert := [
  ⟨0, 1, 37, 45, 4, -5, 5, -4, 4, -3, -6, 5⟩,
  ⟨1, 1, 28, 45, -3, 5, -5, 3, -7, 6, 3, -2⟩,
  ⟨2, 1, 32, 45, 5, -6, 3, -2, 3, -1, -7, 5⟩,
  ⟨3, 1, 17, 44, 6, -3, -5, 2, 5, -7, 3, -1⟩,
  ⟨4, 1, 19, 45, 2, -5, 5, -2, 6, -2, -7, 3⟩,
  ⟨5, 1, 13, 45, 4, 1, -7, 2, -4, 7, -4, 1⟩,
  ⟨6, 3, 7, 44, 4, -7, 3, 0, 7, -3, -5, 1⟩,
  ⟨8, 1, 7, 45, 2, 4, -7, 1, -6, 7, -1, 0⟩,
  ⟨9, 1, 7, 44, 1, 5, -7, 1, -6, 7, -1, 0⟩,
  ⟨10, 1, 10, 45, -1, 5, -5, 1, -8, 5, 4, -1⟩,
  ⟨11, 1, 6, 45, 5, -6, 1, 0, 4, 3, -8, 1⟩,
  ⟨12, 1, 6, 43, 5, -6, 1, 0, -2, -5, 8, -1⟩
]
private def certs9 : List BasisCert := [
  ⟨0, 1, 46, 56, 5, -6, 5, -4, 5, -4, -6, 5⟩,
  ⟨1, 1, 44, 56, -5, 4, 5, -4, 7, -8, 4, -3⟩,
  ⟨2, 4, 37, 56, -6, 5, 4, -3, 1, -4, 8, -5⟩,
  ⟨3, 3, 20, 56, 7, -4, -5, 2, 5, -8, 4, -1⟩,
  ⟨4, 1, 33, 56, 5, -3, -5, 3, -4, 7, -7, 4⟩,
  ⟨5, 1, 13, 56, 7, -4, -4, 1, 2, 5, -9, 2⟩,
  ⟨6, 2, 21, 56, 3, -7, 6, -2, -5, 0, 8, -3⟩,
  ⟨8, 1, 21, 56, -5, 7, -3, 1, -5, 0, 8, -3⟩,
  ⟨9, 1, 9, 56, 7, -2, -6, 1, -1, 7, -7, 1⟩,
  ⟨10, 1, 22, 56, 5, -2, -5, 2, -3, 8, -8, 3⟩,
  ⟨11, 1, 16, 56, 5, 0, -7, 2, -5, 8, -4, 1⟩,
  ⟨12, 2, 9, 56, 6, -1, -6, 1, -1, 8, -8, 1⟩
]
private def certs10 : List BasisCert := [
  ⟨0, 1, 56, 66, 5, -6, 6, -5, 5, -4, -7, 6⟩,
  ⟨1, 1, 48, 66, -7, 6, 4, -3, 4, -6, 7, -5⟩,
  ⟨2, 1, 41, 66, -5, 7, -5, 3, -5, 2, 8, -5⟩,
  ⟨3, 5, 34, 65, -7, 5, 5, -3, -5, 8, -5, 2⟩,
  ⟨4, 1, 42, 66, 7, -6, -3, 2, -3, 6, -8, 5⟩,
  ⟨5, 1, 28, 66, -6, 2, 7, -3, 5, -8, 5, -2⟩,
  ⟨6, 1, 15, 66, 4, 3, -9, 2, -5, 9, -5, 1⟩,
  ⟨8, 1, 37, 66, 1, 3, -9, 5, -7, 8, -2, 1⟩,
  ⟨9, 4, 9, 66, 8, -3, -6, 1, 5, -9, 4, 0⟩,
  ⟨10, 1, 39, 66, 5, -3, -5, 3, -6, 9, -7, 4⟩,
  ⟨11, 1, 25, 66, 3, 2, -8, 3, -7, 9, -3, 1⟩,
  ⟨12, 4, 17, 66, 5, 1, -8, 2, -4, 9, -6, 1⟩,
  ⟨14, 2, 9, 66, 4, 3, -8, 1, -7, 9, -2, 0⟩,
  ⟨15, 1, 8, 66, 7, -8, 1, 0, -2, -6, 9, -1⟩,
  ⟨18, 2, 9, 60, 1, 6, -8, 1, 8, -3, -6, 1⟩,
  ⟨20, 1, 12, 66, -1, 6, -6, 1, -10, 6, 5, -1⟩,
  ⟨21, 1, 7, 66, 6, -7, 1, 0, 5, 4, -10, 1⟩,
  ⟨22, 1, 7, 64, 6, -7, 1, 0, -3, -6, 10, -1⟩
]
private def certs11 : List BasisCert := [
  ⟨0, 2, 69, 80, -6, 7, -6, 5, -5, 4, 8, -7⟩,
  ⟨1, 1, 58, 80, 4, -6, 7, -5, 9, -8, -4, 3⟩,
  ⟨2, 1, 62, 80, 7, -8, 4, -3, 4, -2, -9, 7⟩,
  ⟨3, 14, 55, 80, 6, -5, -6, 5, -1, 5, -10, 6⟩,
  ⟨4, 1, 47, 80, 7, -5, -5, 3, -6, 9, -7, 4⟩,
  ⟨5, 1, 31, 80, 8, -5, -5, 2, -3, 8, -8, 3⟩,
  ⟨6, 1, 15, 80, 9, -5, -5, 1, 5, -10, 6, -1⟩,
  ⟨8, 1, 56, 80, 7, -8, 3, -2, 3, 0, -10, 7⟩,
  ⟨9, 1, 24, 80, 3, -8, 7, -2, -7, 0, 10, -3⟩,
  ⟨10, 1, 34, 80, -6, 2, 7, -3, 7, -10, 5, -2⟩,
  ⟨11, 1, 18, 80, 5, 2, -9, 2, -6, 10, -5, 1⟩,
  ⟨12, 2, 22, 79, 7, -2, -7, 2, -3, 9, -8, 2⟩,
  ⟨14, 1, 36, 80, -1, -4, 9, -4, 9, -8, -2, 1⟩,
  ⟨15, 1, 11, 80, -1, 8, -8, 1, 9, -3, -7, 1⟩,
  ⟨18, 2, 9, 76, 7, -9, 2, 0, 9, -2, -8, 1⟩,
  ⟨20, 1, 9, 80, 7, 1, -9, 1, 8, -9, 1, 0⟩,
  ⟨21, 1, 30, 80, 5, 0, -8, 3, -8, 10, -3, 1⟩,
  ⟨22, 3, 11, 80, 7, -1, -7, 1, 8, -11, 3, 0⟩,
  ⟨23, 1, 9, 74, 1, 7, -9, 1, -8, 9, -1, 0⟩,
  ⟨24, 1, 8, 80, 7, -8, 1, 0, 9, 0, -10, 1⟩,
  ⟨26, 1, 9, 73, 8, -1, -8, 1, 8, -9, 1, 0⟩,
  ⟨29, 2, 9, 67, 8, -2, -7, 1, 1, 7, -9, 1⟩,
  ⟨30, 1, 8, 72, 7, -8, 1, 0, 8, 0, -9, 1⟩
]
private def certs12 : List BasisCert := [
  ⟨0, 1, 84, 99, -7, 6, 7, -6, 8, -9, 6, -5⟩,
  ⟨1, 1, 70, 99, 7, -5, -7, 5, -4, 7, -10, 7⟩,
  ⟨2, 1, 58, 99, 9, -7, -5, 3, 2, 3, -12, 7⟩,
  ⟨3, 4, 34, 99, -5, 10, -7, 2, -10, 7, 5, -2⟩,
  ⟨4, 1, 56, 99, 7, -4, -7, 4, -5, 9, -9, 5⟩,
  ⟨5, 1, 63, 99, 4, 0, -11, 7, -10, 9, 3, -2⟩,
  ⟨6, 2, 17, 99, -4, 10, -7, 1, -11, 7, 5, -1⟩,
  ⟨8, 1, 23, 99, 10, -7, -4, 1, -2, 9, -9, 2⟩,
  ⟨9, 2, 24, 99, 9, -3, -8, 2, -2, 9, -9, 2⟩,
  ⟨10, 1, 38, 99, -2, 7, -8, 3, -11, 8, 5, -2⟩,
  ⟨11, 1, 30, 99, -4, -3, 10, -3, 11, -9, -3, 1⟩,
  ⟨12, 3, 10, 99, 7, -10, 3, 0, -4, -7, 12, -1⟩,
  ⟨14, 1, 18, 99, -4, 9, -6, 1, -9, 0, 11, -2⟩,
  ⟨15, 1, 12, 99, -1, 9, -9, 1, 10, -3, -8, 1⟩,
  ⟨18, 2, 11, 94, 1, 8, -10, 1, 10, -3, -8, 1⟩,
  ⟨20, 1, 10, 99, 8, 1, -10, 1, 9, -10, 1, 0⟩,
  ⟨21, 1, 22, 99, 7, 0, -9, 2, -7, 11, -5, 1⟩,
  ⟨22, 7, 22, 99, 7, 0, -9, 2, -4, 11, -8, 1⟩,
  ⟨23, 1, 10, 92, 1, 8, -10, 1, -9, 10, -1, 0⟩,
  ⟨24, 1, 9, 99, 8, -9, 1, 0, 10, 0, -11, 1⟩,
  ⟨26, 1, 10, 91, 9, -1, -9, 1, 9, -10, 1, 0⟩,
  ⟨29, 6, 17, 82, 9, -8, -2, 1, 2, -9, 8, -1⟩,
  ⟨30, 1, 9, 90, 8, -9, 1, 0, 9, 0, -10, 1⟩
]
private def certs13 : List BasisCert := [
  ⟨0, 1, 87, 120, 7, -9, 7, -5, 6, -3, -11, 8⟩,
  ⟨1, 1, 76, 120, -5, 8, -8, 5, -8, 4, 11, -7⟩,
  ⟨2, 1, 74, 120, -8, 10, -5, 3, -3, -2, 13, -8⟩,
  ⟨3, 3, 52, 120, 9, -4, -9, 4, -1, 8, -12, 5⟩,
  ⟨4, 1, 53, 120, -8, 3, 9, -4, 7, -11, 7, -3⟩,
  ⟨5, 1, 19, 120, 11, -6, -6, 1, 4, 7, -13, 2⟩,
  ⟨6, 1, 37, 120, 11, -9, -3, 1, 3, -10, 10, -3⟩,
  ⟨8, 1, 50, 120, 7, -10, 5, -2, 7, 0, -12, 5⟩,
  ⟨9, 4, 13, 120, 11, -4, -8, 1, 2, 9, -12, 1⟩,
  ⟨10, 1, 26, 120, -6, 10, -5, 1, -7, -4, 14, -3⟩,
  ⟨11, 1, 22, 120, 7, 2, -11, 2, -7, 12, -6, 1⟩,
  ⟨12, 2, 26, 119, 9, -2, -9, 2, -3, 11, -10, 2⟩,
  ⟨14, 1, 55, 120, -1, -5, 11, -5, 11, -10, -2, 1⟩,
  ⟨15, 1, 13, 120, -1, 10, -10, 1, 11, -3, -9, 1⟩,
  ⟨18, 2, 11, 114, 9, -11, 2, 0, 11, -2, -10, 1⟩,
  ⟨20, 1, 11, 120, 9, 1, -11, 1, 10, -11, 1, 0⟩,
  ⟨21, 1, 108, 120, -1, 0, 10, -9, 12, -12, -1, 1⟩,
  ⟨22, 3, 13, 120, 9, -1, -9, 1, 10, -13, 3, 0⟩,
  ⟨23, 1, 11, 112, 1, 9, -11, 1, -10, 11, -1, 0⟩,
  ⟨24, 1, 10, 120, 9, -10, 1, 0, 11, 0, -12, 1⟩,
  ⟨26, 1, 11, 111, 10, -1, -10, 1, 10, -11, 1, 0⟩,
  ⟨29, 2, 11, 103, 10, -2, -9, 1, 1, 9, -11, 1⟩,
  ⟨30, 1, 10, 110, 9, -10, 1, 0, 10, 0, -11, 1⟩
]
private def certs14 : List BasisCert := [
  ⟨0, 1, 101, 143, 10, -8, -7, 5, -6, 9, -10, 7⟩,
  ⟨1, 1, 63, 143, -10, 5, 9, -4, 8, -12, 7, -3⟩,
  ⟨2, 1, 84, 143, 11, -9, -5, 3, -2, 7, -12, 7⟩,
  ⟨3, 1, 31, 142, 12, -5, -9, 2, 9, -13, 5, -1⟩,
  ⟨4, 1, 53, 143, 10, -5, -8, 3, -4, 11, -11, 4⟩,
  ⟨5, 1, 31, 143, -8, 12, -5, 1, -6, -5, 14, -3⟩,
  ⟨6, 1, 44, 143, 4, -11, 10, -3, -9, 0, 13, -4⟩,
  ⟨8, 1, 27, 143, 12, -8, -5, 1, -2, 11, -11, 2⟩,
  ⟨9, 2, 28, 143, 11, -3, -10, 2, -2, 11, -11, 2⟩,
  ⟨10, 1, 60, 143, -2, -5, 12, -5, 13, -9, -7, 3⟩,
  ⟨11, 2, 25, 143, -3, -7, 12, -2, 13, -9, -5, 1⟩,
  ⟨12, 7, 33, 143, 2, -11, 11, -2, 12, -11, -2, 1⟩,
  ⟨14, 1, 22, 143, -5, 11, -7, 1, -11, 0, 13, -2⟩,
  ⟨15, 1, 14, 143, -1, 11, -11, 1, 12, -3, -10, 1⟩,
  ⟨18, 2, 13, 136, 1, 10, -12, 1, 12, -3, -10, 1⟩,
  ⟨20, 1, 12, 143, 10, 1, -12, 1, 11, -12, 1, 0⟩,
  ⟨21, 1, 26, 143, 9, 0, -11, 2, -8, 13, -6, 1⟩,
  ⟨22, 3, 14, 143, 10, -1, -10, 1, 11, -14, 3, 0⟩,
  ⟨23, 1, 12, 134, 1, 10, -12, 1, -11, 12, -1, 0⟩,
  ⟨24, 1, 11, 143, 10, -11, 1, 0, 12, 0, -13, 1⟩,
  ⟨26, 1, 12, 133, 11, -1, -11, 1, 11, -12, 1, 0⟩,
  ⟨29, 8, 21, 122, 11, -10, -2, 1, 2, -11, 10, -1⟩,
  ⟨30, 1, 11, 132, 10, -11, 1, 0, 11, 0, -12, 1⟩
]
private def certs15 : List BasisCert := [
  ⟨0, 1, 104, 168, -11, 8, 8, -5, 3, -8, 13, -8⟩,
  ⟨1, 1, 74, 168, -11, 6, 9, -4, 10, -14, 7, -3⟩,
  ⟨2, 3, 35, 168, 5, 7, -15, 3, -9, 14, -6, 1⟩,
  ⟨3, 1, 60, 166, 11, -4, -11, 4, -1, 10, -14, 5⟩,
  ⟨4, 1, 47, 168, 12, -7, -7, 2, -5, 13, -11, 3⟩,
  ⟨5, 1, 23, 168, 13, -7, -7, 1, 4, 9, -15, 2⟩,
  ⟨6, 12, 67, 168, -10, 3, 12, -5, 3, -11, 12, -4⟩,
  ⟨8, 1, 155, 168, -2, 1, 13, -12, 13, -13, -1, 1⟩,
  ⟨9, 5, 36, 168, 3, -12, 11, -2, -11, 0, 14, -3⟩,
  ⟨10, 1, 20, 168, -4, 12, -9, 1, -15, 8, 8, -1⟩,
  ⟨11, 1, 18, 168, -3, 12, -10, 1, -14, 6, 9, -1⟩,
  ⟨12, 2, 30, 167, 11, -2, -11, 2, -3, 13, -12, 2⟩,
  ⟨14, 1, 36, 168, -8, 12, -5, 1, -11, 0, 14, -3⟩,
  ⟨15, 1, 15, 168, -1, 12, -12, 1, 13, -3, -11, 1⟩,
  ⟨18, 2, 13, 160, 11, -13, 2, 0, 13, -2, -12, 1⟩,
  ⟨20, 1, 13, 168, 11, 1, -13, 1, 12, -13, 1, 0⟩,
  ⟨21, 1, 154, 168, -1, 0, 12, -11, 14, -14, -1, 1⟩,
  ⟨22, 13, 25, 168, 11, -11, -1, 1, 10, 3, -15, 2⟩,
  ⟨23, 1, 13, 158, 1, 11, -13, 1, -12, 13, -1, 0⟩,
  ⟨24, 1, 12, 168, 11, -12, 1, 0, 13, 0, -14, 1⟩,
  ⟨26, 1, 13, 157, 12, -1, -12, 1, 12, -13, 1, 0⟩,
  ⟨29, 2, 13, 147, 12, -2, -11, 1, 1, 11, -13, 1⟩,
  ⟨30, 1, 12, 156, 11, -12, 1, 0, 12, 0, -13, 1⟩
]
private def certs16 : List BasisCert := [
  ⟨0, 1, 125, 195, -6, 10, -11, 7, -10, 5, 14, -9⟩,
  ⟨1, 1, 72, 195, -5, 12, -11, 4, -14, 9, 8, -3⟩,
  ⟨2, 1, 35, 195, 14, -5, -11, 2, -10, 15, -6, 1⟩,
  ⟨3, 7, 16, 193, 15, -7, -9, 1, 6, 9, -16, 1⟩,
  ⟨4, 1, 58, 195, -12, 5, 10, -3, 11, -16, 7, -2⟩,
  ⟨5, 1, 21, 195, 14, -6, -9, 1, -6, 15, -10, 1⟩,
  ⟨6, 3, 52, 195, 4, -13, 12, -3, -11, 0, 15, -4⟩,
  ⟨8, 1, 19, 195, 14, -5, -10, 1, -4, 14, -11, 1⟩,
  ⟨9, 2, 32, 195, 13, -3, -12, 2, -2, 13, -13, 2⟩,
  ⟨10, 1, 82, 195, 2, -9, 12, -5, 15, -11, -7, 3⟩,
  ⟨11, 1, 42, 195, 8, 3, -14, 3, -11, 15, -5, 1⟩,
  ⟨12, 11, 41, 195, 2, -13, 13, -2, -12, 1, 14, -3⟩,
  ⟨14, 1, 26, 195, -6, 13, -8, 1, -13, 0, 15, -2⟩,
  ⟨15, 1, 16, 195, -1, 13, -13, 1, 14, -3, -12, 1⟩,
  ⟨18, 2, 15, 186, 1, 12, -14, 1, 14, -3, -12, 1⟩,
  ⟨20, 1, 14, 195, 12, 1, -14, 1, 13, -14, 1, 0⟩,
  ⟨21, 1, 30, 195, 11, 0, -13, 2, -9, 15, -7, 1⟩,
  ⟨22, 3, 16, 195, 12, -1, -12, 1, 13, -16, 3, 0⟩,
  ⟨23, 1, 14, 184, 1, 12, -14, 1, -13, 14, -1, 0⟩,
  ⟨24, 1, 13, 195, 12, -13, 1, 0, 14, 0, -15, 1⟩,
  ⟨26, 1, 14, 183, 13, -1, -13, 1, 13, -14, 1, 0⟩,
  ⟨29, 41, 64, 170, -9, 2, 12, -5, -10, 14, -1, -3⟩,
  ⟨30, 1, 13, 182, 12, -13, 1, 0, 13, 0, -14, 1⟩
]

private lemma check2 : checkCandidates 2 6 certs2 = true := by decide
private lemma check3 : checkCandidates 3 11 certs3 = true := by decide
private lemma check4 : checkCandidates 4 15 certs4 = true := by decide
private lemma check5 : checkCandidates 5 22 certs5 = true := by decide
private lemma check6 : checkCandidates 6 28 certs6 = true := by decide
private lemma check7 : checkCandidates 7 37 certs7 = true := by decide
private lemma check8 : checkCandidates 8 45 certs8 = true := by decide
private lemma check9 : checkCandidates 9 56 certs9 = true := by decide
private lemma check10 : checkCandidates 10 66 certs10 = true := by decide
private lemma check11 : checkCandidates 11 80 certs11 = true := by decide
private lemma check12 : checkCandidates 12 99 certs12 = true := by decide
private lemma check13 : checkCandidates 13 120 certs13 = true := by decide
private lemma check14 : checkCandidates 14 143 certs14 = true := by decide
private lemma check15 : checkCandidates 15 168 certs15 = true := by decide
private lemma check16 : checkCandidates 16 195 certs16 = true := by decide

/-- Upper bound for `universalDiameter h 4` across the finite range `2 ≤ h ≤ 16`:
`universalDiameter h 4 ≤ maxRulerDiam h` for `2 ≤ h ≤ 10`, and
`universalDiameter h 4 ≤ rigidityDiam h` for `11 ≤ h ≤ 16`. -/
theorem universalDiameter_le_target_of_le_sixteen {h : ℕ} (hh : 2 ≤ h) (hh16 : h ≤ 16) :
    universalDiameter h 4 ≤ if h ≤ 10 then maxRulerDiam h else rigidityDiam h := by
  have hcases : h = 2 ∨ h = 3 ∨ h = 4 ∨ h = 5 ∨ h = 6 ∨ h = 7 ∨ h = 8 ∨ h = 9 ∨
      h = 10 ∨ h = 11 ∨ h = 12 ∨ h = 13 ∨ h = 14 ∨ h = 15 ∨ h = 16 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact universalDiameter_le_of_checkCandidates (by omega) (by decide) check2
  · exact universalDiameter_le_of_checkCandidates (by omega) (by decide) check3
  · exact universalDiameter_le_of_checkCandidates (by omega) (by decide) check4
  · exact universalDiameter_le_of_checkCandidates (by omega) (by decide) check5
  · exact universalDiameter_le_of_checkCandidates (by omega) (by decide) check6
  · exact universalDiameter_le_of_checkCandidates (by omega) (by decide) check7
  · exact universalDiameter_le_of_checkCandidates (by omega) (by decide) check8
  · exact universalDiameter_le_of_checkCandidates (by omega) (by decide) check9
  · exact universalDiameter_le_of_checkCandidates (by omega) (by decide) check10
  · exact universalDiameter_le_of_checkCandidates (by omega) (by decide) check11
  · exact universalDiameter_le_of_checkCandidates (by omega) (by decide) check12
  · exact universalDiameter_le_of_checkCandidates (by omega) (by decide) check13
  · exact universalDiameter_le_of_checkCandidates (by omega) (by decide) check14
  · exact universalDiameter_le_of_checkCandidates (by omega) (by decide) check15
  · exact universalDiameter_le_of_checkCandidates (by omega) (by decide) check16

end BasisCertificates

end Papers.arxiv_2610_02216

end
