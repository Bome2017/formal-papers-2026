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
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Uniform Short Realizations of One, Two, and Three Basic Defects

Constructs uniform primitive four-element families of diameter strictly below `rigidityDiam h`
realizing every sum of up to three basic defects in `{1, 4, 10, 20}` for all `h ≥ 17`, together
with a reusable parametric analysis of the three-direction family
`{0, b - α, b, r₁ * b - (r₁ + α - r₂) * (b - α)}` under standard Lean axioms.

## Main declarations

* `twoDefectSet`, `twoDefectSet_def`: the two-pair construction `{0, 1, q, q + m}` realizing
  `multisetCountInt j₁ + multisetCountInt j₂`.
* `lemma_two_defects`: primitivity, cardinality, normalization, exact defect, and diameter bounds
  `2 * diam A ≤ h ^ 2 + 4 * h + 1` and `diam A < rigidityDiam h`.
* `threeAlpha`, `threeAlpha_def`, `threeFamilySet`, `threeFamilySet_def`: offset parameter `α`
  coprime to `b` and parametric four-point three-direction family.
* `threeFamily_activeList_and_defect`: complete active-relation list, relation degrees, triangle
  heights, and exact defect identity for `threeFamilySet r₁ r₂ b α`.
* `threeDefectSet`, `threeDefectSet_def`: specialization of `threeFamilySet` at `α = threeAlpha r₃`.
* `lemma_three_defects`: primitivity, cardinality, normalization, exact defect
  `multisetCount (h - r₁) + multisetCount (h - r₂) + multisetCount (h - r₃)`, and diameter bounds
  `4 * diam A ≤ 3 * h ^ 2 + 16` and `diam A < rigidityDiam h`.

## Source correspondence

* `short_realizations.tex`: `\label{sec:short_realizations}`, `\label{eq:three_S}`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Pointwise

namespace Papers.arxiv_2610_02216

/-! ### Shared Relation-Lattice Helpers -/

section SharedHelpers

private lemma mem_relLattice_fourVec_iff' {a b D : ℕ} {z : Fin 4 → ℤ} :
    z ∈ relLattice (fourVec a b D) ↔
      z 0 + z 1 + z 2 + z 3 = 0 ∧ z 1 * a + z 2 * b + z 3 * D = 0 := by
  rw [mem_relLattice_iff, Fin.sum_univ_four, Fin.sum_univ_four,
    fourVec_zero, fourVec_one, fourVec_two, fourVec_three]; ring_nf

private lemma inf'_triple (x y z : Fin 4 → ℤ) (i : Fin 4) :
    ({x, y, z} : Finset (Fin 4 → ℤ)).inf' ⟨x, by simp⟩ (fun s ↦ s i) =
      min (x i) (min (y i) (z i)) :=
  le_antisymm (le_min (Finset.inf'_le _ (by simp))
      (le_min (Finset.inf'_le _ (by simp)) (Finset.inf'_le _ (by simp))))
    (Finset.le_inf' ⟨x, by simp⟩ _ fun s hs ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl | rfl <;>
        first | exact min_le_left _ _ | exact min_le_of_right_le (min_le_left _ _) |
          exact min_le_of_right_le (min_le_right _ _))

private lemma neg_mem_activeRelFinset' {h : ℕ} {v z : Fin 4 → ℤ}
    (hz : z ∈ activeRelFinset h v) : -z ∈ activeRelFinset h v := by
  obtain ⟨hzL, hz0, hdeg⟩ := mem_activeRelFinset.mp hz
  exact mem_activeRelFinset.mpr ⟨(relLattice v).neg_mem hzL, neg_ne_zero.mpr hz0,
    (relDeg_neg (mem_relLattice_iff.mp hzL).1).symm ▸ hdeg⟩

private lemma unsignedDir_neg' (z : Fin 4 → ℤ) : unsignedDir (-z) = unsignedDir z := by
  rw [unsignedDir_def, unsignedDir_def, neg_neg, Finset.pair_comm]

private lemma six_set_swap {α : Type*} [DecidableEq α] (a b c d e f : α) :
    ({a, b, c, d, e, f} : Finset α) = {c, d, a, b, e, f} := by
  ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor <;> (rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp)

end SharedHelpers

/-! ### One or Two Basic Defects -/

section TwoDefects

/-- Four-element family `A = {0, 1, q, q + m}` realizing `multisetCountInt j₁ +
multisetCountInt j₂`. -/
def twoDefectSet (h : ℕ) (j₁ j₂ : ℤ) : Finset ℤ :=
  let m : ℕ := ((h : ℤ) - j₁ - 1).toNat
  let ℓ : ℕ := m / 2
  let q : ℕ := ((m : ℤ) * ((h : ℤ) - (ℓ : ℤ)) + (ℓ : ℤ) - j₂).toNat
  fourSet 1 q (q + m)

/-- Definitional unfolding of `twoDefectSet`. -/
theorem twoDefectSet_def (h : ℕ) (j₁ j₂ : ℤ) :
    twoDefectSet h j₁ j₂ =
      let m : ℕ := ((h : ℤ) - j₁ - 1).toNat
      let ℓ : ℕ := m / 2
      let q : ℕ := ((m : ℤ) * ((h : ℤ) - (ℓ : ℤ)) + (ℓ : ℤ) - j₂).toNat
      fourSet 1 q (q + m) := rfl

private lemma twoDefect_rel_param {q m : ℕ} {z : Fin 4 → ℤ}
    (hz : z ∈ relLattice (fourVec 1 q (q + m))) {s k : ℤ} (hs : z 2 + z 3 = s) (hk : -z 3 = k) :
    z = ![((q : ℤ) * s - (m : ℤ) * k) - s, -((q : ℤ) * s - (m : ℤ) * k), s + k, -k] := by
  obtain ⟨hsum, hdot⟩ := mem_relLattice_fourVec_iff'.mp hz
  push_cast at hdot; subst hs; subst hk
  have : z 1 = -((q : ℤ) * (z 2 + z 3) - (m : ℤ) * (-z 3)) := by linarith
  ext i; fin_cases i <;> dsimp <;> linarith

private lemma twoDefect_rel_of_sum_zero {q m : ℕ} {z : Fin 4 → ℤ}
    (hz : z ∈ relLattice (fourVec 1 q (q + m))) (hs0 : z 2 + z 3 = 0) :
    z = (-z 3) • ![-(m : ℤ), (m : ℤ), 1, -1] := by
  have hp := twoDefect_rel_param hz hs0 rfl
  ext i; rw [hp]; fin_cases i <;> dsimp <;> ring

private lemma twoDefect_relDeg_eq {s k e : ℤ} (hs : 1 ≤ s) (hk : 0 ≤ k) :
    (relDeg ![e - s, -e, s + k, -k] : ℤ) = s + k + max 0 (max (-e) (e - s)) := by
  rw [relDeg_def, Fin.sum_univ_four]
  simp only [posPart_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; omega

private lemma twoDefect_pos_s_analysis {h m ℓ q : ℕ} {j₁ j₂ : ℤ} (hh : 17 ≤ h)
    (hj₁ : -1 ≤ j₁ ∧ j₁ ≤ 3) (hj₂ : -1 ≤ j₂ ∧ j₂ ≤ 3)
    (hm_eq : (m : ℤ) = (h : ℤ) - j₁ - 1) (hℓ_eq : ℓ = m / 2)
    (hq_eq : (q : ℤ) = (m : ℤ) * ((h : ℤ) - (ℓ : ℤ)) + (ℓ : ℤ) - j₂)
    {z : Fin 4 → ℤ} (hzL : z ∈ relLattice (fourVec 1 q (q + m))) (hs : 1 ≤ z 2 + z 3) :
    h < 2 * relDeg z ∧
      (relDeg z ≤ h → 0 ≤ j₂ ∧
        z = ![(ℓ : ℤ) - j₂ - 1, -((ℓ : ℤ) - j₂), 1 + ((h : ℤ) - (ℓ : ℤ)),
          -((h : ℤ) - (ℓ : ℤ))]) := by
  set s : ℤ := z 2 + z 3; set k : ℤ := -z 3; set e : ℤ := (q : ℤ) * s - (m : ℤ) * k
  have hz_eq : z = ![e - s, -e, s + k, -k] := twoDefect_rel_param hzL rfl rfl
  have hm_ge : 13 ≤ m := by omega
  have hℓ_ge : 6 ≤ ℓ := by omega
  have hq_gt_h : (h : ℤ) < (q : ℤ) := by
    have := mul_le_mul_of_nonneg_right (by omega : (13 : ℤ) ≤ m) (by omega : 0 ≤ (h : ℤ) - ℓ)
    have : (h : ℤ) ≤ 2 * ((h : ℤ) - (ℓ : ℤ)) := by omega
    linarith
  have hkey : (m : ℤ) * (h : ℤ) < 2 * ((q : ℤ) + (m : ℤ) - 1) := by
    set p : ℤ := (m : ℤ) - 2 * (ℓ : ℤ)
    have : p ≤ 1 := by omega
    have hid : 2 * ((q : ℤ) + (m : ℤ) - 1) - (m : ℤ) * (h : ℤ) =
        (m : ℤ) * (j₁ + 4 + p) - p - 2 * j₂ - 2 := by
      rw [hq_eq]
      calc _ = (m : ℤ) * ((h : ℤ) - 2 * ℓ + 2) + 2 * ℓ - 2 * j₂ - 2 := by ring
        _ = (m : ℤ) * (((m : ℤ) + j₁ + 1) - ((m : ℤ) - p) + 2) + ((m : ℤ) - p) - 2 * j₂ - 2 := by
            rw [show (h : ℤ) = (m : ℤ) + j₁ + 1 by omega, show 2 * (ℓ : ℤ) = (m : ℤ) - p by omega]
        _ = (m : ℤ) * (j₁ + 4 + p) - p - 2 * j₂ - 2 := by ring
    have := mul_le_mul (by omega : (13 : ℤ) ≤ m) (by omega : 3 ≤ j₁ + 4 + p) (by omega) (by omega)
    linarith
  by_cases hk : k < 0
  · have := le_mul_of_one_le_right (by omega : (0 : ℤ) ≤ q) hs
    have := le_mul_of_one_le_right (by omega : (0 : ℤ) ≤ m) (by omega : 1 ≤ -k)
    have he_ge : (q : ℤ) + m ≤ e := by dsimp only [e]; linarith
    have hsum := sum_negPart_eq_relDeg (mem_relLattice_iff.mp hzL).1
    rw [Fin.sum_univ_four] at hsum
    have h1 : negPart z 1 ≤ relDeg z := by omega
    rw [negPart_def, show z 1 = -e by rw [hz_eq]; rfl] at h1
    exact ⟨by omega, fun _ ↦ by omega⟩
  · push Not at hk
    have hmul : ((q : ℤ) + m - 1) * s ≤ (m : ℤ) * (relDeg z : ℤ) := by
      set δ : ℤ := max 0 (max (-e) (e - s))
      rw [hz_eq, twoDefect_relDeg_eq hs hk]
      have hid : (m : ℤ) * (s + k + δ) - ((q : ℤ) + m - 1) * s = (m : ℤ) * δ - (e - s) := by
        dsimp only [e]; ring
      rcases le_or_gt e s with hes | hes
      · have := mul_nonneg (by omega : (0 : ℤ) ≤ m) (le_max_left 0 (max (-e) (e - s))); linarith
      · have := le_trans (le_mul_of_one_le_left (by linarith) (by omega : (1 : ℤ) ≤ m))
          (mul_le_mul_of_nonneg_left (le_trans (le_max_right _ _) (le_max_right _ _) : e - s ≤ δ)
            (by omega))
        linarith
    have hmin : h < 2 * relDeg z := by
      have := le_mul_of_one_le_right (by omega : (0 : ℤ) ≤ q + m - 1) hs
      have := lt_of_mul_lt_mul_left (by linarith : (m : ℤ) * h < (m : ℤ) * (2 * relDeg z))
        (by omega : (0 : ℤ) ≤ m)
      omega
    refine ⟨hmin, fun hdeg_le ↦ ?_⟩
    have hs1 : s = 1 := by
      by_contra hne
      have h2 : 2 * ((q : ℤ) + m - 1) ≤ ((q : ℤ) + m - 1) * s := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_left (by omega) (by omega)
      have := mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hdeg_le) (by omega : (0 : ℤ) ≤ m)
      linarith
    set L : ℤ := (h : ℤ) - (ℓ : ℤ)
    have he_L : e = (m : ℤ) * (L - k) + (ℓ : ℤ) - j₂ := by
      dsimp only [e, L]; rw [hs1, mul_one, hq_eq]; ring
    have hdeg_eq : (relDeg z : ℤ) = 1 + k + max 0 (max (-e) (e - 1)) := by
      rw [hz_eq, hs1]; exact twoDefect_relDeg_eq (by omega) hk
    rcases lt_trichotomy k L with hklt | hkeq | hkgt
    · have := le_mul_of_one_le_right (by omega : (0 : ℤ) ≤ m) (by omega : 1 ≤ L - k)
      have := le_mul_of_one_le_right (by omega : (0 : ℤ) ≤ m - 1) (by omega : 1 ≤ L - k)
      rw [show max 0 (max (-e) (e - 1)) = e - 1 by omega, he_L] at hdeg_eq
      have : (relDeg z : ℤ) = (h : ℤ) - j₂ + ((m : ℤ) - 1) * (L - k) := by
        rw [hdeg_eq]; dsimp only [L]; ring
      omega
    · have he_val : e = (ℓ : ℤ) - j₂ := by rw [he_L, hkeq, sub_self, mul_zero, zero_add]
      rw [show max 0 (max (-e) (e - 1)) = e - 1 by omega, he_val, hkeq] at hdeg_eq
      exact ⟨by omega, by rw [hz_eq, hs1, hkeq, he_val]⟩
    · have := le_mul_of_one_le_right (by omega : (0 : ℤ) ≤ m) (by omega : 1 ≤ k - L)
      have := le_mul_of_one_le_right (by omega : (0 : ℤ) ≤ m + 1) (by omega : 1 ≤ k - L)
      have : (m : ℤ) * (L - k) = -((m : ℤ) * (k - L)) := by ring
      have : (2 : ℤ) * ℓ ≤ m := by omega
      have he_lt : e < 0 := by linarith
      rw [show max 0 (max (-e) (e - 1)) = -e by omega, he_L] at hdeg_eq
      have : (relDeg z : ℤ) = 1 + (h : ℤ) - 2 * ℓ + ((m : ℤ) + 1) * (k - L) + j₂ := by
        rw [hdeg_eq]; dsimp only [L]; ring
      omega

private lemma twoDefect_active_defect {h m ℓ q : ℕ} {j₁ j₂ : ℤ} (hh : 17 ≤ h)
    (hj₁ : -1 ≤ j₁ ∧ j₁ ≤ 3) (hj₂ : -1 ≤ j₂ ∧ j₂ ≤ 3)
    (hm_eq : (m : ℤ) = (h : ℤ) - j₁ - 1) (hℓ_eq : ℓ = m / 2)
    (hq_eq : (q : ℤ) = (m : ℤ) * ((h : ℤ) - (ℓ : ℤ)) + (ℓ : ℤ) - j₂) :
    defect h (fourSet 1 q (q + m)) = multisetCountInt j₁ + multisetCountInt j₂ := by
  let v := fourVec 1 q (q + m)
  let u₁ : Fin 4 → ℤ := ![-(m : ℤ), (m : ℤ), 1, -1]
  let u₂ : Fin 4 → ℤ :=
    ![(ℓ : ℤ) - j₂ - 1, -((ℓ : ℤ) - j₂), 1 + ((h : ℤ) - (ℓ : ℤ)), -((h : ℤ) - (ℓ : ℤ))]
  have hu₁L : u₁ ∈ relLattice v := mem_relLattice_fourVec_iff'.mpr
    (by dsimp [u₁]; exact ⟨by ring, by ring⟩)
  have hu₂L : u₂ ∈ relLattice v := mem_relLattice_fourVec_iff'.mpr
    (by dsimp [u₂]; exact ⟨by ring, by rw [hq_eq]; ring⟩)
  have hu₁_deg : relDeg u₁ = m + 1 := by
    rw [relDeg_def, Fin.sum_univ_four]
    simp only [u₁, posPart_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; omega
  have hu₂_deg : (relDeg u₂ : ℤ) = (h : ℤ) - j₂ := by
    rw [relDeg_def, Fin.sum_univ_four]
    simp only [u₂, posPart_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; omega
  have hmin : ∀ z ∈ relLattice v, z ≠ 0 → h < 2 * relDeg z := fun z hzL hz0 ↦ by
    rcases lt_trichotomy (z 2 + z 3) 0 with _ | hs0 | _
    · have hlt := (twoDefect_pos_s_analysis hh hj₁ hj₂ hm_eq hℓ_eq hq_eq
        ((relLattice v).neg_mem hzL) (by simp; omega)).1
      rwa [relDeg_neg (mem_relLattice_iff.mp hzL).1] at hlt
    · have hz_eq := twoDefect_rel_of_sum_zero hzL hs0
      have hk1 : 1 ≤ (-z 3).natAbs := Int.natAbs_pos.mpr fun h0 ↦ hz0 (by rw [hz_eq, h0, zero_smul])
      rw [hz_eq, relDeg_smul (-z 3) (mem_relLattice_iff.mp hu₁L).1, hu₁_deg]
      have := Nat.le_mul_of_pos_left (m + 1) hk1; omega
    · exact (twoDefect_pos_s_analysis hh hj₁ hj₂ hm_eq hℓ_eq hq_eq hzL (by omega)).1
  have hclass : ∀ z ∈ activeRelFinset h v,
      (0 ≤ j₁ ∧ unsignedDir z = unsignedDir u₁) ∨ (0 ≤ j₂ ∧ unsignedDir z = unsignedDir u₂) := by
    intro z hz; obtain ⟨hzL, hz0, hdeg⟩ := mem_activeRelFinset.mp hz
    rcases lt_trichotomy (z 2 + z 3) 0 with _ | hs0 | _
    · have hndeg : relDeg (-z) ≤ h := by rwa [relDeg_neg (mem_relLattice_iff.mp hzL).1]
      obtain ⟨hj₂0, hnz_eq⟩ := (twoDefect_pos_s_analysis hh hj₁ hj₂ hm_eq hℓ_eq hq_eq
        ((relLattice v).neg_mem hzL) (by simp; omega)).2 hndeg
      exact Or.inr ⟨hj₂0, by rw [← unsignedDir_neg' z, hnz_eq]⟩
    · have hz_eq := twoDefect_rel_of_sum_zero hzL hs0
      have hkpos : 1 ≤ (-z 3).natAbs :=
        Int.natAbs_pos.mpr fun h0 ↦ hz0 (by rw [hz_eq, h0, zero_smul])
      rw [hz_eq, relDeg_smul (-z 3) (mem_relLattice_iff.mp hu₁L).1, hu₁_deg] at hdeg
      have hk1 : (-z 3).natAbs = 1 := by
        by_contra hne; have := Nat.mul_le_mul_right (m + 1) (by omega : 2 ≤ (-z 3).natAbs); omega
      rw [hk1, one_mul] at hdeg; refine Or.inl ⟨by omega, ?_⟩
      rcases Int.natAbs_eq_iff.mp hk1 with h1 | h1
      · rw [hz_eq, h1, Nat.cast_one, one_smul]
      · rw [hz_eq, h1, Nat.cast_one, neg_one_smul, unsignedDir_neg']
    · obtain ⟨hj₂0, hz_eq⟩ :=
        (twoDefect_pos_s_analysis hh hj₁ hj₂ hm_eq hℓ_eq hq_eq hzL (by omega)).2 hdeg
      exact Or.inr ⟨hj₂0, by rw [hz_eq]⟩
  have hne_dir : unsignedDir u₁ ≠ unsignedDir u₂ := fun heq ↦ by
    rw [unsignedDir_def, unsignedDir_def] at heq
    have hm : u₁ ∈ ({u₂, -u₂} : Finset (Fin 4 → ℤ)) := heq ▸ Finset.mem_insert_self u₁ {-u₁}
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h1 | h1 <;>
      · have h2 := congrFun h1 2; have h3 := congrFun h1 3; dsimp [u₁, u₂] at h2 h3; omega
  let S₁ : Finset (Finset (Fin 4 → ℤ)) := if 0 ≤ j₁ then {unsignedDir u₁} else ∅
  let S₂ : Finset (Finset (Fin 4 → ℤ)) := if 0 ≤ j₂ then {unsignedDir u₂} else ∅
  have hmemS₁ : ∀ d, d ∈ S₁ ↔ 0 ≤ j₁ ∧ d = unsignedDir u₁ := fun d ↦ by
    dsimp only [S₁]; split_ifs with h1 <;> simp [h1]
  have hmemS₂ : ∀ d, d ∈ S₂ ↔ 0 ≤ j₂ ∧ d = unsignedDir u₂ := fun d ↦ by
    dsimp only [S₂]; split_ifs with h2 <;> simp [h2]
  have hdirs : unsignedActiveDirs h v = S₁ ∪ S₂ := by
    ext d; rw [mem_unsignedActiveDirs, Finset.mem_union, hmemS₁, hmemS₂]
    refine ⟨fun ⟨z, hz, hd⟩ ↦ hd ▸ hclass z hz, ?_⟩
    rintro (⟨h1, rfl⟩ | ⟨h2, rfl⟩)
    · exact ⟨u₁, mem_activeRelFinset.mpr
        ⟨hu₁L, fun h0 ↦ by have := congrFun h0 2; simp [u₁] at this, by omega⟩, rfl⟩
    · exact ⟨u₂, mem_activeRelFinset.mpr
        ⟨hu₂L, fun h0 ↦ by have := congrFun h0 2; simp [u₂] at this; omega, by omega⟩, rfl⟩
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun d hd1 hd2 ↦
    hne_dir (((hmemS₁ d).mp hd1).2.symm.trans ((hmemS₂ d).mp hd2).2)
  have hcard : (unsignedActiveDirs h v).card ≤ 2 := by
    rw [hdirs, Finset.card_union_of_disjoint hdisj]
    have : S₁.card ≤ 1 := by dsimp only [S₁]; split_ifs <;> simp
    have : S₂.card ≤ 1 := by dsimp only [S₂]; split_ifs <;> simp
    omega
  rw [defect_of_card_dirs_le_two hmin hcard, hdirs, Finset.sum_union hdisj]; congr 1
  · dsimp only [S₁]; split_ifs with h1
    · rw [Finset.sum_singleton, dirDeg_unsignedDir hu₁L, hu₁_deg, multisetCountInt_of_nonneg h1]
      congr 1; omega
    · rw [Finset.sum_empty, multisetCountInt_of_neg (by omega)]
  · dsimp only [S₂]; split_ifs with h2
    · rw [Finset.sum_singleton, dirDeg_unsignedDir hu₂L, multisetCountInt_of_nonneg h2]
      congr 1; omega
    · rw [Finset.sum_empty, multisetCountInt_of_neg (by omega)]

/-- Lemma: for every `h ≥ 17` and `j₁, j₂ ∈ {-1, 0, 1, 2, 3}`,
`twoDefectSet h j₁ j₂` is a normalized, primitive four-element set with defect
`multisetCountInt j₁ + multisetCountInt j₂` and diameter satisfying
`2 * diam A ≤ h ^ 2 + 4 * h + 1` and `diam A < rigidityDiam h`. -/
theorem lemma_two_defects {h : ℕ} (hh : 17 ≤ h) {j₁ j₂ : ℤ}
    (hj₁ : -1 ≤ j₁ ∧ j₁ ≤ 3) (hj₂ : -1 ≤ j₂ ∧ j₂ ≤ 3) :
    IsPrimitive (twoDefectSet h j₁ j₂) ∧
    (twoDefectSet h j₁ j₂).card = 4 ∧
    (twoDefectSet h j₁ j₂).IsNormalized ∧
    defect h (twoDefectSet h j₁ j₂) = multisetCountInt j₁ + multisetCountInt j₂ ∧
    2 * diam (twoDefectSet h j₁ j₂) ≤ h ^ 2 + 4 * h + 1 ∧
    diam (twoDefectSet h j₁ j₂) < rigidityDiam h := by
  rw [twoDefectSet_def]; dsimp only
  set m : ℕ := ((h : ℤ) - j₁ - 1).toNat; set ℓ : ℕ := m / 2
  set q : ℕ := ((m : ℤ) * ((h : ℤ) - (ℓ : ℤ)) + (ℓ : ℤ) - j₂).toNat
  have hm_eq : (m : ℤ) = (h : ℤ) - j₁ - 1 := Int.toNat_of_nonneg (by omega)
  have hq_ge := mul_le_mul (by omega : (13 : ℤ) ≤ m) (by omega : 9 ≤ (h : ℤ) - ℓ)
    (by omega) (by omega)
  have hq_eq : (q : ℤ) = (m : ℤ) * ((h : ℤ) - (ℓ : ℤ)) + (ℓ : ℤ) - j₂ :=
    Int.toNat_of_nonneg (by linarith)
  have hnorm : (fourSet 1 q (q + m)).IsNormalized := fourSet_isNormalized (by simp)
  have hdiam : diam (fourSet 1 q (q + m)) = q + m := fourSet_diam (by omega) (by omega)
  have h2diam : 2 * (q + m) ≤ h ^ 2 + 4 * h + 1 := by
    have : (q : ℤ) + m ≤ (m : ℤ) * (h + 1) - ((m : ℤ) - 1) * ℓ + 1 := by rw [hq_eq]; linarith
    have := mul_le_mul_of_nonneg_left (by omega : (m : ℤ) - 1 ≤ 2 * ℓ) (by omega : (0 : ℤ) ≤ m - 1)
    have : 0 ≤ ((h : ℤ) - m) ^ 2 + 4 * ((h : ℤ) - m) := add_nonneg (sq_nonneg _) (by omega)
    have : ((h : ℤ) ^ 2 + 4 * h + 1) -
        (2 * ((m : ℤ) * (h + 1)) - ((m : ℤ) - 1) * ((m : ℤ) - 1) + 2) =
        ((h : ℤ) - m) ^ 2 + 4 * ((h : ℤ) - m) := by ring
    exact_mod_cast (by linarith : (2 : ℤ) * ((q : ℤ) + m) ≤ (h : ℤ) ^ 2 + 4 * h + 1)
  have hlt_rig : q + m < rigidityDiam h := by
    rw [rigidityDiam_def]
    have hZ : (h : ℤ) ^ 2 + 4 * h + 1 < 2 * (((h - 3 : ℕ) : ℤ) * ((h - 1 : ℕ) : ℤ)) := by
      rw [show ((h - 3 : ℕ) : ℤ) = (h : ℤ) - 3 by omega,
        show ((h - 1 : ℕ) : ℤ) = (h : ℤ) - 1 by omega]
      have := mul_le_mul_of_nonneg_right (by omega : (5 : ℤ) ≤ h - 12) (by omega : (0 : ℤ) ≤ h)
      linarith
    have : h ^ 2 + 4 * h + 1 < 2 * ((h - 3) * (h - 1)) := by exact_mod_cast hZ
    omega
  exact ⟨isPrimitive_of_isNormalized hnorm, fourSet_card (by omega) (by omega) (by omega), hnorm,
    twoDefect_active_defect hh hj₁ hj₂ hm_eq rfl hq_eq,
    by rw [hdiam]; exact h2diam, by rw [hdiam]; exact hlt_rig⟩

end TwoDefects

/-! ### Parametric Three-Direction Family -/

section ParametricThreeFamily

/-- Offset parameter `α` chosen coprime to `b` near `b / 2`. -/
def threeAlpha (b : ℕ) : ℕ :=
  if b % 2 = 1 then (b - 1) / 2 else if b % 4 = 0 then b / 2 - 1 else b / 2 - 2

/-- Definitional unfolding of `threeAlpha`. -/
theorem threeAlpha_def (b : ℕ) :
    threeAlpha b =
      if b % 2 = 1 then (b - 1) / 2 else if b % 4 = 0 then b / 2 - 1 else b / 2 - 2 := rfl

/-- Parametric four-element three-direction family `{0, b - α, b, r₁ * b - β * (b - α)}`
with `β = r₁ + α - r₂`. -/
def threeFamilySet (r₁ r₂ b α : ℕ) : Finset ℤ :=
  fourSet (b - α) b (r₁ * b - (r₁ + α - r₂) * (b - α))

/-- Definitional unfolding of `threeFamilySet`. -/
theorem threeFamilySet_def (r₁ r₂ b α : ℕ) :
    threeFamilySet r₁ r₂ b α = fourSet (b - α) b (r₁ * b - (r₁ + α - r₂) * (b - α)) := rfl

private lemma coprime_sub_left_of_coprime {α b : ℕ} (hα : α ≤ b) (hcop : Nat.Coprime α b) :
    Nat.Coprime (b - α) b := by
  rw [Nat.coprime_iff_gcd_eq_one]
  refine Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _))
  exact (Nat.dvd_add_right (Nat.gcd_dvd_left (b - α) b)).mp
    (by rw [Nat.sub_add_cancel hα]; exact Nat.gcd_dvd_right _ _)

private lemma threeFamily_lastCoord_bound {α b D : ℕ} (hα : α ≤ b) {z : Fin 4 → ℤ}
    (hzL : z ∈ relLattice (fourVec (b - α) b D)) :
    (D : ℤ) * |z 3| ≤ (b : ℤ) * (relDeg z : ℤ) := by
  obtain ⟨_, hdot⟩ := mem_relLattice_fourVec_iff'.mp hzL
  have h12 : |z 1 + z 2| ≤ (relDeg z : ℤ) := by
    simpa [Finset.sum_pair (by decide : (1 : Fin 4) ≠ 2)] using abs_sum_subset_le_relDeg hzL {1, 2}
  have h2 : |z 2| ≤ (relDeg z : ℤ) := by simpa using abs_sum_subset_le_relDeg hzL {2}
  have hx_cast : ((b - α : ℕ) : ℤ) = (b : ℤ) - (α : ℤ) := by omega
  have heq : -(z 3 * (D : ℤ)) = ((b - α : ℕ) : ℤ) * (z 1 + z 2) + (α : ℤ) * z 2 := by
    rw [hx_cast] at hdot ⊢; linarith
  calc (D : ℤ) * |z 3| = |-(z 3 * (D : ℤ))| := by
        rw [abs_neg, abs_mul, abs_of_nonneg (a := (D : ℤ)) (Nat.cast_nonneg D), mul_comm]
    _ = |((b - α : ℕ) : ℤ) * (z 1 + z 2) + (α : ℤ) * z 2| := by rw [heq]
    _ ≤ |((b - α : ℕ) : ℤ) * (z 1 + z 2)| + |(α : ℤ) * z 2| := abs_add_le _ _
    _ = ((b - α : ℕ) : ℤ) * |z 1 + z 2| + (α : ℤ) * |z 2| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (a := ((b - α : ℕ) : ℤ)) (Nat.cast_nonneg _),
          abs_of_nonneg (a := (α : ℤ)) (Nat.cast_nonneg _)]
    _ ≤ ((b - α : ℕ) : ℤ) * (relDeg z : ℤ) + (α : ℤ) * (relDeg z : ℤ) :=
        add_le_add (mul_le_mul_of_nonneg_left h12 (Nat.cast_nonneg _))
          (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))
    _ = (b : ℤ) * (relDeg z : ℤ) := by rw [hx_cast]; ring

/-- General active-relation and defect characterization for the parametric three-direction family
`threeFamilySet r₁ r₂ b α = {0, b - α, b, r₁ * b - (r₁ + α - r₂) * (b - α)}`. -/
theorem threeFamily_activeList_and_defect {h r₁ r₂ b α : ℕ} (hh : 17 ≤ h)
    (hr₁ : h - 3 ≤ r₁ ∧ r₁ ≤ h) (hr₂ : h - 3 ≤ r₂ ∧ r₂ ≤ h) (hb : h - 3 ≤ b ∧ b ≤ h)
    (hα1 : 1 ≤ α) (h2α : 2 * α ≤ b) (hcop : Nat.Coprime α b)
    (hβ_pos : 0 < r₁ + α - r₂) (hβ_lt : r₁ + α - r₂ < b) (hxr₁ : b - α < r₁)
    (hD : b * h < 2 * (r₁ * b - (r₁ + α - r₂) * (b - α)))
    (hcx : h < r₁ + (b - α)) (hcb : h < 2 * b - (r₁ + α - r₂)) :
    let x := b - α
    let β := r₁ + α - r₂
    let D := r₁ * b - β * x
    let R : Fin 4 → ℤ := ![-(α : ℤ), (b : ℤ), -(x : ℤ), 0]
    let S : Fin 4 → ℤ := ![(r₂ : ℤ) - (α : ℤ) - 1, (β : ℤ), -(r₁ : ℤ), 1]
    (0 < x ∧ x < b ∧ b < D) ∧
    Nat.gcd (Nat.gcd x b) D = 1 ∧
    IsPrimitive (threeFamilySet r₁ r₂ b α) ∧
    (threeFamilySet r₁ r₂ b α).card = 4 ∧
    (threeFamilySet r₁ r₂ b α).IsNormalized ∧
    diam (threeFamilySet r₁ r₂ b α) = D ∧
    (∀ z ∈ activeRelFinset h (fourVec x b D), |z 3| ≤ 1) ∧
    activeRelFinset h (fourVec x b D) = {R, -R, S, -S, S - R, -(S - R)} ∧
    relDeg R = b ∧ relDeg S = r₁ ∧ relDeg (S - R) = r₂ ∧
    transHeight {0, S, R} = ((r₁ + α : ℕ) : ℤ) ∧
    transHeight {0, -S, -R} = ((r₂ + b - α : ℕ) : ℤ) ∧
    defect h (threeFamilySet r₁ r₂ b α) +
      ((if r₁ + α ≤ h then multisetCount (h - (r₁ + α)) else 0) +
       (if r₂ + b - α ≤ h then multisetCount (h - (r₂ + b - α)) else 0)) =
      multisetCount (h - r₁) + multisetCount (h - r₂) + multisetCount (h - b) := by
  dsimp only; set x := b - α; set β := r₁ + α - r₂; set D := r₁ * b - β * x
  let R : Fin 4 → ℤ := ![-(α : ℤ), (b : ℤ), -(x : ℤ), 0]
  let S : Fin 4 → ℤ := ![(r₂ : ℤ) - (α : ℤ) - 1, (β : ℤ), -(r₁ : ℤ), 1]
  let v := fourVec x b D
  have hx_pos : 0 < x := by omega
  have hxb : x < b := by omega
  have hbD : b < D := by
    have := Nat.mul_lt_mul_of_pos_left (by omega : 2 < h) (by omega : 0 < b); omega
  have hx_cast : (x : ℤ) = (b : ℤ) - (α : ℤ) := by omega
  have hβ_cast : (β : ℤ) = (r₁ : ℤ) + (α : ℤ) - (r₂ : ℤ) := by omega
  have hD_cast : (D : ℤ) = (r₁ : ℤ) * (b : ℤ) - (β : ℤ) * (x : ℤ) := by
    have : (D : ℤ) + (β : ℤ) * (x : ℤ) = (r₁ : ℤ) * (b : ℤ) := by
      exact_mod_cast Nat.sub_add_cancel (by omega : β * x ≤ r₁ * b)
    linarith
  have hgcd : Nat.gcd (Nat.gcd x b) D = 1 := by
    rw [(coprime_sub_left_of_coprime (by omega) hcop).gcd_eq_one, Nat.gcd_one_left]
  have hnorm : (fourSet x b D).IsNormalized := fourSet_isNormalized hgcd
  have hRL : R ∈ relLattice v := mem_relLattice_fourVec_iff'.mpr
    (by dsimp [R]; rw [hx_cast]; exact ⟨by ring, by ring⟩)
  have hSL : S ∈ relLattice v := mem_relLattice_fourVec_iff'.mpr
    (by dsimp [S]; rw [hβ_cast, hD_cast, hβ_cast]; exact ⟨by ring, by ring⟩)
  have hSRL : S - R ∈ relLattice v := (relLattice v).sub_mem hSL hRL
  have hR_deg : relDeg R = b := by
    rw [relDeg_def, Fin.sum_univ_four]
    simp only [R, posPart_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; omega
  have hS_deg : relDeg S = r₁ := by
    rw [relDeg_def, Fin.sum_univ_four]
    simp only [S, posPart_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; omega
  have hSR_deg : relDeg (S - R) = r₂ := by
    rw [relDeg_def, Fin.sum_univ_four]
    simp only [S, R, posPart_def, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]; omega
  have hR_act : R ∈ activeRelFinset h v := mem_activeRelFinset.mpr
    ⟨hRL, fun h0 ↦ by have := congrFun h0 1; simp [R] at this; omega, by omega⟩
  have hS_act : S ∈ activeRelFinset h v := mem_activeRelFinset.mpr
    ⟨hSL, fun h0 ↦ by have := congrFun h0 3; simp [S] at this, by omega⟩
  have hSR_act : S - R ∈ activeRelFinset h v := mem_activeRelFinset.mpr
    ⟨hSRL, fun h0 ↦ by have := congrFun h0 3; simp [S, R] at this, by omega⟩
  have hbasis := span_eq_relLattice_of_minor_eq hx_pos hxb hbD hgcd hSL hRL (by
    rw [show S 1 * R 2 - S 2 * R 1 = (D : ℤ) by dsimp [S, R]; rw [hD_cast]; ring,
      Int.natAbs_natCast])
  have hli : LinearIndependent ℤ ![S, R] := Fintype.linearIndependent_iff.mpr fun f hf i ↦ by
    rw [Fin.sum_univ_two] at hf
    have h3 : f 0 * 1 + f 1 * 0 = 0 := congrFun hf 3
    have hf0 : f 0 = 0 := by omega
    have h1 : f 0 * (β : ℤ) + f 1 * (b : ℤ) = 0 := congrFun hf 1
    rw [hf0, zero_mul, zero_add] at h1
    have hf1 : f 1 = 0 := (mul_eq_zero.mp h1).resolve_right (by omega)
    fin_cases i <;> assumption
  have hz3_le : ∀ z ∈ activeRelFinset h v, |z 3| ≤ 1 := fun z hz ↦ by
    obtain ⟨hzL, _, hdeg⟩ := mem_activeRelFinset.mp hz
    have hbnd := threeFamily_lastCoord_bound (by omega : α ≤ b) hzL
    have hbh := mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hdeg) (Nat.cast_nonneg b)
    have hD2 : (b : ℤ) * (h : ℤ) < (D : ℤ) * 2 := by
      have : (b : ℤ) * h < 2 * (D : ℤ) := by exact_mod_cast hD
      linarith
    have := lt_of_mul_lt_mul_left ((hbnd.trans hbh).trans_lt hD2) (by omega : (0 : ℤ) ≤ D)
    omega
  have hz3_one : ∀ z ∈ activeRelFinset h v, z 3 = 1 → z = S ∨ z = S - R := fun z hz hz3 ↦ by
    obtain ⟨hzL, _, hdeg⟩ := mem_activeRelFinset.mp hz
    obtain ⟨⟨c₁, c₂⟩, hrep, _⟩ := hbasis z hzL
    have hc₁ : c₁ = 1 := by have h3 : z 3 = c₁ * 1 + c₂ * 0 := congrFun hrep 3; omega
    have hz_eq : z = S + c₂ • R := by rw [hrep, hc₁, one_smul]
    by_cases hc2_ge : 1 ≤ c₂
    · exfalso
      have h2 : |z 2| ≤ (h : ℤ) :=
        (by simpa using abs_sum_subset_le_relDeg hzL {2} : |z 2| ≤ (relDeg z : ℤ)).trans
          (Int.ofNat_le.mpr hdeg)
      have hz2 : z 2 = -(r₁ : ℤ) + c₂ * (-(x : ℤ)) := by rw [hz_eq]; simp [S, R]
      have := le_mul_of_one_le_left (by omega : (0 : ℤ) ≤ x) hc2_ge
      have : (h : ℤ) < (r₁ : ℤ) + (x : ℤ) := by omega
      rw [abs_of_nonpos (by linarith)] at h2; linarith
    · by_cases hc2_le : c₂ ≤ -2
      · exfalso
        have h1 : |z 1| ≤ (h : ℤ) :=
          (by simpa using abs_sum_subset_le_relDeg hzL {1} : |z 1| ≤ (relDeg z : ℤ)).trans
            (Int.ofNat_le.mpr hdeg)
        have hz1 : z 1 = (β : ℤ) + c₂ * (b : ℤ) := by rw [hz_eq]; simp [S, R]
        have := mul_le_mul_of_nonneg_right (by omega : 2 ≤ -c₂) (by omega : (0 : ℤ) ≤ b)
        have : (h : ℤ) < 2 * (b : ℤ) - (β : ℤ) := by omega
        rw [abs_of_nonpos (by linarith)] at h1; linarith
      · rcases (by omega : c₂ = 0 ∨ c₂ = -1) with rfl | rfl
        · exact Or.inl (by simp [hz_eq])
        · exact Or.inr (by rw [hz_eq, neg_one_smul, sub_eq_add_neg])
  have hact_eq : activeRelFinset h v = {R, -R, S, -S, S - R, -(S - R)} := by
    ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor
    · intro hz
      have hz3_cases : z 3 = 0 ∨ z 3 = 1 ∨ z 3 = -1 := by
        obtain ⟨_, _⟩ := abs_le.mp (hz3_le z hz); omega
      rcases hz3_cases with hz3 | hz3 | hz3
      · obtain ⟨hzL, hz0, hdeg⟩ := mem_activeRelFinset.mp hz
        obtain ⟨⟨c₁, c₂⟩, hrep, _⟩ := hbasis z hzL
        have hc₁ : c₁ = 0 := by have h3 : z 3 = c₁ * 1 + c₂ * 0 := congrFun hrep 3; omega
        have hz_eq : z = c₂ • R := by rw [hrep, hc₁, zero_smul, zero_add]
        have hc2_pos : 1 ≤ c₂.natAbs :=
          Int.natAbs_pos.mpr fun h0 ↦ hz0 (by rw [hz_eq, h0, zero_smul])
        rw [hz_eq, relDeg_smul c₂ (mem_relLattice_iff.mp hRL).1, hR_deg] at hdeg
        have hc2_1 : c₂.natAbs = 1 := by
          by_contra hne; have := Nat.mul_le_mul_right b (by omega : 2 ≤ c₂.natAbs); omega
        rcases Int.natAbs_eq_iff.mp hc2_1 with h1 | h1
        · exact Or.inl (by rw [hz_eq, h1, Nat.cast_one, one_smul])
        · exact Or.inr (Or.inl (by rw [hz_eq, h1, Nat.cast_one, neg_one_smul]))
      · rcases hz3_one z hz hz3 with rfl | rfl
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · rcases hz3_one (-z) (neg_mem_activeRelFinset' hz) (by simp [hz3]) with h1 | h1
        · exact Or.inr (Or.inr (Or.inr (Or.inl (neg_eq_iff_eq_neg.mp h1))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (neg_eq_iff_eq_neg.mp h1)))))
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
      · exact hR_act
      · exact neg_mem_activeRelFinset' hR_act
      · exact hS_act
      · exact neg_mem_activeRelFinset' hS_act
      · exact hSR_act
      · exact neg_mem_activeRelFinset' hSR_act
  have hmin : ∀ z ∈ relLattice v, z ≠ 0 → h < 2 * relDeg z := fun z hzL hz0 ↦ by
    by_contra hle
    have hact : z ∈ activeRelFinset h v := mem_activeRelFinset.mpr ⟨hzL, hz0, by omega⟩
    rw [hact_eq] at hact; simp only [Finset.mem_insert, Finset.mem_singleton] at hact
    rcases hact with rfl | rfl | rfl | rfl | rfl | rfl
    · omega
    · rw [relDeg_neg (mem_relLattice_iff.mp hRL).1] at hle; omega
    · omega
    · rw [relDeg_neg (mem_relLattice_iff.mp hSL).1] at hle; omega
    · omega
    · rw [relDeg_neg (mem_relLattice_iff.mp hSRL).1] at hle; omega
  have hht1 : transHeight {0, S, R} = ((r₁ + α : ℕ) : ℤ) := by
    rw [transHeight_of_nonempty ⟨0, by simp⟩, Fin.sum_univ_four]
    simp_rw [inf'_triple, Pi.zero_apply]
    simp only [S, R, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; omega
  have hht_sum := triangle_height_sum (mem_relLattice_iff.mp hSL).1 (mem_relLattice_iff.mp hRL).1
  rw [hS_deg, hR_deg, hSR_deg] at hht_sum
  have hht2 : transHeight {0, -S, -R} = ((r₂ + b - α : ℕ) : ℤ) := by rw [hht1] at hht_sum; omega
  have hdef_raw := defect_of_three_dirs_eq hli hmin
    (hact_eq.trans (six_set_swap R (-R) S (-S) (S - R) (-(S - R)))) (by omega)
  rw [hht1, hht2, hS_deg, hR_deg, hSR_deg, Int.toNat_natCast, Int.toNat_natCast] at hdef_raw
  have hdef : defect h (threeFamilySet r₁ r₂ b α) +
      ((if r₁ + α ≤ h then multisetCount (h - (r₁ + α)) else 0) +
       (if r₂ + b - α ≤ h then multisetCount (h - (r₂ + b - α)) else 0)) =
      multisetCount (h - r₁) + multisetCount (h - r₂) + multisetCount (h - b) := by
    change defect h (fourSet x b D) + _ = _
    simp only [Int.ofNat_le] at hdef_raw; omega
  exact ⟨⟨hx_pos, hxb, hbD⟩, hgcd, isPrimitive_of_isNormalized hnorm,
    fourSet_card hx_pos hxb hbD, hnorm, fourSet_diam (le_trans hxb.le hbD.le) hbD.le,
    hz3_le, hact_eq, hR_deg, hS_deg, hSR_deg, hht1, hht2, hdef⟩

end ParametricThreeFamily

/-! ### Three Basic Defects -/

section ThreeDefects

/-- Four-element family realizing three basic defects `multisetCount (h - r₁) +
multisetCount (h - r₂) + multisetCount (h - r₃)`. -/
def threeDefectSet (r₁ r₂ r₃ : ℕ) : Finset ℤ :=
  threeFamilySet r₁ r₂ r₃ (threeAlpha r₃)

/-- Definitional unfolding of `threeDefectSet`. -/
theorem threeDefectSet_def (r₁ r₂ r₃ : ℕ) :
    threeDefectSet r₁ r₂ r₃ = threeFamilySet r₁ r₂ r₃ (threeAlpha r₃) := rfl

private lemma threeAlpha_spec {b : ℕ} (hb : 14 ≤ b) :
    1 ≤ threeAlpha b ∧ b - 4 ≤ 2 * threeAlpha b ∧ 2 * threeAlpha b < b ∧
      Nat.Coprime (threeAlpha b) b := by
  have hcop_of : ∀ a k : ℕ, 2 * a + k = b →
      (k = 1 ∨ (a % 2 = 1 ∧ (k = 2 ∨ k = 4))) → Nat.Coprime a b := fun a k hab hk ↦ by
    rw [Nat.coprime_iff_gcd_eq_one]
    have hd1 : Nat.gcd a b ∣ a := Nat.gcd_dvd_left a b
    have hdk : Nat.gcd a b ∣ k :=
      (Nat.dvd_add_right (dvd_mul_of_dvd_right hd1 2)).mp (hab.symm ▸ Nat.gcd_dvd_right a b)
    have hpos : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_right _ (by omega)
    rcases hk with rfl | ⟨_, rfl | rfl⟩
    · exact Nat.dvd_one.mp hdk
    · have := Nat.le_of_dvd (by decide) hdk
      have : Nat.gcd a b ≠ 2 := fun h ↦ by rw [h] at hd1; omega
      omega
    · have := Nat.le_of_dvd (by decide) hdk
      have : Nat.gcd a b ≠ 2 := fun h ↦ by rw [h] at hd1; omega
      have : Nat.gcd a b ≠ 3 := fun h ↦ by rw [h] at hdk; omega
      have : Nat.gcd a b ≠ 4 := fun h ↦ by rw [h] at hd1; omega
      omega
  by_cases h1 : b % 2 = 1
  · rw [show threeAlpha b = (b - 1) / 2 by simp only [threeAlpha_def, h1, ↓reduceIte]]
    exact ⟨by omega, by omega, by omega, hcop_of _ 1 (by omega) (Or.inl rfl)⟩
  · by_cases h4 : b % 4 = 0
    · rw [show threeAlpha b = b / 2 - 1 by simp only [threeAlpha_def, h1, h4, ↓reduceIte]]
      exact ⟨by omega, by omega, by omega, hcop_of _ 2 (by omega) (Or.inr ⟨by omega, Or.inl rfl⟩)⟩
    · rw [show threeAlpha b = b / 2 - 2 by simp only [threeAlpha_def, h1, h4, ↓reduceIte]]
      exact ⟨by omega, by omega, by omega, hcop_of _ 4 (by omega) (Or.inr ⟨by omega, Or.inr rfl⟩)⟩

private lemma threeDefect_D_bounds {h r₁ r₂ b α : ℕ} (hh : 17 ≤ h)
    (hr₁ : h - 3 ≤ r₁ ∧ r₁ ≤ h) (hr₂ : h - 3 ≤ r₂ ∧ r₂ ≤ h) (hb : h - 3 ≤ b ∧ b ≤ h)
    (hα_lo : b - 4 ≤ 2 * α) (hα_hi : 2 * α < b) :
    let D := r₁ * b - (r₁ + α - r₂) * (b - α)
    b * h < 2 * D ∧ 4 * D ≤ 3 * h ^ 2 + 16 ∧ D < rigidityDiam h := by
  dsimp only; set x := b - α; set β := r₁ + α - r₂; set D := r₁ * b - β * x
  have hx_cast : (x : ℤ) = (b : ℤ) - (α : ℤ) := by omega
  have hβ_cast : (β : ℤ) = (r₁ : ℤ) + (α : ℤ) - (r₂ : ℤ) := by omega
  let Dz : ℤ := (r₁ : ℤ) * b - (β : ℤ) * x
  have hD_convex : Dz = (α : ℤ) * r₁ + (x : ℤ) * r₂ - (α : ℤ) * x := by
    dsimp only [Dz]; rw [hβ_cast, hx_cast]; ring
  have hprod_id : (b : ℤ) ^ 2 - 4 * (α : ℤ) * x = ((b : ℤ) - 2 * α) ^ 2 := by rw [hx_cast]; ring
  have hprod_le : 4 * (α : ℤ) * x ≤ (b : ℤ) ^ 2 := by
    have := sq_nonneg ((b : ℤ) - 2 * α); linarith
  have hprod_ge : (b : ℤ) ^ 2 - 16 ≤ 4 * (α : ℤ) * x := by
    have : ((b : ℤ) - 2 * α) ^ 2 ≤ 4 ^ 2 := by
      rw [sq, sq]; exact mul_self_le_mul_self (by omega) (by omega)
    linarith
  have hDz_lo : 2 * (b : ℤ) * h < 4 * Dz := by
    have := mul_nonneg (by omega : (0 : ℤ) ≤ α) (by omega : (0 : ℤ) ≤ r₁ - (h - 3))
    have := mul_nonneg (by omega : (0 : ℤ) ≤ x) (by omega : (0 : ℤ) ≤ r₂ - (h - 3))
    have : (α : ℤ) * r₁ + (x : ℤ) * r₂ - (b : ℤ) * (h - 3) =
        (α : ℤ) * (r₁ - (h - 3)) + (x : ℤ) * (r₂ - (h - 3)) := by rw [hx_cast]; ring
    have : (b : ℤ) ^ 2 ≤ (b : ℤ) * h := by
      rw [sq]; exact mul_le_mul_of_nonneg_left (by omega) (by omega)
    have := mul_lt_mul_of_pos_left (by omega : (12 : ℤ) < h) (by omega : (0 : ℤ) < b)
    linarith
  have hβx_lt : β * x < r₁ * b := by
    have : 0 < 2 * (b : ℤ) * h := mul_pos (by omega) (by omega)
    exact_mod_cast (by dsimp only [Dz] at hDz_lo; linarith : (β : ℤ) * x < (r₁ : ℤ) * b)
  have hD_cast : (D : ℤ) = Dz := by
    have : (D : ℤ) + (β : ℤ) * x = (r₁ : ℤ) * b := by
      exact_mod_cast Nat.sub_add_cancel (le_of_lt hβx_lt)
    dsimp only [Dz]; linarith
  have h4D : 4 * D ≤ 3 * h ^ 2 + 16 := by
    have := mul_nonneg (by omega : (0 : ℤ) ≤ α) (by omega : (0 : ℤ) ≤ h - r₁)
    have := mul_nonneg (by omega : (0 : ℤ) ≤ x) (by omega : (0 : ℤ) ≤ h - r₂)
    have : (b : ℤ) * h - ((α : ℤ) * r₁ + (x : ℤ) * r₂) =
        (α : ℤ) * (h - r₁) + (x : ℤ) * (h - r₂) := by rw [hx_cast]; ring
    have := mul_nonneg (by omega : (0 : ℤ) ≤ 3 * h - b) (by omega : (0 : ℤ) ≤ h - b)
    exact_mod_cast (by rw [hD_cast]; linarith : 4 * (D : ℤ) ≤ 3 * (h : ℤ) ^ 2 + 16)
  have hrig : D < rigidityDiam h := by
    rw [rigidityDiam_def]
    have hZ : 3 * (h : ℤ) ^ 2 + 16 < 4 * (((h - 3 : ℕ) : ℤ) * ((h - 1 : ℕ) : ℤ)) := by
      rw [show ((h - 3 : ℕ) : ℤ) = (h : ℤ) - 3 by omega,
        show ((h - 1 : ℕ) : ℤ) = (h : ℤ) - 1 by omega]
      have := le_mul_of_one_le_right (by omega : (0 : ℤ) ≤ h) (by omega : (1 : ℤ) ≤ h - 16)
      linarith
    have : 3 * h ^ 2 + 16 < 4 * ((h - 3) * (h - 1)) := by exact_mod_cast hZ
    omega
  exact ⟨by exact_mod_cast (by rw [hD_cast]; linarith : (b : ℤ) * h < 2 * D), h4D, hrig⟩

/-- Lemma: for every `h ≥ 17` and
`r₁, r₂, r₃ ∈ {h - 3, h - 2, h - 1, h}`, `threeDefectSet r₁ r₂ r₃` is a normalized, primitive
four-element set with defect
`multisetCount (h - r₁) + multisetCount (h - r₂) + multisetCount (h - r₃)` and diameter
satisfying `4 * diam A ≤ 3 * h ^ 2 + 16` and `diam A < rigidityDiam h`. -/
theorem lemma_three_defects {h r₁ r₂ r₃ : ℕ} (hh : 17 ≤ h)
    (hr₁ : h - 3 ≤ r₁ ∧ r₁ ≤ h) (hr₂ : h - 3 ≤ r₂ ∧ r₂ ≤ h) (hr₃ : h - 3 ≤ r₃ ∧ r₃ ≤ h) :
    IsPrimitive (threeDefectSet r₁ r₂ r₃) ∧
    (threeDefectSet r₁ r₂ r₃).card = 4 ∧
    (threeDefectSet r₁ r₂ r₃).IsNormalized ∧
    defect h (threeDefectSet r₁ r₂ r₃) =
      multisetCount (h - r₁) + multisetCount (h - r₂) + multisetCount (h - r₃) ∧
    4 * diam (threeDefectSet r₁ r₂ r₃) ≤ 3 * h ^ 2 + 16 ∧
    diam (threeDefectSet r₁ r₂ r₃) < rigidityDiam h := by
  rw [threeDefectSet_def]
  obtain ⟨hα1, hα_lo, hα_hi, hcop⟩ := threeAlpha_spec (by omega : 14 ≤ r₃)
  obtain ⟨hD, h4D, hrig⟩ := threeDefect_D_bounds hh hr₁ hr₂ hr₃ hα_lo hα_hi
  have hmain := threeFamily_activeList_and_defect hh hr₁ hr₂ hr₃ hα1 (by omega) hcop
    (by omega) (by omega) (by omega) hD (by omega) (by omega)
  dsimp only at hmain
  obtain ⟨_, _, hprim, hcard, hnorm, hdiam, _, _, _, _, _, _, _, hdef⟩ := hmain
  have hH1 : ¬ r₁ + threeAlpha r₃ ≤ h := by omega
  have hH2 : ¬ r₂ + r₃ - threeAlpha r₃ ≤ h := by omega
  simp only [hH1, hH2, ↓reduceIte, add_zero] at hdef
  exact ⟨hprim, hcard, hnorm, hdef, by rw [hdiam]; exact h4D, by rw [hdiam]; exact hrig⟩

end ThreeDefects

end Papers.arxiv_2610_02216

end
