module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Aldrich, Daniel Gulbrandsen, Clara
   Keddy, "Enumerating Integral Points on Triangles in $\mathbb{R}^3$", arXiv:2610.20899,
   https://arxiv.org/abs/2610.20899. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Denumerant.Popoviciu
public import PaperLib.NumberTheory.GeometryOfNumbers.PlanePick
public import Mathlib.Data.Nat.Choose.Basic
public import Papers.arxiv_2610_20899.AxialTriangleDefs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integral Point Enumeration on Axial Triangles in `ℝ³`

This module formalizes both independent proofs of the integral-point count on axial triangles in
`ℝ³` from Aldrich, Gulbrandsen, and Keddy (`arXiv:2610.20899`), together with their corollaries
and concrete witnesses under standard Lean axioms:

1. **Combinatorial Popoviciu proof** (`denumerant_axial_plane`, `two_mul_denumerant_axial_plane`):
   decomposes `Nat.denumerant ![b * c, a * c, a * b] (a * b * c)` into two-variable denumerants
   and sums Popoviciu's formula over modular periods.
2. **Geometric 3D Pick proof** (`ncard_axialTriangleBoundary_inter_stdIntLattice`,
   `ncard_axialTriangle_inter_stdIntLattice_pick`, `ncard_axialTriangle_inter_stdIntLattice_int`,
   `ncard_axialTriangleRelInterior_inter_stdIntLattice`): embeds the shifted axial triangle into
   `ZLattice.planeSubmodule` and applies Pick's theorem in `ℝ³`.
3. **Egyptian fractions, divisibility corollaries, three-bin partitions, and witnesses**
   (`egyptian_fraction_iff_mem_axialTriangle`, `denumerant_mul_lcm`, `denumerant_of_dvd_three`,
   `binPartitionCount`, `binPartitionCount_eq_choose`, `ncard_axialTriangle_two_three_six`,
   `ncard_axialTriangleRelInterior_two_three_six`, `ncard_axialTriangle_neg_two_three_neg_six`).

## Source correspondence

`main.tex` (`arXiv:2610.20899`), Section 1 (`\label{thm:A}`, `L69-100`) and Section 3.1
(`\label{thm:Clara1}`, `L488-647`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_20899

open Set Submodule Module MeasureTheory AlgebraicGeometry
open PaperLib.EuclideanLattice (stdIntLattice mem_stdIntLattice_iff)
open scoped Matrix ZLattice

private lemma ncard_stdIntLattice_inter_image
    (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (hf_inj : Function.Injective f) (hf_surj : Function.Surjective f)
    (hf_int : ∀ x, f x ∈ stdIntLattice 3 ↔ x ∈ stdIntLattice 3) (S : Set _) :
    ((stdIntLattice 3 : Set (EuclideanSpace ℝ (Fin 3))) ∩ f '' S).ncard =
      ((stdIntLattice 3 : Set (EuclideanSpace ℝ (Fin 3))) ∩ S).ncard := by
  have himg : f '' ((stdIntLattice 3 : Set (EuclideanSpace ℝ (Fin 3))) ∩ S) =
      (stdIntLattice 3 : Set (EuclideanSpace ℝ (Fin 3))) ∩ f '' S := by
    rw [Set.image_inter hf_inj]; congr 1; ext y
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ (hf_int x).mpr hx,
      fun hy ↦ by obtain ⟨x, rfl⟩ := hf_surj y; exact ⟨x, (hf_int x).mp hy, rfl⟩⟩
  rw [← himg, Set.ncard_image_of_injective _ hf_inj]

/-! ### Section 1: Combinatorial Popoviciu Proof for Axial Planes -/

private lemma gcd_axial_triple (a b c : ℕ) :
    Nat.gcd (b * c) (Nat.gcd (a * c) (a * b)) = Nat.gcd a b * Nat.gcd c (Nat.lcm a b) := by
  rw [← Nat.gcd_assoc, Nat.gcd_mul_right, Nat.gcd_comm b a, ← Nat.gcd_mul_lcm a b,
    Nat.gcd_mul_left]

private lemma gcd_delta_mul_inv_left {a b c : ℕ} (ha : 0 < a) {β : ℤ}
    (hβ : β * ((a / Nat.gcd a b : ℕ) : ℤ) ≡ 1 [ZMOD (b / Nat.gcd a b : ℕ)]) :
    Int.gcd (Nat.gcd c (Nat.lcm a b) : ℤ) (β * (a : ℤ)) = Nat.gcd c a := by
  let d := Nat.gcd a b; have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left b ha
  have ha_eq : a = d * (a / d) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)).symm
  have hb_eq : b = d * (b / d) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)).symm
  have hlcm_eq : Nat.lcm a b = d * ((a / d) * (b / d)) := Nat.eq_of_mul_eq_mul_left hd_pos
    (by calc d * Nat.lcm a b = a * b := Nat.gcd_mul_lcm a b
      _ = d * (d * ((a / d) * (b / d))) := by nth_rw 1 [ha_eq, hb_eq]; ring)
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hβ.symm
  have hk' : β * ((a / d : ℕ) : ℤ) = 1 + (b / d : ℕ) * k := by linarith
  have hcop : (b / d).Coprime (1 + ((b / d : ℕ) : ℤ) * k).natAbs := by
    rw [Nat.coprime_iff_gcd_eq_one, ← Int.gcd_natCast_natCast, ← Int.isCoprime_iff_gcd_eq_one]
    cases Int.natAbs_eq (1 + ((b / d : ℕ) : ℤ) * k) with
    | inl h => exact ⟨-k, 1, by rw [← h]; ring⟩
    | inr h => exact ⟨-k, -1, by
        rw [show ((1 + ((b / d : ℕ) : ℤ) * k).natAbs : ℤ) = -(1 + (b / d : ℕ) * k) by omega]
        ring⟩
  have hgcd_ab : Int.gcd (Nat.lcm a b : ℤ) (β * (a : ℤ)) = a := by
    have hlcm_z : (Nat.lcm a b : ℤ) = (d : ℤ) * (((a / d : ℕ) : ℤ) * ((b / d : ℕ) : ℤ)) := by
      exact_mod_cast hlcm_eq
    have hba_z : β * (a : ℤ) = (d : ℤ) * (β * ((a / d : ℕ) : ℤ)) := by
      rw [show (a : ℤ) = (d : ℤ) * ((a / d : ℕ) : ℤ) by exact_mod_cast ha_eq]; ring
    rw [hlcm_z, hba_z, Int.gcd_mul_left, hk']
    have hprod : Int.gcd (((a / d : ℕ) : ℤ) * ((b / d : ℕ) : ℤ)) (1 + ((b / d : ℕ) : ℤ) * k) =
        Int.gcd ((a / d : ℕ) : ℤ) (1 + ((b / d : ℕ) : ℤ) * k) := by
      simp only [Int.gcd_def, Int.natAbs_mul, Int.natAbs_natCast]; exact hcop.gcd_mul_right_cancel _
    rw [hprod, ← hk']
    have hdvd : Int.gcd ((a / d : ℕ) : ℤ) (β * ((a / d : ℕ) : ℤ)) = a / d := by
      simp only [Int.gcd_def, Int.natAbs_mul, Int.natAbs_natCast]
      exact Nat.gcd_eq_left (dvd_mul_left (a / d) β.natAbs)
    rw [hdvd, Int.natAbs_natCast, ← ha_eq]
  rw [show Int.gcd (Nat.gcd c (Nat.lcm a b) : ℤ) (β * (a : ℤ)) =
      Nat.gcd c (Int.gcd (Nat.lcm a b : ℤ) (β * (a : ℤ))) from by
      simp only [Int.gcd_def, Int.natAbs_natCast]; exact Nat.gcd_assoc _ _ _, hgcd_ab]

private lemma sum_emod_mul_period_rat {δ : ℕ} (hδ : 0 < δ) (m : ℤ) :
    ∑ i ∈ Finset.range δ, (((m * ((δ : ℤ) - i)) % (δ : ℤ) : ℤ) : ℚ) / (δ : ℚ) =
      (δ : ℚ) / 2 - (Int.gcd (δ : ℤ) m : ℚ) / 2 := by
  let g := Int.gcd (δ : ℤ) m
  have hg_dvd_δ : g ∣ δ := Int.natCast_dvd_natCast.mp (Int.gcd_dvd_left (δ : ℤ) m)
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left m.natAbs hδ
  let q := δ / g; have hq_pos : 0 < q := Nat.div_pos (Nat.le_of_dvd hδ hg_dvd_δ) hg_pos
  have hδ_eq : δ = g * q := (Nat.mul_div_cancel' hg_dvd_δ).symm
  let u := m / (g : ℤ)
  have hm_eq : m = (g : ℤ) * u := (Int.mul_ediv_cancel' (Int.gcd_dvd_right (δ : ℤ) m)).symm
  have hcop : IsCoprime (-u) (q : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]; simp only [Int.gcd_def, Int.natAbs_neg, Int.natAbs_natCast]
    apply Nat.dvd_antisymm _ (Nat.one_dvd _)
    have hm_abs : m.natAbs = g * u.natAbs := by
      have h := congrArg Int.natAbs hm_eq; rwa [Int.natAbs_mul, Int.natAbs_natCast] at h
    obtain ⟨k, hk⟩ : g * Nat.gcd u.natAbs q ∣ g := Nat.dvd_gcd
      (hδ_eq ▸ Nat.mul_dvd_mul_left g (Nat.gcd_dvd_right _ _))
      (hm_abs ▸ Nat.mul_dvd_mul_left g (Nat.gcd_dvd_left _ _))
    exact ⟨k, Nat.eq_of_mul_eq_mul_left hg_pos (by rw [← mul_assoc, ← hk, mul_one])⟩
  have hterm : ∀ i : ℕ, (((m * ((δ : ℤ) - i)) % (δ : ℤ) : ℤ) : ℚ) / (δ : ℚ) =
      (((0 + (i : ℤ) * (-u)) % (q : ℤ) : ℤ) : ℚ) / (q : ℚ) := fun i ↦ by
    have hδ_z : (δ : ℤ) = (g : ℤ) * (q : ℤ) := by exact_mod_cast hδ_eq
    have hmod : (u * (δ : ℤ) + (i : ℤ) * (-u)) % (q : ℤ) = (0 + (i : ℤ) * (-u)) % (q : ℤ) := by
      rw [zero_add]; exact (Int.modEq_iff_dvd.mpr ⟨u * (g : ℤ), by rw [hδ_z]; ring⟩).symm
    rw [show m * ((δ : ℤ) - i) = (g : ℤ) * (u * (δ : ℤ) + (i : ℤ) * (-u)) by rw [hm_eq]; ring,
      hδ_z, Int.mul_emod_mul_of_pos _ _ (by exact_mod_cast hg_pos), ← hδ_z, hmod,
      show (δ : ℚ) = (g : ℚ) * (q : ℚ) by exact_mod_cast hδ_eq, Int.cast_mul, Int.cast_natCast]
    field_simp [show (g : ℚ) ≠ 0 by exact_mod_cast hg_pos.ne',
      show (q : ℚ) ≠ 0 by exact_mod_cast hq_pos.ne']
  have hper : ∀ k : ℕ, ∑ i ∈ Finset.range (k * q),
      (((0 + (i : ℤ) * (-u)) % (q : ℤ) : ℤ) : ℚ) / (q : ℚ) =
      (k : ℚ) * ∑ r ∈ Finset.range q, (((0 + (r : ℤ) * (-u)) % (q : ℤ) : ℤ) : ℚ) / (q : ℚ) := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul, Finset.sum_range_add, ih]
      have hshift : ∑ r ∈ Finset.range q,
          (((0 + ((k * q + r : ℕ) : ℤ) * (-u)) % (q : ℤ) : ℤ) : ℚ) / (q : ℚ) =
          ∑ r ∈ Finset.range q, (((0 + (r : ℤ) * (-u)) % (q : ℤ) : ℤ) : ℚ) / (q : ℚ) :=
        Finset.sum_congr rfl fun r _ ↦ by
          rw [show (0 + ((k * q + r : ℕ) : ℤ) * (-u)) % (q : ℤ) = (0 + (r : ℤ) * (-u)) % (q : ℤ)
            from Int.modEq_iff_dvd.mpr ⟨-(k * (-u)), by push_cast; ring⟩]
      rw [hshift]; push_cast; ring
  simp_rw [hterm]
  rw [hδ_eq, hper g, ← Finset.sum_div, Int.sum_emod_coprime_period_rat hq_pos 0 (-u) hcop, ← hδ_eq,
    show (δ : ℚ) = (g : ℚ) * (q : ℚ) by exact_mod_cast hδ_eq]
  field_simp [show (q : ℚ) ≠ 0 by exact_mod_cast hq_pos.ne']; ring

private lemma sum_popoviciu_mod_term {a b c δ c' : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hδ : δ = Nat.gcd c (Nat.lcm a b)) (hc' : c' = c / δ)
    {γ : ℤ} (hγ : γ * ((a / Nat.gcd a b : ℕ) : ℤ) ≡ 1 [ZMOD (b / Nat.gcd a b : ℕ)]) :
    ∑ j ∈ Finset.range (δ + 1),
      (((γ * (((δ - j) * (c' * (a * b)) : ℕ) : ℤ)) % ((b * c : ℕ) : ℤ) : ℤ) : ℚ) /
        ((b * c : ℕ) : ℚ) = (δ : ℚ) / 2 - (Nat.gcd c a : ℚ) / 2 := by
  subst hδ hc'; set δ := Nat.gcd c (Nat.lcm a b); set c' := c / δ
  have hδ_pos : 0 < δ := Nat.gcd_pos_of_pos_left _ hc
  have hc_eq : c = δ * c' := (Nat.mul_div_cancel' (Nat.gcd_dvd_left c (Nat.lcm a b))).symm
  have hc'_pos : 0 < c' := Nat.div_pos (Nat.le_of_dvd hc (Nat.gcd_dvd_left c _)) hδ_pos
  rw [Finset.sum_range_succ, Nat.sub_self]
  simp only [zero_mul, Nat.cast_zero, mul_zero, Int.zero_emod, Int.cast_zero, zero_div, add_zero]
  have hrewrite : ∀ j ∈ Finset.range δ,
      (((γ * (((δ - j) * (c' * (a * b)) : ℕ) : ℤ)) % ((b * c : ℕ) : ℤ) : ℤ) : ℚ) /
        ((b * c : ℕ) : ℚ) =
        ((((γ * (a : ℤ)) * ((δ : ℤ) - j)) % (δ : ℤ) : ℤ) : ℚ) / (δ : ℚ) := fun j hj ↦ by
    have hsub_z : ((δ - j : ℕ) : ℤ) = (δ : ℤ) - j := by
      exact_mod_cast Int.ofNat_sub (Finset.mem_range.mp hj).le
    rw [show γ * (((δ - j) * (c' * (a * b)) : ℕ) : ℤ) =
        ((b * c' : ℕ) : ℤ) * ((γ * (a : ℤ)) * ((δ : ℤ) - j)) by push_cast; rw [hsub_z]; ring,
      show ((b * c : ℕ) : ℤ) = ((b * c' : ℕ) : ℤ) * (δ : ℤ) by
        exact_mod_cast show b * c = (b * c') * δ by rw [hc_eq]; ring,
      Int.mul_emod_mul_of_pos _ _ (by exact_mod_cast Nat.mul_pos hb hc'_pos),
      show ((b * c : ℕ) : ℚ) = (b : ℚ) * (c' : ℚ) * (δ : ℚ) by
        exact_mod_cast show b * c = b * c' * δ by rw [hc_eq]; ring]
    push_cast; field_simp [show (b : ℚ) ≠ 0 by exact_mod_cast hb.ne',
      show (c' : ℚ) ≠ 0 by exact_mod_cast hc'_pos.ne',
      show (δ : ℚ) ≠ 0 by exact_mod_cast hδ_pos.ne']
  rw [Finset.sum_congr rfl hrewrite, sum_emod_mul_period_rat hδ_pos (γ * (a : ℤ)),
    gcd_delta_mul_inv_left ha hγ]

/-- For `0 < a, b, c : ℕ`, `(Nat.denumerant ![b * c, a * c, a * b] (a * b * c) : ℝ)` equals
`gcd(bc, ac, ab) / 2 + (gcd(a, b) + gcd(a, c) + gcd(b, c)) / 2 + 1`. -/
theorem denumerant_axial_plane {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (Nat.denumerant ![b * c, a * c, a * b] (a * b * c) : ℝ) =
      (Nat.gcd (b * c) (Nat.gcd (a * c) (a * b)) : ℝ) / 2 +
        ((Nat.gcd a b : ℝ) + Nat.gcd a c + Nat.gcd b c) / 2 + 1 := by
  have hab_pos := Nat.mul_pos ha hb; have hbc_pos := Nat.mul_pos hb hc
  have hac_pos := Nat.mul_pos ha hc; let d := Nat.gcd a b
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left b ha
  let δ := Nat.gcd c (Nat.lcm a b); have hδ_pos : 0 < δ := Nat.gcd_pos_of_pos_left _ hc
  have hc_eq : c = δ * (c / δ) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left c (Nat.lcm a b))).symm
  let c' := c / δ
  have hc'_pos : 0 < c' := Nat.div_pos (Nat.le_of_dvd hc (Nat.gcd_dvd_left c _)) hδ_pos
  have hcop_δ : c'.Coprime (Nat.lcm a b / δ) := Nat.coprime_div_gcd_div_gcd hδ_pos
  have hgcd_bc_ac : Nat.gcd (b * c) (a * c) = c * d := by
    rw [Nat.gcd_mul_right, Nat.gcd_comm b a, mul_comm c d]
  have hdvd_iff : ∀ i ∈ Finset.range (c + 1),
      Nat.gcd (b * c) (a * c) ∣ a * b * c - i * (a * b) ↔ c' ∣ i := fun i hi ↦ by
    have hi_le : i ≤ c := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [hgcd_bc_ac, show a * b * c - i * (a * b) = (c - i) * (a * b) by
      rw [Nat.mul_comm (a * b) c, Nat.sub_mul]]
    have hdvd_c : c * d ∣ c * (a * b) :=
      Nat.mul_dvd_mul_left c (Nat.dvd_trans (Nat.gcd_dvd_left a b) (Nat.dvd_mul_right a b))
    have hadd : (c - i) * (a * b) + i * (a * b) = c * (a * b) := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hi_le]
    have hcd_iff : c * d ∣ (c - i) * (a * b) ↔ c * d ∣ i * (a * b) :=
      ⟨fun h ↦ (Nat.dvd_add_right h).mp (hadd ▸ hdvd_c),
       fun h ↦ (Nat.dvd_add_left h).mp (hadd ▸ hdvd_c)⟩
    rw [hcd_iff, ← Nat.gcd_mul_lcm a b, show d = Nat.gcd a b from rfl,
      ← mul_assoc i d (Nat.lcm a b), mul_comm i d, mul_assoc d i (Nat.lcm a b), mul_comm c d,
      Nat.mul_dvd_mul_iff_left hd_pos, hc_eq, show Nat.lcm a b = δ * (Nat.lcm a b / δ) from
        (Nat.mul_div_cancel' (Nat.gcd_dvd_right c (Nat.lcm a b))).symm,
      ← mul_assoc i δ _, mul_comm i δ, mul_assoc δ i _, Nat.mul_dvd_mul_iff_left hδ_pos]
    exact ⟨fun h ↦ hcop_δ.dvd_of_dvd_mul_right h, fun h ↦ dvd_mul_of_dvd_left h _⟩
  have hsum_rec := Nat.denumerant_fin_three_eq_sum (b * c) (a * c) hab_pos (a * b * c)
  rw [Nat.mul_div_cancel_left c hab_pos] at hsum_rec
  have hsum_δ : Nat.denumerant ![b * c, a * c, a * b] (a * b * c) =
      ∑ j ∈ Finset.range (δ + 1),
        Nat.denumerant ![b * c, a * c] (((δ - j) * (c' * (a * b)) : ℕ) : ℤ) := by
    have hzero : ∑ i ∈ (Finset.range (c + 1)).filter (fun i ↦ ¬ c' ∣ i),
        Nat.denumerant ![b * c, a * c] ((a * b * c - i * (a * b) : ℕ) : ℤ) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ Nat.denumerant_pair_eq_zero_of_not_dvd (by
        have hm := Finset.mem_filter.mp hi; simp [hdvd_iff i hm.1, hm.2])
    rw [← (show ((a * b * c : ℕ) : ℤ) = (a : ℤ) * b * c by push_cast; rfl), hsum_rec,
      ← Finset.sum_filter_add_sum_filter_not (Finset.range (c + 1)) (c' ∣ ·), hzero, add_zero]
    refine (Finset.sum_bij (fun j _ ↦ j * c') ?_ ?_ ?_ (fun j _ ↦ ?_)).symm
    · intro j hj; rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨Nat.lt_succ_of_le (hc_eq ▸
        Nat.mul_le_mul_right c' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))), dvd_mul_left c' j⟩
    · intro _ _ _ _ heq; exact Nat.eq_of_mul_eq_mul_right hc'_pos heq
    · intro i hi; obtain ⟨hir, ⟨j, rfl⟩⟩ := Finset.mem_filter.mp hi
      exact ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_mul_le_mul_left (by
        rw [mul_comm c' δ, ← hc_eq]; exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hir))
        hc'_pos)), mul_comm j c'⟩
    · congr 2; rw [show a * b * c = δ * (c' * (a * b)) by rw [hc_eq]; ring,
        mul_assoc j c' (a * b), Nat.sub_mul]
  obtain ⟨β, α, hβ, hα⟩ := Nat.exists_popoviciu_inverses (a := b * c) (b := a * c) (Or.inl hbc_pos)
  have hdiv_ac : (a * c) / (c * d) = a / d := by rw [mul_comm a c, Nat.mul_div_mul_left a d hc]
  have hdiv_bc : (b * c) / (c * d) = b / d := by rw [mul_comm b c, Nat.mul_div_mul_left b d hc]
  have hβ_d : β * ((a / d : ℕ) : ℤ) ≡ 1 [ZMOD (b / d : ℕ)] := by
    rwa [hgcd_bc_ac, hdiv_ac, hdiv_bc] at hβ
  have hα_d : α * ((b / d : ℕ) : ℤ) ≡ 1 [ZMOD (a / d : ℕ)] := by
    rwa [hgcd_bc_ac, hdiv_ac, hdiv_bc] at hα
  have hrat : (Nat.denumerant ![b * c, a * c, a * b] (a * b * c) : ℚ) =
      (Nat.gcd (b * c) (Nat.gcd (a * c) (a * b)) : ℚ) / 2 +
        ((Nat.gcd a b : ℚ) + Nat.gcd a c + Nat.gcd b c) / 2 + 1 := by
    have hterm_pop : ∀ j ∈ Finset.range (δ + 1),
        (Nat.denumerant ![b * c, a * c] (((δ - j) * (c' * (a * b)) : ℕ) : ℤ) : ℚ) =
          ((((δ - j : ℕ) * (c' * (a * b))) * (c * d) : ℕ) : ℚ) / (((b * c) * (a * c) : ℕ) : ℚ) -
            (((β * (((δ - j) * (c' * (a * b)) : ℕ) : ℤ)) % ((b * c : ℕ) : ℤ) : ℤ) : ℚ) /
              ((b * c : ℕ) : ℚ) -
            (((α * (((δ - j) * (c' * (a * b)) : ℕ) : ℤ)) % ((a * c : ℕ) : ℤ) : ℤ) : ℚ) /
              ((a * c : ℕ) : ℚ) + 1 := fun j hj ↦ by
      have hdvd_j : Nat.gcd (b * c) (a * c) ∣ (δ - j) * (c' * (a * b)) := by
        rw [show (δ - j) * (c' * (a * b)) = a * b * c - (j * c') * (a * b) by
          rw [show a * b * c = δ * (c' * (a * b)) by rw [hc_eq]; ring,
            mul_assoc j c' (a * b), Nat.sub_mul]]
        exact (hdvd_iff (j * c') (Finset.mem_range.mpr (Nat.lt_succ_of_le (hc_eq ▸
          Nat.mul_le_mul_right c' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))))).mpr
          (dvd_mul_left _ _)
      simpa [hgcd_bc_ac] using Nat.denumerant_pair_eq_popoviciu_rat hbc_pos hac_pos hdvd_j hβ hα
    rw [hsum_δ, Nat.cast_sum, Finset.sum_congr rfl hterm_pop]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one]
    have hterm1 : ∑ j ∈ Finset.range (δ + 1),
        ((((δ - j) * (c' * (a * b))) * (c * d) : ℕ) : ℚ) / (((b * c) * (a * c) : ℕ) : ℚ) =
        (d : ℚ) * ((δ : ℚ) + 1) / 2 := by
      have hcast_j : ∀ j ∈ Finset.range (δ + 1),
          ((((δ - j) * (c' * (a * b))) * (c * d) : ℕ) : ℚ) / (((b * c) * (a * c) : ℕ) : ℚ) =
            ((δ : ℚ) - (j : ℚ)) * (d : ℚ) / (δ : ℚ) := fun j hj ↦ by
        have hsub_q : ((δ - j : ℕ) : ℚ) = (δ : ℚ) - (j : ℚ) := by
          exact_mod_cast Int.ofNat_sub (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
        push_cast; rw [hsub_q, show (c : ℚ) = (δ : ℚ) * (c' : ℚ) by exact_mod_cast hc_eq]
        field_simp [show (a : ℚ) ≠ 0 by exact_mod_cast ha.ne',
          show (b : ℚ) ≠ 0 by exact_mod_cast hb.ne', show (δ : ℚ) ≠ 0 by exact_mod_cast hδ_pos.ne',
          show (c' : ℚ) ≠ 0 by exact_mod_cast hc'_pos.ne']
      have h2 : 2 * ∑ j ∈ Finset.range (δ + 1), j = (δ + 1) * δ := by
        induction δ with
        | zero => simp
        | succ k ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
      have h2q := congrArg (Nat.cast : ℕ → ℚ) h2; push_cast at h2q
      rw [Finset.sum_congr rfl hcast_j,
        show (∑ j ∈ Finset.range (δ + 1), ((δ : ℚ) - j) * d / δ) =
          ((d : ℚ) / δ) * ∑ j ∈ Finset.range (δ + 1), ((δ : ℚ) - j) by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring,
        Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        show ((δ + 1 : ℕ) : ℚ) * (δ : ℚ) - ∑ x ∈ Finset.range (δ + 1), (x : ℚ) =
          (δ : ℚ) * ((δ : ℚ) + 1) / 2 by push_cast; linarith]
      field_simp [show (δ : ℚ) ≠ 0 by exact_mod_cast hδ_pos.ne']
    have hterm2 := sum_popoviciu_mod_term ha hb hc (rfl : δ = _) (rfl : c' = _) hβ_d
    have hterm3 := sum_popoviciu_mod_term hb ha hc
      (show δ = Nat.gcd c (Nat.lcm b a) by simp [δ, Nat.lcm_comm]) (rfl : c' = _)
      (by simpa [Nat.gcd_comm b a] using hα_d)
    simp_rw [mul_comm b a] at hterm3
    rw [hterm1, hterm2, hterm3,
      show (Nat.gcd (b * c) (Nat.gcd (a * c) (a * b)) : ℚ) = (d : ℚ) * (δ : ℚ) by
        exact_mod_cast gcd_axial_triple a b c,
      Nat.gcd_comm c a, Nat.gcd_comm c b]
    push_cast; ring
  have hreal := congrArg (Rat.cast : ℚ → ℝ) hrat; push_cast at hreal; exact hreal

/-- Exact natural-number form of `denumerant_axial_plane`. -/
theorem two_mul_denumerant_axial_plane {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    2 * Nat.denumerant ![b * c, a * c, a * b] (a * b * c) =
      Nat.gcd (b * c) (Nat.gcd (a * c) (a * b)) + Nat.gcd a b + Nat.gcd a c + Nat.gcd b c + 2 :=
  Nat.cast_injective (R := ℝ) (by have := denumerant_axial_plane ha hb hc; push_cast; linarith)

/-! ### Section 2: Geometric 3D Pick Proof for Axial Planes -/

private lemma cross_axial_edges (a b c : ℝ) :
    ![-a, b, 0] ⨯₃ ![-a, 0, c] = ![b * c, a * c, a * b] := by
  ext i; rw [cross_apply]; fin_cases i <;> simp [mul_comm]

private lemma ncard_stdIntLattice_inter_segment_drop2 (x₀ y₀ x₁ y₁ : ℤ) :
    ((stdIntLattice 3 : Set (EuclideanSpace ℝ (Fin 3))) ∩
      segment ℝ !₂[(x₀ : ℝ), (y₀ : ℝ), 0] !₂[(x₁ : ℝ), (y₁ : ℝ), 0]).ncard =
      Int.gcd (x₁ - x₀) (y₁ - y₀) + 1 := by
  let emb : (Fin 2 → ℤ) → EuclideanSpace ℝ (Fin 3) := fun z ↦ !₂[(z 0 : ℝ), (z 1 : ℝ), 0]
  have hemb_inj : Function.Injective emb := fun u v huv ↦ funext fun i ↦ by
    have hi := congrArg (fun p : EuclideanSpace ℝ (Fin 3) ↦ p i.castSucc) huv
    fin_cases i <;> exact Int.cast_injective hi
  have himg : emb '' Polygon.latticePoints
      (segment ℝ (intToEuclidean 2 ![x₀, y₀]) (intToEuclidean 2 ![x₁, y₁])) =
      (stdIntLattice 3 : Set (EuclideanSpace ℝ (Fin 3))) ∩
        segment ℝ !₂[(x₀ : ℝ), (y₀ : ℝ), 0] !₂[(x₁ : ℝ), (y₁ : ℝ), 0] := by
    ext p; simp only [Set.mem_image, Polygon.mem_latticePoints, Set.mem_inter_iff, SetLike.mem_coe,
      mem_stdIntLattice_iff]
    constructor
    · rintro ⟨z, ⟨s, t, hs, ht, hst, hcomb⟩, rfl⟩
      refine ⟨fun i ↦ by fin_cases i; exacts [⟨z 0, by simp [emb]⟩, ⟨z 1, by simp [emb]⟩,
        ⟨0, by simp [emb]⟩], ⟨s, t, hs, ht, hst, ?_⟩⟩
      ext i; fin_cases i
      · simpa [emb] using congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) hcomb
      · simpa [emb] using congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1) hcomb
      · simp [emb]
    · rintro ⟨hp_int, s, t, hs, ht, hst, hcomb⟩
      obtain ⟨z0, hz0⟩ := hp_int 0; obtain ⟨z1, hz1⟩ := hp_int 1
      have hp2 : p 2 = 0 := by
        simpa using (congrArg (fun q : EuclideanSpace ℝ (Fin 3) ↦ q 2) hcomb).symm
      refine ⟨![z0, z1], ⟨s, t, hs, ht, hst, ?_⟩, ?_⟩
      · ext i; fin_cases i
        · simpa [hz0] using congrArg (fun q : EuclideanSpace ℝ (Fin 3) ↦ q 0) hcomb
        · simpa [hz1] using congrArg (fun q : EuclideanSpace ℝ (Fin 3) ↦ q 1) hcomb
      · ext i; fin_cases i <;> simp [emb, hz0, hz1, hp2]
  rw [← himg, Set.ncard_image_of_injective _ hemb_inj, Polygon.ncard_latticePoints_segment]; rfl

private lemma ncard_stdIntLattice_inter_segment_perm (σ : Equiv.Perm (Fin 3))
    (u v : EuclideanSpace ℝ (Fin 3)) :
    ((stdIntLattice 3 : Set (EuclideanSpace ℝ (Fin 3))) ∩
      segment ℝ (!₂[u (σ 0), u (σ 1), u (σ 2)]) (!₂[v (σ 0), v (σ 1), v (σ 2)])).ncard =
    ((stdIntLattice 3 : Set (EuclideanSpace ℝ (Fin 3))) ∩ segment ℝ u v).ncard := by
  let L : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    { toFun := fun x ↦ WithLp.toLp 2 (fun i ↦ x (σ i))
      invFun := fun x ↦ WithLp.toLp 2 (fun i ↦ x (σ.symm i))
      map_add' := fun x y ↦ by ext i; simp, map_smul' := fun r x ↦ by ext i; simp
      left_inv := fun x ↦ by ext i; simp, right_inv := fun x ↦ by ext i; simp }
  have hL_int : ∀ x, L x ∈ stdIntLattice 3 ↔ x ∈ stdIntLattice 3 := fun x ↦ by
    rw [mem_stdIntLattice_iff, mem_stdIntLattice_iff]
    exact ⟨fun h i ↦ by simpa [L] using h (σ.symm i), fun h i ↦ h (σ i)⟩
  have hL_seg : L '' segment ℝ u v = segment ℝ (!₂[u (σ 0), u (σ 1), u (σ 2)])
      (!₂[v (σ 0), v (σ 1), v (σ 2)]) := by
    change ⇑L.toAffineMap '' segment ℝ u v = _
    rw [image_segment ℝ L.toAffineMap,
      show L.toAffineMap u = !₂[u (σ 0), u (σ 1), u (σ 2)] by ext i; fin_cases i <;> rfl,
      show L.toAffineMap v = !₂[v (σ 0), v (σ 1), v (σ 2)] by ext i; fin_cases i <;> rfl]
  rw [← hL_seg, ncard_stdIntLattice_inter_image L L.injective L.surjective hL_int]

private lemma finite_stdIntLattice_inter_bounded {S : Set (EuclideanSpace ℝ (Fin 3))}
    (hS : Bornology.IsBounded S) :
    ((stdIntLattice 3 : Set (EuclideanSpace ℝ (Fin 3))) ∩ S).Finite := by
  have : DiscreteTopology (stdIntLattice 3).toAddSubgroup :=
    inferInstanceAs (DiscreteTopology (stdIntLattice 3))
  rw [Set.inter_comm]
  exact Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete hS
    (stdIntLattice 3).toAddSubgroup.isClosed_of_discreteTopology

private lemma isBounded_segment_r3 (x y : EuclideanSpace ℝ (Fin 3)) :
    Bornology.IsBounded (segment ℝ x y) := by
  rw [← convexHull_pair]; exact ((Set.toFinite {x, y}).isCompact_convexHull ℝ).isBounded

private lemma segment_inter_segment_axis {u v w : EuclideanSpace ℝ (Fin 3)} {k : Fin 3}
    (huk : u k ≠ 0) (hvk : v k = 0) (hwk : w k = 0) : segment ℝ u v ∩ segment ℝ v w = {v} := by
  refine Subset.antisymm ?_
    (singleton_subset_iff.mpr ⟨right_mem_segment _ _ _, left_mem_segment _ _ _⟩)
  rintro p ⟨⟨s, t, _, _, hst, rfl⟩, ⟨s', t', _, _, _, hp'⟩⟩
  have hk := congrArg (fun q : EuclideanSpace ℝ (Fin 3) ↦ q k) hp'
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hvk, hwk, mul_zero, add_zero] at hk
  simp [(mul_eq_zero.mp hk.symm).resolve_right huk,
    show t = 1 by linarith [(mul_eq_zero.mp hk.symm).resolve_right huk]]

/-- Boundary lattice-point count for any nonzero axial triangle:
`|∂T ∩ ℤ³| = Int.gcd a b + Int.gcd a c + Int.gcd b c`. -/
theorem ncard_axialTriangleBoundary_inter_stdIntLattice {a b c : ℤ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    ((stdIntLattice 3 : Set (EuclideanSpace ℝ (Fin 3))) ∩ axialTriangleBoundary a b c).ncard =
      Int.gcd a b + Int.gcd a c + Int.gcd b c := by
  let S₁₂ := segment ℝ (axialTriangleVertices a b c 0) (axialTriangleVertices a b c 1)
  let S₂₃ := segment ℝ (axialTriangleVertices a b c 1) (axialTriangleVertices a b c 2)
  let S₃₁ := segment ℝ (axialTriangleVertices a b c 2) (axialTriangleVertices a b c 0)
  have ha' : (a : ℝ) ≠ 0 := Int.cast_ne_zero.mpr ha
  have h12_23 : S₁₂ ∩ S₂₃ = {!₂[0, (b : ℝ), 0]} := by
    rw [← axialTriangleVertices_one a b c]
    exact segment_inter_segment_axis (k := 0) (by simpa) (by simp) (by simp)
  have h23_31 : S₂₃ ∩ S₃₁ = {!₂[0, 0, (c : ℝ)]} := by
    rw [← axialTriangleVertices_two a b c]
    exact segment_inter_segment_axis (k := 1) (by simpa) (by simp) (by simp)
  have h12_31 : S₁₂ ∩ S₃₁ = {!₂[(a : ℝ), 0, 0]} := by
    rw [Set.inter_comm, ← axialTriangleVertices_zero a b c]
    exact segment_inter_segment_axis (k := 2) (by simpa) (by simp) (by simp)
  have hfin12 : ((stdIntLattice 3 : Set _) ∩ S₁₂).Finite :=
    finite_stdIntLattice_inter_bounded (isBounded_segment_r3 _ _)
  have hfin23 : ((stdIntLattice 3 : Set _) ∩ S₂₃).Finite :=
    finite_stdIntLattice_inter_bounded (isBounded_segment_r3 _ _)
  have hfin31 : ((stdIntLattice 3 : Set _) ∩ S₃₁).Finite :=
    finite_stdIntLattice_inter_bounded (isBounded_segment_r3 _ _)
  have hbd_eq : (stdIntLattice 3 : Set _) ∩ axialTriangleBoundary a b c =
      ((stdIntLattice 3 : Set _) ∩ S₁₂) ∪ ((stdIntLattice 3 : Set _) ∩ S₂₃) ∪
        ((stdIntLattice 3 : Set _) ∩ S₃₁) := by
    rw [axialTriangleBoundary_def]; ext x; simp only [Set.mem_inter_iff, Set.mem_union]; tauto
  have hinter_pt : ∀ (A B : Set (EuclideanSpace ℝ (Fin 3))) (p : EuclideanSpace ℝ (Fin 3)),
      p ∈ stdIntLattice 3 → A ∩ B = {p} →
      ((stdIntLattice 3 : Set _) ∩ A) ∩ ((stdIntLattice 3 : Set _) ∩ B) = {p} :=
    fun A B p hp hAB ↦ by
      ext x; simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
      refine ⟨fun ⟨⟨_, hxA⟩, ⟨_, hxB⟩⟩ ↦ by
        have h : x ∈ ({p} : Set _) := hAB ▸ ⟨hxA, hxB⟩; exact h, ?_⟩
      rintro rfl; have hmem : x ∈ A ∩ B := by rw [hAB]; exact Set.mem_singleton x
      exact ⟨⟨hp, hmem.1⟩, ⟨hp, hmem.2⟩⟩
  have hinc1 := Set.ncard_union_add_ncard_inter _ _ hfin12 hfin23
  have hinc2 := Set.ncard_union_add_ncard_inter _ _ (hfin12.union hfin23) hfin31
  have hv0 : !₂[(a : ℝ), 0, 0] ∈ stdIntLattice 3 :=
    axialTriangleVertices_zero a b c ▸ axialTriangleVertices_mem_stdIntLattice a b c 0
  have hv1 : !₂[0, (b : ℝ), 0] ∈ stdIntLattice 3 :=
    axialTriangleVertices_one a b c ▸ axialTriangleVertices_mem_stdIntLattice a b c 1
  have hv2 : !₂[0, 0, (c : ℝ)] ∈ stdIntLattice 3 :=
    axialTriangleVertices_two a b c ▸ axialTriangleVertices_mem_stdIntLattice a b c 2
  rw [hinter_pt S₁₂ S₂₃ !₂[0, (b : ℝ), 0] hv1 h12_23, Set.ncard_singleton] at hinc1
  have hinter2 : (((stdIntLattice 3 : Set _) ∩ S₁₂) ∪ ((stdIntLattice 3 : Set _) ∩ S₂₃)) ∩
      ((stdIntLattice 3 : Set _) ∩ S₃₁) = {!₂[(a : ℝ), 0, 0], !₂[0, 0, (c : ℝ)]} := by
    rw [Set.union_inter_distrib_right, hinter_pt S₁₂ S₃₁ !₂[(a : ℝ), 0, 0] hv0 h12_31,
      hinter_pt S₂₃ S₃₁ !₂[0, 0, (c : ℝ)] hv2 h23_31]; rfl
  rw [hinter2, Set.ncard_pair fun h ↦ ha' (by simpa using congrArg (fun p : _ ↦ p 0) h)] at hinc2
  have hc12 : ((stdIntLattice 3 : Set _) ∩ S₁₂).ncard = Int.gcd a b + 1 := by
    simpa [S₁₂, Int.gcd, Int.natAbs_neg] using ncard_stdIntLattice_inter_segment_drop2 a 0 0 b
  have hc23 : ((stdIntLattice 3 : Set _) ∩ S₂₃).ncard = Int.gcd b c + 1 := by
    have hp := ncard_stdIntLattice_inter_segment_perm
      ⟨![1, 2, 0], ![2, 0, 1], fun i ↦ by fin_cases i <;> rfl, fun i ↦ by fin_cases i <;> rfl⟩
      (axialTriangleVertices a b c 1) (axialTriangleVertices a b c 2)
    change ((stdIntLattice 3 : Set _) ∩ S₂₃).ncard = _; rw [← hp]
    simpa [Int.gcd, Int.natAbs_neg] using ncard_stdIntLattice_inter_segment_drop2 b 0 0 c
  have hc31 : ((stdIntLattice 3 : Set _) ∩ S₃₁).ncard = Int.gcd a c + 1 := by
    have hp := ncard_stdIntLattice_inter_segment_perm
      ⟨![0, 2, 1], ![0, 2, 1], fun i ↦ by fin_cases i <;> rfl, fun i ↦ by fin_cases i <;> rfl⟩
      (axialTriangleVertices a b c 2) (axialTriangleVertices a b c 0)
    change ((stdIntLattice 3 : Set _) ∩ S₃₁).ncard = _; rw [← hp]
    simpa [Int.gcd, Int.natAbs_neg, Nat.gcd_comm] using
      ncard_stdIntLattice_inter_segment_drop2 0 c a 0
  rw [hbd_eq]; omega

/-- Geometric 3D Pick proof for positive axial triangles via `axialShiftIsometry a` into
`ZLattice.planeSubmodule (b * c : ℤ) (-(a * c : ℤ)) (-(a * b : ℤ))`,
`ZLattice.pick_theorem_planeIntLattice`, cross-product area, and
`Polygon.ncard_latticePoints_segment`. -/
theorem ncard_axialTriangle_inter_stdIntLattice_pick {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (((stdIntLattice 3 : Set (EuclideanSpace ℝ (Fin 3))) ∩ axialTriangle a b c).ncard : ℝ) =
      (Nat.gcd (b * c) (Nat.gcd (a * c) (a * b)) : ℝ) / 2 +
        ((Nat.gcd a b : ℝ) + Nat.gcd a c + Nat.gcd b c) / 2 + 1 := by
  have hb_ne : (b : ℤ) ≠ 0 := by omega
  have hc_ne : (c : ℤ) ≠ 0 := by omega
  let V :=
    ZLattice.planeSubmodule ((b : ℤ) * (c : ℤ)) (-((a : ℤ) * (c : ℤ))) (-((a : ℤ) * (b : ℤ)))
  have : Fact (Module.finrank ℝ V = 2) :=
    ZLattice.fact_finrank_planeSubmodule (Or.inl (mul_ne_zero (by omega) (by omega)))
  let poly := axialShiftedPolygon a b c
  obtain ⟨o, hconv⟩ := axialShiftedPolygon_isStrictlyPosConvex hb_ne hc_ne
  have hvert : ∀ i : Fin 3, (poly i : EuclideanSpace ℝ (Fin 3)) ∈ stdIntLattice 3 := fun i ↦ by
    rw [axialShiftedPolygon_vertices_map, axialShiftIsometry_mem_stdIntLattice_iff]
    exact axialTriangleVertices_mem_stdIntLattice a b c i
  have hpick := ZLattice.pick_theorem_planeIntLattice o hconv hvert
  have hncard_hull : ((stdIntLattice 3 : Set _) ∩ Subtype.val '' poly.hull ℝ).ncard =
      ((stdIntLattice 3 : Set _) ∩ axialTriangle a b c).ncard := by
    rw [axialShiftedPolygon_hull_eq,
      ncard_stdIntLattice_inter_image (axialShiftIsometry a) (axialShiftIsometry a).injective
        (axialShiftIsometry a).surjective (fun x ↦ axialShiftIsometry_mem_stdIntLattice_iff a)]
  have hncard_bd : ((stdIntLattice 3 : Set _) ∩ Subtype.val '' frontier (poly.hull ℝ)).ncard =
      Nat.gcd a b + Nat.gcd a c + Nat.gcd b c := by
    rw [axialShiftedPolygon_frontier_hull_eq hb_ne hc_ne hconv,
      ncard_stdIntLattice_inter_image (axialShiftIsometry a) (axialShiftIsometry a).injective
        (axialShiftIsometry a).surjective (fun x ↦ axialShiftIsometry_mem_stdIntLattice_iff a),
      ncard_axialTriangleBoundary_inter_stdIntLattice (by omega) hb_ne hc_ne]; simp [Int.gcd_def]
  have harea : μHE[2].real (Subtype.val '' poly.hull ℝ) =
      Real.sqrt (((b * c : ℕ) : ℝ) ^ 2 + ((a * c : ℕ) : ℝ) ^ 2 + ((a * b : ℕ) : ℝ) ^ 2) / 2 := by
    rw [ZLattice.euclideanHausdorffMeasure_real_image_hull_eq_signedArea hconv,
      Polygon.signedArea_three]
    have hpos_area : 0 < o.areaForm (poly 1 -ᵥ poly 0) (poly 2 -ᵥ poly 0) :=
      pos_of_mul_pos_right
        (by have hs := hconv.signedArea_pos; rwa [Polygon.signedArea_three] at hs) (by positivity)
    let u : EuclideanSpace ℝ (Fin 3) := (poly 1 -ᵥ poly 0 : V)
    let v : EuclideanSpace ℝ (Fin 3) := (poly 2 -ᵥ poly 0 : V)
    have hsq : o.areaForm (poly 1 -ᵥ poly 0) (poly 2 -ᵥ poly 0) ^ 2 =
        ‖WithLp.toLp 2 (u.ofLp ⨯₃ v.ofLp)‖ ^ 2 := by
      have hpyth := o.inner_sq_add_areaForm_sq (poly 1 -ᵥ poly 0) (poly 2 -ᵥ poly 0)
      have h_in : ∀ x y : V, @inner ℝ V _ x y =
          ((x : EuclideanSpace ℝ (Fin 3)).ofLp) ⬝ᵥ ((y : EuclideanSpace ℝ (Fin 3)).ofLp) := by
        intro x y; change inner ℝ (x : EuclideanSpace ℝ (Fin 3)) (y : EuclideanSpace ℝ (Fin 3)) = _
        rw [PiLp.inner_apply, dotProduct]
        simp only [Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]; ring
      have hnu : ‖poly 1 -ᵥ poly 0‖ ^ 2 = u.ofLp ⬝ᵥ u.ofLp := by
        rw [← real_inner_self_eq_norm_sq]; exact h_in _ _
      have hnv : ‖poly 2 -ᵥ poly 0‖ ^ 2 = v.ofLp ⬝ᵥ v.ofLp := by
        rw [← real_inner_self_eq_norm_sq]; exact h_in _ _
      have hcs : ‖WithLp.toLp 2 (u.ofLp ⨯₃ v.ofLp)‖ ^ 2 =
          (u.ofLp ⨯₃ v.ofLp) ⬝ᵥ (u.ofLp ⨯₃ v.ofLp) := by
        rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, dotProduct]
        simp only [Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
      have hcm : u.ofLp ⬝ᵥ v.ofLp = v.ofLp ⬝ᵥ u.ofLp := by
        rw [← h_in (poly 1 -ᵥ poly 0) (poly 2 -ᵥ poly 0),
          ← h_in (poly 2 -ᵥ poly 0) (poly 1 -ᵥ poly 0), real_inner_comm]
      rw [hcs, cross_dot_cross, ← hnu, ← hnv, ← hcm, ← h_in (poly 1 -ᵥ poly 0) (poly 2 -ᵥ poly 0)]
      linarith
    have hcross_uv : u.ofLp ⨯₃ v.ofLp = ![(b : ℝ) * c, -((a : ℝ) * c), -((a : ℝ) * b)] := by
      have hu : u.ofLp = ![(a : ℝ), (b : ℝ), 0] := by
        ext i; change ((poly 1 : EuclideanSpace ℝ (Fin 3)) - (poly 0 : _)) i = _
        rw [axialShiftedPolygon_one, axialShiftedPolygon_zero]; fin_cases i <;> simp
      have hv : v.ofLp = ![(a : ℝ), 0, (c : ℝ)] := by
        ext i; change ((poly 2 : EuclideanSpace ℝ (Fin 3)) - (poly 0 : _)) i = _
        rw [axialShiftedPolygon_two, axialShiftedPolygon_zero]; fin_cases i <;> simp
      rw [hu, hv]; ext i; rw [cross_apply]; fin_cases i <;> simp [mul_comm]
    have hnorm_cross : ‖WithLp.toLp 2 (u.ofLp ⨯₃ v.ofLp)‖ =
        Real.sqrt (((b * c : ℕ) : ℝ) ^ 2 + ((a * c : ℕ) : ℝ) ^ 2 + ((a * b : ℕ) : ℝ) ^ 2) := by
      have hsq_ref := congrArg (fun f : Fin 3 → ℝ ↦ f 0 ^ 2 + f 1 ^ 2 + f 2 ^ 2)
        (cross_axial_edges (a : ℝ) (b : ℝ) (c : ℝ))
      rw [EuclideanSpace.norm_eq]; simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
      change Real.sqrt ((u.ofLp ⨯₃ v.ofLp) 0 ^ 2 + (u.ofLp ⨯₃ v.ofLp) 1 ^ 2 +
        (u.ofLp ⨯₃ v.ofLp) 2 ^ 2) = _; rw [hcross_uv]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hsq_ref ⊢
      congr 1; push_cast; linarith
    rw [(sq_eq_sq₀ hpos_area.le (norm_nonneg _)).mp hsq, hnorm_cross]; ring
  have hsqrt_ne :
      Real.sqrt (((b * c : ℕ) : ℝ) ^ 2 + ((a * c : ℕ) : ℝ) ^ 2 + ((a * b : ℕ) : ℝ) ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr (by
      have : 0 < ((b * c : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hb hc
      positivity)).ne'
  rw [hncard_hull, hncard_bd, harea,
    show Nat.gcd ((b : ℤ) * (c : ℤ)).natAbs (Nat.gcd (-((a : ℤ) * (c : ℤ))).natAbs
      (-((a : ℤ) * (b : ℤ))).natAbs) = Nat.gcd (b * c) (Nat.gcd (a * c) (a * b)) by
      simp only [Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_natCast],
    show Real.sqrt ((((b : ℤ) * (c : ℤ) : ℤ) : ℝ) ^ 2 + ((-((a : ℤ) * (c : ℤ)) : ℤ) : ℝ) ^ 2 +
      ((-((a : ℤ) * (b : ℤ)) : ℤ) : ℝ) ^ 2) = Real.sqrt (((b * c : ℕ) : ℝ) ^ 2 +
      ((a * c : ℕ) : ℝ) ^ 2 + ((a * b : ℕ) : ℝ) ^ 2) by congr 1; push_cast; ring] at hpick
  rw [hpick]; field_simp [hsqrt_ne]; push_cast; ring

/-- Arbitrary nonzero integer extension of the axial triangle lattice-point count formula. -/
theorem ncard_axialTriangle_inter_stdIntLattice_int {a b c : ℤ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    (((stdIntLattice 3 : Set (EuclideanSpace ℝ (Fin 3))) ∩ axialTriangle a b c).ncard : ℝ) =
      (Int.gcd (b * c) (Int.gcd (a * c) (a * b)) : ℝ) / 2 +
        ((Int.gcd a b : ℝ) + Int.gcd a c + Int.gcd b c) / 2 + 1 := by
  obtain ⟨e, he_int, he_tri, -, -⟩ := exists_octant_isometry_axialTriangle a b c
  rw [← ncard_stdIntLattice_inter_image e e.injective e.surjective he_int, he_tri,
    ncard_axialTriangle_inter_stdIntLattice_pick (Int.natAbs_pos.mpr ha)
      (Int.natAbs_pos.mpr hb) (Int.natAbs_pos.mpr hc)]
  rw [show Int.gcd (b * c) (Int.gcd (a * c) (a * b)) =
      Nat.gcd (b.natAbs * c.natAbs) (Nat.gcd (a.natAbs * c.natAbs) (a.natAbs * b.natAbs)) by
      simp only [Int.gcd_def, Int.natAbs_natCast, Int.natAbs_mul],
    show Int.gcd a b = Nat.gcd a.natAbs b.natAbs from rfl,
    show Int.gcd a c = Nat.gcd a.natAbs c.natAbs from rfl,
    show Int.gcd b c = Nat.gcd b.natAbs c.natAbs from rfl]

/-- Relative-interior integral point count (Ehrhart--Macdonald reciprocity for axial triangles). -/
theorem ncard_axialTriangleRelInterior_inter_stdIntLattice {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (((stdIntLattice 3 : Set (EuclideanSpace ℝ (Fin 3))) ∩
        axialTriangleRelInterior a b c).ncard : ℝ) =
      (Nat.gcd (b * c) (Nat.gcd (a * c) (a * b)) : ℝ) / 2 -
        ((Nat.gcd a b : ℝ) + Nat.gcd a c + Nat.gcd b c) / 2 + 1 := by
  have hfin_tri := finite_stdIntLattice_inter_bounded (isCompact_axialTriangle a b c).isBounded
  have hsplit : ((stdIntLattice 3 : Set _) ∩ axialTriangle a b c) =
      ((stdIntLattice 3 : Set _) ∩ axialTriangleRelInterior a b c) ∪
        ((stdIntLattice 3 : Set _) ∩ axialTriangleBoundary a b c) := by
    rw [← Set.inter_union_distrib_left, axialTriangleRelInterior_def,
      Set.sdiff_union_of_subset (axialTriangleBoundary_subset_axialTriangle a b c)]
  have hdisj : Disjoint ((stdIntLattice 3 : Set _) ∩ axialTriangleRelInterior a b c)
      ((stdIntLattice 3 : Set _) ∩ axialTriangleBoundary a b c) :=
    Set.disjoint_iff.mpr fun _ ⟨⟨_, h1⟩, ⟨_, h2⟩⟩ ↦
      (mem_axialTriangleRelInterior_iff_sdiff.mp h1).2 h2
  have hadd := Set.ncard_union_eq hdisj
    (hfin_tri.subset (Set.inter_subset_inter_right _
      (axialTriangleRelInterior_def a b c ▸ Set.sdiff_subset)))
    (hfin_tri.subset
      (Set.inter_subset_inter_right _ (axialTriangleBoundary_subset_axialTriangle a b c)))
  rw [← hsplit] at hadd
  have hadd_r : (((stdIntLattice 3 : Set _) ∩ axialTriangle a b c).ncard : ℝ) =
      (((stdIntLattice 3 : Set _) ∩ axialTriangleRelInterior a b c).ncard : ℝ) +
        (((stdIntLattice 3 : Set _) ∩ axialTriangleBoundary a b c).ncard : ℝ) := by
    exact_mod_cast hadd
  have hbd_r : (((stdIntLattice 3 : Set _) ∩ axialTriangleBoundary a b c).ncard : ℝ) =
       (Nat.gcd a b : ℝ) + Nat.gcd a c + Nat.gcd b c := by
    rw [ncard_axialTriangleBoundary_inter_stdIntLattice (by omega) (by omega) (by omega)]
    simp only [Int.gcd_natCast_natCast, Nat.cast_add]
  have hfull := ncard_axialTriangle_inter_stdIntLattice_pick ha hb hc; linarith

/-! ### Section 3: Egyptian Fractions, Divisibility Formulas, and Bin Partitions -/

/-- Egyptian fraction equivalence: for `0 < a, b, c, n`, `1 / a + 1 / b + 1 / c = 1 / n` in `ℚ`
iff `(n, n, n)` lies on `axialTriangle a b c`. -/
theorem egyptian_fraction_iff_mem_axialTriangle {a b c n : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hn : 0 < n) :
    (1 : ℚ) / a + 1 / b + 1 / c = 1 / n ↔ !₂[(n : ℝ), (n : ℝ), (n : ℝ)] ∈ axialTriangle a b c := by
  rw [mem_axialTriangle_iff_nonneg ha hb hc]
  have ha_q : (a : ℚ) ≠ 0 := by exact_mod_cast ha.ne'
  have hb_q : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
  have hc_q : (c : ℚ) ≠ 0 := by exact_mod_cast hc.ne'
  have hn_q : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have hcast : ((b * c : ℕ) : ℝ) * n + ((a * c : ℕ) : ℝ) * n + ((a * b : ℕ) : ℝ) * n =
      ((a * b * c : ℕ) : ℝ) ↔ ((b * c : ℕ) : ℚ) * n + ((a * c : ℕ) : ℚ) * n +
      ((a * b : ℕ) : ℚ) * n = ((a * b * c : ℕ) : ℚ) := by
    simp only [← Nat.cast_mul, ← Nat.cast_add]; exact Nat.cast_inj.trans Nat.cast_inj.symm
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Nat.cast_nonneg, true_and]
  rw [hcast]; exact ⟨fun h ↦ by
      push_cast; have hm := congrArg (· * ((a : ℚ) * b * c * n)) h
      field_simp [ha_q, hb_q, hc_q, hn_q] at hm; linarith,
    fun h ↦ by push_cast at h; field_simp [ha_q, hb_q, hc_q, hn_q]; linarith⟩

/-- Evaluation of `Nat.denumerant ![a, b, c] (k * l)` at multiples of `l = lcm(a, lcm(b, c))`
for positive `a, b, c : ℕ`. -/
theorem denumerant_mul_lcm {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (k : ℕ) :
    let l := Nat.lcm a (Nat.lcm b c)
    (Nat.denumerant ![a, b, c] (k * l) : ℝ) =
      (k : ℝ) ^ 2 *
          (Nat.gcd (l ^ 2 / (b * c)) (Nat.gcd (l ^ 2 / (a * c)) (l ^ 2 / (a * b))) : ℝ) / 2 +
        (k : ℝ) *
          ((Nat.gcd (l / a) (l / b) : ℝ) + Nat.gcd (l / a) (l / c) + Nat.gcd (l / b) (l / c)) / 2 +
        1 := by
  intro l; rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [Nat.denumerant_zero (a := ![a, b, c]) (fun i ↦ by fin_cases i <;> assumption)]
  · have hl_pos : 0 < l := Nat.lcm_pos ha (Nat.lcm_pos hb hc)
    have ha_l : a ∣ l := Nat.dvd_lcm_left a (Nat.lcm b c)
    have hb_l : b ∣ l := (Nat.dvd_lcm_left b c).trans (Nat.dvd_lcm_right a (Nat.lcm b c))
    have hc_l : c ∣ l := (Nat.dvd_lcm_right b c).trans (Nat.dvd_lcm_right a (Nat.lcm b c))
    let A := k * (l / a); let B := k * (l / b); let C := k * (l / c)
    have hdiv_mul : ∀ {u : ℕ}, u ∣ l → u * (k * (l / u)) = k * l := fun hu ↦ by
      rw [mul_left_comm, Nat.mul_div_cancel' hu]
    have hA_pos : 0 < A := Nat.mul_pos hk (Nat.div_pos (Nat.le_of_dvd hl_pos ha_l) ha)
    have hB_pos : 0 < B := Nat.mul_pos hk (Nat.div_pos (Nat.le_of_dvd hl_pos hb_l) hb)
    have hC_pos : 0 < C := Nat.mul_pos hk (Nat.div_pos (Nat.le_of_dvd hl_pos hc_l) hc)
    have hden_eq : Nat.denumerant ![a, b, c] (k * l) =
        Nat.denumerant ![B * C, A * C, A * B] (A * B * C) := by
      rw [show (k : ℤ) * l = ((k * l : ℕ) : ℤ) by push_cast; rfl,
        show (A : ℤ) * B * C = ((A * B * C : ℕ) : ℤ) by push_cast; rfl,
        Nat.denumerant_fin_three_eq_ncard, Nat.denumerant_fin_three_eq_ncard,
        Set.ncard_ofPred, Set.ncard_ofPred]
      refine Nat.card_congr (Equiv.subtypeEquivRight fun x ↦ ?_)
      have hsc : (k * l) * (B * C * x 0 + A * C * x 1 + A * B * x 2) =
          (A * B * C) * (a * x 0 + b * x 1 + c * x 2) := by
        calc (k * l) * (B * C * x 0 + A * C * x 1 + A * B * x 2)
            = (a * A) * (B * C * x 0) + (b * B) * (A * C * x 1) + (c * C) * (A * B * x 2) := by
                rw [hdiv_mul ha_l, hdiv_mul hb_l, hdiv_mul hc_l]; ring
          _ = (A * B * C) * (a * x 0 + b * x 1 + c * x 2) := by ring
      exact ⟨fun hx ↦ Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hk hl_pos) (by rw [hsc, hx, mul_comm]),
        fun hx ↦ Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (Nat.mul_pos hA_pos hB_pos) hC_pos)
          (by rw [← hsc, hx, mul_comm])⟩
    have hdiv_pair : ∀ {u v : ℕ}, 0 < u → 0 < v → u ∣ l → v ∣ l →
        (l / u) * (l / v) = l ^ 2 / (u * v) := fun {u v} hu hv hul hvl ↦
      Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hu hv) (by
        calc (u * v) * ((l / u) * (l / v)) = (u * (l / u)) * (v * (l / v)) := by ring
          _ = (u * v) * (l ^ 2 / (u * v)) := by
              rw [Nat.mul_div_cancel' hul, Nat.mul_div_cancel' hvl, ← sq,
                Nat.mul_div_cancel' (by rw [sq]; exact mul_dvd_mul hul hvl)])
    rw [hden_eq, denumerant_axial_plane hA_pos hB_pos hC_pos,
      show B * C = k ^ 2 * (l ^ 2 / (b * c)) by
        rw [← hdiv_pair hb hc hb_l hc_l]; dsimp [B, C]; ring,
      show A * C = k ^ 2 * (l ^ 2 / (a * c)) by
        rw [← hdiv_pair ha hc ha_l hc_l]; dsimp [A, C]; ring,
      show A * B = k ^ 2 * (l ^ 2 / (a * b)) by
        rw [← hdiv_pair ha hb ha_l hb_l]; dsimp [A, B]; ring,
      Nat.gcd_mul_left, Nat.gcd_mul_left,
      show Nat.gcd A B = k * Nat.gcd (l / a) (l / b) from Nat.gcd_mul_left k _ _,
      show Nat.gcd A C = k * Nat.gcd (l / a) (l / c) from Nat.gcd_mul_left k _ _,
      show Nat.gcd B C = k * Nat.gcd (l / b) (l / c) from Nat.gcd_mul_left k _ _]
    push_cast; ring

/-- Closed-form evaluation of `Nat.denumerant ![a, b, c] n` when positive integers `a, b, c` all
divide `n`. -/
theorem denumerant_of_dvd_three {a b c n : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (han : a ∣ n) (hbn : b ∣ n) (hcn : c ∣ n) :
    (Nat.denumerant ![a, b, c] n : ℝ) =
      (Nat.gcd (n ^ 2 / (b * c)) (Nat.gcd (n ^ 2 / (a * c)) (n ^ 2 / (a * b))) : ℝ) / 2 +
        ((Nat.gcd (n / a) (n / b) : ℝ) + Nat.gcd (n / a) (n / c) + Nat.gcd (n / b) (n / c)) / 2 +
        1 := by
  let l := Nat.lcm a (Nat.lcm b c); have hl_dvd : l ∣ n := Nat.lcm_dvd han (Nat.lcm_dvd hbn hcn)
  let k := n / l; have hn_eq : n = k * l := (Nat.div_mul_cancel hl_dvd).symm
  have ha_l : a ∣ l := Nat.dvd_lcm_left a (Nat.lcm b c)
  have hb_l : b ∣ l := (Nat.dvd_lcm_left b c).trans (Nat.dvd_lcm_right a (Nat.lcm b c))
  have hc_l : c ∣ l := (Nat.dvd_lcm_right b c).trans (Nat.dvd_lcm_right a (Nat.lcm b c))
  have hdiv1 : ∀ {u : ℕ}, 0 < u → u ∣ l → u ∣ n → k * (l / u) = n / u := fun hu hul hun ↦
    Nat.eq_of_mul_eq_mul_left hu (by rw [mul_left_comm, Nat.mul_div_cancel' hul, ← hn_eq,
      Nat.mul_div_cancel' hun])
  have hdiv2 : ∀ {u v : ℕ}, 0 < u → 0 < v → u ∣ l → v ∣ l → u ∣ n → v ∣ n →
      k ^ 2 * (l ^ 2 / (u * v)) = n ^ 2 / (u * v) := fun hu hv hul hvl hun hvn ↦
    Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hu hv) (by
      rw [mul_left_comm, Nat.mul_div_cancel' (by rw [sq]; exact mul_dvd_mul hul hvl),
        show k ^ 2 * l ^ 2 = n ^ 2 by rw [hn_eq]; ring,
        Nat.mul_div_cancel' (by rw [sq]; exact mul_dvd_mul hun hvn)])
  have hcor := denumerant_mul_lcm ha hb hc k; dsimp only at hcor
  rw [← (show (n : ℤ) = (k : ℤ) * l by exact_mod_cast hn_eq)] at hcor; rw [hcor]
  have hg1 : (k : ℝ) ^ 2 *
      (Nat.gcd (l ^ 2 / (b * c)) (Nat.gcd (l ^ 2 / (a * c)) (l ^ 2 / (a * b))) : ℝ) =
      (Nat.gcd (n ^ 2 / (b * c)) (Nat.gcd (n ^ 2 / (a * c)) (n ^ 2 / (a * b))) : ℝ) := by
    exact_mod_cast (by
      rw [← hdiv2 hb hc hb_l hc_l hbn hcn, ← hdiv2 ha hc ha_l hc_l han hcn,
        ← hdiv2 ha hb ha_l hb_l han hbn, ← Nat.gcd_mul_left, ← Nat.gcd_mul_left])
  have hg_pair : ∀ {u v : ℕ}, 0 < u → 0 < v → u ∣ l → v ∣ l → u ∣ n → v ∣ n →
      (k : ℝ) * (Nat.gcd (l / u) (l / v) : ℝ) = (Nat.gcd (n / u) (n / v) : ℝ) :=
    fun hu hv hul hvl hun hvn ↦ by
      exact_mod_cast (by rw [← hdiv1 hu hul hun, ← hdiv1 hv hvl hvn, ← Nat.gcd_mul_left])
  rw [hg1, mul_add, mul_add, hg_pair ha hb ha_l hb_l han hbn,
    hg_pair ha hc ha_l hc_l han hcn, hg_pair hb hc hb_l hc_l hbn hcn]

/-- Number of ways to distribute `n` indistinguishable objects among three bins. -/
noncomputable def binPartitionCount (n : ℕ) : ℕ := Nat.denumerant ![1, 1, 1] n

/-- Definitional unfolding of `binPartitionCount`. -/
theorem binPartitionCount_def (n : ℕ) : binPartitionCount n = Nat.denumerant ![1, 1, 1] n := by rfl

/-- Polynomial formula for three-bin partitions: `binPartitionCount n = n² / 2 + 3n / 2 + 1`. -/
theorem binPartitionCount_eq (n : ℕ) :
    (binPartitionCount n : ℝ) = (n : ℝ) ^ 2 / 2 + 3 * (n : ℝ) / 2 + 1 := by
  rw [binPartitionCount_def, denumerant_of_dvd_three Nat.one_pos Nat.one_pos Nat.one_pos
    (one_dvd n) (one_dvd n) (one_dvd n)]
  simp only [one_mul, Nat.div_one, Nat.gcd_self]; push_cast; ring

/-- Binomial-coefficient formula: `binPartitionCount n = Nat.choose (n + 2) 2`. -/
@[simp, grind =] theorem binPartitionCount_eq_choose (n : ℕ) :
    binPartitionCount n = (n + 2).choose 2 := by
  have h2 : 2 * binPartitionCount n = (n + 2) * (n + 1) :=
    Nat.cast_injective (R := ℝ) (by have := binPartitionCount_eq n; push_cast; linarith)
  have hch : 2 * (n + 2).choose 2 = (n + 2) * (n + 1) := by
    rw [Nat.choose_two_right, show n + 2 - 1 = n + 1 by omega]
    exact Nat.mul_div_cancel' (by rw [mul_comm]; exact (Nat.even_mul_succ_self (n + 1)).two_dvd)
  omega

/-- Coprime `(3, 4, 5)` witness: `Nat.denumerant ![4 * 5, 3 * 5, 3 * 4] (3 * 4 * 5) = 3`. -/
theorem denumerant_twenty_fifteen_twelve_sixty :
    Nat.denumerant ![4 * 5, 3 * 5, 3 * 4] (3 * 4 * 5) = 3 := by
  have h := denumerant_axial_plane (a := 3) (b := 4) (c := 5) (by decide) (by decide) (by decide)
  norm_num at h; exact Nat.cast_injective (R := ℝ) (by push_cast; exact h)

/-! ### Section 4: Concrete Intended-Domain Non-Vacuity Witnesses -/

/-- Witness `(2, 3, 6)` for `IsAxialTriangle`, `1 / 2 + 1 / 3 + 1 / 6 = 1`, and `|ℤ³ ∩ T| = 7`. -/
theorem ncard_axialTriangle_two_three_six :
    IsAxialTriangle (axialTriangle 2 3 6) ∧
      ((1 : ℚ) / 2 + 1 / 3 + 1 / 6 = 1 / 1 ∧ !₂[(1 : ℝ), 1, 1] ∈ axialTriangle 2 3 6) ∧
      ((stdIntLattice 3 : Set (EuclideanSpace ℝ (Fin 3))) ∩ axialTriangle 2 3 6).ncard = 7 := by
  refine ⟨isAxialTriangle_axialTriangle (by decide) (by decide) (by decide), ⟨by norm_num, ?_⟩, ?_⟩
  · simpa using (egyptian_fraction_iff_mem_axialTriangle (a := 2) (b := 3) (c := 6) (n := 1)
      (by decide) (by decide) (by decide) (by decide)).mp (by norm_num)
  · have h := ncard_axialTriangle_inter_stdIntLattice_pick (a := 2) (b := 3) (c := 6)
      (by decide) (by decide) (by decide); norm_num at h
    exact Nat.cast_injective (R := ℝ) (by push_cast; exact h)

/-- Relative-interior witness for `(2, 3, 6)`: `(1, 1, 1)` is the unique interior lattice point. -/
theorem ncard_axialTriangleRelInterior_two_three_six :
    ((stdIntLattice 3 : Set _) ∩ axialTriangleRelInterior 2 3 6).ncard = 1 := by
  have h := ncard_axialTriangleRelInterior_inter_stdIntLattice (a := 2) (b := 3) (c := 6)
    (by decide) (by decide) (by decide)
  have h1 : (((stdIntLattice 3 : Set _) ∩ axialTriangleRelInterior 2 3 6).ncard : ℝ) = 1 := by
    rw [show Nat.gcd (3 * 6) (Nat.gcd (2 * 6) (2 * 3)) = 6 by decide,
      show Nat.gcd 2 3 = 1 by decide, show Nat.gcd 2 6 = 2 by decide,
      show Nat.gcd 3 6 = 3 by decide] at h; linarith
  exact Nat.cast_injective (R := ℝ) (by simpa using h1)

/-- Octant-reflected witness `(-2, 3, -6)`: `|(ℤ³ ∩ axialTriangle (-2) 3 (-6))| = 7`. -/
theorem ncard_axialTriangle_neg_two_three_neg_six :
    IsAxialTriangle (axialTriangle (-2) 3 (-6)) ∧
      ((stdIntLattice 3 : Set _) ∩ axialTriangle (-2) 3 (-6)).ncard = 7 := by
  refine ⟨isAxialTriangle_axialTriangle (by decide) (by decide) (by decide), ?_⟩
  have h := ncard_axialTriangle_inter_stdIntLattice_int (a := -2) (b := 3) (c := -6)
    (by decide) (by decide) (by decide); norm_num at h
  exact Nat.cast_injective (R := ℝ) (by push_cast; exact h)

end Papers.arxiv_2610_20899

end
