module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Darren Gerrity, Ivan Soprunov, "On the
   discrete Heine-Shephard problem for four lattice polygons", arXiv:2602.16104,
   https://arxiv.org/abs/2602.16104. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_16104.PluckerReduction
public import Papers.arxiv_2602_16104.EsterovGusev

import Mathlib.Data.Nat.ModEq

/-!
# Boundary Realizability of $\mathrm{Pl}_{4,2}(\mathbb{Z})$

This module proves the elementary gcd-quotient identity together with a
verified negative-integer counterexample when $b < 0$, establishes the Generalized Chinese
Remainder Theorem congruence solver, and proves Theorem 6.2
(`thm_6_2_boundary_realizability`) from Section 6 of `arXiv:2602.16104`
(`HS-problem-four-polygons-2-9-26.tex`): every boundary point of $\mathrm{Pl}_{4,2}(\mathbb{Z})$
is realized by four (possibly degenerate) lattice segments, and hence lies in
$\mathcal{V}^{\mathrm{sf}}_{4,2}(\mathbb{Z})$.

## Main declarations

- `erratum_lemma_6_1_counterexample`: counterexample at `(a₁, a₂, b) = (2, 3, -6)` showing the
  hypothesis `0 < b` is essential in Lemma 6.1.
- `nat_gcd_div_gcd_eq`, `lemma_6_1_simple_nt`: Lemma 6.1.
- `crt_linear_system`: Generalized CRT solver.
- `thm_6_2_boundary_realizability`, `IsBoundaryPl42Int.mem_SFV42Int`: Theorem 6.2 and membership
  in $\mathcal{V}^{\mathrm{sf}}_{4,2}(\mathbb{Z})$.

## Source correspondence (`HS-problem-four-polygons-2-9-26.tex`)

- Section 6:
  `erratum_lemma_6_1_counterexample`, `nat_gcd_div_gcd_eq`, `lemma_6_1_simple_nt`,
  `crt_linear_system`, `thm_6_2_boundary_realizability`, `IsBoundaryPl42Int.mem_SFV42Int`.

## Formalization Notes

Lemma 6.1 is stated in the source paper for arbitrary $b \in \mathbb{Z}$,
which fails for $b < 0$ (e.g. `(2, 3, -6)` gives `1 ≠ -1`, proved in
`erratum_lemma_6_1_counterexample`) and relies on $0 / 0$ when $b = 0$. The sharp positive
hypothesis `0 < b` is used in `lemma_6_1_simple_nt` (and holds in Theorem 6.2 where
$b = v_{14} > 0$).
-/

public section

open AlgebraicGeometry MeasureTheory Metric Set
open scoped BigOperators Pointwise RealInnerProductSpace

namespace Papers.arxiv_2602_16104

/-! ### Elementary gcd-quotient identity and erratum counterexample -/

/-- Counterexample showing that the gcd-quotient identity fails for `b < 0`: at
`(a₁, a₂, b) = (2, 3, -6)`, the denominators are nonzero and the two sides are `1 ≠ -1`. -/
theorem erratum_lemma_6_1_counterexample :
    Int.gcd (Int.gcd 2 3 : ℤ) (-6) = 1 ∧
      (Int.gcd 2 (-6) : ℤ) ≠ 0 ∧
      (Int.gcd 3 (-6) : ℤ) ≠ 0 ∧
      ((Int.gcd ((-6) / (Int.gcd 2 (-6) : ℤ)) ((-6) / (Int.gcd 3 (-6) : ℤ)) : ℕ) : ℤ) ≠
        (-6) / ((Int.gcd 2 (-6) : ℤ) * (Int.gcd 3 (-6) : ℤ)) := by
  decide

/-- Natural-number gcd-quotient identity for `0 < b` and `Nat.gcd (Nat.gcd a₁ a₂) b = 1`. -/
theorem nat_gcd_div_gcd_eq {a₁ a₂ b : ℕ} (hb : 0 < b)
    (hgcd : Nat.gcd (Nat.gcd a₁ a₂) b = 1) :
    Nat.gcd (b / Nat.gcd a₁ b) (b / Nat.gcd a₂ b) =
      b / (Nat.gcd a₁ b * Nat.gcd a₂ b) := by
  let d₁ : ℕ := Nat.gcd a₁ b
  let d₂ : ℕ := Nat.gcd a₂ b
  have hd₁_dvd_b : d₁ ∣ b := Nat.gcd_dvd_right a₁ b
  have hd₂_dvd_b : d₂ ∣ b := Nat.gcd_dvd_right a₂ b
  have hd₁_pos : 0 < d₁ := Nat.pos_of_dvd_of_pos hd₁_dvd_b hb
  have hd₂_pos : 0 < d₂ := Nat.pos_of_dvd_of_pos hd₂_dvd_b hb
  have hcop : Nat.Coprime d₁ d₂ := by
    apply Nat.eq_one_of_dvd_one
    rw [← hgcd]
    refine Nat.dvd_gcd (Nat.dvd_gcd ?_ ?_) ?_
    · exact (Nat.gcd_dvd_left d₁ d₂).trans (Nat.gcd_dvd_left a₁ b)
    · exact (Nat.gcd_dvd_right d₁ d₂).trans (Nat.gcd_dvd_left a₂ b)
    · exact (Nat.gcd_dvd_left d₁ d₂).trans hd₁_dvd_b
  have hmul_dvd : d₁ * d₂ ∣ b := hcop.mul_dvd_of_dvd_of_dvd hd₁_dvd_b hd₂_dvd_b
  let q : ℕ := b / (d₁ * d₂)
  have hbq : b = d₁ * d₂ * q := (Nat.mul_div_cancel' hmul_dvd).symm
  have hq₁ : b / d₁ = d₂ * q := by
    calc b / d₁ = (d₁ * (d₂ * q)) / d₁ := by rw [hbq, mul_assoc]
      _ = d₂ * q := Nat.mul_div_right (d₂ * q) hd₁_pos
  have hq₂ : b / d₂ = d₁ * q := by
    calc b / d₂ = (d₂ * (d₁ * q)) / d₂ := by rw [hbq, mul_assoc, mul_left_comm d₁ d₂ q]
      _ = d₁ * q := Nat.mul_div_right (d₁ * q) hd₂_pos
  change Nat.gcd (b / d₁) (b / d₂) = q
  rw [hq₁, hq₂, Nat.gcd_mul_right, Nat.gcd_comm d₂ d₁, hcop.gcd_eq_one, one_mul]

/-- Integer gcd-quotient identity for `0 < b` and `Int.gcd (Int.gcd a₁ a₂ : ℤ) b = 1`. -/
theorem lemma_6_1_simple_nt {a₁ a₂ b : ℤ} (hb : 0 < b)
    (hgcd : Int.gcd (Int.gcd a₁ a₂ : ℤ) b = 1) :
    (Int.gcd (b / (Int.gcd a₁ b : ℤ)) (b / (Int.gcd a₂ b : ℤ)) : ℤ) =
      b / ((Int.gcd a₁ b : ℤ) * (Int.gcd a₂ b : ℤ)) := by
  have hb_nat : 0 < b.natAbs := Int.natAbs_pos.mpr hb.ne'
  have hb_cast : (b.natAbs : ℤ) = b := Int.natAbs_of_nonneg hb.le
  have hgcd_nat : Nat.gcd (Nat.gcd a₁.natAbs a₂.natAbs) b.natAbs = 1 := by
    simpa [Int.gcd_def] using hgcd
  have hnat := nat_gcd_div_gcd_eq hb_nat hgcd_nat
  have hd₁ : (Int.gcd a₁ b : ℤ) = (Nat.gcd a₁.natAbs b.natAbs : ℤ) := rfl
  have hd₂ : (Int.gcd a₂ b : ℤ) = (Nat.gcd a₂.natAbs b.natAbs : ℤ) := rfl
  have h1 : b / (Int.gcd a₁ b : ℤ) =
      ((b.natAbs / Nat.gcd a₁.natAbs b.natAbs : ℕ) : ℤ) := by
    rw [hd₁]
    nth_rw 1 [← hb_cast]
    rw [Int.natCast_ediv]
  have h2 : b / (Int.gcd a₂ b : ℤ) =
      ((b.natAbs / Nat.gcd a₂.natAbs b.natAbs : ℕ) : ℤ) := by
    rw [hd₂]
    nth_rw 1 [← hb_cast]
    rw [Int.natCast_ediv]
  have h3 : b / ((Int.gcd a₁ b : ℤ) * (Int.gcd a₂ b : ℤ)) =
      ((b.natAbs / (Nat.gcd a₁.natAbs b.natAbs * Nat.gcd a₂.natAbs b.natAbs) : ℕ) : ℤ) := by
    rw [hd₁, hd₂, ← Nat.cast_mul]
    nth_rw 1 [← hb_cast]
    rw [Int.natCast_ediv]
  rw [h1, h2, h3, Int.gcd_natCast_natCast]
  exact_mod_cast hnat

/-! ### Generalized Chinese Remainder Theorem solver -/

/-- Generalized CRT solver for a pair of linear congruences `c * u₁₂ + u₂₄ ≡ 0 [ZMOD m₂]` and
`c * u₁₃ + u₃₄ ≡ 0 [ZMOD m₃]` via `Nat.chineseRemainder'`. -/
theorem crt_linear_system {m₂ m₃ : ℕ} (hm₂ : 0 < m₂) (hm₃ : 0 < m₃)
    {u₁₂ u₁₃ u₂₄ u₃₄ : ℤ}
    (hcop₂ : Nat.Coprime u₁₂.natAbs m₂) (hcop₃ : Nat.Coprime u₁₃.natAbs m₃)
    (hcompat : u₁₃ * u₂₄ ≡ u₁₂ * u₃₄ [ZMOD Nat.gcd m₂ m₃]) :
    ∃ c : ℕ, (m₂ : ℤ) ∣ (c : ℤ) * u₁₂ + u₂₄ ∧ (m₃ : ℤ) ∣ (c : ℤ) * u₁₃ + u₃₄ := by
  have hbez₂ : u₁₂ * u₁₂.gcdA (m₂ : ℤ) + (m₂ : ℤ) * u₁₂.gcdB (m₂ : ℤ) = 1 := by
    have h := Int.gcd_eq_gcd_ab u₁₂ (m₂ : ℤ)
    have hg : Int.gcd u₁₂ (m₂ : ℤ) = 1 := by
      rw [Int.gcd_def, Int.natAbs_natCast]
      exact hcop₂
    rw [hg, Int.natCast_one] at h
    exact h.symm
  have hbez₃ : u₁₃ * u₁₃.gcdA (m₃ : ℤ) + (m₃ : ℤ) * u₁₃.gcdB (m₃ : ℤ) = 1 := by
    have h := Int.gcd_eq_gcd_ab u₁₃ (m₃ : ℤ)
    have hg : Int.gcd u₁₃ (m₃ : ℤ) = 1 := by
      rw [Int.gcd_def, Int.natAbs_natCast]
      exact hcop₃
    rw [hg, Int.natCast_one] at h
    exact h.symm
  let z₂ : ℤ := -(u₁₂.gcdA (m₂ : ℤ)) * u₂₄
  let z₃ : ℤ := -(u₁₃.gcdA (m₃ : ℤ)) * u₃₄
  have hz₂_dvd : (m₂ : ℤ) ∣ z₂ * u₁₂ + u₂₄ := by
    refine ⟨u₁₂.gcdB (m₂ : ℤ) * u₂₄, ?_⟩
    linear_combination -u₂₄ * hbez₂
  have hz₃_dvd : (m₃ : ℤ) ∣ z₃ * u₁₃ + u₃₄ := by
    refine ⟨u₁₃.gcdB (m₃ : ℤ) * u₃₄, ?_⟩
    linear_combination -u₃₄ * hbez₃
  have hm₂_ne : (m₂ : ℤ) ≠ 0 := by exact_mod_cast hm₂.ne'
  have hm₃_ne : (m₃ : ℤ) ≠ 0 := by exact_mod_cast hm₃.ne'
  let r₂ : ℕ := (z₂ % (m₂ : ℤ)).toNat
  let r₃ : ℕ := (z₃ % (m₃ : ℤ)).toNat
  have hr₂_cast : (r₂ : ℤ) = z₂ % (m₂ : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg z₂ hm₂_ne)
  have hr₃_cast : (r₃ : ℤ) = z₃ % (m₃ : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg z₃ hm₃_ne)
  have hr₂_sub : (m₂ : ℤ) ∣ (r₂ : ℤ) - z₂ := by
    rw [hr₂_cast]
    exact ⟨-(z₂ / (m₂ : ℤ)), by linarith [Int.emod_add_mul_ediv z₂ (m₂ : ℤ)]⟩
  have hr₃_sub : (m₃ : ℤ) ∣ (r₃ : ℤ) - z₃ := by
    rw [hr₃_cast]
    exact ⟨-(z₃ / (m₃ : ℤ)), by linarith [Int.emod_add_mul_ediv z₃ (m₃ : ℤ)]⟩
  have hr₂_dvd : (m₂ : ℤ) ∣ (r₂ : ℤ) * u₁₂ + u₂₄ := by
    have hrew : (r₂ : ℤ) * u₁₂ + u₂₄ = ((r₂ : ℤ) - z₂) * u₁₂ + (z₂ * u₁₂ + u₂₄) := by ring
    rw [hrew]
    exact dvd_add (dvd_mul_of_dvd_left hr₂_sub u₁₂) hz₂_dvd
  have hr₃_dvd : (m₃ : ℤ) ∣ (r₃ : ℤ) * u₁₃ + u₃₄ := by
    have hrew : (r₃ : ℤ) * u₁₃ + u₃₄ = ((r₃ : ℤ) - z₃) * u₁₃ + (z₃ * u₁₃ + u₃₄) := by ring
    rw [hrew]
    exact dvd_add (dvd_mul_of_dvd_left hr₃_sub u₁₃) hz₃_dvd
  let g : ℕ := Nat.gcd m₂ m₃
  have hg_dvd_m₂ : (g : ℤ) ∣ (m₂ : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left m₂ m₃)
  have hg_dvd_m₃ : (g : ℤ) ∣ (m₃ : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right m₂ m₃)
  have hcomp_dvd : (g : ℤ) ∣ u₁₂ * u₃₄ - u₁₃ * u₂₄ := Int.modEq_iff_dvd.mp hcompat
  have hg_prod_dvd : (g : ℤ) ∣ ((r₂ : ℤ) - (r₃ : ℤ)) * (u₁₂ * u₁₃) := by
    have hid : ((r₂ : ℤ) - (r₃ : ℤ)) * (u₁₂ * u₁₃) =
        u₁₃ * ((r₂ : ℤ) * u₁₂ + u₂₄) - u₁₂ * ((r₃ : ℤ) * u₁₃ + u₃₄) +
          (u₁₂ * u₃₄ - u₁₃ * u₂₄) := by ring
    rw [hid]
    exact dvd_add
      (dvd_sub (dvd_mul_of_dvd_right (hg_dvd_m₂.trans hr₂_dvd) u₁₃)
        (dvd_mul_of_dvd_right (hg_dvd_m₃.trans hr₃_dvd) u₁₂))
      hcomp_dvd
  have hg_cop : Nat.Coprime g (u₁₂ * u₁₃).natAbs := by
    rw [Int.natAbs_mul]
    refine Nat.Coprime.mul_right ?_ ?_
    · exact hcop₂.symm.coprime_dvd_left (Nat.gcd_dvd_left m₂ m₃)
    · exact hcop₃.symm.coprime_dvd_left (Nat.gcd_dvd_right m₂ m₃)
  have hg_sub_dvd : (g : ℤ) ∣ (r₂ : ℤ) - (r₃ : ℤ) := by
    rw [Int.natCast_dvd] at hg_prod_dvd ⊢
    rw [Int.natAbs_mul] at hg_prod_dvd
    exact hg_cop.dvd_of_dvd_mul_right hg_prod_dvd
  have hmod_int : (r₃ : ℤ) ≡ (r₂ : ℤ) [ZMOD (g : ℤ)] := Int.modEq_iff_dvd.mpr hg_sub_dvd
  have hmod : r₂ ≡ r₃ [MOD Nat.gcd m₂ m₃] := (Int.natCast_modEq_iff.mp hmod_int).symm
  obtain ⟨c, hc₂, hc₃⟩ := Nat.chineseRemainder' hmod
  refine ⟨c, ?_, ?_⟩
  · have hc₂_dvd : (m₂ : ℤ) ∣ (c : ℤ) - (r₂ : ℤ) :=
      Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr hc₂.symm)
    have hrew : (c : ℤ) * u₁₂ + u₂₄ = ((c : ℤ) - (r₂ : ℤ)) * u₁₂ + ((r₂ : ℤ) * u₁₂ + u₂₄) := by
      ring
    rw [hrew]
    exact dvd_add (dvd_mul_of_dvd_left hc₂_dvd u₁₂) hr₂_dvd
  · have hc₃_dvd : (m₃ : ℤ) ∣ (c : ℤ) - (r₃ : ℤ) :=
      Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr hc₃.symm)
    have hrew : (c : ℤ) * u₁₃ + u₃₄ = ((c : ℤ) - (r₃ : ℤ)) * u₁₃ + ((r₃ : ℤ) * u₁₃ + u₃₄) := by
      ring
    rw [hrew]
    exact dvd_add (dvd_mul_of_dvd_left hc₃_dvd u₁₃) hr₃_dvd

/-! ### Boundary realizability (`Theorem 6.2`) -/

private lemma realized_by_latticeSeg_perm {σ : Equiv.Perm (Fin 4)}
    {v : MvPolynomial (Fin 4) ℤ}
    (h : ∃ P : Fin 4 → Set (EuclideanSpace ℝ (Fin 2)),
      (∀ i, IsLatticeSeg (P i)) ∧
        ∀ i j : Fin 4, i < j →
          ((edgeCoeff4 (permForm4 σ v) i j : ℤ) : ℝ) = normMixedArea (P i) (P j)) :
    ∃ P : Fin 4 → Set (EuclideanSpace ℝ (Fin 2)),
      (∀ i, IsLatticeSeg (P i)) ∧
        ∀ i j : Fin 4, i < j → ((edgeCoeff4 v i j : ℤ) : ℝ) = normMixedArea (P i) (P j) := by
  rcases h with ⟨P, hP_seg, hP_eq⟩
  refine ⟨fun i ↦ P (σ i), fun i ↦ hP_seg (σ i), fun i j hij ↦ ?_⟩
  have hperm : edgeCoeff4 v i j = edgeCoeff4 (permForm4 σ v) (σ i) (σ j) := by
    rw [edgeCoeff4_permForm4, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rw [hperm]
  rcases lt_or_gt_of_ne (σ.injective.ne hij.ne) with hlt | hgt
  · exact hP_eq (σ i) (σ j) hlt
  · rw [edgeCoeff4_comm, normMixedArea_comm]
    exact hP_eq (σ j) (σ i) hgt

private lemma realized_by_latticeSeg_zero_vertex0 {w : MvPolynomial (Fin 4) ℤ}
    (hw : w ∈ Pl42Int) (hz : ∀ j : Fin 4, j ≠ 0 → edgeCoeff4 w 0 j = 0) :
    ∃ P : Fin 4 → Set (EuclideanSpace ℝ (Fin 2)),
      (∀ i, IsLatticeSeg (P i)) ∧
        ∀ i j : Fin 4, i < j → ((edgeCoeff4 w i j : ℤ) : ℝ) = normMixedArea (P i) (P j) := by
  have hw_nn := (mem_Pl42Int_iff.mp hw).2.1
  let c₁₂ : ℕ := (edgeCoeff4 w 1 2).natAbs
  let c₁₃ : ℕ := (edgeCoeff4 w 1 3).natAbs
  let c₂₃ : ℕ := (edgeCoeff4 w 2 3).natAbs
  have hc₁₂ : (c₁₂ : ℤ) = edgeCoeff4 w 1 2 := Int.natAbs_of_nonneg (hw_nn 1 2 (by decide))
  have hc₁₃ : (c₁₃ : ℤ) = edgeCoeff4 w 1 3 := Int.natAbs_of_nonneg (hw_nn 1 3 (by decide))
  have hc₂₃ : (c₂₃ : ℤ) = edgeCoeff4 w 2 3 := Int.natAbs_of_nonneg (hw_nn 2 3 (by decide))
  obtain ⟨Q, hQ_seg, hQ12, hQ13, hQ23⟩ := sfForm3_realized_by_latticeSeg c₁₂ c₁₃ c₂₃
  let P : Fin 4 → Set (EuclideanSpace ℝ (Fin 2)) :=
    fun i ↦ match i with | 0 => latticeSeg 0 0 | 1 => Q 0 | 2 => Q 1 | 3 => Q 2
  have hzero_left : ∀ k : Fin 3, normMixedArea (latticeSeg 0 0) (Q k) = 0 := fun k ↦ by
    obtain ⟨a, b, hk⟩ := isLatticeSeg_iff.mp (hQ_seg k)
    rw [hk, normMixedArea_latticeSeg, Polygon.intDet2_def]
    simp
  refine ⟨P, fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · fin_cases i
    · exact isLatticeSeg_latticeSeg 0 0
    · exact hQ_seg 0
    · exact hQ_seg 1
    · exact hQ_seg 2
  · fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | dsimp only [P]
    · rw [show (⟨0, by decide⟩ : Fin 4) = 0 from rfl,
        show (⟨1, by decide⟩ : Fin 4) = 1 from rfl, hz 1 (by decide), Int.cast_zero,
        (hzero_left 0).symm]
    · rw [show (⟨0, by decide⟩ : Fin 4) = 0 from rfl,
        show (⟨2, by decide⟩ : Fin 4) = 2 from rfl, hz 2 (by decide), Int.cast_zero,
        (hzero_left 1).symm]
    · rw [show (⟨0, by decide⟩ : Fin 4) = 0 from rfl,
        show (⟨3, by decide⟩ : Fin 4) = 3 from rfl, hz 3 (by decide), Int.cast_zero,
        (hzero_left 2).symm]
    · rw [show (⟨1, by decide⟩ : Fin 4) = 1 from rfl,
        show (⟨2, by decide⟩ : Fin 4) = 2 from rfl, ← hc₁₂, Int.cast_natCast]
      exact hQ12
    · rw [show (⟨1, by decide⟩ : Fin 4) = 1 from rfl,
        show (⟨3, by decide⟩ : Fin 4) = 3 from rfl, ← hc₁₃, Int.cast_natCast]
      exact hQ13
    · rw [show (⟨2, by decide⟩ : Fin 4) = 2 from rfl,
        show (⟨3, by decide⟩ : Fin 4) = 3 from rfl, ← hc₂₃, Int.cast_natCast]
      exact hQ23

private lemma latticeSeg_four_realizes {v₀₁ v₀₂ v₀₃ v₁₂ v₁₃ v₂₃ : ℤ}
    (hv₀₁ : 0 ≤ v₀₁) (hv₀₂ : 0 ≤ v₀₂) (hv₀₃ : 0 ≤ v₀₃)
    {a b c : ℤ}
    (h12 : |a * v₀₂ - b * v₀₁| = v₁₂)
    (h13 : |a * v₀₃ - c * v₀₁| = v₁₃)
    (h23 : |b * v₀₃ - c * v₀₂| = v₂₃)
    {u : MvPolynomial (Fin 4) ℤ}
    (hu01 : edgeCoeff4 u 0 1 = v₀₁) (hu02 : edgeCoeff4 u 0 2 = v₀₂)
    (hu03 : edgeCoeff4 u 0 3 = v₀₃) (hu12 : edgeCoeff4 u 1 2 = v₁₂)
    (hu13 : edgeCoeff4 u 1 3 = v₁₃) (hu23 : edgeCoeff4 u 2 3 = v₂₃) :
    ∃ P : Fin 4 → Set (EuclideanSpace ℝ (Fin 2)),
      (∀ i, IsLatticeSeg (P i)) ∧
        ∀ i j : Fin 4, i < j → ((edgeCoeff4 u i j : ℤ) : ℝ) = normMixedArea (P i) (P j) := by
  let P : Fin 4 → Set (EuclideanSpace ℝ (Fin 2)) :=
    fun i ↦ match i with
      | 0 => latticeSeg 0 ![1, 0]
      | 1 => latticeSeg 0 ![a, v₀₁]
      | 2 => latticeSeg 0 ![b, v₀₂]
      | 3 => latticeSeg 0 ![c, v₀₃]
  refine ⟨P, fun i ↦ by fin_cases i <;> exact isLatticeSeg_latticeSeg _ _, fun i j hij ↦ ?_⟩
  fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) |
    (dsimp only [P]; simp only [normMixedArea_latticeSeg_zero])
  · rw [show (⟨0, by decide⟩ : Fin 4) = 0 from rfl,
      show (⟨1, by decide⟩ : Fin 4) = 1 from rfl, hu01]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_one, one_mul, Int.cast_zero,
      zero_mul, sub_zero]
    exact (abs_of_nonneg (by exact_mod_cast hv₀₁)).symm
  · rw [show (⟨0, by decide⟩ : Fin 4) = 0 from rfl,
      show (⟨2, by decide⟩ : Fin 4) = 2 from rfl, hu02]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_one, one_mul, Int.cast_zero,
      zero_mul, sub_zero]
    exact (abs_of_nonneg (by exact_mod_cast hv₀₂)).symm
  · rw [show (⟨0, by decide⟩ : Fin 4) = 0 from rfl,
      show (⟨3, by decide⟩ : Fin 4) = 3 from rfl, hu03]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_one, one_mul, Int.cast_zero,
      zero_mul, sub_zero]
    exact (abs_of_nonneg (by exact_mod_cast hv₀₃)).symm
  · rw [show (⟨1, by decide⟩ : Fin 4) = 1 from rfl,
      show (⟨2, by decide⟩ : Fin 4) = 2 from rfl, hu12]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have h12R : |((a * v₀₂ - b * v₀₁ : ℤ) : ℝ)| = (v₁₂ : ℝ) := by exact_mod_cast h12
    simpa [mul_comm (v₀₁ : ℝ) (b : ℝ)] using h12R.symm
  · rw [show (⟨1, by decide⟩ : Fin 4) = 1 from rfl,
      show (⟨3, by decide⟩ : Fin 4) = 3 from rfl, hu13]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have h13R : |((a * v₀₃ - c * v₀₁ : ℤ) : ℝ)| = (v₁₃ : ℝ) := by exact_mod_cast h13
    simpa [mul_comm (v₀₁ : ℝ) (c : ℝ)] using h13R.symm
  · rw [show (⟨2, by decide⟩ : Fin 4) = 2 from rfl,
      show (⟨3, by decide⟩ : Fin 4) = 3 from rfl, hu23]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have h23R : |((b * v₀₃ - c * v₀₂ : ℤ) : ℝ)| = (v₂₃ : ℝ) := by exact_mod_cast h23
    simpa [mul_comm (v₀₂ : ℝ) (c : ℝ)] using h23R.symm

private lemma gcd_erase0_nat {u : MvPolynomial (Fin 4) ℤ} :
    Finset.gcd (Finset.univ.erase (0 : Fin 4)) (fun j ↦ (edgeCoeff4 u 0 j).natAbs) =
      Nat.gcd (Nat.gcd (edgeCoeff4 u 0 1).natAbs (edgeCoeff4 u 0 2).natAbs)
        (edgeCoeff4 u 0 3).natAbs := by
  have h0 : Finset.univ.erase (0 : Fin 4) = {1, 2, 3} := by decide
  rw [h0]
  simp only [Finset.gcd_insert, Finset.gcd_singleton, normalize_apply, normUnit_eq_one,
    Units.val_one, mul_one]
  exact (Nat.gcd_assoc _ _ _).symm

private lemma realized_by_latticeSeg_aligned_boundary {u : MvPolynomial (Fin 4) ℤ}
    (hu_prim : IsK4Primitive u)
    (heq : edgeCoeff4 u 0 2 * edgeCoeff4 u 1 3 =
      edgeCoeff4 u 0 3 * edgeCoeff4 u 1 2 + edgeCoeff4 u 0 1 * edgeCoeff4 u 2 3) :
    ∃ P : Fin 4 → Set (EuclideanSpace ℝ (Fin 2)),
      (∀ i, IsLatticeSeg (P i)) ∧
        ∀ i j : Fin 4, i < j → ((edgeCoeff4 u i j : ℤ) : ℝ) = normMixedArea (P i) (P j) := by
  obtain ⟨hu_pl, hu_gcd⟩ := isK4Primitive_iff.mp hu_prim
  have hu_nn := (mem_Pl42Int_iff.mp hu_pl).2.1
  let v₀₁ : ℤ := edgeCoeff4 u 0 1
  let v₀₂ : ℤ := edgeCoeff4 u 0 2
  let v₀₃ : ℤ := edgeCoeff4 u 0 3
  let v₁₂ : ℤ := edgeCoeff4 u 1 2
  let v₁₃ : ℤ := edgeCoeff4 u 1 3
  let v₂₃ : ℤ := edgeCoeff4 u 2 3
  have hv₀₁ : 0 ≤ v₀₁ := hu_nn 0 1 (by decide)
  have hv₀₂ : 0 ≤ v₀₂ := hu_nn 0 2 (by decide)
  have hv₀₃ : 0 ≤ v₀₃ := hu_nn 0 3 (by decide)
  have hv₁₂ : 0 ≤ v₁₂ := hu_nn 1 2 (by decide)
  have hv₁₃ : 0 ≤ v₁₃ := hu_nn 1 3 (by decide)
  have hv₂₃ : 0 ≤ v₂₃ := hu_nn 2 3 (by decide)
  have hgcd0 : Nat.gcd (Nat.gcd v₀₁.natAbs v₀₂.natAbs) v₀₃.natAbs = 1 := by
    simpa [gcd_erase0_nat] using hu_gcd 0
  rcases eq_or_lt_of_le hv₀₃ with hv03_zero | hv03_pos
  · have hv₀₃_eq : v₀₃ = 0 := hv03_zero.symm
    have hcop012 : Nat.Coprime v₀₁.natAbs v₀₂.natAbs := by
      have hv03_nat : v₀₃.natAbs = 0 := by rw [hv₀₃_eq]; rfl
      simpa [hv03_nat] using hgcd0
    have hbez : v₀₁ * v₀₁.gcdA v₀₂ + v₀₂ * v₀₁.gcdB v₀₂ = 1 := by
      have h := Int.gcd_eq_gcd_ab v₀₁ v₀₂
      have hg : Int.gcd v₀₁ v₀₂ = 1 := hcop012
      rw [hg, Int.natCast_one] at h
      exact h.symm
    let a : ℤ := v₁₂ * v₀₁.gcdB v₀₂
    let b : ℤ := -(v₁₂ * v₀₁.gcdA v₀₂)
    let c : ℤ := v₁₃ * v₀₁.gcdA v₀₂ + v₂₃ * v₀₁.gcdB v₀₂
    have heq' : v₀₂ * v₁₃ = v₀₁ * v₂₃ := by
      have h : v₀₂ * v₁₃ = v₀₃ * v₁₂ + v₀₁ * v₂₃ := heq
      rw [hv₀₃_eq, zero_mul, zero_add] at h
      exact h
    have h12_eq : a * v₀₂ - b * v₀₁ = v₁₂ := by
      calc a * v₀₂ - b * v₀₁
          = v₁₂ * (v₀₁ * v₀₁.gcdA v₀₂ + v₀₂ * v₀₁.gcdB v₀₂) := by
            simp only [a, b]; ring
        _ = v₁₂ := by rw [hbez, mul_one]
    have hc01 : c * v₀₁ = v₁₃ := by
      calc c * v₀₁ = v₁₃ * (v₀₁ * v₀₁.gcdA v₀₂) + (v₀₁ * v₂₃) * v₀₁.gcdB v₀₂ := by
            simp only [c]; ring
        _ = v₁₃ * (v₀₁ * v₀₁.gcdA v₀₂) + (v₀₂ * v₁₃) * v₀₁.gcdB v₀₂ := by rw [heq']
        _ = v₁₃ * (v₀₁ * v₀₁.gcdA v₀₂ + v₀₂ * v₀₁.gcdB v₀₂) := by ring
        _ = v₁₃ := by rw [hbez, mul_one]
    have hc02 : c * v₀₂ = v₂₃ := by
      calc c * v₀₂ = (v₀₂ * v₁₃) * v₀₁.gcdA v₀₂ + v₂₃ * (v₀₂ * v₀₁.gcdB v₀₂) := by
            simp only [c]; ring
        _ = (v₀₁ * v₂₃) * v₀₁.gcdA v₀₂ + v₂₃ * (v₀₂ * v₀₁.gcdB v₀₂) := by rw [heq']
        _ = v₂₃ * (v₀₁ * v₀₁.gcdA v₀₂ + v₀₂ * v₀₁.gcdB v₀₂) := by ring
        _ = v₂₃ := by rw [hbez, mul_one]
    have h12 : |a * v₀₂ - b * v₀₁| = v₁₂ := by rw [h12_eq, abs_of_nonneg hv₁₂]
    have h13 : |a * v₀₃ - c * v₀₁| = v₁₃ := by
      rw [hv₀₃_eq, mul_zero, zero_sub, hc01, abs_neg, abs_of_nonneg hv₁₃]
    have h23 : |b * v₀₃ - c * v₀₂| = v₂₃ := by
      rw [hv₀₃_eq, mul_zero, zero_sub, hc02, abs_neg, abs_of_nonneg hv₂₃]
    exact latticeSeg_four_realizes hv₀₁ hv₀₂ hv₀₃ h12 h13 h23 rfl rfl rfl rfl rfl rfl
  · let g₂ : ℕ := Int.gcd v₀₁ v₀₃
    let g₃ : ℕ := Int.gcd v₀₂ v₀₃
    have hv03_nat_pos : 0 < v₀₃.natAbs := Int.natAbs_pos.mpr hv03_pos.ne'
    have hg₂_dvd_01 : g₂ ∣ v₀₁.natAbs := Nat.gcd_dvd_left v₀₁.natAbs v₀₃.natAbs
    have hg₂_dvd_03 : g₂ ∣ v₀₃.natAbs := Nat.gcd_dvd_right v₀₁.natAbs v₀₃.natAbs
    have hg₃_dvd_02 : g₃ ∣ v₀₂.natAbs := Nat.gcd_dvd_left v₀₂.natAbs v₀₃.natAbs
    have hg₃_dvd_03 : g₃ ∣ v₀₃.natAbs := Nat.gcd_dvd_right v₀₂.natAbs v₀₃.natAbs
    have hg₂_pos : 0 < g₂ := Nat.pos_of_dvd_of_pos hg₂_dvd_03 hv03_nat_pos
    have hg₃_pos : 0 < g₃ := Nat.pos_of_dvd_of_pos hg₃_dvd_03 hv03_nat_pos
    have hg₂_dvdZ_01 : (g₂ : ℤ) ∣ v₀₁ := Int.natCast_dvd.mpr hg₂_dvd_01
    have hg₂_dvdZ_03 : (g₂ : ℤ) ∣ v₀₃ := Int.natCast_dvd.mpr hg₂_dvd_03
    have hg₃_dvdZ_02 : (g₃ : ℤ) ∣ v₀₂ := Int.natCast_dvd.mpr hg₃_dvd_02
    have hg₃_dvdZ_03 : (g₃ : ℤ) ∣ v₀₃ := Int.natCast_dvd.mpr hg₃_dvd_03
    have hcop_g₂_02 : Nat.Coprime g₂ v₀₂.natAbs := by
      apply Nat.eq_one_of_dvd_one
      rw [← hgcd0]
      exact Nat.dvd_gcd (Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans hg₂_dvd_01)
        (Nat.gcd_dvd_right _ _)) ((Nat.gcd_dvd_left _ _).trans hg₂_dvd_03)
    have hcop_g₃_01 : Nat.Coprime g₃ v₀₁.natAbs := by
      apply Nat.eq_one_of_dvd_one
      rw [← hgcd0]
      exact Nat.dvd_gcd (Nat.dvd_gcd (Nat.gcd_dvd_right _ _)
        ((Nat.gcd_dvd_left _ _).trans hg₃_dvd_02)) ((Nat.gcd_dvd_left _ _).trans hg₃_dvd_03)
    have hcop_g₂_g₃ : Nat.Coprime g₂ g₃ := by
      apply Nat.eq_one_of_dvd_one
      rw [← hgcd0]
      exact Nat.dvd_gcd (Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans hg₂_dvd_01)
        ((Nat.gcd_dvd_right _ _).trans hg₃_dvd_02)) ((Nat.gcd_dvd_left _ _).trans hg₂_dvd_03)
    have hg₂_dvdZ_13 : (g₂ : ℤ) ∣ v₁₃ := by
      have hmul : (g₂ : ℤ) ∣ v₀₂ * v₁₃ := by
        have heqv : v₀₂ * v₁₃ = v₀₃ * v₁₂ + v₀₁ * v₂₃ := heq
        rw [heqv]
        exact dvd_add (dvd_mul_of_dvd_left hg₂_dvdZ_03 v₁₂)
          (dvd_mul_of_dvd_left hg₂_dvdZ_01 v₂₃)
      rw [Int.natCast_dvd] at hmul ⊢
      rw [Int.natAbs_mul] at hmul
      exact hcop_g₂_02.dvd_of_dvd_mul_left hmul
    have hg₃_dvdZ_23 : (g₃ : ℤ) ∣ v₂₃ := by
      have hmul : (g₃ : ℤ) ∣ v₀₁ * v₂₃ := by
        have heqv : v₀₂ * v₁₃ = v₀₃ * v₁₂ + v₀₁ * v₂₃ := heq
        have hsub : v₀₁ * v₂₃ = v₀₂ * v₁₃ - v₀₃ * v₁₂ := by linarith
        rw [hsub]
        exact dvd_sub (dvd_mul_of_dvd_left hg₃_dvdZ_02 v₁₃)
          (dvd_mul_of_dvd_left hg₃_dvdZ_03 v₁₂)
      rw [Int.natCast_dvd] at hmul ⊢
      rw [Int.natAbs_mul] at hmul
      exact hcop_g₃_01.dvd_of_dvd_mul_left hmul
    let m₂ : ℕ := v₀₃.natAbs / g₂
    let m₃ : ℕ := v₀₃.natAbs / g₃
    have hm₂_pos : 0 < m₂ := Nat.div_pos (Nat.le_of_dvd hv03_nat_pos hg₂_dvd_03) hg₂_pos
    have hm₃_pos : 0 < m₃ := Nat.div_pos (Nat.le_of_dvd hv03_nat_pos hg₃_dvd_03) hg₃_pos
    let u₁₂ : ℤ := v₀₁ / (g₂ : ℤ)
    let u₁₃ : ℤ := v₀₂ / (g₃ : ℤ)
    let u₂₄ : ℤ := v₁₃ / (g₂ : ℤ)
    let u₃₄ : ℤ := v₂₃ / (g₃ : ℤ)
    have hu₁₂_mul : u₁₂ * (g₂ : ℤ) = v₀₁ := Int.ediv_mul_cancel hg₂_dvdZ_01
    have hu₁₃_mul : u₁₃ * (g₃ : ℤ) = v₀₂ := Int.ediv_mul_cancel hg₃_dvdZ_02
    have hu₂₄_mul : u₂₄ * (g₂ : ℤ) = v₁₃ := Int.ediv_mul_cancel hg₂_dvdZ_13
    have hu₃₄_mul : u₃₄ * (g₃ : ℤ) = v₂₃ := Int.ediv_mul_cancel hg₃_dvdZ_23
    have hm₂_mul : (m₂ : ℤ) * (g₂ : ℤ) = v₀₃ := by
      have hm : m₂ * g₂ = v₀₃.natAbs := Nat.div_mul_cancel hg₂_dvd_03
      have hmZ : ((m₂ * g₂ : ℕ) : ℤ) = (v₀₃.natAbs : ℤ) := congrArg Nat.cast hm
      rwa [Nat.cast_mul, Int.natAbs_of_nonneg hv₀₃] at hmZ
    have hm₃_mul : (m₃ : ℤ) * (g₃ : ℤ) = v₀₃ := by
      have hm : m₃ * g₃ = v₀₃.natAbs := Nat.div_mul_cancel hg₃_dvd_03
      have hmZ : ((m₃ * g₃ : ℕ) : ℤ) = (v₀₃.natAbs : ℤ) := congrArg Nat.cast hm
      rwa [Nat.cast_mul, Int.natAbs_of_nonneg hv₀₃] at hmZ
    have hcop₂ : Nat.Coprime u₁₂.natAbs m₂ := by
      have hu₁₂_nat : u₁₂.natAbs = v₀₁.natAbs / g₂ := by
        have h : ((v₀₁.natAbs / g₂ : ℕ) : ℤ) * (g₂ : ℤ) = u₁₂ * (g₂ : ℤ) := by
          rw [hu₁₂_mul, ← Nat.cast_mul, Nat.div_mul_cancel hg₂_dvd_01, Int.natAbs_of_nonneg hv₀₁]
        have hg₂_ne : (g₂ : ℤ) ≠ 0 := by exact_mod_cast hg₂_pos.ne'
        have hu_eq : u₁₂ = ((v₀₁.natAbs / g₂ : ℕ) : ℤ) := (mul_right_cancel₀ hg₂_ne h).symm
        rw [hu_eq, Int.natAbs_natCast]
      rw [hu₁₂_nat]
      exact Nat.coprime_div_gcd_div_gcd hg₂_pos
    have hcop₃ : Nat.Coprime u₁₃.natAbs m₃ := by
      have hu₁₃_nat : u₁₃.natAbs = v₀₂.natAbs / g₃ := by
        have h : ((v₀₂.natAbs / g₃ : ℕ) : ℤ) * (g₃ : ℤ) = u₁₃ * (g₃ : ℤ) := by
          rw [hu₁₃_mul, ← Nat.cast_mul, Nat.div_mul_cancel hg₃_dvd_02, Int.natAbs_of_nonneg hv₀₂]
        have hg₃_ne : (g₃ : ℤ) ≠ 0 := by exact_mod_cast hg₃_pos.ne'
        have hu_eq : u₁₃ = ((v₀₂.natAbs / g₃ : ℕ) : ℤ) := (mul_right_cancel₀ hg₃_ne h).symm
        rw [hu_eq, Int.natAbs_natCast]
      rw [hu₁₃_nat]
      exact Nat.coprime_div_gcd_div_gcd hg₃_pos
    have hgcd_int : Int.gcd (Int.gcd v₀₁ v₀₂ : ℤ) v₀₃ = 1 := by
      simpa [Int.gcd_def] using hgcd0
    have hlem61 := lemma_6_1_simple_nt hv03_pos hgcd_int
    let g : ℕ := Nat.gcd m₂ m₃
    have hg_eq : (g : ℤ) = v₀₃ / ((g₂ : ℤ) * (g₃ : ℤ)) := by
      have hcast_m₂ : (m₂ : ℤ) = v₀₃ / (g₂ : ℤ) := by
        have h := congrArg (fun x : ℤ ↦ x / (g₂ : ℤ)) hm₂_mul
        have hg₂_ne : (g₂ : ℤ) ≠ 0 := by exact_mod_cast hg₂_pos.ne'
        simpa [Int.mul_ediv_cancel _ hg₂_ne] using h
      have hcast_m₃ : (m₃ : ℤ) = v₀₃ / (g₃ : ℤ) := by
        have h := congrArg (fun x : ℤ ↦ x / (g₃ : ℤ)) hm₃_mul
        have hg₃_ne : (g₃ : ℤ) ≠ 0 := by exact_mod_cast hg₃_pos.ne'
        simpa [Int.mul_ediv_cancel _ hg₃_ne] using h
      calc (g : ℤ) = (Int.gcd (m₂ : ℤ) (m₃ : ℤ) : ℤ) := by rw [Int.gcd_natCast_natCast]
        _ = (Int.gcd (v₀₃ / (g₂ : ℤ)) (v₀₃ / (g₃ : ℤ)) : ℤ) := by rw [hcast_m₂, hcast_m₃]
        _ = v₀₃ / ((g₂ : ℤ) * (g₃ : ℤ)) := hlem61
    have hg_mul : (g₂ : ℤ) * (g₃ : ℤ) * (g : ℤ) = v₀₃ := by
      have hdvd : (g₂ : ℤ) * (g₃ : ℤ) ∣ v₀₃ := by
        rw [← Nat.cast_mul, Int.natCast_dvd]
        exact hcop_g₂_g₃.mul_dvd_of_dvd_of_dvd hg₂_dvd_03 hg₃_dvd_03
      rw [hg_eq, mul_comm ((g₂ : ℤ) * (g₃ : ℤ)) _, Int.ediv_mul_cancel hdvd]
    have hcompat : u₁₃ * u₂₄ ≡ u₁₂ * u₃₄ [ZMOD Nat.gcd m₂ m₃] := by
      have heqv : v₀₂ * v₁₃ = v₀₃ * v₁₂ + v₀₁ * v₂₃ := heq
      have hprod : ((g₂ : ℤ) * (g₃ : ℤ)) * (u₁₃ * u₂₄) =
          ((g₂ : ℤ) * (g₃ : ℤ)) * ((g : ℤ) * v₁₂ + u₁₂ * u₃₄) := by
        calc ((g₂ : ℤ) * (g₃ : ℤ)) * (u₁₃ * u₂₄)
            = (u₁₃ * (g₃ : ℤ)) * (u₂₄ * (g₂ : ℤ)) := by ring
          _ = v₀₂ * v₁₃ := by rw [hu₁₃_mul, hu₂₄_mul]
          _ = v₀₃ * v₁₂ + v₀₁ * v₂₃ := heqv
          _ = ((g₂ : ℤ) * (g₃ : ℤ) * (g : ℤ)) * v₁₂ +
                (u₁₂ * (g₂ : ℤ)) * (u₃₄ * (g₃ : ℤ)) := by rw [hg_mul, hu₁₂_mul, hu₃₄_mul]
          _ = ((g₂ : ℤ) * (g₃ : ℤ)) * ((g : ℤ) * v₁₂ + u₁₂ * u₃₄) := by ring
      have hg₂₃_ne : (g₂ : ℤ) * (g₃ : ℤ) ≠ 0 :=
        mul_ne_zero (by exact_mod_cast hg₂_pos.ne') (by exact_mod_cast hg₃_pos.ne')
      have heq_red := mul_left_cancel₀ hg₂₃_ne hprod
      rw [Int.modEq_iff_dvd]
      refine ⟨-v₁₂, ?_⟩
      linarith
    obtain ⟨c, hc₂, hc₃⟩ := crt_linear_system hm₂_pos hm₃_pos hcop₂ hcop₃ hcompat
    have hc_dvd₁ : v₀₃ ∣ (c : ℤ) * v₀₁ + v₁₃ := by
      have h := mul_dvd_mul_right hc₂ (g₂ : ℤ)
      rw [hm₂_mul] at h
      have hrew : ((c : ℤ) * u₁₂ + u₂₄) * (g₂ : ℤ) = (c : ℤ) * v₀₁ + v₁₃ := by
        calc ((c : ℤ) * u₁₂ + u₂₄) * (g₂ : ℤ)
            = (c : ℤ) * (u₁₂ * (g₂ : ℤ)) + u₂₄ * (g₂ : ℤ) := by ring
          _ = (c : ℤ) * v₀₁ + v₁₃ := by rw [hu₁₂_mul, hu₂₄_mul]
      rwa [hrew] at h
    have hc_dvd₂ : v₀₃ ∣ (c : ℤ) * v₀₂ + v₂₃ := by
      have h := mul_dvd_mul_right hc₃ (g₃ : ℤ)
      rw [hm₃_mul] at h
      have hrew : ((c : ℤ) * u₁₃ + u₃₄) * (g₃ : ℤ) = (c : ℤ) * v₀₂ + v₂₃ := by
        calc ((c : ℤ) * u₁₃ + u₃₄) * (g₃ : ℤ)
            = (c : ℤ) * (u₁₃ * (g₃ : ℤ)) + u₃₄ * (g₃ : ℤ) := by ring
          _ = (c : ℤ) * v₀₂ + v₂₃ := by rw [hu₁₃_mul, hu₃₄_mul]
      rwa [hrew] at h
    let a : ℤ := ((c : ℤ) * v₀₁ + v₁₃) / v₀₃
    let b : ℤ := ((c : ℤ) * v₀₂ + v₂₃) / v₀₃
    have ha_mul : a * v₀₃ = (c : ℤ) * v₀₁ + v₁₃ := Int.ediv_mul_cancel hc_dvd₁
    have hb_mul : b * v₀₃ = (c : ℤ) * v₀₂ + v₂₃ := Int.ediv_mul_cancel hc_dvd₂
    have h13_eq : a * v₀₃ - (c : ℤ) * v₀₁ = v₁₃ := by linarith
    have h23_eq : b * v₀₃ - (c : ℤ) * v₀₂ = v₂₃ := by linarith
    have h12_eq : a * v₀₂ - b * v₀₁ = v₁₂ := by
      have heqv : v₀₂ * v₁₃ = v₀₃ * v₁₂ + v₀₁ * v₂₃ := heq
      have hmul : v₀₃ * (a * v₀₂ - b * v₀₁) = v₀₃ * v₁₂ := by
        calc v₀₃ * (a * v₀₂ - b * v₀₁)
            = (a * v₀₃) * v₀₂ - (b * v₀₃) * v₀₁ := by ring
          _ = ((c : ℤ) * v₀₁ + v₁₃) * v₀₂ - ((c : ℤ) * v₀₂ + v₂₃) * v₀₁ := by
              rw [ha_mul, hb_mul]
          _ = v₀₂ * v₁₃ - v₀₁ * v₂₃ := by ring
          _ = v₀₃ * v₁₂ := by linarith
      exact mul_left_cancel₀ hv03_pos.ne' hmul
    have h12 : |a * v₀₂ - b * v₀₁| = v₁₂ := by rw [h12_eq, abs_of_nonneg hv₁₂]
    have h13 : |a * v₀₃ - (c : ℤ) * v₀₁| = v₁₃ := by rw [h13_eq, abs_of_nonneg hv₁₃]
    have h23 : |b * v₀₃ - (c : ℤ) * v₀₂| = v₂₃ := by rw [h23_eq, abs_of_nonneg hv₂₃]
    exact latticeSeg_four_realizes hv₀₁ hv₀₂ hv₀₃ h12 h13 h23 rfl rfl rfl rfl rfl rfl

private lemma exists_perm_fin4_of_insert_eq_univ {i j k l : Fin 4}
    (huniv : ({i, j, k, l} : Finset (Fin 4)) = Finset.univ) :
    ∃ τ : Equiv.Perm (Fin 4), τ 0 = i ∧ τ 1 = j ∧ τ 2 = l ∧ τ 3 = k := by
  let f : Fin 4 → Fin 4 := fun t ↦ match t with | 0 => i | 1 => j | 2 => l | 3 => k
  have hsurj : Function.Surjective f := by
    intro x
    have hx : x ∈ ({i, j, k, l} : Finset (Fin 4)) := by rw [huniv]; exact Finset.mem_univ x
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨2, rfl⟩
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_surjective_and_card f).mpr ⟨hsurj, rfl⟩
  exact ⟨Equiv.ofBijective f hbij, rfl, rfl, rfl, rfl⟩

/-- Every boundary point of $\mathrm{Pl}_{4,2}(\mathbb{Z})$ is realized by four (possibly
degenerate) planar lattice segments. -/
theorem thm_6_2_boundary_realizability {v : MvPolynomial (Fin 4) ℤ}
    (hv : IsBoundaryPl42Int v) :
    ∃ P : Fin 4 → Set (EuclideanSpace ℝ (Fin 2)),
      (∀ i, IsLatticeSeg (P i)) ∧
        ∀ i j : Fin 4, i < j → ((edgeCoeff4 v i j : ℤ) : ℝ) = normMixedArea (P i) (P j) := by
  have hv_pl : v ∈ Pl42Int := (isBoundaryPl42Int_iff.mp hv).1
  by_cases hzero : ∃ i₀ : Fin 4, ∀ j : Fin 4, j ≠ i₀ → edgeCoeff4 v i₀ j = 0
  · obtain ⟨i₀, hi₀⟩ := hzero
    let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 i₀
    have hw_pl : permForm4 σ v ∈ Pl42Int := (permForm4_mem_Pl42Int_iff σ v).mpr hv_pl
    have hw_z : ∀ j : Fin 4, j ≠ 0 → edgeCoeff4 (permForm4 σ v) 0 j = 0 := by
      intro j hj
      rw [edgeCoeff4_permForm4]
      have hsym : σ.symm 0 = i₀ := by simp [σ]
      have hjne : σ.symm j ≠ i₀ := by
        rw [← hsym]
        exact σ.symm.injective.ne hj
      rw [hsym]
      exact hi₀ (σ.symm j) hjne
    exact realized_by_latticeSeg_perm (realized_by_latticeSeg_zero_vertex0 hw_pl hw_z)
  · push Not at hzero
    obtain ⟨lam, v₁, hlam_pos, hv₁_prim, hv_eq, _⟩ := prop_5_2_reduction hv_pl hzero
    have hv₁_bd : IsBoundaryPl42Int v₁ :=
      isBoundaryPl42Int_of_scaleForm4_pos hlam_pos (isK4Primitive_iff.mp hv₁_prim).1
        (hv_eq ▸ hv)
    obtain ⟨_, i, j, k, l, huniv, heq_bd⟩ := isBoundaryPl42Int_iff.mp hv₁_bd
    obtain ⟨τ, hτ0, hτ1, hτ2, hτ3⟩ := exists_perm_fin4_of_insert_eq_univ huniv
    let σ : Equiv.Perm (Fin 4) := τ.symm
    let u : MvPolynomial (Fin 4) ℤ := permForm4 σ v₁
    have hu_prim : IsK4Primitive u := (permForm4_isK4Primitive_iff σ v₁).mpr hv₁_prim
    have hu_eq : edgeCoeff4 u 0 2 * edgeCoeff4 u 1 3 =
        edgeCoeff4 u 0 3 * edgeCoeff4 u 1 2 + edgeCoeff4 u 0 1 * edgeCoeff4 u 2 3 := by
      simp only [u, edgeCoeff4_permForm4]
      have hsym : σ.symm = τ := Equiv.symm_symm τ
      rw [hsym, hτ0, hτ1, hτ2, hτ3, edgeCoeff4_comm v₁ k l, add_comm]
      exact heq_bd
    obtain ⟨P₁, hP₁_seg, hP₁_eq⟩ :=
      realized_by_latticeSeg_perm (realized_by_latticeSeg_aligned_boundary hu_prim hu_eq)
    refine ⟨fun t ↦ (lam t : ℝ) • P₁ t, fun t ↦ (hP₁_seg t).nat_smul (lam t),
      fun a b hab ↦ ?_⟩
    rw [hv_eq, edgeCoeff4_scaleForm4,
      normMixedArea_nat_smul_nat_smul (hP₁_seg a).isLatticePolygon
        (hP₁_seg b).isLatticePolygon,
      ← hP₁_eq a b hab]
    push_cast
    ring

/-- Corollary: every boundary point of $\mathrm{Pl}_{4,2}(\mathbb{Z})$ lies in
$\mathcal{V}^{\mathrm{sf}}_{4,2}(\mathbb{Z})$. -/
theorem IsBoundaryPl42Int.mem_SFV42Int {v : MvPolynomial (Fin 4) ℤ}
    (hv : IsBoundaryPl42Int v) : v ∈ SFV42Int := by
  obtain ⟨P, hP_seg, hP_eq⟩ := thm_6_2_boundary_realizability hv
  rw [mem_SFV42Int_iff]
  exact ⟨P, fun i ↦ (hP_seg i).isLatticePolygon,
    (mem_Pl42Int_iff.mp (isBoundaryPl42Int_iff.mp hv).1).1, hP_eq⟩

end Papers.arxiv_2602_16104
