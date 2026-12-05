module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gleb Koshevoy, Vadim Schechtman, Alexander
   Varchenko, "Quaternities, correspondences, and tetrahedron equations (Summa tetralogiae)",
   arXiv:2601.18039, https://arxiv.org/abs/2601.18039. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.Variety.BorelOrbit
public import Papers.arxiv_2601_18039.Combinatorics
public import Papers.arxiv_2601_18039.MatrixEmbed
public import Papers.arxiv_2601_18039.RationalCorrespondences
public import Papers.arxiv_2601_18039.SonnetEquation18Matrix

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# The 18-Coordinate Birational Sonnet Equation (§6.7)

This module formalizes Section 6.7 (`\label{tetr-eq-diagram}`--`\label{tetr-eq-corresp}`) of the
paper under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), resolving the
problem posed at `L1099–1125`: the upper composite correspondence
`cPlus18Open = L(3) R(1) R(3) L(5) L(2) R(3) R(1)` and lower composite correspondence
`cMinus18Open = R(4) R(2) L(1) L(4) R(2) R(4) L(3)` in $\mathbb{A}^{18} \times \mathbb{A}^{18}$:

1. Admit explicit 30-parameter open parametrizations `upper18` and `lower18` over `upper18Dom` and
   `lower18Dom` (`mem_cPlus18Open_iff`, `mem_cMinus18Open_iff`) realizing 26-dimensional irreducible
   varieties (`isIrreducible_affineZariski_cPlus18Open`,
   `isIrreducible_affineZariski_cMinus18Open`).
2. Coincide birationally in $\mathbb{A}^{36}_K$ (`sonnet18_birationalEq`) via explicit rational
   fiber reparametrizations `upperToLower18` and `lowerToUpper18`.

## Main declarations

* `Papers.arxiv_2601_18039.mem_cPlus18Open_iff`, `mem_cMinus18Open_iff`.
* `Papers.arxiv_2601_18039.upperToLower18`, `lowerToUpper18`.
* `Papers.arxiv_2601_18039.isIrreducible_affineZariski_cPlus18Open`,
  `isIrreducible_affineZariski_cMinus18Open`, `sonnet18_birationalEq`.

## Source correspondence

* Section 6.7 (`bz-wronskians6.tex:1099-1172`): `mem_cPlus18Open_iff`, `mem_cMinus18Open_iff`,
  `isIrreducible_affineZariski_cPlus18Open`, `isIrreducible_affineZariski_cMinus18Open`,
  `sonnet18_birationalEq`.

## Formalization Notes

* None in §6.7 (`L1099–1172`); both paths coincide birationally as $26$-dimensional irreducible
  subvarieties ($18$ input coordinates plus $8$ independent fiber degrees of freedom).
-/

@[expose] public section

namespace Papers.arxiv_2601_18039

open AlgebraicGeometry

section BirationalSonnet18

private lemma mem_bR18Open_iff_0 {K : Type*} [Field K] {x y : Fin 18 → K} :
    (x, y) ∈ bR18Open K 0 ↔
      (∀ i, x i ≠ 0) ∧ y 0 ≠ 0 ∧ y 6 ≠ 0 ∧ y 1 ≠ 0 ∧
      x 0 * x 6 + x 3 * x 1 * x 8 ≠ 0 ∧
      y = r6Step 0 x (y 0) (y 6) (y 1) :=
  mem_bR18Open_iff 0

private lemma mem_bR18Open_iff_1 {K : Type*} [Field K] {x y : Fin 18 → K} :
    (x, y) ∈ bR18Open K 1 ↔
      (∀ i, x i ≠ 0) ∧ y 3 ≠ 0 ∧ y 9 ≠ 0 ∧ y 4 ≠ 0 ∧
      x 3 * x 9 + x 6 * x 4 * x 11 ≠ 0 ∧
      y = r6Step 1 x (y 3) (y 9) (y 4) :=
  mem_bR18Open_iff 1

private lemma mem_bR18Open_iff_2 {K : Type*} [Field K] {x y : Fin 18 → K} :
    (x, y) ∈ bR18Open K 2 ↔
      (∀ i, x i ≠ 0) ∧ y 6 ≠ 0 ∧ y 12 ≠ 0 ∧ y 7 ≠ 0 ∧
      x 6 * x 12 + x 9 * x 7 * x 14 ≠ 0 ∧
      y = r6Step 2 x (y 6) (y 12) (y 7) :=
  mem_bR18Open_iff 2

private lemma mem_bR18Open_iff_3 {K : Type*} [Field K] {x y : Fin 18 → K} :
    (x, y) ∈ bR18Open K 3 ↔
      (∀ i, x i ≠ 0) ∧ y 9 ≠ 0 ∧ y 15 ≠ 0 ∧ y 10 ≠ 0 ∧
      x 9 * x 15 + x 12 * x 10 * x 17 ≠ 0 ∧
      y = r6Step 3 x (y 9) (y 15) (y 10) :=
  mem_bR18Open_iff 3

private lemma r6Step_mem_bR18Open_0 {K : Type*} [Field K] {x : Fin 18 → K} {p0 p1 p2 : K}
    (hx : ∀ i, x i ≠ 0) (hp0 : p0 ≠ 0) (hp1 : p1 ≠ 0) (hp2 : p2 ≠ 0)
    (hdet : x 0 * x 6 + x 3 * x 1 * x 8 ≠ 0) :
    (x, r6Step 0 x p0 p1 p2) ∈ bR18Open K 0 := by
  rw [mem_bR18Open_iff_0]
  have e0 : r6Step 0 x p0 p1 p2 0 = p0 := by rw [r6Step0_eq_of18]; rfl
  have e6 : r6Step 0 x p0 p1 p2 6 = p1 := by rw [r6Step0_eq_of18]; rfl
  have e1 : r6Step 0 x p0 p1 p2 1 = p2 := by rw [r6Step0_eq_of18]; rfl
  rw [e0, e6, e1]
  exact ⟨hx, hp0, hp1, hp2, hdet, rfl⟩

private lemma r6Step_mem_bR18Open_1 {K : Type*} [Field K] {x : Fin 18 → K} {p0 p1 p2 : K}
    (hx : ∀ i, x i ≠ 0) (hp0 : p0 ≠ 0) (hp1 : p1 ≠ 0) (hp2 : p2 ≠ 0)
    (hdet : x 3 * x 9 + x 6 * x 4 * x 11 ≠ 0) :
    (x, r6Step 1 x p0 p1 p2) ∈ bR18Open K 1 := by
  rw [mem_bR18Open_iff_1]
  have e3 : r6Step 1 x p0 p1 p2 3 = p0 := by rw [r6Step1_eq_of18]; rfl
  have e9 : r6Step 1 x p0 p1 p2 9 = p1 := by rw [r6Step1_eq_of18]; rfl
  have e4 : r6Step 1 x p0 p1 p2 4 = p2 := by rw [r6Step1_eq_of18]; rfl
  rw [e3, e9, e4]
  exact ⟨hx, hp0, hp1, hp2, hdet, rfl⟩

private lemma r6Step_mem_bR18Open_2 {K : Type*} [Field K] {x : Fin 18 → K} {p0 p1 p2 : K}
    (hx : ∀ i, x i ≠ 0) (hp0 : p0 ≠ 0) (hp1 : p1 ≠ 0) (hp2 : p2 ≠ 0)
    (hdet : x 6 * x 12 + x 9 * x 7 * x 14 ≠ 0) :
    (x, r6Step 2 x p0 p1 p2) ∈ bR18Open K 2 := by
  rw [mem_bR18Open_iff_2]
  have e6 : r6Step 2 x p0 p1 p2 6 = p0 := by rw [r6Step2_eq_of18]; rfl
  have e12 : r6Step 2 x p0 p1 p2 12 = p1 := by rw [r6Step2_eq_of18]; rfl
  have e7 : r6Step 2 x p0 p1 p2 7 = p2 := by rw [r6Step2_eq_of18]; rfl
  rw [e6, e12, e7]
  exact ⟨hx, hp0, hp1, hp2, hdet, rfl⟩

private lemma r6Step_mem_bR18Open_3 {K : Type*} [Field K] {x : Fin 18 → K} {p0 p1 p2 : K}
    (hx : ∀ i, x i ≠ 0) (hp0 : p0 ≠ 0) (hp1 : p1 ≠ 0) (hp2 : p2 ≠ 0)
    (hdet : x 9 * x 15 + x 12 * x 10 * x 17 ≠ 0) :
    (x, r6Step 3 x p0 p1 p2) ∈ bR18Open K 3 := by
  rw [mem_bR18Open_iff_3]
  have e9 : r6Step 3 x p0 p1 p2 9 = p0 := by rw [r6Step3_eq_of18]; rfl
  have e15 : r6Step 3 x p0 p1 p2 15 = p1 := by rw [r6Step3_eq_of18]; rfl
  have e10 : r6Step 3 x p0 p1 p2 10 = p2 := by rw [r6Step3_eq_of18]; rfl
  rw [e9, e15, e10]
  exact ⟨hx, hp0, hp1, hp2, hdet, rfl⟩

private lemma upper18_mem_cPlus18Open {K : Type*} [Field K] {x : Fin 18 → K} {u : Fin 12 → K}
    (hu : (x, u) ∈ upper18Dom K) :
    (x, upper18 x u) ∈ cPlus18Open K := by
  rcases hu with ⟨hx, hup, hp1, hp2, hp3, hp5⟩
  have h0 := hx 0; have h1 := hx 1; have h2 := hx 2; have h4 := hx 4
  have h5 := hx 5; have h6 := hx 6; have h7 := hx 7; have h8 := hx 8
  have h10 := hx 10; have h11 := hx 11; have h12 := hx 12; have h13 := hx 13
  have h14 := hx 14; have h15 := hx 15; have h16 := hx 16; have h17 := hx 17
  have u0 := hup 0; have u1 := hup 1; have u2 := hup 2; have u3 := hup 3
  have u4 := hup 4; have u5 := hup 5; have u6 := hup 6; have u7 := hup 7
  have u8 := hup 8; have u9 := hup 9; have u10 := hup 10; have u11 := hup 11
  let y1 := r6Step 0 x (u 0) (u 1) (u 2)
  let y2 := r6Step 2 y1 (u 3) (u 4) (u 5)
  let y3 := swapTriples 4 (swapTriples 1 y2)
  let y4 := r6Step 2 y3 (u 6) (u 7) (u 8)
  let y5 := r6Step 0 y4 (u 9) (u 10) (u 11)
  have hy1_eq : y1 = of18 (u 0) (u 2) (u 0 * x 5 * x 8 / (x 6 * x 2))
      (sonnetP1 x) (x 0 * x 7 / u 1) (x 6 * x 2 / u 0)
      (u 1) (u 1 * x 1 * x 4 / (x 0 * x 7)) (x 7 * x 2 / u 2)
      (x 9) (x 10) (x 11) (x 12) (x 13) (x 14) (x 15) (x 16) (x 17) :=
    r6Step0_eq_of18 x (u 0) (u 1) (u 2)
  have hy1 : (x, y1) ∈ bR18Open K 0 := r6Step_mem_bR18Open_0 hx u0 u1 u2 hp1
  have hy1_nz : ∀ i, y1 i ≠ 0 := hy1.2.2
  have hdet2 : y1 6 * y1 12 + y1 9 * y1 7 * y1 14 ≠ 0 := by
    rw [hy1_eq]
    simp only [of18_6, of18_7, of18_9, of18_12, of18_14]
    rw [show u 1 * x 12 + x 9 * (u 1 * x 1 * x 4 / (x 0 * x 7)) * x 14 =
        u 1 * sonnetP3 x / (x 0 * x 7) by rw [sonnetP3_def]; field_simp]
    exact div_ne_zero (mul_ne_zero u1 hp3) (mul_ne_zero h0 h7)
  have hy2 : (y1, y2) ∈ bR18Open K 2 := r6Step_mem_bR18Open_2 hy1_nz u3 u4 u5 hdet2
  have hy3_eq := upper18_y3_closed hx hup
  dsimp only at hy3_eq
  have hy3_nz : ∀ i, y3 i ≠ 0 := by
    intro i; dsimp only [y3, y2, y1]; rw [hy3_eq]
    fin_cases i
    · exact u0
    · exact u2
    · exact div_ne_zero (mul_ne_zero (mul_ne_zero u0 h5) h8) (mul_ne_zero h6 h2)
    · exact u3
    · exact u5
    · exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero u3 u2) h11) h14)
        (mul_ne_zero (mul_ne_zero h12 h7) h2)
    · exact hp1
    · exact div_ne_zero (mul_ne_zero h0 h7) u1
    · exact div_ne_zero (mul_ne_zero h6 h2) u0
    · exact div_ne_zero (mul_ne_zero u1 hp3) (mul_ne_zero h0 h7)
    · exact div_ne_zero (mul_ne_zero u1 h13) u4
    · exact div_ne_zero (mul_ne_zero (mul_ne_zero h12 h7) h2) (mul_ne_zero u3 u2)
    · exact h15
    · exact h16
    · exact h17
    · exact u4
    · exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero u4 h1) h4) h10)
        (mul_ne_zero (mul_ne_zero h0 h7) h13)
    · exact div_ne_zero (mul_ne_zero (mul_ne_zero h7 h13) h2) (mul_ne_zero u2 u5)
  have hdet3 : y3 6 * y3 12 + y3 9 * y3 7 * y3 14 ≠ 0 := by
    dsimp only [y3, y2, y1]; rw [hy3_eq]
    simp only [of18_6, of18_7, of18_9, of18_12, of18_14]
    rw [show sonnetP1 x * x 15 + u 1 * sonnetP3 x / (x 0 * x 7) * (x 0 * x 7 / u 1) * x 17 =
        sonnetP5 x by rw [sonnetP5_def, sonnetP1_def, sonnetP3_def]; field_simp; ring]
    exact hp5
  have hy4 : (y3, y4) ∈ bR18Open K 2 := r6Step_mem_bR18Open_2 hy3_nz u6 u7 u8 hdet3
  have hy4_nz : ∀ i, y4 i ≠ 0 := hy4.2.2
  have hy4_eq := upper18_y4_closed hx hup hp1
  dsimp only at hy4_eq
  have hdet4 : y4 0 * y4 6 + y4 3 * y4 1 * y4 8 ≠ 0 := by
    dsimp only [y4, y3, y2, y1]; rw [hy4_eq]
    simp only [of18_0, of18_1, of18_3, of18_6, of18_8]
    rw [show u 0 * u 6 + u 3 * u 2 * (x 12 * x 7 * x 17 * u 0 * u 6 /
        (x 6 * x 15 * u 2 * u 3)) = u 0 * u 6 * sonnetP2 x / (x 6 * x 15) by
      rw [sonnetP2_def]; field_simp]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero u0 u6) hp2) (mul_ne_zero h6 h15)
  have hy5 : (y4, y5) ∈ bR18Open K 0 := r6Step_mem_bR18Open_0 hy4_nz u9 u10 u11 hdet4
  exact ⟨y5, ⟨y4, ⟨y3, ⟨y2, ⟨y1, hy1, hy2⟩,
    ⟨swapTriples 1 y2, rfl, rfl⟩⟩, hy4⟩, hy5⟩, rfl⟩

private lemma lower18_mem_cMinus18Open {K : Type*} [Field K] {x : Fin 18 → K} {v : Fin 12 → K}
    (hv : (x, v) ∈ lower18Dom K) :
    (x, lower18 x v) ∈ cMinus18Open K := by
  rcases hv with ⟨hx, hvp, hp1, hp2, hp4, hp5⟩
  have h0 := hx 0; have h1 := hx 1; have h6 := hx 6; have h8 := hx 8
  have h15 := hx 15; have h16 := hx 16
  have v0 := hvp 0; have v1 := hvp 1; have v2 := hvp 2; have v3 := hvp 3
  have v4 := hvp 4; have v5 := hvp 5; have v6 := hvp 6; have v7 := hvp 7
  have v8 := hvp 8; have v9 := hvp 9; have v10 := hvp 10; have v11 := hvp 11
  let w1 := swapTriples 2 x
  let w2 := r6Step 3 w1 (v 0) (v 1) (v 2)
  let w3 := r6Step 1 w2 (v 3) (v 4) (v 5)
  let w4 := swapTriples 0 (swapTriples 3 w3)
  let w5 := r6Step 1 w4 (v 6) (v 7) (v 8)
  have hw1_nz : ∀ i, w1 i ≠ 0 := fun i ↦ by
    dsimp only [w1]; rw [swapTriples2_eq_of18]; fin_cases i <;> exact hx _
  have hdet1 : w1 9 * w1 15 + w1 12 * w1 10 * w1 17 ≠ 0 := by
    dsimp only [w1]
    rw [swapTriples2_eq_of18]
    simpa only [of18_9, of18_10, of18_12, of18_15, of18_17, ← sonnetP2_def] using hp2
  have hw2 : (w1, w2) ∈ bR18Open K 3 := r6Step_mem_bR18Open_3 hw1_nz v0 v1 v2 hdet1
  have hw2_nz : ∀ i, w2 i ≠ 0 := hw2.2.2
  have hw2_eq := lower18_w2_closed x v
  dsimp only at hw2_eq
  have hdet2 : w2 3 * w2 9 + w2 6 * w2 4 * w2 11 ≠ 0 := by
    dsimp only [w2, w1]; rw [hw2_eq]
    simp only [of18_3, of18_4, of18_6, of18_9, of18_11]
    rw [show x 3 * v 0 + x 9 * x 4 * (x 14 * x 17 * v 0 / (x 15 * x 8)) =
        v 0 * sonnetP4 x / (x 15 * x 8) by rw [sonnetP4_def]; field_simp]
    exact div_ne_zero (mul_ne_zero v0 hp4) (mul_ne_zero h15 h8)
  have hw3 : (w2, w3) ∈ bR18Open K 1 := r6Step_mem_bR18Open_1 hw2_nz v3 v4 v5 hdet2
  have hw3_nz : ∀ i, w3 i ≠ 0 := hw3.2.2
  have hw4_nz : ∀ i, w4 i ≠ 0 := fun i ↦ by
    dsimp only [w4]; rw [swapTriples03_eq_of18]; fin_cases i <;> exact hw3_nz _
  have hw4_eq := lower18_w4_closed hx hvp
  dsimp only at hw4_eq
  have hdet3 : w4 3 * w4 9 + w4 6 * w4 4 * w4 11 ≠ 0 := by
    dsimp only [w4, w3, w2, w1]; rw [hw4_eq]
    simp only [of18_3, of18_4, of18_6, of18_9, of18_11]
    rw [show x 0 * sonnetP2 x + v 0 * sonnetP4 x / (x 15 * x 8) * x 1 * (x 15 * x 8 / v 0) =
        sonnetP5 x by rw [sonnetP5_def, sonnetP2_def, sonnetP4_def]; field_simp; ring]
    exact hp5
  have hw5 : (w4, w5) ∈ bR18Open K 1 := r6Step_mem_bR18Open_1 hw4_nz v6 v7 v8 hdet3
  have hw5_nz : ∀ i, w5 i ≠ 0 := hw5.2.2
  have hw5_eq := lower18_w5_closed hx hvp hp2
  dsimp only at hw5_eq
  have hdet4 : w5 9 * w5 15 + w5 12 * w5 10 * w5 17 ≠ 0 := by
    dsimp only [w5, w4, w3, w2, w1]; rw [hw5_eq]
    simp only [of18_9, of18_10, of18_12, of18_15, of18_17]
    rw [show v 7 * v 1 + v 4 * (x 3 * x 1 * v 1 * v 2 * v 7 / (x 0 * x 6 * x 16 * v 4)) *
        (x 16 * x 8 / v 2) = v 1 * v 7 * sonnetP1 x / (x 0 * x 6) by
      rw [sonnetP1_def]; field_simp]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero v1 v7) hp1) (mul_ne_zero h0 h6)
  have hw6 : (w5, lower18 x v) ∈ bR18Open K 3 :=
    r6Step_mem_bR18Open_3 hw5_nz v9 v10 v11 hdet4
  exact ⟨w5, ⟨w4, ⟨w3, ⟨w2, ⟨w1, rfl, hw2⟩, hw3⟩,
    ⟨swapTriples 3 w3, rfl, rfl⟩⟩, hw5⟩, hw6⟩

/-- Parametrization theorem for `cPlus18Open K`: every point in `cPlus18Open K` arises from
`upper18Dom K` via `upper18`, and conversely. -/
theorem mem_cPlus18Open_iff {K : Type*} [Field K] {x z : Fin 18 → K} :
    (x, z) ∈ cPlus18Open K ↔ ∃ u : Fin 12 → K, (x, u) ∈ upper18Dom K ∧ z = upper18 x u := by
  constructor
  · rintro ⟨y5, ⟨y4, ⟨y3, ⟨y2, ⟨y1, hy1, hy2⟩, hy3⟩, hy4⟩, hy5⟩, hy6⟩
    dsimp only at hy1 hy2 hy3 hy4 hy5 hy6
    rw [mem_bR18Open_iff_0] at hy1 hy5
    rw [mem_bR18Open_iff_2] at hy2 hy4
    rw [mem_bL18_iff 2] at hy6
    have hy3_eq : y3 = swapTriples 4 (swapTriples 1 y2) := by
      rcases hy3 with ⟨y', h1, h2⟩
      rw [mem_bL18_iff 1] at h1
      rw [mem_bL18_iff 4] at h2
      exact h2.trans (congrArg (swapTriples 4) h1)
    let u : Fin 12 → K := fun i ↦ match i.val with
      | 0 => y1 0 | 1 => y1 6 | 2 => y1 1
      | 3 => y2 6 | 4 => y2 12 | 5 => y2 7
      | 6 => y4 6 | 7 => y4 12 | 8 => y4 7
      | 9 => y5 0 | 10 => y5 6 | _ => y5 1
    have hx : ∀ i, x i ≠ 0 := hy1.1
    have hu : ∀ i, u i ≠ 0 := fun i ↦ by
      fin_cases i <;> simp only [u] <;>
        first | exact hy1.2.1 | exact hy1.2.2.1 | exact hy1.2.2.2.1 |
          exact hy2.2.1 | exact hy2.2.2.1 | exact hy2.2.2.2.1 |
          exact hy4.2.1 | exact hy4.2.2.1 | exact hy4.2.2.2.1 |
          exact hy5.2.1 | exact hy5.2.2.1 | exact hy5.2.2.2.1
    have hp1 : sonnetP1 x ≠ 0 := hy1.2.2.2.2.1
    have hy1_eq : y1 = r6Step 0 x (u 0) (u 1) (u 2) := hy1.2.2.2.2.2
    have hy2_eq : y2 = r6Step 2 y1 (u 3) (u 4) (u 5) := hy2.2.2.2.2.2
    have hy4_eq : y4 = r6Step 2 y3 (u 6) (u 7) (u 8) := hy4.2.2.2.2.2
    have hy5_eq : y5 = r6Step 0 y4 (u 9) (u 10) (u 11) := hy5.2.2.2.2.2
    have h0 := hx 0; have h6 := hx 6; have h7 := hx 7; have h15 := hx 15
    have u0 := hu 0; have u1 := hu 1; have u2 := hu 2; have u3 := hu 3; have u6 := hu 6
    have hy3_closed := upper18_y3_closed hx hu
    have hy4_closed := upper18_y4_closed hx hu hp1
    dsimp only at hy3_closed hy4_closed
    have hy3_is : y3 = swapTriples 4 (swapTriples 1 (r6Step 2 (r6Step 0 x (u 0) (u 1) (u 2))
        (u 3) (u 4) (u 5))) := by rw [hy3_eq, hy2_eq, hy1_eq]
    have hy4_is : y4 = r6Step 2 (swapTriples 4 (swapTriples 1
        (r6Step 2 (r6Step 0 x (u 0) (u 1) (u 2)) (u 3) (u 4) (u 5)))) (u 6) (u 7) (u 8) := by
      rw [hy4_eq, hy3_is]
    have hp3 : sonnetP3 x ≠ 0 := by
      have hd2 := hy2.2.2.2.2.1
      rw [hy1_eq, r6Step0_eq_of18] at hd2
      simp only [of18_6, of18_7, of18_9, of18_12, of18_14] at hd2
      intro hp3_0
      apply hd2
      rw [sonnetP3_def] at hp3_0
      calc u 1 * x 12 + x 9 * (u 1 * x 1 * x 4 / (x 0 * x 7)) * x 14 =
          u 1 * (x 0 * x 12 * x 7 + x 9 * x 1 * x 4 * x 14) / (x 0 * x 7) := by field_simp
        _ = 0 := by rw [hp3_0, mul_zero, zero_div]
    have hp5 : sonnetP5 x ≠ 0 := by
      have hd3 := hy4.2.2.2.2.1
      rw [hy3_is, hy3_closed] at hd3
      simp only [of18_6, of18_7, of18_9, of18_12, of18_14] at hd3
      intro hp5_0
      apply hd3
      calc sonnetP1 x * x 15 + u 1 * sonnetP3 x / (x 0 * x 7) * (x 0 * x 7 / u 1) * x 17 =
          sonnetP5 x := by rw [sonnetP5_def, sonnetP1_def, sonnetP3_def]; field_simp; ring
        _ = 0 := hp5_0
    have hp2 : sonnetP2 x ≠ 0 := by
      have hd4 := hy5.2.2.2.2.1
      rw [hy4_is, hy4_closed] at hd4
      simp only [of18_0, of18_1, of18_3, of18_6, of18_8] at hd4
      intro hp2_0
      apply hd4
      rw [sonnetP2_def] at hp2_0
      calc u 0 * u 6 + u 3 * u 2 * (x 12 * x 7 * x 17 * u 0 * u 6 /
          (x 6 * x 15 * u 2 * u 3)) = u 0 * u 6 * (x 6 * x 15 + x 12 * x 7 * x 17) /
            (x 6 * x 15) := by field_simp
        _ = 0 := by rw [hp2_0, mul_zero, zero_div]
    refine ⟨u, ⟨hx, hu, hp1, hp2, hp3, hp5⟩, ?_⟩
    dsimp only at hy6
    rw [hy6, hy5_eq, hy4_is]
    rfl
  · rintro ⟨u, hu, rfl⟩
    exact upper18_mem_cPlus18Open hu

/-- Parametrization theorem for `cMinus18Open K`: every point in `cMinus18Open K` arises from
`lower18Dom K` via `lower18`, and conversely. -/
theorem mem_cMinus18Open_iff {K : Type*} [Field K] {x z : Fin 18 → K} :
    (x, z) ∈ cMinus18Open K ↔ ∃ v : Fin 12 → K, (x, v) ∈ lower18Dom K ∧ z = lower18 x v := by
  constructor
  · rintro ⟨w5, ⟨w4, ⟨w3, ⟨w2, ⟨w1, hw1, hw2⟩, hw3⟩, hw4⟩, hw5⟩, hw6⟩
    dsimp only at hw1 hw2 hw3 hw4 hw5 hw6
    rw [mem_bL18_iff 2] at hw1
    rw [mem_bR18Open_iff_3] at hw2 hw6
    rw [mem_bR18Open_iff_1] at hw3 hw5
    have hw4_eq : w4 = swapTriples 0 (swapTriples 3 w3) := by
      rcases hw4 with ⟨y', h1, h2⟩
      rw [mem_bL18_iff 3] at h1
      rw [mem_bL18_iff 0] at h2
      exact h2.trans (congrArg (swapTriples 0) h1)
    let v : Fin 12 → K := fun i ↦ match i.val with
      | 0 => w2 9 | 1 => w2 15 | 2 => w2 10
      | 3 => w3 3 | 4 => w3 9 | 5 => w3 4
      | 6 => w5 3 | 7 => w5 9 | 8 => w5 4
      | 9 => z 9 | 10 => z 15 | _ => z 10
    have hx : ∀ i, x i ≠ 0 := fun i ↦ by
      have hw1_nz := hw2.1
      dsimp only at hw1
      rw [hw1, swapTriples2_eq_of18] at hw1_nz
      fin_cases i
      · exact hw1_nz 0
      · exact hw1_nz 1
      · exact hw1_nz 2
      · exact hw1_nz 3
      · exact hw1_nz 4
      · exact hw1_nz 5
      · exact hw1_nz 9
      · exact hw1_nz 10
      · exact hw1_nz 11
      · exact hw1_nz 6
      · exact hw1_nz 7
      · exact hw1_nz 8
      · exact hw1_nz 12
      · exact hw1_nz 13
      · exact hw1_nz 14
      · exact hw1_nz 15
      · exact hw1_nz 16
      · exact hw1_nz 17
    have hv : ∀ i, v i ≠ 0 := fun i ↦ by
      fin_cases i <;> simp only [v] <;>
        first | exact hw2.2.1 | exact hw2.2.2.1 | exact hw2.2.2.2.1 |
          exact hw3.2.1 | exact hw3.2.2.1 | exact hw3.2.2.2.1 |
          exact hw5.2.1 | exact hw5.2.2.1 | exact hw5.2.2.2.1 |
          exact hw6.2.1 | exact hw6.2.2.1 | exact hw6.2.2.2.1
    have hw1_eq : w1 = swapTriples 2 x := hw1
    have hw2_eq : w2 = r6Step 3 w1 (v 0) (v 1) (v 2) := hw2.2.2.2.2.2
    have hw3_eq : w3 = r6Step 1 w2 (v 3) (v 4) (v 5) := hw3.2.2.2.2.2
    have hw5_eq : w5 = r6Step 1 w4 (v 6) (v 7) (v 8) := hw5.2.2.2.2.2
    have hz_eq : z = r6Step 3 w5 (v 9) (v 10) (v 11) := hw6.2.2.2.2.2
    have h0 := hx 0; have h6 := hx 6; have h8 := hx 8; have h15 := hx 15
    have v0 := hv 0; have v1 := hv 1; have v2 := hv 2; have v4 := hv 4; have v7 := hv 7
    have hp2 : sonnetP2 x ≠ 0 := by
      have hd1 := hw2.2.2.2.2.1
      rw [hw1_eq, swapTriples2_eq_of18] at hd1
      simpa only [of18_9, of18_10, of18_12, of18_15, of18_17, ← sonnetP2_def] using hd1
    have hw2_closed := lower18_w2_closed x v
    have hw4_closed := lower18_w4_closed hx hv
    have hw5_closed := lower18_w5_closed hx hv hp2
    dsimp only at hw2_closed hw4_closed hw5_closed
    have hw2_is : w2 = r6Step 3 (swapTriples 2 x) (v 0) (v 1) (v 2) := by rw [hw2_eq, hw1_eq]
    have hw4_is : w4 = swapTriples 0 (swapTriples 3
        (r6Step 1 (r6Step 3 (swapTriples 2 x) (v 0) (v 1) (v 2)) (v 3) (v 4) (v 5))) := by
      rw [hw4_eq, hw3_eq, hw2_is]
    have hw5_is : w5 = r6Step 1 (swapTriples 0 (swapTriples 3
        (r6Step 1 (r6Step 3 (swapTriples 2 x) (v 0) (v 1) (v 2)) (v 3) (v 4) (v 5))))
        (v 6) (v 7) (v 8) := by rw [hw5_eq, hw4_is]
    have hp4 : sonnetP4 x ≠ 0 := by
      have hd2 := hw3.2.2.2.2.1
      rw [hw2_is, hw2_closed] at hd2
      simp only [of18_3, of18_4, of18_6, of18_9, of18_11] at hd2
      intro hp4_0
      apply hd2
      rw [sonnetP4_def] at hp4_0
      calc x 3 * v 0 + x 9 * x 4 * (x 14 * x 17 * v 0 / (x 15 * x 8)) =
          v 0 * (x 3 * x 15 * x 8 + x 9 * x 4 * x 14 * x 17) / (x 15 * x 8) := by
            field_simp
        _ = 0 := by rw [hp4_0, mul_zero, zero_div]
    have hp5 : sonnetP5 x ≠ 0 := by
      have hd3 := hw5.2.2.2.2.1
      rw [hw4_is, hw4_closed] at hd3
      simp only [of18_3, of18_4, of18_6, of18_9, of18_11] at hd3
      intro hp5_0
      apply hd3
      calc x 0 * sonnetP2 x + v 0 * sonnetP4 x / (x 15 * x 8) * x 1 * (x 15 * x 8 / v 0) =
          sonnetP5 x := by rw [sonnetP5_def, sonnetP2_def, sonnetP4_def]; field_simp; ring
        _ = 0 := hp5_0
    have hp1 : sonnetP1 x ≠ 0 := by
      have hd4 := hw6.2.2.2.2.1
      rw [hw5_is, hw5_closed] at hd4
      simp only [of18_9, of18_10, of18_12, of18_15, of18_17] at hd4
      intro hp1_0
      apply hd4
      rw [sonnetP1_def] at hp1_0
      calc v 7 * v 1 + v 4 * (x 3 * x 1 * v 1 * v 2 * v 7 / (x 0 * x 6 * x 16 * v 4)) *
          (x 16 * x 8 / v 2) = v 1 * v 7 * (x 0 * x 6 + x 3 * x 1 * x 8) / (x 0 * x 6) := by
            have h16 := hx 16; field_simp
        _ = 0 := by rw [hp1_0, mul_zero, zero_div]
    refine ⟨v, ⟨hx, hv, hp1, hp2, hp4, hp5⟩, ?_⟩
    rw [hz_eq, hw5_is]
    rfl
  · rintro ⟨v, hv, rfl⟩
    exact lower18_mem_cMinus18Open hv

/-- Construct a length-12 vector from explicit scalar coordinates. -/
def of12 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : α) : Fin 12 → α :=
  fun i ↦ match i.val with
    | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4 | 5 => a5
    | 6 => a6 | 7 => a7 | 8 => a8 | 9 => a9 | 10 => a10 | _ => a11

@[simp] theorem of12_0 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : α) :
    of12 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 0 = a0 := rfl
@[simp] theorem of12_1 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : α) :
    of12 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 1 = a1 := rfl
@[simp] theorem of12_2 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : α) :
    of12 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 2 = a2 := rfl
@[simp] theorem of12_3 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : α) :
    of12 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 3 = a3 := rfl
@[simp] theorem of12_4 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : α) :
    of12 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 4 = a4 := rfl
@[simp] theorem of12_5 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : α) :
    of12 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 5 = a5 := rfl
@[simp] theorem of12_6 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : α) :
    of12 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 6 = a6 := rfl
@[simp] theorem of12_7 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : α) :
    of12 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 7 = a7 := rfl
@[simp] theorem of12_8 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : α) :
    of12 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 8 = a8 := rfl
@[simp] theorem of12_9 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : α) :
    of12 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 9 = a9 := rfl
@[simp] theorem of12_10 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : α) :
    of12 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 10 = a10 := rfl
@[simp] theorem of12_11 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : α) :
    of12 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 11 = a11 := rfl

/-- Fiber reparametrization mapping upper path parameters `u : Fin 12 → K` to lower path
parameters `v : Fin 12 → K`. -/
def upperToLower18 {K : Type*} [Field K] (x : Fin 18 → K) (u : Fin 12 → K) : Fin 12 → K :=
  of12 1 1 1 (u 9) 1 (u 11)
    (u 0 * u 6 * sonnetP2 x / (x 6 * x 15)) (x 0 * x 6 * u 7 / sonnetP1 x) (u 0 * u 8 / u 10)
    (u 10) (u 4) (u 10 * u 2 * u 5 / (u 0 * u 8))

/-- Fiber reparametrization mapping lower path parameters `v : Fin 12 → K` to upper path
parameters `u : Fin 12 → K`. -/
def lowerToUpper18 {K : Type*} [Field K] (x : Fin 18 → K) (v : Fin 12 → K) : Fin 12 → K :=
  of12 1 1 1 1 (v 10) (v 8 * v 11)
    (x 6 * x 15 * v 6 / sonnetP2 x) (v 1 * v 7 * sonnetP1 x / (x 0 * x 6)) (v 8 * v 9)
    (v 3) (v 9) (v 5)

private lemma lower18_upperToLower18 {K : Type*} [Field K] {x : Fin 18 → K} {u : Fin 12 → K}
    (hu : (x, u) ∈ upper18Dom K) (hp4 : sonnetP4 x ≠ 0) :
    (x, upperToLower18 x u) ∈ lower18Dom K ∧ lower18 x (upperToLower18 x u) = upper18 x u := by
  rcases hu with ⟨hx, hup, hp1, hp2, hp3, hp5⟩
  have h0 := hx 0; have h2 := hx 2; have h5 := hx 5; have h6 := hx 6; have h7 := hx 7
  have h8 := hx 8; have h13 := hx 13; have h15 := hx 15; have h16 := hx 16
  have u0 := hup 0; have u2 := hup 2; have u4 := hup 4; have u5 := hup 5
  have u6 := hup 6; have u7 := hup 7; have u8 := hup 8; have u9 := hup 9
  have u10 := hup 10; have u11 := hup 11
  have hv : ∀ i, upperToLower18 x u i ≠ 0 := fun i ↦ by
    fin_cases i
    · exact one_ne_zero
    · exact one_ne_zero
    · exact one_ne_zero
    · exact u9
    · exact one_ne_zero
    · exact u11
    · exact div_ne_zero (mul_ne_zero (mul_ne_zero u0 u6) hp2) (mul_ne_zero h6 h15)
    · exact div_ne_zero (mul_ne_zero (mul_ne_zero h0 h6) u7) hp1
    · exact div_ne_zero (mul_ne_zero u0 u8) u10
    · exact u10
    · exact u4
    · exact div_ne_zero (mul_ne_zero (mul_ne_zero u10 u2) u5) (mul_ne_zero u0 u8)
  refine ⟨⟨hx, hv, hp1, hp2, hp4, hp5⟩, ?_⟩
  rw [lower18_eq_closed hx hv hp2, upper18_eq_closed hx hup hp1]
  rw [lower18Closed_def, upper18Closed_def]
  dsimp only [upperToLower18]
  simp only [of12_1, of12_3, of12_5, of12_6, of12_7, of12_8, of12_9, of12_10, of12_11]
  refine of18_eq_of18 rfl rfl rfl rfl rfl ?_ rfl ?_ ?_ rfl rfl ?_ ?_ ?_ ?_ rfl rfl ?_ <;>
    field_simp

private lemma upper18_lowerToUpper18 {K : Type*} [Field K] {x : Fin 18 → K} {v : Fin 12 → K}
    (hv : (x, v) ∈ lower18Dom K) (hp3 : sonnetP3 x ≠ 0) :
    (x, lowerToUpper18 x v) ∈ upper18Dom K ∧ upper18 x (lowerToUpper18 x v) = lower18 x v := by
  rcases hv with ⟨hx, hvp, hp1, hp2, hp4, hp5⟩
  have h0 := hx 0; have h2 := hx 2; have h5 := hx 5; have h6 := hx 6; have h7 := hx 7
  have h8 := hx 8; have h13 := hx 13; have h15 := hx 15; have h16 := hx 16
  have v1 := hvp 1; have v3 := hvp 3; have v5 := hvp 5; have v6 := hvp 6
  have v7 := hvp 7; have v8 := hvp 8; have v9 := hvp 9; have v10 := hvp 10; have v11 := hvp 11
  have hu : ∀ i, lowerToUpper18 x v i ≠ 0 := fun i ↦ by
    fin_cases i
    · exact one_ne_zero
    · exact one_ne_zero
    · exact one_ne_zero
    · exact one_ne_zero
    · exact v10
    · exact mul_ne_zero v8 v11
    · exact div_ne_zero (mul_ne_zero (mul_ne_zero h6 h15) v6) hp2
    · exact div_ne_zero (mul_ne_zero (mul_ne_zero v1 v7) hp1) (mul_ne_zero h0 h6)
    · exact mul_ne_zero v8 v9
    · exact v3
    · exact v9
    · exact v5
  refine ⟨⟨hx, hu, hp1, hp2, hp3, hp5⟩, ?_⟩
  rw [upper18_eq_closed hx hu hp1, lower18_eq_closed hx hvp hp2]
  rw [upper18Closed_def, lower18Closed_def]
  dsimp only [lowerToUpper18]
  simp only [of12_0, of12_2, of12_4, of12_5, of12_6, of12_7, of12_8, of12_9, of12_10, of12_11]
  refine of18_eq_of18 rfl rfl rfl ?_ ?_ ?_ rfl ?_ ?_ rfl ?_ ?_ ?_ ?_ ?_ rfl rfl ?_ <;>
    field_simp

private noncomputable def mvSonnetP1 (K : Type*) [Field K] : MvPolynomial (Fin 30) K :=
  let X := MvPolynomial.X (R := K)
  X 0 * X 6 + X 3 * X 1 * X 8

private noncomputable def mvSonnetP2 (K : Type*) [Field K] : MvPolynomial (Fin 30) K :=
  let X := MvPolynomial.X (R := K)
  X 6 * X 15 + X 12 * X 7 * X 17

private noncomputable def mvSonnetP3 (K : Type*) [Field K] : MvPolynomial (Fin 30) K :=
  let X := MvPolynomial.X (R := K)
  X 0 * X 12 * X 7 + X 9 * X 1 * X 4 * X 14

private noncomputable def mvSonnetP4 (K : Type*) [Field K] : MvPolynomial (Fin 30) K :=
  let X := MvPolynomial.X (R := K)
  X 3 * X 15 * X 8 + X 9 * X 4 * X 14 * X 17

private noncomputable def mvSonnetP5 (K : Type*) [Field K] : MvPolynomial (Fin 30) K :=
  let X := MvPolynomial.X (R := K)
  X 0 * X 6 * X 15 + X 0 * X 12 * X 7 * X 17 +
    X 3 * X 15 * X 1 * X 8 + X 9 * X 1 * X 4 * X 14 * X 17

private noncomputable def upper18NumCore (K : Type*) [Field K] :
    Fin 18 → MvPolynomial (Fin 30) K :=
  let X := MvPolynomial.X (R := K)
  let U : Fin 12 → MvPolynomial (Fin 30) K := fun i ↦ X ⟨18 + i.val, by omega⟩
  of18 (U 9) (U 11) (X 11 * X 14 * X 17 * U 9)
    (U 0 * U 6 * mvSonnetP2 K) (U 0 * U 8) (X 5 * X 8 * U 0 * U 6)
    (mvSonnetP5 K) (X 16 * mvSonnetP1 K) (X 6 * X 15 * X 2)
    (U 10) (U 10 * U 2 * U 5) (X 5 * X 8 * U 0 * U 8)
    (U 7) (X 0 * X 7 * X 13 * U 7) (X 6 * X 16 * X 2)
    (U 4) (X 1 * X 4 * X 10 * U 4) (X 7 * X 13 * X 2)

private noncomputable def upper18DenCore (K : Type*) [Field K] :
    Fin 18 → MvPolynomial (Fin 30) K :=
  let X := MvPolynomial.X (R := K)
  let U : Fin 12 → MvPolynomial (Fin 30) K := fun i ↦ X ⟨18 + i.val, by omega⟩
  of18 1 1 (X 15 * X 5 * X 8)
    (X 6 * X 15) (U 10) (X 6 * X 2 * U 9)
    1 (U 7) (U 0 * U 6)
    1 (U 0 * U 8) (X 6 * X 2 * U 11)
    1 (X 16 * U 4 * mvSonnetP1 K) (U 0 * U 8)
    1 (X 0 * X 7 * X 13) (U 2 * U 5)

private noncomputable def upper18Num (K : Type*) [Field K] : Fin 36 → MvPolynomial (Fin 30) K :=
  fun i ↦
    if _ : i.val < 18 then MvPolynomial.X ⟨i.val, by omega⟩
    else upper18NumCore K ⟨i.val - 18, by omega⟩

private noncomputable def upper18Den (K : Type*) [Field K] : Fin 36 → MvPolynomial (Fin 30) K :=
  fun i ↦ if _ : i.val < 18 then 1 else upper18DenCore K ⟨i.val - 18, by omega⟩

private noncomputable def lower18NumCore (K : Type*) [Field K] :
    Fin 18 → MvPolynomial (Fin 30) K :=
  let X := MvPolynomial.X (R := K)
  let V : Fin 12 → MvPolynomial (Fin 30) K := fun i ↦ X ⟨18 + i.val, by omega⟩
  of18 (V 3) (V 5) (X 11 * X 14 * X 17 * V 3)
    (V 6) (V 8) (X 15 * X 5 * X 8 * V 6)
    (mvSonnetP5 K) (X 0 * X 6 * X 16) (X 2 * mvSonnetP2 K)
    (V 9) (V 11) (X 5 * X 8 * V 8 * V 9)
    (V 1 * V 7 * mvSonnetP1 K) (X 7 * X 13 * V 1 * V 7) (X 6 * X 16 * X 2)
    (V 10) (X 1 * X 4 * X 10 * V 10) (X 7 * X 13 * X 2)

private noncomputable def lower18DenCore (K : Type*) [Field K] :
    Fin 18 → MvPolynomial (Fin 30) K :=
  let X := MvPolynomial.X (R := K)
  let V : Fin 12 → MvPolynomial (Fin 30) K := fun i ↦ X ⟨18 + i.val, by omega⟩
  of18 1 1 (X 15 * X 5 * X 8)
    1 1 (X 2 * V 3 * mvSonnetP2 K)
    1 (V 1 * V 7) (V 6)
    1 1 (X 6 * X 2 * V 5)
    (X 0 * X 6) (X 6 * X 16 * V 10) (V 8 * V 9)
    1 (X 0 * X 7 * X 13) (V 11 * V 8)

private noncomputable def lower18Num (K : Type*) [Field K] : Fin 36 → MvPolynomial (Fin 30) K :=
  fun i ↦
    if _ : i.val < 18 then MvPolynomial.X ⟨i.val, by omega⟩
    else lower18NumCore K ⟨i.val - 18, by omega⟩

private noncomputable def lower18Den (K : Type*) [Field K] : Fin 36 → MvPolynomial (Fin 30) K :=
  fun i ↦ if _ : i.val < 18 then 1 else lower18DenCore K ⟨i.val - 18, by omega⟩

private lemma exists_sonnet18_common_pt (K : Type*) [Field K] [Infinite K] :
    ∃ x : Fin 18 → K, (x, fun _ ↦ (1 : K)) ∈ upper18Dom K ∧
      (x, fun _ ↦ (1 : K)) ∈ lower18Dom K := by
  obtain ⟨t, ht0, ht1⟩ := exists_ne_zero_ne_neg_one K
  let x : Fin 18 → K := of18 1 1 1 t 1 1 1 1 1 t 1 1 1 1 1 t 1 1
  have hx : ∀ i, x i ≠ 0 := fun i ↦ by fin_cases i <;> simp [x, ht0]
  have hp1 : sonnetP1 x ≠ 0 := by
    simp only [x, sonnetP1_def, of18_0, of18_1, of18_3, of18_6, of18_8]
    intro h; exact ht1 (by linear_combination h)
  have hp2 : sonnetP2 x ≠ 0 := by
    simp only [x, sonnetP2_def, of18_6, of18_7, of18_12, of18_15, of18_17]
    intro h; exact ht1 (by linear_combination h)
  have hp3 : sonnetP3 x ≠ 0 := by
    simp only [x, sonnetP3_def, of18_0, of18_1, of18_4, of18_7, of18_9, of18_12, of18_14]
    intro h; exact ht1 (by linear_combination h)
  have hp4 : sonnetP4 x ≠ 0 := by
    simp only [x, sonnetP4_def, of18_3, of18_4, of18_8, of18_9, of18_14, of18_15, of18_17]
    have hne : t * (t + 1) ≠ 0 := mul_ne_zero ht0 (fun h2 ↦ ht1 (by linear_combination h2))
    intro h; exact hne (by linear_combination h)
  have hp5 : sonnetP5 x ≠ 0 := by
    simp only [x, sonnetP5_def, of18_0, of18_1, of18_3, of18_4, of18_6, of18_7, of18_8, of18_9,
      of18_12, of18_14, of18_15, of18_17]
    have hpow : (t + 1) ^ 2 ≠ 0 := pow_ne_zero 2 (fun h ↦ ht1 (by linear_combination h))
    intro h; apply hpow; linear_combination h
  exact ⟨x, ⟨hx, fun _ ↦ one_ne_zero, hp1, hp2, hp3, hp5⟩,
    ⟨hx, fun _ ↦ one_ne_zero, hp1, hp2, hp4, hp5⟩⟩

private lemma pairFinEquiv_18_12_apply {K : Type*} (x : Fin 18 → K) (u : Fin 12 → K)
    (i : Fin 30) :
    pairFinEquiv 18 12 K (x, u) i =
      if h : i.val < 18 then x ⟨i.val, h⟩ else u ⟨i.val - 18, by omega⟩ :=
  pairFinEquiv_apply (x, u) i

private lemma pairFinEquiv_18_18_apply {K : Type*} (x z : Fin 18 → K) (i : Fin 36) :
    pairFinEquiv 18 18 K (x, z) i =
      if h : i.val < 18 then x ⟨i.val, h⟩ else z ⟨i.val - 18, by omega⟩ :=
  pairFinEquiv_apply (x, z) i

private lemma aeval_upper18DenCore_ne_zero {K : Type*} [Field K] {x : Fin 18 → K} {u : Fin 12 → K}
    (hx : ∀ i, x i ≠ 0) (hu : ∀ i, u i ≠ 0) (hp1 : sonnetP1 x ≠ 0) (j : Fin 18) :
    MvPolynomial.aeval (pairFinEquiv 18 12 K (x, u)) (upper18DenCore K j) ≠ 0 := by
  rw [sonnetP1_def] at hp1
  fin_cases j <;> simp [upper18DenCore, mvSonnetP1, pairFinEquiv_18_12_apply, hx, hu, hp1]

private lemma upper18Closed_eq_rat {K : Type*} [Field K] (x : Fin 18 → K) (u : Fin 12 → K)
    (j : Fin 18) :
    upper18Closed x u j =
      MvPolynomial.aeval (pairFinEquiv 18 12 K (x, u)) (upper18NumCore K j) /
        MvPolynomial.aeval (pairFinEquiv 18 12 K (x, u)) (upper18DenCore K j) := by
  fin_cases j <;>
    simp [upper18Closed_def, upper18NumCore, upper18DenCore, mvSonnetP1, mvSonnetP2,
      mvSonnetP5, sonnetP1_def, sonnetP2_def, sonnetP5_def, pairFinEquiv_18_12_apply]

private lemma aeval_lower18DenCore_ne_zero {K : Type*} [Field K] {x : Fin 18 → K} {v : Fin 12 → K}
    (hx : ∀ i, x i ≠ 0) (hv : ∀ i, v i ≠ 0) (hp2 : sonnetP2 x ≠ 0) (j : Fin 18) :
    MvPolynomial.aeval (pairFinEquiv 18 12 K (x, v)) (lower18DenCore K j) ≠ 0 := by
  rw [sonnetP2_def] at hp2
  fin_cases j <;> simp [lower18DenCore, mvSonnetP2, pairFinEquiv_18_12_apply, hx, hv, hp2]

private lemma lower18Closed_eq_rat {K : Type*} [Field K] (x : Fin 18 → K) (v : Fin 12 → K)
    (j : Fin 18) :
    lower18Closed x v j =
      MvPolynomial.aeval (pairFinEquiv 18 12 K (x, v)) (lower18NumCore K j) /
        MvPolynomial.aeval (pairFinEquiv 18 12 K (x, v)) (lower18DenCore K j) := by
  fin_cases j <;>
    simp [lower18Closed_def, lower18NumCore, lower18DenCore, mvSonnetP1, mvSonnetP2,
      mvSonnetP5, sonnetP1_def, sonnetP2_def, sonnetP5_def, pairFinEquiv_18_12_apply]

/-- Over an infinite field `K`, the graph of `cPlus18Open K` in $\mathbb{A}^{36}_K$ is Zariski
irreducible (`§6.7`). -/
theorem isIrreducible_affineZariski_cPlus18Open (K : Type*) [Field K] [Infinite K] :
    @IsIrreducible (Fin 36 → K) (affineZariskiTopology K (Fin 36))
      (pairFinEquiv 18 18 K '' cPlus18Open K) := by
  let D : Set (Fin 30 → K) := pairFinEquiv 18 12 K '' upper18Dom K
  have hD_open : @IsOpen (Fin 30 → K) (affineZariskiTopology K (Fin 30)) D := by
    convert isOpen_affineZariski_aeval_ne_zero
      ((∏ i : Fin 30, MvPolynomial.X i) *
        mvSonnetP1 K * mvSonnetP2 K * mvSonnetP3 K * mvSonnetP5 K) using 1
    ext w
    simp only [D, Set.mem_image, Prod.exists, Set.mem_ofPred_eq, map_mul, map_prod,
      MvPolynomial.aeval_X, mul_ne_zero_iff, Finset.prod_ne_zero_iff, Finset.mem_univ,
      forall_true_left]
    constructor
    · rintro ⟨x, u, ⟨hx, hu, hp1, hp2, hp3, hp5⟩, rfl⟩
      refine ⟨⟨⟨⟨fun i ↦ ?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
      · rw [pairFinEquiv_18_12_apply]; split_ifs
        · exact hx _
        · exact hu _
      · simpa [mvSonnetP1, sonnetP1_def, pairFinEquiv_18_12_apply] using hp1
      · simpa [mvSonnetP2, sonnetP2_def, pairFinEquiv_18_12_apply] using hp2
      · simpa [mvSonnetP3, sonnetP3_def, pairFinEquiv_18_12_apply] using hp3
      · simpa [mvSonnetP5, sonnetP5_def, pairFinEquiv_18_12_apply] using hp5
    · rintro ⟨⟨⟨⟨hw, hp1⟩, hp2⟩, hp3⟩, hp5⟩
      refine ⟨fun i ↦ w ⟨i.val, by omega⟩, fun i ↦ w ⟨18 + i.val, by omega⟩,
        ⟨fun i ↦ hw _, fun i ↦ hw _, ?_, ?_, ?_, ?_⟩, ?_⟩
      · simpa [mvSonnetP1, sonnetP1_def] using hp1
      · simpa [mvSonnetP2, sonnetP2_def] using hp2
      · simpa [mvSonnetP3, sonnetP3_def] using hp3
      · simpa [mvSonnetP5, sonnetP5_def] using hp5
      · ext i; rw [pairFinEquiv_18_12_apply]; split_ifs
        · rfl
        · exact congrArg w (Fin.ext (by dsimp; omega))
  obtain ⟨x₀, hx₀, -⟩ := exists_sonnet18_common_pt K
  have hD_irr : @IsIrreducible (Fin 30 → K) (affineZariskiTopology K (Fin 30)) D :=
    isIrreducible_affineZariski_open_nonempty hD_open
      ⟨pairFinEquiv 18 12 K (x₀, fun _ ↦ 1), ⟨(x₀, fun _ ↦ 1), hx₀, rfl⟩⟩
  have hQ : ∀ w ∈ D, ∀ i : Fin 36, MvPolynomial.aeval w (upper18Den K i) ≠ 0 := by
    rintro _ ⟨⟨x, u⟩, ⟨hx, hu, hp1, _, _, _⟩, rfl⟩ i
    by_cases hi : i.val < 18
    · simp [upper18Den, hi]
    · simp only [upper18Den, hi, ↓reduceDIte]
      exact aeval_upper18DenCore_ne_zero hx hu hp1 ⟨i.val - 18, by omega⟩
  have himg : pairFinEquiv 18 18 K '' cPlus18Open K =
      (fun w i ↦ MvPolynomial.aeval w (upper18Num K i) /
        MvPolynomial.aeval w (upper18Den K i)) '' D := by
    have hpt : ∀ x u, (x, u) ∈ upper18Dom K →
        pairFinEquiv 18 18 K (x, upper18 x u) =
          fun i ↦ MvPolynomial.aeval (pairFinEquiv 18 12 K (x, u)) (upper18Num K i) /
            MvPolynomial.aeval (pairFinEquiv 18 12 K (x, u)) (upper18Den K i) := by
      intro x u hu
      rw [upper18_eq_closed hu.1 hu.2.1 hu.2.2.1]
      ext i
      by_cases hi : i.val < 18
      · simp [pairFinEquiv_18_18_apply, pairFinEquiv_18_12_apply, upper18Num, upper18Den, hi]
      · simp only [pairFinEquiv_18_18_apply, hi, ↓reduceDIte, upper18Num, upper18Den]
        exact upper18Closed_eq_rat x u ⟨i.val - 18, by omega⟩
    ext z
    constructor
    · rintro ⟨⟨x, z'⟩, hmem, rfl⟩
      obtain ⟨u, hu, rfl⟩ := mem_cPlus18Open_iff.mp hmem
      exact ⟨pairFinEquiv 18 12 K (x, u), ⟨(x, u), hu, rfl⟩, (hpt x u hu).symm⟩
    · rintro ⟨_, ⟨⟨x, u⟩, hu, rfl⟩, rfl⟩
      exact ⟨(x, upper18 x u), upper18_mem_cPlus18Open hu, hpt x u hu⟩
  rw [himg]
  exact isIrreducible_affineZariski_image_rat (upper18Num K) (upper18Den K) hD_irr hQ

/-- Over an infinite field `K`, the graph of `cMinus18Open K` in $\mathbb{A}^{36}_K$ is Zariski
irreducible (`§6.7`). -/
theorem isIrreducible_affineZariski_cMinus18Open (K : Type*) [Field K] [Infinite K] :
    @IsIrreducible (Fin 36 → K) (affineZariskiTopology K (Fin 36))
      (pairFinEquiv 18 18 K '' cMinus18Open K) := by
  let D : Set (Fin 30 → K) := pairFinEquiv 18 12 K '' lower18Dom K
  have hD_open : @IsOpen (Fin 30 → K) (affineZariskiTopology K (Fin 30)) D := by
    convert isOpen_affineZariski_aeval_ne_zero
      ((∏ i : Fin 30, MvPolynomial.X i) *
        mvSonnetP1 K * mvSonnetP2 K * mvSonnetP4 K * mvSonnetP5 K) using 1
    ext w
    simp only [D, Set.mem_image, Prod.exists, Set.mem_ofPred_eq, map_mul, map_prod,
      MvPolynomial.aeval_X, mul_ne_zero_iff, Finset.prod_ne_zero_iff, Finset.mem_univ,
      forall_true_left]
    constructor
    · rintro ⟨x, v, ⟨hx, hv, hp1, hp2, hp4, hp5⟩, rfl⟩
      refine ⟨⟨⟨⟨fun i ↦ ?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
      · rw [pairFinEquiv_18_12_apply]; split_ifs
        · exact hx _
        · exact hv _
      · simpa [mvSonnetP1, sonnetP1_def, pairFinEquiv_18_12_apply] using hp1
      · simpa [mvSonnetP2, sonnetP2_def, pairFinEquiv_18_12_apply] using hp2
      · simpa [mvSonnetP4, sonnetP4_def, pairFinEquiv_18_12_apply] using hp4
      · simpa [mvSonnetP5, sonnetP5_def, pairFinEquiv_18_12_apply] using hp5
    · rintro ⟨⟨⟨⟨hw, hp1⟩, hp2⟩, hp4⟩, hp5⟩
      refine ⟨fun i ↦ w ⟨i.val, by omega⟩, fun i ↦ w ⟨18 + i.val, by omega⟩,
        ⟨fun i ↦ hw _, fun i ↦ hw _, ?_, ?_, ?_, ?_⟩, ?_⟩
      · simpa [mvSonnetP1, sonnetP1_def] using hp1
      · simpa [mvSonnetP2, sonnetP2_def] using hp2
      · simpa [mvSonnetP4, sonnetP4_def] using hp4
      · simpa [mvSonnetP5, sonnetP5_def] using hp5
      · ext i; rw [pairFinEquiv_18_12_apply]; split_ifs
        · rfl
        · exact congrArg w (Fin.ext (by dsimp; omega))
  obtain ⟨x₀, -, hx₀⟩ := exists_sonnet18_common_pt K
  have hD_irr : @IsIrreducible (Fin 30 → K) (affineZariskiTopology K (Fin 30)) D :=
    isIrreducible_affineZariski_open_nonempty hD_open
      ⟨pairFinEquiv 18 12 K (x₀, fun _ ↦ 1), ⟨(x₀, fun _ ↦ 1), hx₀, rfl⟩⟩
  have hQ : ∀ w ∈ D, ∀ i : Fin 36, MvPolynomial.aeval w (lower18Den K i) ≠ 0 := by
    rintro _ ⟨⟨x, v⟩, ⟨hx, hv, _, hp2, _, _⟩, rfl⟩ i
    by_cases hi : i.val < 18
    · simp [lower18Den, hi]
    · simp only [lower18Den, hi, ↓reduceDIte]
      exact aeval_lower18DenCore_ne_zero hx hv hp2 ⟨i.val - 18, by omega⟩
  have himg : pairFinEquiv 18 18 K '' cMinus18Open K =
      (fun w i ↦ MvPolynomial.aeval w (lower18Num K i) /
        MvPolynomial.aeval w (lower18Den K i)) '' D := by
    have hpt : ∀ x v, (x, v) ∈ lower18Dom K →
        pairFinEquiv 18 18 K (x, lower18 x v) =
          fun i ↦ MvPolynomial.aeval (pairFinEquiv 18 12 K (x, v)) (lower18Num K i) /
            MvPolynomial.aeval (pairFinEquiv 18 12 K (x, v)) (lower18Den K i) := by
      intro x v hv
      rw [lower18_eq_closed hv.1 hv.2.1 hv.2.2.2.1]
      ext i
      by_cases hi : i.val < 18
      · simp [pairFinEquiv_18_18_apply, pairFinEquiv_18_12_apply, lower18Num, lower18Den, hi]
      · simp only [pairFinEquiv_18_18_apply, hi, ↓reduceDIte, lower18Num, lower18Den]
        exact lower18Closed_eq_rat x v ⟨i.val - 18, by omega⟩
    ext z
    constructor
    · rintro ⟨⟨x, z'⟩, hmem, rfl⟩
      obtain ⟨v, hv, rfl⟩ := mem_cMinus18Open_iff.mp hmem
      exact ⟨pairFinEquiv 18 12 K (x, v), ⟨(x, v), hv, rfl⟩, (hpt x v hv).symm⟩
    · rintro ⟨_, ⟨⟨x, v⟩, hv, rfl⟩, rfl⟩
      exact ⟨(x, lower18 x v), lower18_mem_cMinus18Open hv, hpt x v hv⟩
  rw [himg]
  exact isIrreducible_affineZariski_image_rat (lower18Num K) (lower18Den K) hD_irr hQ

/-- **Main Theorem (`§6.7`, `L1116–1125`)**: Over any infinite field `K`, the upper path
`cPlus18Open = L(3) R(1) R(3) L(5) L(2) R(3) R(1)` and the lower path
`cMinus18Open = R(4) R(2) L(1) L(4) R(2) R(4) L(3)` coincide birationally (`BirationalEq`) in
$\mathbb{A}^{36}_K = \mathbb{A}^{18}_K \times \mathbb{A}^{18}_K$. -/
theorem sonnet18_birationalEq (K : Type*) [Field K] [Infinite K] :
    BirationalEq K (pairFinEquiv 18 18 K '' cPlus18Open K)
      (pairFinEquiv 18 18 K '' cMinus18Open K) := by
  let S₁ := pairFinEquiv 18 18 K '' cPlus18Open K
  let S₂ := pairFinEquiv 18 18 K '' cMinus18Open K
  let P1 : MvPolynomial (Fin 36) K :=
    MvPolynomial.X 0 * MvPolynomial.X 6 + MvPolynomial.X 3 * MvPolynomial.X 1 * MvPolynomial.X 8
  let P2 : MvPolynomial (Fin 36) K :=
    MvPolynomial.X 6 * MvPolynomial.X 15 + MvPolynomial.X 12 * MvPolynomial.X 7 * MvPolynomial.X 17
  let P3 : MvPolynomial (Fin 36) K :=
    MvPolynomial.X 0 * MvPolynomial.X 12 * MvPolynomial.X 7 +
      MvPolynomial.X 9 * MvPolynomial.X 1 * MvPolynomial.X 4 * MvPolynomial.X 14
  let P4 : MvPolynomial (Fin 36) K :=
    MvPolynomial.X 3 * MvPolynomial.X 15 * MvPolynomial.X 8 +
      MvPolynomial.X 9 * MvPolynomial.X 4 * MvPolynomial.X 14 * MvPolynomial.X 17
  let P5 : MvPolynomial (Fin 36) K :=
    MvPolynomial.X 0 * MvPolynomial.X 6 * MvPolynomial.X 15 +
      MvPolynomial.X 0 * MvPolynomial.X 12 * MvPolynomial.X 7 * MvPolynomial.X 17 +
      MvPolynomial.X 3 * MvPolynomial.X 15 * MvPolynomial.X 1 * MvPolynomial.X 8 +
      MvPolynomial.X 9 * MvPolynomial.X 1 * MvPolynomial.X 4 * MvPolynomial.X 14 * MvPolynomial.X 17
  let W : Set (Fin 36 → K) :=
    {w | (∀ i : Fin 18, w ⟨i.val, by omega⟩ ≠ 0) ∧
      sonnetP1 (fun i ↦ w ⟨i.val, by omega⟩) ≠ 0 ∧
      sonnetP2 (fun i ↦ w ⟨i.val, by omega⟩) ≠ 0 ∧
      sonnetP3 (fun i ↦ w ⟨i.val, by omega⟩) ≠ 0 ∧
      sonnetP4 (fun i ↦ w ⟨i.val, by omega⟩) ≠ 0 ∧
      sonnetP5 (fun i ↦ w ⟨i.val, by omega⟩) ≠ 0}
  have hW_open : @IsOpen (Fin 36 → K) (affineZariskiTopology K (Fin 36)) W := by
    convert isOpen_affineZariski_aeval_ne_zero
      ((∏ i : Fin 18, MvPolynomial.X ⟨i.val, by omega⟩) * P1 * P2 * P3 * P4 * P5) using 1
    ext w
    simp [W, P1, P2, P3, P4, P5, sonnetP1_def, sonnetP2_def, sonnetP3_def, sonnetP4_def,
      sonnetP5_def, Finset.prod_ne_zero_iff, and_assoc]
  have heq : S₁ ∩ W = S₂ ∩ W := by
    ext w
    constructor
    · rintro ⟨⟨⟨x, z⟩, hmem, rfl⟩, hwW⟩
      obtain ⟨u, hu, rfl⟩ := mem_cPlus18Open_iff.mp hmem
      have hp4 : sonnetP4 x ≠ 0 := by
        simpa [W, pairFinEquiv_18_18_apply] using hwW.2.2.2.2.1
      obtain ⟨hv, hlow⟩ := lower18_upperToLower18 hu hp4
      refine ⟨⟨(x, lower18 x (upperToLower18 x u)),
        mem_cMinus18Open_iff.mpr ⟨upperToLower18 x u, hv, rfl⟩, ?_⟩, hwW⟩
      rw [hlow]
    · rintro ⟨⟨⟨x, z⟩, hmem, rfl⟩, hwW⟩
      obtain ⟨v, hv, rfl⟩ := mem_cMinus18Open_iff.mp hmem
      have hp3 : sonnetP3 x ≠ 0 := by
        simpa [W, pairFinEquiv_18_18_apply] using hwW.2.2.2.1
      obtain ⟨hu, hup⟩ := upper18_lowerToUpper18 hv hp3
      refine ⟨⟨(x, upper18 x (lowerToUpper18 x v)),
        mem_cPlus18Open_iff.mpr ⟨lowerToUpper18 x v, hu, rfl⟩, ?_⟩, hwW⟩
      rw [hup]
  obtain ⟨x₀, hx₀1, hx₀2⟩ := exists_sonnet18_common_pt K
  have hne1 : (S₁ ∩ W).Nonempty := by
    refine ⟨pairFinEquiv 18 18 K (x₀, upper18 x₀ (fun _ ↦ 1)),
      ⟨(x₀, upper18 x₀ (fun _ ↦ 1)), upper18_mem_cPlus18Open hx₀1, rfl⟩, ?_⟩
    refine ⟨fun i ↦ ?_, hx₀1.2.2.1, hx₀1.2.2.2.1, hx₀1.2.2.2.2.1,
      hx₀2.2.2.2.2.1, hx₀1.2.2.2.2.2⟩
    simpa [pairFinEquiv_18_18_apply] using hx₀1.1 i
  exact ⟨W, hW_open, heq,
    isIrreducible_affineZariski_subset_zariskiClosure_inter_of_isOpen
      (isIrreducible_affineZariski_cPlus18Open K) hW_open hne1,
    isIrreducible_affineZariski_subset_zariskiClosure_inter_of_isOpen
      (isIrreducible_affineZariski_cMinus18Open K) hW_open (heq ▸ hne1)⟩

private def sonnet18BackX {K : Type*} [Field K] (z : Fin 18 → K) : Fin 18 → K :=
  of18 (z 13 * z 15 * z 7 / (z 10 * z 17 * z 4)) 1 1
    (-z 7 * (-z 10 * z 12 * z 17 + z 13 * z 14 * z 15 * z 9) /
      (z 1 * z 10 * z 11 * z 14 * z 17))
    1 1 (z 4 * z 9 / (z 1 * z 11)) 1 1
    ((-z 0 * z 10 * z 12 * z 17 * z 4 * z 5 * z 7 * z 8 +
      z 0 * z 13 * z 14 * z 15 * z 4 * z 5 * z 7 * z 8 * z 9 +
      z 1 * z 10 * z 11 * z 14 * z 17 * z 4 * z 6 -
      z 1 * z 11 * z 13 * z 14 * z 15 * z 3 * z 7 * z 8) /
      (z 1 * z 10 * z 11 * z 14 * z 17 * z 4))
    (z 13 * z 16 * z 7) (z 2 * z 5 * z 8)
    (-z 8 * (z 0 * z 4 * z 5 * z 9 - z 1 * z 11 * z 3) / (z 1 * z 11))
    (z 10 * z 17 * z 4) 1 (z 0 * z 5 * z 8) (z 1 * z 11 * z 14) 1

private def sonnet18BackU {K : Type*} [Field K] (z : Fin 18 → K) : Fin 12 → K :=
  of12 (z 4 * z 9 / (z 1 * z 11)) (z 13 * z 15 * z 7 / (z 10 * z 17 * z 4)) 1
    (-(z 0 * z 4 * z 5 * z 9 - z 1 * z 11 * z 3) / (z 1 * z 11))
    (z 15) (z 10 * z 4) (z 0 * z 5) (z 12) (z 1 * z 11) (z 0) (z 9) (z 1)

private lemma upper18Closed_sonnet18Back {K : Type*} [Field K] {z : Fin 18 → K}
    (hz : ∀ i, z i ≠ 0)
    (hq1 : -z 10 * z 12 * z 17 + z 13 * z 14 * z 15 * z 9 ≠ 0)
    (hq2 : z 0 * z 4 * z 5 * z 9 - z 1 * z 11 * z 3 ≠ 0)
    (hq3 : z 0 * z 12 * z 5 * z 7 * z 8 - z 1 * z 11 * z 14 * z 6 ≠ 0)
    (hq4 : -z 10 * z 17 * z 4 * z 6 + z 13 * z 15 * z 3 * z 7 * z 8 ≠ 0)
    (hq5 : -z 0 * z 10 * z 12 * z 17 * z 4 * z 5 * z 7 * z 8 +
      z 0 * z 13 * z 14 * z 15 * z 4 * z 5 * z 7 * z 8 * z 9 +
      z 1 * z 10 * z 11 * z 14 * z 17 * z 4 * z 6 -
      z 1 * z 11 * z 13 * z 14 * z 15 * z 3 * z 7 * z 8 ≠ 0) :
    (sonnet18BackX z, sonnet18BackU z) ∈ upper18Dom K ∧
      sonnetP4 (sonnet18BackX z) ≠ 0 ∧
      upper18 (sonnet18BackX z) (sonnet18BackU z) = z := by
  have z0 := hz 0; have z1 := hz 1; have z2 := hz 2; have z3 := hz 3
  have z4 := hz 4; have z5 := hz 5; have z6 := hz 6; have z7 := hz 7
  have z8 := hz 8; have z9 := hz 9; have z10 := hz 10; have z11 := hz 11
  have z12 := hz 12; have z13 := hz 13; have z14 := hz 14; have z15 := hz 15
  have z16 := hz 16; have z17 := hz 17
  have hx : ∀ i, sonnet18BackX z i ≠ 0 := by
    intro i
    fin_cases i <;> simp only [sonnet18BackX, of18_0, of18_1, of18_2, of18_3, of18_4, of18_5,
      of18_6, of18_7, of18_8, of18_9, of18_10, of18_11, of18_12, of18_13, of18_14, of18_15,
      of18_16, of18_17, Fin.isValue, Fin.reduceFinMk]
    · exact div_ne_zero (mul_ne_zero (mul_ne_zero z13 z15) z7)
        (mul_ne_zero (mul_ne_zero z10 z17) z4)
    · exact one_ne_zero
    · exact one_ne_zero
    · exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr z7) hq1)
        (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero z1 z10) z11) z14) z17)
    · exact one_ne_zero
    · exact one_ne_zero
    · exact div_ne_zero (mul_ne_zero z4 z9) (mul_ne_zero z1 z11)
    · exact one_ne_zero
    · exact one_ne_zero
    · exact div_ne_zero hq5
        (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero z1 z10) z11) z14) z17) z4)
    · exact mul_ne_zero (mul_ne_zero z13 z16) z7
    · exact mul_ne_zero (mul_ne_zero z2 z5) z8
    · exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr z8) hq2) (mul_ne_zero z1 z11)
    · exact mul_ne_zero (mul_ne_zero z10 z17) z4
    · exact one_ne_zero
    · exact mul_ne_zero (mul_ne_zero z0 z5) z8
    · exact mul_ne_zero (mul_ne_zero z1 z11) z14
    · exact one_ne_zero
  have hu : ∀ i, sonnet18BackU z i ≠ 0 := by
    intro i
    fin_cases i <;> simp only [sonnet18BackU, of12]
    · exact div_ne_zero (mul_ne_zero z4 z9) (mul_ne_zero z1 z11)
    · exact div_ne_zero (mul_ne_zero (mul_ne_zero z13 z15) z7)
        (mul_ne_zero (mul_ne_zero z10 z17) z4)
    · exact one_ne_zero
    · exact div_ne_zero (neg_ne_zero.mpr hq2) (mul_ne_zero z1 z11)
    · exact z15
    · exact mul_ne_zero z10 z4
    · exact mul_ne_zero z0 z5
    · exact z12
    · exact mul_ne_zero z1 z11
    · exact z0
    · exact z9
    · exact z1
  have hp1_eq : sonnetP1 (sonnet18BackX z) = z 12 * z 7 / (z 1 * z 11 * z 14) := by
    simp only [sonnetP1_def, sonnet18BackX, of18_0, of18_1, of18_3, of18_6, of18_8]
    field_simp; ring
  have hp2_eq : sonnetP2 (sonnet18BackX z) = z 3 * z 8 := by
    simp only [sonnetP2_def, sonnet18BackX, of18_6, of18_7, of18_12, of18_15, of18_17]
    field_simp; ring
  have hp3_eq : sonnetP3 (sonnet18BackX z) =
      -(z 0 * z 12 * z 5 * z 7 * z 8 - z 1 * z 11 * z 14 * z 6) / (z 1 * z 11 * z 14) := by
    simp only [sonnetP3_def, sonnet18BackX, of18_0, of18_1, of18_4, of18_7, of18_9, of18_12,
      of18_14]
    field_simp; ring
  have hp4_eq : sonnetP4 (sonnet18BackX z) =
      -(-z 10 * z 17 * z 4 * z 6 + z 13 * z 15 * z 3 * z 7 * z 8) / (z 10 * z 17 * z 4) := by
    simp only [sonnetP4_def, sonnet18BackX, of18_3, of18_4, of18_8, of18_9, of18_14, of18_15,
      of18_17]
    field_simp; ring
  have hp5_eq : sonnetP5 (sonnet18BackX z) = z 6 := by
    simp only [sonnetP5_def, sonnet18BackX, of18_0, of18_1, of18_3, of18_4, of18_6, of18_7, of18_8,
      of18_9, of18_12, of18_14, of18_15, of18_17]
    field_simp; ring
  have hp1 : sonnetP1 (sonnet18BackX z) ≠ 0 := by
    rw [hp1_eq]; exact div_ne_zero (mul_ne_zero z12 z7) (mul_ne_zero (mul_ne_zero z1 z11) z14)
  have hp2 : sonnetP2 (sonnet18BackX z) ≠ 0 := by
    rw [hp2_eq]; exact mul_ne_zero z3 z8
  have hp3 : sonnetP3 (sonnet18BackX z) ≠ 0 := by
    rw [hp3_eq]; exact div_ne_zero (neg_ne_zero.mpr hq3) (mul_ne_zero (mul_ne_zero z1 z11) z14)
  have hp4 : sonnetP4 (sonnet18BackX z) ≠ 0 := by
    rw [hp4_eq]; exact div_ne_zero (neg_ne_zero.mpr hq4) (mul_ne_zero (mul_ne_zero z10 z17) z4)
  have hp5 : sonnetP5 (sonnet18BackX z) ≠ 0 := by rw [hp5_eq]; exact z6
  refine ⟨⟨hx, hu, hp1, hp2, hp3, hp5⟩, hp4, ?_⟩
  rw [upper18_eq_closed hx hu hp1, upper18Closed_def, hp1_eq, hp2_eq, hp5_eq]
  ext i
  fin_cases i <;>
    simp only [sonnet18BackX, sonnet18BackU, of18_0, of18_1, of18_2, of18_3, of18_4, of18_5,
      of18_6, of18_7, of18_8, of18_9, of18_10, of18_11, of18_12, of18_13, of18_14, of18_15,
      of18_16, of18_17, of12_0, of12_2, of12_4, of12_5, of12_6, of12_7, of12_8, of12_9,
      of12_10, of12_11, Fin.isValue, Fin.reduceFinMk] <;>
    field_simp

private lemma isGoodAffineCorr_sonnet18_both (K : Type*) [Field K] [Infinite K] :
    IsGoodAffineCorr K (cPlus18Open K) ∧ IsGoodAffineCorr K (cMinus18Open K) := by
  let X := MvPolynomial.X (R := K) (σ := Fin 18)
  let U : Set (Fin 18 → K) :=
    {x | (∀ i, x i ≠ 0) ∧ sonnetP1 x ≠ 0 ∧ sonnetP2 x ≠ 0 ∧ sonnetP3 x ≠ 0 ∧
      sonnetP4 x ≠ 0 ∧ sonnetP5 x ≠ 0}
  have hU_open : @IsOpen (Fin 18 → K) (affineZariskiTopology K (Fin 18)) U := by
    let P1 := X 0 * X 6 + X 3 * X 1 * X 8
    let P2 := X 6 * X 15 + X 12 * X 7 * X 17
    let P3 := X 0 * X 12 * X 7 + X 9 * X 1 * X 4 * X 14
    let P4 := X 3 * X 15 * X 8 + X 9 * X 4 * X 14 * X 17
    let P5 := X 0 * X 6 * X 15 + X 0 * X 12 * X 7 * X 17 +
      X 3 * X 15 * X 1 * X 8 + X 9 * X 1 * X 4 * X 14 * X 17
    convert isOpen_affineZariski_aeval_ne_zero ((∏ i : Fin 18, X i) * P1 * P2 * P3 * P4 * P5)
      using 1
    ext x
    simp [U, X, P1, P2, P3, P4, P5, sonnetP1_def, sonnetP2_def, sonnetP3_def, sonnetP4_def,
      sonnetP5_def, Finset.prod_ne_zero_iff, and_assoc]
  obtain ⟨x₀, hx₀1, hx₀2⟩ := exists_sonnet18_common_pt K
  have hU_ne : U.Nonempty :=
    ⟨x₀, hx₀1.1, hx₀1.2.2.1, hx₀1.2.2.2.1, hx₀1.2.2.2.2.1, hx₀2.2.2.2.2.1, hx₀1.2.2.2.2.2⟩
  let Q1 : MvPolynomial (Fin 18) K := -X 10 * X 12 * X 17 + X 13 * X 14 * X 15 * X 9
  let Q2 : MvPolynomial (Fin 18) K := X 0 * X 4 * X 5 * X 9 - X 1 * X 11 * X 3
  let Q3 : MvPolynomial (Fin 18) K := X 0 * X 12 * X 5 * X 7 * X 8 - X 1 * X 11 * X 14 * X 6
  let Q4 : MvPolynomial (Fin 18) K := -X 10 * X 17 * X 4 * X 6 + X 13 * X 15 * X 3 * X 7 * X 8
  let Q5 : MvPolynomial (Fin 18) K :=
    -X 0 * X 10 * X 12 * X 17 * X 4 * X 5 * X 7 * X 8 +
      X 0 * X 13 * X 14 * X 15 * X 4 * X 5 * X 7 * X 8 * X 9 +
      X 1 * X 10 * X 11 * X 14 * X 17 * X 4 * X 6 -
      X 1 * X 11 * X 13 * X 14 * X 15 * X 3 * X 7 * X 8
  let V : Set (Fin 18 → K) :=
    {z | (∀ i, z i ≠ 0) ∧ MvPolynomial.aeval z Q1 ≠ 0 ∧ MvPolynomial.aeval z Q2 ≠ 0 ∧
      MvPolynomial.aeval z Q3 ≠ 0 ∧ MvPolynomial.aeval z Q4 ≠ 0 ∧ MvPolynomial.aeval z Q5 ≠ 0}
  have hV_open : @IsOpen (Fin 18 → K) (affineZariskiTopology K (Fin 18)) V := by
    convert isOpen_affineZariski_aeval_ne_zero ((∏ i : Fin 18, X i) * Q1 * Q2 * Q3 * Q4 * Q5)
      using 1
    ext z; simp [V, X, Finset.prod_ne_zero_iff, and_assoc]
  obtain ⟨t, ht⟩ := by
    classical
    exact Infinite.exists_notMem_finset ({0, 1, -1} : Finset K)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
  rcases ht with ⟨ht0, ht1, htm1⟩
  have htm : t - 1 ≠ 0 := sub_ne_zero.mpr ht1
  have htp : t + 1 ≠ 0 := fun h ↦ htm1 (by linear_combination h)
  let z₀ : Fin 18 → K := of18 t 1 t 1 1 1 1 1 1 1 (t ^ 2) 1 1 1 1 1 1 1
  have hV_ne : V.Nonempty := by
    refine ⟨z₀, fun i ↦ by fin_cases i <;> simp [z₀, ht0], ?_, ?_, ?_, ?_, ?_⟩
    · have hQ1 : MvPolynomial.aeval z₀ Q1 = -(t - 1) * (t + 1) := by
        simp [Q1, X, z₀]; ring
      rw [hQ1]; exact mul_ne_zero (neg_ne_zero.mpr htm) htp
    · have hQ2 : MvPolynomial.aeval z₀ Q2 = t - 1 := by simp [Q2, X, z₀]
      rw [hQ2]; exact htm
    · have hQ3 : MvPolynomial.aeval z₀ Q3 = t - 1 := by simp [Q3, X, z₀]
      rw [hQ3]; exact htm
    · have hQ4 : MvPolynomial.aeval z₀ Q4 = -(t - 1) * (t + 1) := by
        simp [Q4, X, z₀]; ring
      rw [hQ4]; exact mul_ne_zero (neg_ne_zero.mpr htm) htp
    · have hQ5 : MvPolynomial.aeval z₀ Q5 = -((t - 1) ^ 2 * (t + 1)) := by
        simp [Q5, X, z₀]; ring
      rw [hQ5]; exact neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 htm) htp)
  have hV_sub : ∀ z ∈ V, (sonnet18BackX z, z) ∈ cPlus18Open K ∧
      (sonnet18BackX z, z) ∈ cMinus18Open K := by
    rintro z ⟨hz, hq1, hq2, hq3, hq4, hq5⟩
    have hq1' : -z 10 * z 12 * z 17 + z 13 * z 14 * z 15 * z 9 ≠ 0 := by
      simpa [Q1, X] using hq1
    have hq2' : z 0 * z 4 * z 5 * z 9 - z 1 * z 11 * z 3 ≠ 0 := by simpa [Q2, X] using hq2
    have hq3' : z 0 * z 12 * z 5 * z 7 * z 8 - z 1 * z 11 * z 14 * z 6 ≠ 0 := by
      simpa [Q3, X] using hq3
    have hq4' : -z 10 * z 17 * z 4 * z 6 + z 13 * z 15 * z 3 * z 7 * z 8 ≠ 0 := by
      simpa [Q4, X] using hq4
    have hq5' : -z 0 * z 10 * z 12 * z 17 * z 4 * z 5 * z 7 * z 8 +
        z 0 * z 13 * z 14 * z 15 * z 4 * z 5 * z 7 * z 8 * z 9 +
        z 1 * z 10 * z 11 * z 14 * z 17 * z 4 * z 6 -
        z 1 * z 11 * z 13 * z 14 * z 15 * z 3 * z 7 * z 8 ≠ 0 := by
      simpa [Q5, X] using hq5
    obtain ⟨hu, hp4, hup⟩ := upper18Closed_sonnet18Back hz hq1' hq2' hq3' hq4' hq5'
    obtain ⟨hv, hlow⟩ := lower18_upperToLower18 hu hp4
    refine ⟨mem_cPlus18Open_iff.mpr ⟨sonnet18BackU z, hu, hup.symm⟩,
      mem_cMinus18Open_iff.mpr ⟨upperToLower18 (sonnet18BackX z) (sonnet18BackU z), hv, ?_⟩⟩
    exact (hlow.trans hup).symm
  refine ⟨⟨⟨U, hU_open, hU_ne, fun x hx ↦
        ⟨(x, upper18 x (fun _ ↦ 1)),
          mem_cPlus18Open_iff.mpr ⟨fun _ ↦ 1,
            ⟨hx.1, fun _ ↦ one_ne_zero, hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2.2⟩, rfl⟩, rfl⟩⟩,
      ⟨V, hV_open, hV_ne, fun z hz ↦ ⟨(sonnet18BackX z, z), (hV_sub z hz).1, rfl⟩⟩⟩,
    ⟨⟨U, hU_open, hU_ne, fun x hx ↦
        ⟨(x, lower18 x (fun _ ↦ 1)),
          mem_cMinus18Open_iff.mpr ⟨fun _ ↦ 1,
            ⟨hx.1, fun _ ↦ one_ne_zero, hx.2.1, hx.2.2.1, hx.2.2.2.2.1, hx.2.2.2.2.2⟩, rfl⟩, rfl⟩⟩,
      ⟨V, hV_open, hV_ne, fun z hz ↦ ⟨(sonnet18BackX z, z), (hV_sub z hz).2, rfl⟩⟩⟩⟩

/-- Over an infinite field `K`, `cPlus18Open K` is a good affine correspondence. -/
theorem isGoodAffineCorr_cPlus18Open (K : Type*) [Field K] [Infinite K] :
    IsGoodAffineCorr K (cPlus18Open K) :=
  (isGoodAffineCorr_sonnet18_both K).1

/-- Over an infinite field `K`, `cMinus18Open K` is a good affine correspondence. -/
theorem isGoodAffineCorr_cMinus18Open (K : Type*) [Field K] [Infinite K] :
    IsGoodAffineCorr K (cMinus18Open K) :=
  (isGoodAffineCorr_sonnet18_both K).2

end BirationalSonnet18

end Papers.arxiv_2601_18039
