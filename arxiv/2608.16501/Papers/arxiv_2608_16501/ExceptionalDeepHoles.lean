module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michel Planat, "Symmetry-Fixed Holonomies
   and Spectral Isolation in Two-Cycle Photonic Geometries A Square Parent Manifold for a Qubit
   and a Hexagonal Qutrit Manifold", arXiv:2608.16501 (v1), https://arxiv.org/abs/2608.16501,
   DOI: https://doi.org/10.3390/quantum8030088. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_16501.LatticeUnits

/-!
# Exact Deep Holes of the Square and Hexagonal Lattices

This module completes the deep-hole classification of Theorem 3.1 (, Part (ii))
from Michel Planat's paper *Symmetry-Fixed Holonomies and Spectral Isolation in Two-Cycle Photonic
Geometries: A Square Parent Manifold for a Qubit and a Hexagonal Qutrit Manifold*
(`arXiv:2608.16501v1`).

## Main declarations

- `Papers.arxiv_2608_16501.minDualQuad_squareModulus_half`,
  `Papers.arxiv_2608_16501.isDeepHole_squareModulus_iff`:
  at $\tau = i$, $\delta_i(1/2, 1/2) = 1/2$, and the deep holes of $Q_i$ are precisely the points
  projecting to $(1/2, 1/2) \in \mathbb{R}^2/\mathbb{Z}^2$ (the unique nontrivial fixed point of
  $S_4$).
- `Papers.arxiv_2608_16501.minDualQuad_hexModulus_deepHole`,
  `Papers.arxiv_2608_16501.isDeepHole_hexModulus_iff`:
  at $\tau = \rho$, $\delta_\rho(1/3, 2/3) = \delta_\rho(2/3, 1/3) = 4/9$, and the deep holes of
  $Q_\rho$ are precisely the points projecting to $(1/3, 2/3)$ or $(2/3, 1/3)$ in
  $\mathbb{R}^2/\mathbb{Z}^2$ (the nontrivial fixed points of $S_3$).

## Source correspondence

- `SymmetryFixedHolonomiesarxiv.tex` (`arXiv:2608.16501v1`):
  - Theorem (, Part (ii)): `minDualQuad_squareModulus_half`,
    `isDeepHole_squareModulus_iff`, `minDualQuad_hexModulus_deepHole`, `isDeepHole_hexModulus_iff`

## Formalization Notes

None.
-/

public section

open Matrix UpperHalfPlane

namespace Papers.arxiv_2608_16501

private lemma squareModulus_eq_imaginaryModulus :
    squareModulus = imaginaryModulus (t := 1) zero_lt_one := by
  rw [squareModulus_def, imaginaryModulus_def]
  simp

/-- At $\tau = i$, $\delta_i(1/2, 1/2) = 1/2$. -/
theorem minDualQuad_squareModulus_half :
    minDualQuad squareModulus ![1 / 2, 1 / 2] = 1 / 2 := by
  rw [squareModulus_eq_imaginaryModulus, minDualQuad_imaginary_axis (t := 1) zero_lt_one]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, distInt_half]
  norm_num

/-- **Theorem 3.1 (`thm:units`, Part (ii), square deep hole)**: The deep holes of $Q_i$ are
precisely the holonomies projecting to $(1/2, 1/2) \in \mathbb{R}^2/\mathbb{Z}^2$. -/
theorem isDeepHole_squareModulus_iff (a : Fin 2 → ℝ) :
    IsDeepHole squareModulus a ↔ toHolonomyTorus a = toHolonomyTorus ![1 / 2, 1 / 2] := by
  have hhalf_vec : (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) = ![1 / 2, 1 / 2] := by
    ext i; fin_cases i <;> rfl
  rw [squareModulus_eq_imaginaryModulus, isDeepHole_imaginary_axis_iff (t := 1) zero_lt_one,
    hhalf_vec]

/-- At $\tau = \rho$, $\delta_\rho(1/3, -1/3) = 4/9$. -/
private lemma minDualQuad_hexModulus_third_neg_third :
    minDualQuad hexModulus ![1 / 3, -1 / 3] = 4 / 9 := by
  refine le_antisymm ?_ ?_
  · calc minDualQuad hexModulus ![1 / 3, -1 / 3]
      _ ≤ dualQuadForm hexModulus (fun i ↦ ((![0, 0] : Fin 2 → ℤ) i : ℝ) + ![1 / 3, -1 / 3] i) :=
        minDualQuad_le _ _ _
      _ = 4 / 9 := by rw [dualQuadForm_hexModulus]; norm_num
  · obtain ⟨k, hk⟩ := exists_minDualQuad_eq hexModulus ![1 / 3, -1 / 3]
    rw [← hk, dualQuadForm_hexModulus]
    let X : ℤ := 3 * k 0 + 1
    let Y : ℤ := 3 * k 1 - 1
    have hY_cases : 1 ≤ Y ∨ Y ≤ -1 := by omega
    have hY_sq : 1 ≤ Y ^ 2 := by rcases hY_cases with h | h <;> nlinarith
    have h4 : 4 * (X ^ 2 - X * Y + Y ^ 2) = (2 * X - Y) ^ 2 + 3 * Y ^ 2 := by ring
    have hint_pos : (3 : ℤ) ≤ X ^ 2 - X * Y + Y ^ 2 := by
      by_cases h0 : 2 * k 0 - k 1 + 1 = 0
      · have hY2 : 2 ≤ Y ∨ Y ≤ -2 := by dsimp [Y]; omega
        have hY_sq4 : 4 ≤ Y ^ 2 := by rcases hY2 with h | h <;> nlinarith
        have hXY_sq : 0 ≤ (2 * X - Y) ^ 2 := sq_nonneg _
        linarith only [hY_sq4, hXY_sq, h4]
      · have hXY3 : 3 ≤ 2 * X - Y ∨ 2 * X - Y ≤ -3 := by dsimp [X, Y]; omega
        have hXY_sq9 : 9 ≤ (2 * X - Y) ^ 2 := by rcases hXY3 with h | h <;> nlinarith
        linarith only [hY_sq, hXY_sq9, h4]
    have hint_real : (3 : ℝ) ≤ (X : ℝ) ^ 2 - (X : ℝ) * (Y : ℝ) + (Y : ℝ) ^ 2 := by
      exact_mod_cast hint_pos
    have hquad_eq : 4 / 3 * (((k 0 : ℝ) + 1 / 3) ^ 2 -
        ((k 0 : ℝ) + 1 / 3) * ((k 1 : ℝ) + -1 / 3) + ((k 1 : ℝ) + -1 / 3) ^ 2) =
        4 / 27 * ((X : ℝ) ^ 2 - (X : ℝ) * (Y : ℝ) + (Y : ℝ) ^ 2) := by
      dsimp [X, Y]; push_cast; ring
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hquad_eq]
    linarith only [hint_real]

/-- At $\tau = \rho$, $\delta_\rho(-1/3, 1/3) = 4/9$. -/
private lemma minDualQuad_hexModulus_neg_third_third :
    minDualQuad hexModulus ![-1 / 3, 1 / 3] = 4 / 9 := by
  refine le_antisymm ?_ ?_
  · calc minDualQuad hexModulus ![-1 / 3, 1 / 3]
      _ ≤ dualQuadForm hexModulus (fun i ↦ ((![0, 0] : Fin 2 → ℤ) i : ℝ) + ![-1 / 3, 1 / 3] i) :=
        minDualQuad_le _ _ _
      _ = 4 / 9 := by rw [dualQuadForm_hexModulus]; norm_num
  · obtain ⟨k, hk⟩ := exists_minDualQuad_eq hexModulus ![-1 / 3, 1 / 3]
    rw [← hk, dualQuadForm_hexModulus]
    let X : ℤ := 3 * k 0 - 1
    let Y : ℤ := 3 * k 1 + 1
    have hY_cases : 1 ≤ Y ∨ Y ≤ -1 := by omega
    have hY_sq : 1 ≤ Y ^ 2 := by rcases hY_cases with h | h <;> nlinarith
    have h4 : 4 * (X ^ 2 - X * Y + Y ^ 2) = (2 * X - Y) ^ 2 + 3 * Y ^ 2 := by ring
    have hint_pos : (3 : ℤ) ≤ X ^ 2 - X * Y + Y ^ 2 := by
      by_cases h0 : 2 * k 0 - k 1 - 1 = 0
      · have hY2 : 2 ≤ Y ∨ Y ≤ -2 := by dsimp [Y]; omega
        have hY_sq4 : 4 ≤ Y ^ 2 := by rcases hY2 with h | h <;> nlinarith
        have hXY_sq : 0 ≤ (2 * X - Y) ^ 2 := sq_nonneg _
        linarith only [hY_sq4, hXY_sq, h4]
      · have hXY3 : 3 ≤ 2 * X - Y ∨ 2 * X - Y ≤ -3 := by dsimp [X, Y]; omega
        have hXY_sq9 : 9 ≤ (2 * X - Y) ^ 2 := by rcases hXY3 with h | h <;> nlinarith
        linarith only [hY_sq, hXY_sq9, h4]
    have hint_real : (3 : ℝ) ≤ (X : ℝ) ^ 2 - (X : ℝ) * (Y : ℝ) + (Y : ℝ) ^ 2 := by
      exact_mod_cast hint_pos
    have hquad_eq : 4 / 3 * (((k 0 : ℝ) + -1 / 3) ^ 2 -
        ((k 0 : ℝ) + -1 / 3) * ((k 1 : ℝ) + 1 / 3) + ((k 1 : ℝ) + 1 / 3) ^ 2) =
        4 / 27 * ((X : ℝ) ^ 2 - (X : ℝ) * (Y : ℝ) + (Y : ℝ) ^ 2) := by
      dsimp [X, Y]; push_cast; ring
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hquad_eq]
    linarith only [hint_real]

/-- On the centered unit square $[-1/2, 1/2]^2$, the hexagonal minimum quadratic value satisfies
$\delta_\rho(u, v) \le 4/9$, with equality if and only if $(u, v) = (1/3, -1/3)$ or
$(u, v) = (-1/3, 1/3)$. -/
private lemma minDualQuad_hexModulus_unitSquare {u v : ℝ}
    (hu0 : -1 / 2 ≤ u) (hu1 : u ≤ 1 / 2) (hv0 : -1 / 2 ≤ v) (hv1 : v ≤ 1 / 2) :
    minDualQuad hexModulus ![u, v] ≤ 4 / 9 ∧
      (minDualQuad hexModulus ![u, v] = 4 / 9 ↔
        (u = 1 / 3 ∧ v = -1 / 3) ∨ (u = -1 / 3 ∧ v = 1 / 3)) := by
  have hmpr : (u = 1 / 3 ∧ v = -1 / 3) ∨ (u = -1 / 3 ∧ v = 1 / 3) →
      minDualQuad hexModulus ![u, v] = 4 / 9 := by
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact minDualQuad_hexModulus_third_neg_third
    · exact minDualQuad_hexModulus_neg_third_third
  have hpos_quad (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 1)
      (h2b : 2 * b - a ≤ 1) (h2a : 2 * a - b ≤ 1) (ha_le : a ≤ 1 / 2) :
      a ^ 2 - a * b + b ^ 2 ≤ 1 / 3 ∧
        (a ^ 2 - a * b + b ^ 2 = 1 / 3 ↔ a = 1 / 3 ∧ b = 2 / 3) := by
    have hid : 3 * (1 / 3 - (a ^ 2 - a * b + b ^ 2)) =
        (1 - 2 * b + a) * (1 - 2 * a + b) + (a + b) * (1 - a - b) := by ring
    have ht1 : 0 ≤ (1 - 2 * b + a) * (1 - 2 * a + b) := mul_nonneg (by linarith) (by linarith)
    have ht2 : 0 ≤ (a + b) * (1 - a - b) := mul_nonneg (by linarith) (by linarith)
    refine ⟨by linarith, ⟨fun heq ↦ ?_, fun ⟨ha', hb'⟩ ↦ by rw [ha', hb']; norm_num⟩⟩
    have hprod1 : (1 - 2 * b + a) * (1 - 2 * a + b) = 0 := by linarith
    have hprod2 : (a + b) * (1 - a - b) = 0 := by linarith
    have hab_eq1 : a + b = 1 := by
      rcases mul_eq_zero.mp hprod2 with hab0 | hab1
      · exfalso
        have ha0 : a = 0 := by linarith
        have hb0 : b = 0 := by linarith
        rw [ha0, hb0] at heq
        norm_num at heq
      · linarith
    rcases mul_eq_zero.mp hprod1 with h2ba | h2ab
    · exact ⟨by linarith, by linarith⟩
    · exfalso; linarith
  have hk00 : minDualQuad hexModulus ![u, v] ≤ (4 / 3 : ℝ) * (u ^ 2 - u * v + v ^ 2) := by
    have h := minDualQuad_le hexModulus ![u, v] ![0, 0]
    rw [dualQuadForm_hexModulus] at h
    simpa using h
  by_cases huv_same : (0 ≤ u ∧ 0 ≤ v) ∨ (u ≤ 0 ∧ v ≤ 0)
  · have hq_lt : u ^ 2 - u * v + v ^ 2 ≤ 1 / 4 := by
      rcases huv_same with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · have : 0 ≤ (1 / 2 - u) * (1 / 2 + u - v) + (1 / 2 - v) * v :=
          add_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_nonneg (by linarith) hv)
        linarith
      · have : 0 ≤ (1 / 2 + u) * (1 / 2 - u + v) + (1 / 2 + v) * (-v) :=
          add_nonneg (mul_nonneg (by linarith) (by linarith))
            (mul_nonneg (by linarith) (by linarith))
        linarith
    exact ⟨by linarith, ⟨fun heq ↦ by linarith, hmpr⟩⟩
  · push Not at huv_same
    have hk01 : minDualQuad hexModulus ![u, v] ≤
        (4 / 3 : ℝ) * (u ^ 2 - u * (v + 1) + (v + 1) ^ 2) := by
      have h := minDualQuad_le hexModulus ![u, v] ![0, 1]
      rw [dualQuadForm_hexModulus] at h
      simpa [add_comm] using h
    have hk10 : minDualQuad hexModulus ![u, v] ≤
        (4 / 3 : ℝ) * ((u - 1) ^ 2 - (u - 1) * v + v ^ 2) := by
      have h := minDualQuad_le hexModulus ![u, v] ![-1, 0]
      rw [dualQuadForm_hexModulus] at h
      simpa [sub_eq_add_neg, add_comm] using h
    have hk0m1 : minDualQuad hexModulus ![u, v] ≤
        (4 / 3 : ℝ) * (u ^ 2 - u * (v - 1) + (v - 1) ^ 2) := by
      have h := minDualQuad_le hexModulus ![u, v] ![0, -1]
      rw [dualQuadForm_hexModulus] at h
      simpa [sub_eq_add_neg, add_comm] using h
    have hk10' : minDualQuad hexModulus ![u, v] ≤
        (4 / 3 : ℝ) * ((u + 1) ^ 2 - (u + 1) * v + v ^ 2) := by
      have h := minDualQuad_le hexModulus ![u, v] ![1, 0]
      rw [dualQuadForm_hexModulus] at h
      simpa [add_comm] using h
    by_cases hu_pos : 0 ≤ u
    · have hv_neg : v < 0 := huv_same.1 hu_pos
      by_cases h1 : u - 2 * v ≤ 1 ∧ 2 * u - v ≤ 1
      · let A := 2 * u - v
        let B := u - 2 * v
        have hA0 : 0 ≤ A := by dsimp [A]; linarith
        have hB0 : 0 ≤ B := by dsimp [B]; linarith
        have hA1 : A ≤ 1 := h1.2
        have hB1 : B ≤ 1 := h1.1
        have hAB_id : u ^ 2 - u * v + v ^ 2 = (A ^ 2 - A * B + B ^ 2) / 3 := by
          dsimp [A, B]; ring
        have hAB_poly : 1 - (A ^ 2 - A * B + B ^ 2) =
            (1 - A) * (1 + A - B) + (1 - B) * B := by ring
        have h1AB : 0 ≤ 1 + A - B := by dsimp [A, B]; linarith
        have htA : 0 ≤ (1 - A) * (1 + A - B) := mul_nonneg (by linarith) h1AB
        have htB : 0 ≤ (1 - B) * B := mul_nonneg (by linarith) hB0
        have hAB_le : A ^ 2 - A * B + B ^ 2 ≤ 1 := by linarith only [hAB_poly, htA, htB]
        refine ⟨by linarith only [hk00, hAB_id, hAB_le], ⟨fun heq ↦ ?_, hmpr⟩⟩
        left
        have hAB_eq : A ^ 2 - A * B + B ^ 2 = 1 :=
          by linarith only [hk00, hAB_id, hAB_le, heq]
        have hpA : (1 - A) * (1 + A - B) = 0 := by linarith only [hAB_poly, hAB_eq, htA, htB]
        have hpB : (1 - B) * B = 0 := by linarith only [hAB_poly, hAB_eq, htA, htB]
        have hB_eq1 : B = 1 := by
          rcases mul_eq_zero.mp hpB with h1B' | hB0'
          · linarith only [h1B']
          · exfalso
            have hA_eq1 : A = 1 := by
              rcases mul_eq_zero.mp hpA with h1A' | h1AB'
              · linarith only [h1A']
              · linarith only [h1AB', hB0', hA0]
            dsimp [A, B] at hA_eq1 hB0'
            linarith only [hA_eq1, hB0', hu_pos, hv_neg]
        have hA_eq1 : A = 1 := by
          rcases mul_eq_zero.mp hpA with h1A' | h1AB'
          · linarith only [h1A']
          · dsimp [A, B] at h1AB' hB_eq1
            linarith only [h1AB', hB_eq1, hv0]
        dsimp [A, B] at hA_eq1 hB_eq1
        exact ⟨by linarith only [hA_eq1, hB_eq1], by linarith only [hA_eq1, hB_eq1]⟩
      · push Not at h1
        by_cases huv_le : u + v ≤ 0
        · have hu_m2v : 1 < u - 2 * v := by
            by_contra hle
            have : 1 < 2 * u - v := h1 (not_lt.mp hle)
            linarith
          obtain ⟨hle, heq_iff⟩ := hpos_quad u (v + 1) hu_pos (by linarith) (by linarith)
            (by linarith) (by linarith) hu1
          refine ⟨by linarith, ⟨fun heq ↦ ?_, hmpr⟩⟩
          obtain ⟨hu_eq, hv_eq⟩ := heq_iff.mp (by linarith)
          exact Or.inl ⟨hu_eq, by linarith⟩
        · push Not at huv_le
          have h2u_v : 1 < 2 * u - v := by
            by_contra hle
            have : u - 2 * v ≤ 1 := by linarith
            exact hle (h1 this)
          obtain ⟨hle, heq_iff⟩ := hpos_quad (-v) (1 - u) (by linarith) (by linarith)
            (by linarith) (by linarith) (by linarith) (by linarith)
          have hring : (-v) ^ 2 - (-v) * (1 - u) + (1 - u) ^ 2 =
              (u - 1) ^ 2 - (u - 1) * v + v ^ 2 := by ring
          refine ⟨by linarith, ⟨fun heq ↦ ?_, hmpr⟩⟩
          obtain ⟨hv_eq, hu_eq⟩ := heq_iff.mp (by linarith)
          exact Or.inl ⟨by linarith, by linarith⟩
    · have hu_neg : u < 0 := not_le.mp hu_pos
      have hv_pos : 0 ≤ v := (huv_same.2 hu_neg.le).le
      by_cases h1 : -u + 2 * v ≤ 1 ∧ -2 * u + v ≤ 1
      · let A := -2 * u + v
        let B := -u + 2 * v
        have hA0 : 0 ≤ A := by dsimp [A]; linarith
        have hB0 : 0 ≤ B := by dsimp [B]; linarith
        have hA1 : A ≤ 1 := h1.2
        have hB1 : B ≤ 1 := h1.1
        have hAB_id : u ^ 2 - u * v + v ^ 2 = (A ^ 2 - A * B + B ^ 2) / 3 := by
          dsimp [A, B]; ring
        have hAB_poly : 1 - (A ^ 2 - A * B + B ^ 2) =
            (1 - A) * (1 + A - B) + (1 - B) * B := by ring
        have h1A : 0 ≤ 1 - A := by linarith only [hA1]
        have h1AB : 0 ≤ 1 + A - B := by dsimp [A, B]; linarith only [hu_neg, hv1]
        have h1B : 0 ≤ 1 - B := by linarith only [hB1]
        have htA : 0 ≤ (1 - A) * (1 + A - B) := mul_nonneg h1A h1AB
        have htB : 0 ≤ (1 - B) * B := mul_nonneg h1B hB0
        have hAB_le : A ^ 2 - A * B + B ^ 2 ≤ 1 := by linarith only [hAB_poly, htA, htB]
        refine ⟨by linarith only [hk00, hAB_id, hAB_le], ⟨fun heq ↦ ?_, hmpr⟩⟩
        right
        have hAB_eq : A ^ 2 - A * B + B ^ 2 = 1 := by linarith only [hk00, hAB_id, hAB_le, heq]
        have hpA : (1 - A) * (1 + A - B) = 0 := by linarith only [hAB_poly, hAB_eq, htA, htB]
        have hpB : (1 - B) * B = 0 := by linarith only [hAB_poly, hAB_eq, htA, htB]
        have hB_eq1 : B = 1 := by
          rcases mul_eq_zero.mp hpB with h1B' | hB0'
          · linarith only [h1B']
          · exfalso
            have hA_eq1 : A = 1 := by
              rcases mul_eq_zero.mp hpA with h1A' | h1AB'
              · linarith only [h1A']
              · linarith only [h1AB', hB0', hA0]
            dsimp [A, B] at hA_eq1 hB0'
            linarith only [hA_eq1, hB0', hu_neg, hv_pos]
        have hA_eq1 : A = 1 := by
          rcases mul_eq_zero.mp hpA with h1A' | h1AB'
          · linarith only [h1A']
          · dsimp [A, B] at h1AB' hB_eq1
            linarith only [h1AB', hB_eq1, hv1]
        dsimp [A, B] at hA_eq1 hB_eq1
        exact ⟨by linarith only [hA_eq1, hB_eq1], by linarith only [hA_eq1, hB_eq1]⟩
      · push Not at h1
        by_cases huv_ge : 0 ≤ u + v
        · have hmu_2v : 1 < -u + 2 * v := by
            by_contra hle
            have : 1 < -2 * u + v := h1 (not_lt.mp hle)
            linarith
          obtain ⟨hle, heq_iff⟩ := hpos_quad (-u) (1 - v) (by linarith) (by linarith)
            (by linarith) (by linarith) (by linarith) (by linarith)
          have hring : (-u) ^ 2 - (-u) * (1 - v) + (1 - v) ^ 2 =
              u ^ 2 - u * (v - 1) + (v - 1) ^ 2 := by ring
          refine ⟨by linarith, ⟨fun heq ↦ ?_, hmpr⟩⟩
          obtain ⟨hu_eq, hv_eq⟩ := heq_iff.mp (by linarith)
          exact Or.inr ⟨by linarith, by linarith⟩
        · push Not at huv_ge
          have hm2u_v : 1 < -2 * u + v := by
            by_contra hle
            have : -u + 2 * v ≤ 1 := by linarith
            exact hle (h1 this)
          obtain ⟨hle, heq_iff⟩ := hpos_quad v (u + 1) hv_pos (by linarith)
            (by linarith) (by linarith) (by linarith) hv1
          have hring : v ^ 2 - v * (u + 1) + (u + 1) ^ 2 =
              (u + 1) ^ 2 - (u + 1) * v + v ^ 2 := by ring
          refine ⟨by linarith, ⟨fun heq ↦ ?_, hmpr⟩⟩
          obtain ⟨hv_eq, hu_eq⟩ := heq_iff.mp (by linarith)
          exact Or.inr ⟨by linarith, by linarith⟩

/-- At $\tau = \rho$, $\delta_\rho(1/3, 2/3) = \delta_\rho(2/3, 1/3) = 4/9$. -/
theorem minDualQuad_hexModulus_deepHole :
    minDualQuad hexModulus ![1 / 3, 2 / 3] = 4 / 9 ∧
    minDualQuad hexModulus ![2 / 3, 1 / 3] = 4 / 9 := by
  have h1 : minDualQuad hexModulus ![1 / 3, 2 / 3] = 4 / 9 := by
    have hshift := minDualQuad_add_int hexModulus ![1 / 3, -1 / 3] ![0, 1]
    have hvec : (fun i ↦ (![1 / 3, -1 / 3] : Fin 2 → ℝ) i + ((![0, 1] : Fin 2 → ℤ) i : ℝ)) =
        ![1 / 3, 2 / 3] := by
      ext i; fin_cases i <;> simp; norm_num
    rw [hvec] at hshift
    rw [hshift]
    exact ((minDualQuad_hexModulus_unitSquare (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)).2).mpr (Or.inl ⟨rfl, rfl⟩)
  have h2 : minDualQuad hexModulus ![2 / 3, 1 / 3] = 4 / 9 := by
    have hshift := minDualQuad_add_int hexModulus ![-1 / 3, 1 / 3] ![1, 0]
    have hvec : (fun i ↦ (![-1 / 3, 1 / 3] : Fin 2 → ℝ) i + ((![1, 0] : Fin 2 → ℤ) i : ℝ)) =
        ![2 / 3, 1 / 3] := by
      ext i; fin_cases i <;> simp; norm_num
    rw [hvec] at hshift
    rw [hshift]
    exact ((minDualQuad_hexModulus_unitSquare (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)).2).mpr (Or.inr ⟨rfl, rfl⟩)
  exact ⟨h1, h2⟩

/-- **Theorem 3.1 (`thm:units`, Part (ii), hexagonal deep holes)**: The deep holes of $Q_\rho$ are
precisely the holonomies projecting to $(1/3, 2/3)$ or $(2/3, 1/3)$ in
$\mathbb{R}^2/\mathbb{Z}^2$. -/
theorem isDeepHole_hexModulus_iff (a : Fin 2 → ℝ) :
    IsDeepHole hexModulus a ↔
      toHolonomyTorus a = toHolonomyTorus ![1 / 3, 2 / 3] ∨
      toHolonomyTorus a = toHolonomyTorus ![2 / 3, 1 / 3] := by
  have hmax_le (b : Fin 2 → ℝ) : minDualQuad hexModulus b ≤ 4 / 9 := by
    let m : Fin 2 → ℤ := fun i ↦ -⌊b i + 1 / 2⌋
    have hshift := minDualQuad_add_int hexModulus b m
    let u := b 0 + (m 0 : ℝ)
    let v := b 1 + (m 1 : ℝ)
    have hvec : (fun i ↦ b i + (m i : ℝ)) = ![u, v] := by
      ext i; fin_cases i <;> rfl
    have hu0 : -1 / 2 ≤ u := by
      have := Int.floor_le (b 0 + 1 / 2)
      simp only [u, m, Int.cast_neg]; linarith
    have hu1 : u ≤ 1 / 2 := by
      have := Int.sub_one_lt_floor (b 0 + 1 / 2)
      simp only [u, m, Int.cast_neg]; linarith
    have hv0 : -1 / 2 ≤ v := by
      have := Int.floor_le (b 1 + 1 / 2)
      simp only [v, m, Int.cast_neg]; linarith
    have hv1 : v ≤ 1 / 2 := by
      have := Int.sub_one_lt_floor (b 1 + 1 / 2)
      simp only [v, m, Int.cast_neg]; linarith
    rw [← hshift, hvec]
    exact (minDualQuad_hexModulus_unitSquare hu0 hu1 hv0 hv1).1
  have hval_iff (b : Fin 2 → ℝ) :
      minDualQuad hexModulus b = 4 / 9 ↔
        toHolonomyTorus b = toHolonomyTorus ![1 / 3, 2 / 3] ∨
        toHolonomyTorus b = toHolonomyTorus ![2 / 3, 1 / 3] := by
    let m : Fin 2 → ℤ := fun i ↦ -⌊b i + 1 / 2⌋
    have hshift := minDualQuad_add_int hexModulus b m
    let u := b 0 + (m 0 : ℝ)
    let v := b 1 + (m 1 : ℝ)
    have hvec : (fun i ↦ b i + (m i : ℝ)) = ![u, v] := by
      ext i; fin_cases i <;> rfl
    have hu0 : -1 / 2 ≤ u := by
      have := Int.floor_le (b 0 + 1 / 2)
      simp only [u, m, Int.cast_neg]; linarith
    have hu1 : u ≤ 1 / 2 := by
      have := Int.sub_one_lt_floor (b 0 + 1 / 2)
      simp only [u, m, Int.cast_neg]; linarith
    have hv0 : -1 / 2 ≤ v := by
      have := Int.floor_le (b 1 + 1 / 2)
      simp only [v, m, Int.cast_neg]; linarith
    have hv1 : v ≤ 1 / 2 := by
      have := Int.sub_one_lt_floor (b 1 + 1 / 2)
      simp only [v, m, Int.cast_neg]; linarith
    rw [← hshift, hvec, (minDualQuad_hexModulus_unitSquare hu0 hu1 hv0 hv1).2]
    simp only [toHolonomyTorus_eq_iff_vec]
    constructor
    · rintro (⟨hu_eq, hv_eq⟩ | ⟨hu_eq, hv_eq⟩)
      · left
        refine ⟨![m 0, m 1 + 1], ?_⟩
        ext i; fin_cases i
        · simp; linarith [show b 0 + (m 0 : ℝ) = 1 / 3 from hu_eq]
        · simp; linarith [show b 1 + (m 1 : ℝ) = -1 / 3 from hv_eq]
      · right
        refine ⟨![m 0 + 1, m 1], ?_⟩
        ext i; fin_cases i
        · simp; linarith [show b 0 + (m 0 : ℝ) = -1 / 3 from hu_eq]
        · simp; linarith [show b 1 + (m 1 : ℝ) = 1 / 3 from hv_eq]
    · rintro (⟨k, hk⟩ | ⟨k, hk⟩)
      · left
        have hb0 : b 0 = 1 / 3 - (k 0 : ℝ) := by
          have h0 := congrFun hk 0
          simp only [Pi.sub_apply, Matrix.cons_val_zero] at h0
          linarith
        have hb1 : b 1 = 2 / 3 - (k 1 : ℝ) := by
          have h1 := congrFun hk 1
          simp only [Pi.sub_apply, Matrix.cons_val_one, Matrix.cons_val_zero] at h1
          linarith
        have hm0_eq : m 0 = k 0 := by
          have hfl : ⌊(5 / 6 : ℝ) - (k 0 : ℝ)⌋ = -k 0 := by
            rw [show (5 / 6 : ℝ) - (k 0 : ℝ) = (5 / 6 : ℝ) + ((-k 0 : ℤ) : ℝ) by push_cast; ring,
              Int.floor_add_intCast]
            have : ⌊(5 / 6 : ℝ)⌋ = 0 := Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
            omega
          dsimp [m]; rw [hb0, show 1 / 3 - (k 0 : ℝ) + 1 / 2 = 5 / 6 - (k 0 : ℝ) by ring, hfl]
          ring
        have hm1_eq : m 1 = k 1 - 1 := by
          have hfl : ⌊(7 / 6 : ℝ) - (k 1 : ℝ)⌋ = 1 - k 1 := by
            rw [show (7 / 6 : ℝ) - (k 1 : ℝ) = (1 / 6 : ℝ) + ((1 - k 1 : ℤ) : ℝ) by push_cast; ring,
              Int.floor_add_intCast]
            have : ⌊(1 / 6 : ℝ)⌋ = 0 := Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
            omega
          dsimp [m]; rw [hb1, show 2 / 3 - (k 1 : ℝ) + 1 / 2 = 7 / 6 - (k 1 : ℝ) by ring, hfl]
          ring
        refine ⟨?_, ?_⟩
        · simp only [u, hb0, hm0_eq]; ring
        · simp only [v, hb1, hm1_eq, Int.cast_sub, Int.cast_one]; ring
      · right
        have hb0 : b 0 = 2 / 3 - (k 0 : ℝ) := by
          have h0 := congrFun hk 0
          simp only [Pi.sub_apply, Matrix.cons_val_zero] at h0
          linarith
        have hb1 : b 1 = 1 / 3 - (k 1 : ℝ) := by
          have h1 := congrFun hk 1
          simp only [Pi.sub_apply, Matrix.cons_val_one, Matrix.cons_val_zero] at h1
          linarith
        have hm0_eq : m 0 = k 0 - 1 := by
          have hfl : ⌊(7 / 6 : ℝ) - (k 0 : ℝ)⌋ = 1 - k 0 := by
            rw [show (7 / 6 : ℝ) - (k 0 : ℝ) = (1 / 6 : ℝ) + ((1 - k 0 : ℤ) : ℝ) by push_cast; ring,
              Int.floor_add_intCast]
            have : ⌊(1 / 6 : ℝ)⌋ = 0 := Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
            omega
          dsimp [m]; rw [hb0, show 2 / 3 - (k 0 : ℝ) + 1 / 2 = 7 / 6 - (k 0 : ℝ) by ring, hfl]
          ring
        have hm1_eq : m 1 = k 1 := by
          have hfl : ⌊(5 / 6 : ℝ) - (k 1 : ℝ)⌋ = -k 1 := by
            rw [show (5 / 6 : ℝ) - (k 1 : ℝ) = (5 / 6 : ℝ) + ((-k 1 : ℤ) : ℝ) by push_cast; ring,
              Int.floor_add_intCast]
            have : ⌊(5 / 6 : ℝ)⌋ = 0 := Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
            omega
          dsimp [m]; rw [hb1, show 1 / 3 - (k 1 : ℝ) + 1 / 2 = 5 / 6 - (k 1 : ℝ) by ring, hfl]
          ring
        refine ⟨?_, ?_⟩
        · simp only [u, hb0, hm0_eq, Int.cast_sub, Int.cast_one]; ring
        · simp only [v, hb1, hm1_eq]; ring
  rw [← hval_iff a]
  constructor
  · intro ha
    exact le_antisymm (hmax_le a) (minDualQuad_hexModulus_deepHole.1 ▸ ha ![1 / 3, 2 / 3])
  · intro heq b
    rw [heq]
    exact hmax_le b

end Papers.arxiv_2608_16501
