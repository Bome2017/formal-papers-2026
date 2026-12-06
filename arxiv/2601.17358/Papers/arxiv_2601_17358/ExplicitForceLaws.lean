module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zbigniew Fiedorowicz, Muthu Veerappan
   Ramalingam, "Generalizations of the Squircle-Lemniscate Relation and Keplerian Dynamics",
   arXiv:2601.17358 (v5), https://arxiv.org/abs/2601.17358. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_17358.CentralForce
public import Mathlib.Algebra.Polynomial.Eval.Defs

import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-!
# Explicit Radial Central Force Laws for Lamé Curves

Formalization of Section 6, Remark 11 (eq. (32)) of Fiedorowicz and
Ramalingam (`arXiv:2601.17358v5`): the half-angle expansion of `u^(2n) = cos^(2n) θ + sin^(2n) θ`,
its polynomial representation in `w^2 = sin^2 θ cos^2 θ`, and the explicit radial central force
formulas `F(r)` for `n = 2, 3, 4, 5` (in both unrescaled `C = (2n - 1) m h^2` and
constant-absorbed forms, with the repaired `n = 5` formula and counterexamples to the published
`n = 5` formula).

## Main declarations

- `Papers.arxiv_2601_17358.lame_half_angle_expansion`: eq. (32) expressing `u^(2n)` in terms of
  `cos(2 θ)`.
- `Papers.arxiv_2601_17358.lame_inv_rpow_eq_poly_w_sq`: polynomial representation
  `u^(2n) = P(w^2)` with `deg P ≤ n / 2` for every integer `n ≥ 1`.
- `Papers.arxiv_2601_17358.cos_four_mul_eq_one_sub_eight_w_sq`: trigonometric identity
  `cos(4 θ) = 1 - 2 sin^2(2 θ) = 1 - 8 (sin θ cos θ)^2`.
- `Papers.arxiv_2601_17358.lame_inv_rpow_eq_poly_cos_four`: polynomial representation
  `u^(2n) = Q(cos(4 θ))` with `deg Q ≤ n / 2` for every integer `n ≥ 1`.
- `Papers.arxiv_2601_17358.central_force_n2`, `Papers.arxiv_2601_17358.central_force_n3`,
  `Papers.arxiv_2601_17358.central_force_n4`,
  `Papers.arxiv_2601_17358.central_force_n5_repaired`: explicit radial central force laws
  `F(r)` for `n = 2, 3, 4, 5` with `C = (2n - 1) m h^2`.
- `Papers.arxiv_2601_17358.central_force_n2_literal`,
  `Papers.arxiv_2601_17358.central_force_n3_literal`,
  `Papers.arxiv_2601_17358.central_force_n4_literal`,
  `Papers.arxiv_2601_17358.central_force_n5_repaired_literal`: constant-absorbed radial central
  force laws matching the literal constant convention of Remark 11.
- `Papers.arxiv_2601_17358.erratum_n5_force_counterexample`: counterexample refuting the
  published `n = 5` formula `F(r) = C r^2 (√(5 r^10 + 2) - 5 r^5)^3` for every constant `C`.
- `Papers.arxiv_2601_17358.n5_kepler_orbit_force_counterexample`: dynamical Keplerian-orbit
  specialization on `lameCurveSet 5` refuting the published `n = 5` formula for every constant `C'`.

## Source correspondence

- Section 6, Remark 11 (eq. (32)):
  `lame_half_angle_expansion`, `lame_inv_rpow_eq_poly_w_sq`,
  `cos_four_mul_eq_one_sub_eight_w_sq`, `lame_inv_rpow_eq_poly_cos_four`, `central_force_n2`,
  `central_force_n2_literal`, `central_force_n3`, `central_force_n3_literal`,
  `central_force_n4`, `central_force_n4_literal`, `central_force_n5_repaired`,
  `central_force_n5_repaired_literal`.

## Formalization Notes

- Section 6, Remark 11 (`generalized_lemnisquircle_v6.tex`, line 587, `arXiv:2601.17358v5`): for
  `n = 5`, the source prints `F(r) = C r^2 (√(5 r^10 + 2) - 5 r^5)^3`; solving the quadratic
  `u^10 = 1 - 5 w^2 + 5 w^4` gives `F(r) = -(C / 10000) r^(-3) (√(5 r^10 + 20) - 5 r^5)^4`.
  Formalized in `central_force_n5_repaired` (and `central_force_n5_repaired_literal`) and
  refuted in `erratum_n5_force_counterexample` and `n5_kepler_orbit_force_counterexample`.
-/

public section

namespace Papers.arxiv_2601_17358

open Real Polynomial

private lemma lameInvRadius_nat_pow_eq (n : ℕ) (hn : 1 ≤ n) (θ : ℝ) :
    lameInvRadius n θ ^ (2 * n) = Real.cos θ ^ (2 * n) + Real.sin θ ^ (2 * n) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2n_eq : ((2 * n : ℕ) : ℝ) = 2 * (n : ℝ) := by push_cast; ring
  have h1 : lameInvRadius n θ ^ (2 * n) = lameInvRadius n θ ^ (2 * (n : ℝ)) := by
    rw [← Real.rpow_natCast, h2n_eq]
  rw [h1, lameInvRadius_rpow_two_mul hn_pos, ← h2n_eq, Real.rpow_natCast, Real.rpow_natCast]
  simp [pow_mul]

private lemma trig_even_power_recurrence (k : ℕ) (θ : ℝ) :
    Real.cos θ ^ (2 * (k + 2)) + Real.sin θ ^ (2 * (k + 2)) =
      (Real.cos θ ^ (2 * (k + 1)) + Real.sin θ ^ (2 * (k + 1))) -
        (Real.sin θ * Real.cos θ) ^ 2 * (Real.cos θ ^ (2 * k) + Real.sin θ ^ (2 * k)) := by
  have hpy : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  have hc1 : Real.cos θ ^ (2 * (k + 2)) = Real.cos θ ^ (2 * k) * Real.cos θ ^ 4 := by
    rw [← pow_add]; ring_nf
  have hs1 : Real.sin θ ^ (2 * (k + 2)) = Real.sin θ ^ (2 * k) * Real.sin θ ^ 4 := by
    rw [← pow_add]; ring_nf
  have hc2 : Real.cos θ ^ (2 * (k + 1)) = Real.cos θ ^ (2 * k) * Real.cos θ ^ 2 := by
    rw [← pow_add]; ring_nf
  have hs2 : Real.sin θ ^ (2 * (k + 1)) = Real.sin θ ^ (2 * k) * Real.sin θ ^ 2 := by
    rw [← pow_add]; ring_nf
  rw [hc1, hs1, hc2, hs2]
  calc Real.cos θ ^ (2 * k) * Real.cos θ ^ 4 + Real.sin θ ^ (2 * k) * Real.sin θ ^ 4
      = (Real.cos θ ^ 2 + Real.sin θ ^ 2) *
          (Real.cos θ ^ (2 * k) * Real.cos θ ^ 2 + Real.sin θ ^ (2 * k) * Real.sin θ ^ 2) -
        (Real.sin θ * Real.cos θ) ^ 2 * (Real.cos θ ^ (2 * k) + Real.sin θ ^ (2 * k)) := by ring
    _ = (Real.cos θ ^ (2 * k) * Real.cos θ ^ 2 + Real.sin θ ^ (2 * k) * Real.sin θ ^ 2) -
        (Real.sin θ * Real.cos θ) ^ 2 * (Real.cos θ ^ (2 * k) + Real.sin θ ^ (2 * k)) := by
        rw [hpy, one_mul]

private lemma trig_even_power_poly : ∀ (n : ℕ),
    ∃ P : Polynomial ℝ, P.natDegree ≤ n / 2 ∧
      ∀ θ : ℝ, Real.cos θ ^ (2 * n) + Real.sin θ ^ (2 * n) = P.eval ((Real.sin θ * Real.cos θ) ^ 2)
  | 0 => ⟨C 2, by simp, fun θ ↦ by simp; ring⟩
  | 1 => ⟨C 1, by simp, fun θ ↦ by
      simp only [mul_one, eval_C]
      exact Real.cos_sq_add_sin_sq θ⟩
  | k + 2 => by
      obtain ⟨P₁, hdeg₁, hev₁⟩ := trig_even_power_poly (k + 1)
      obtain ⟨P₀, hdeg₀, hev₀⟩ := trig_even_power_poly k
      refine ⟨P₁ - X * P₀, ?_, fun θ ↦ ?_⟩
      · have hmul : (X * P₀).natDegree ≤ (k + 2) / 2 := by
          calc (X * P₀).natDegree ≤ X.natDegree + P₀.natDegree := natDegree_mul_le
            _ ≤ 1 + k / 2 := by simp [hdeg₀]
            _ = (k + 2) / 2 := by omega
        exact (natDegree_sub_le P₁ (X * P₀)).trans (max_le (by omega) hmul)
      · rw [trig_even_power_recurrence, hev₁ θ, hev₀ θ]
        simp [eval_sub, eval_mul, eval_X]

private lemma lame_w_sq_bounds (θ : ℝ) :
    0 ≤ (Real.sin θ * Real.cos θ) ^ 2 ∧ (Real.sin θ * Real.cos θ) ^ 2 ≤ 1 / 4 := by
  have hpy : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  refine ⟨sq_nonneg _, ?_⟩
  nlinarith [sq_nonneg (Real.cos θ ^ 2 - Real.sin θ ^ 2)]

private lemma lame_special_force_setup {n : ℕ} (hn : 1 < n) (m h θ : ℝ) :
    let r : ℝ := lamePolarRadius n θ
    0 < r ∧
    lameInvRadius n θ ^ (2 * n) = (r ^ (2 * n))⁻¹ ∧
    binetCentralForce m h (lameInvRadius n θ) (deriv (deriv (lameInvRadius n)) θ) =
      -((2 * (n : ℝ) - 1) * m * h ^ 2) * r ^ (4 * n - 3 : ℕ) *
        ((Real.sin θ * Real.cos θ) ^ 2) ^ (n - 1) := by
  have hn_gt1 : (1 : ℝ) < (n : ℝ) := Nat.one_lt_cast.mpr hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hr_pos : 0 < lamePolarRadius n θ := lamePolarRadius_pos hn_pos θ
  have hu_eq : lameInvRadius n θ = (lamePolarRadius n θ)⁻¹ :=
    lameInvRadius_eq_inv_lamePolarRadius hn_pos θ
  have h4n_eq : ((4 * n - 3 : ℕ) : ℝ) = 4 * (n : ℝ) - 3 := by
    have h4n_ge : 3 ≤ 4 * n := by omega
    rw [Nat.cast_sub h4n_ge]
    push_cast
    ring
  have h2n2_eq : ((2 * (n - 1) : ℕ) : ℝ) = 2 * (n : ℝ) - 2 := by
    have hn_ge : 1 ≤ n := by omega
    rw [Nat.cast_mul, Nat.cast_sub hn_ge]
    push_cast
    ring
  refine ⟨hr_pos, ?_, ?_⟩
  · rw [hu_eq, inv_pow]
  · rw [central_force_formula (m := m) (h := h) hn_gt1 θ, ← h4n_eq, Real.rpow_natCast,
      ← h2n2_eq, Real.rpow_natCast, pow_mul, sq_abs]

/-- Section 6, Remark 11 (eq. (32)): half-angle expansion of
`u^(2n) = cos^(2n) θ + sin^(2n) θ` for integer `n ≥ 1`. -/
theorem lame_half_angle_expansion {n : ℕ} (hn : 1 ≤ n) (θ : ℝ) :
    lameInvRadius n θ ^ (2 * n) =
      ((1 + Real.cos (2 * θ)) / 2) ^ n + ((1 - Real.cos (2 * θ)) / 2) ^ n := by
  have hcos : Real.cos θ ^ 2 = (1 + Real.cos (2 * θ)) / 2 := by rw [Real.cos_sq]; ring
  have hsin : Real.sin θ ^ 2 = (1 - Real.cos (2 * θ)) / 2 := by
    rw [Real.sin_sq, Real.cos_sq]; ring
  rw [lameInvRadius_nat_pow_eq n hn θ, pow_mul, pow_mul, hcos, hsin]

/-- Section 6, Remark 11: for every integer `n ≥ 1`, `u^(2n)` is a polynomial of degree at most
`n / 2` in `w^2 = sin^2 θ cos^2 θ`. -/
theorem lame_inv_rpow_eq_poly_w_sq {n : ℕ} (hn : 1 ≤ n) :
    ∃ P : Polynomial ℝ, P.natDegree ≤ n / 2 ∧
      ∀ θ : ℝ, lameInvRadius n θ ^ (2 * n) = P.eval ((Real.sin θ * Real.cos θ) ^ 2) := by
  obtain ⟨P, hdeg, hev⟩ := trig_even_power_poly n
  exact ⟨P, hdeg, fun θ ↦ (lameInvRadius_nat_pow_eq n hn θ).trans (hev θ)⟩

/-- Trigonometric reduction `cos(4 θ) = 1 - 2 sin^2(2 θ) = 1 - 8 (sin θ cos θ)^2`. -/
theorem cos_four_mul_eq_one_sub_eight_w_sq (θ : ℝ) :
    Real.cos (4 * θ) = 1 - 2 * Real.sin (2 * θ) ^ 2 ∧
      1 - 2 * Real.sin (2 * θ) ^ 2 = 1 - 8 * (Real.sin θ * Real.cos θ) ^ 2 := by
  constructor
  · have h4 : 4 * θ = 2 * (2 * θ) := by ring
    have hpy : Real.cos (2 * θ) ^ 2 + Real.sin (2 * θ) ^ 2 = 1 := Real.cos_sq_add_sin_sq (2 * θ)
    rw [h4, Real.cos_two_mul']
    linarith
  · rw [Real.sin_two_mul]
    ring

/-- For every integer `n ≥ 1`, `u^(2n)` is a polynomial of degree at most `n / 2` in
`cos(4 θ)`. -/
theorem lame_inv_rpow_eq_poly_cos_four {n : ℕ} (hn : 1 ≤ n) :
    ∃ Q : Polynomial ℝ, Q.natDegree ≤ n / 2 ∧
      ∀ θ : ℝ, lameInvRadius n θ ^ (2 * n) = Q.eval (Real.cos (4 * θ)) := by
  obtain ⟨P, hdeg, hev⟩ := lame_inv_rpow_eq_poly_w_sq hn
  let L : Polynomial ℝ := Polynomial.C (1 / 8 : ℝ) * (1 - Polynomial.X)
  refine ⟨P.comp L, ?_, fun θ ↦ ?_⟩
  · have hL_deg : L.natDegree ≤ 1 := by
      have h1 : (1 - Polynomial.X : Polynomial ℝ).natDegree ≤ 1 := by
        refine (natDegree_sub_le (1 : Polynomial ℝ) Polynomial.X).trans ?_
        simp
      exact (natDegree_mul_le (p := Polynomial.C (1 / 8 : ℝ))
        (q := 1 - Polynomial.X)).trans (by simpa using h1)
    calc (P.comp L).natDegree = P.natDegree * L.natDegree := natDegree_comp
      _ ≤ P.natDegree * 1 := Nat.mul_le_mul_left P.natDegree hL_deg
      _ = P.natDegree := mul_one _
      _ ≤ n / 2 := hdeg
  · rw [hev θ, eval_comp]
    congr 1
    have hcos := cos_four_mul_eq_one_sub_eight_w_sq θ
    have hL_eval : L.eval (Real.cos (4 * θ)) = (1 / 8 : ℝ) * (1 - Real.cos (4 * θ)) := by
      simp [L]
    rw [hL_eval]
    linarith [hcos.1, hcos.2]

/-- Section 6, Remark 11 (`n = 2` explicit radial central force law): along the quartic Lamé
curve `x^4 + y^4 = 1`, the central force magnitude is `F(r) = (C / 2) r (1 - r^4)` where
`C = 3 m h^2` (`C = (2n - 1) m h^2` at `n = 2`). -/
theorem central_force_n2 (m h θ : ℝ) :
    let r : ℝ := lamePolarRadius 2 θ
    let C : ℝ := (2 * (2 : ℝ) - 1) * m * h ^ 2
    binetCentralForce m h (lameInvRadius 2 θ) (deriv (deriv (lameInvRadius 2)) θ) =
      (C / 2) * r * (1 - r ^ 4) := by
  obtain ⟨hr_pos, hu4, hF⟩ := lame_special_force_setup (by omega : 1 < 2) m h θ
  simp only [Nat.cast_ofNat] at hr_pos hu4 hF
  have hu_pow := lameInvRadius_nat_pow_eq 2 (by omega) θ
  norm_num at hu_pow
  have hu_poly : lameInvRadius 2 θ ^ 4 = 1 - 2 * (Real.sin θ * Real.cos θ) ^ 2 := by
    rw [hu_pow]
    have hpy : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    calc Real.cos θ ^ 4 + Real.sin θ ^ 4
        = (Real.cos θ ^ 2 + Real.sin θ ^ 2) ^ 2 - 2 * (Real.sin θ * Real.cos θ) ^ 2 := by ring
      _ = 1 - 2 * (Real.sin θ * Real.cos θ) ^ 2 := by rw [hpy, one_pow]
  have hw2 : (Real.sin θ * Real.cos θ) ^ 2 = (1 - (lamePolarRadius 2 θ ^ 4)⁻¹) / 2 := by
    linarith [hu4]
  dsimp only
  rw [hF, hw2]
  have hr_ne : lamePolarRadius 2 θ ≠ 0 := hr_pos.ne'
  norm_num
  field_simp [hr_ne]
  ring

/-- Section 6, Remark 11 (`n = 2` constant-absorbed form): absorbing `1/2` into the physical
proportionality constant `C = (3 / 2) m h^2` yields `F(r) = C r (1 - r^4)`. -/
theorem central_force_n2_literal (m h θ : ℝ) :
    let r : ℝ := lamePolarRadius 2 θ
    let C : ℝ := (3 / 2 : ℝ) * m * h ^ 2
    binetCentralForce m h (lameInvRadius 2 θ) (deriv (deriv (lameInvRadius 2)) θ) =
      C * r * (1 - r ^ 4) := by
  have h0 := central_force_n2 m h θ
  dsimp only at h0 ⊢
  rw [h0]
  ring

/-- Section 6, Remark 11 (`n = 3` explicit radial central force law): along the sextic Lamé
curve `x^6 + y^6 = 1`, the central force magnitude is `F(r) = -(C / 9) (1 - r^6)^2 / r^3` where
`C = 5 m h^2` (`C = (2n - 1) m h^2` at `n = 3`). -/
theorem central_force_n3 (m h θ : ℝ) :
    let r : ℝ := lamePolarRadius 3 θ
    let C : ℝ := (2 * (3 : ℝ) - 1) * m * h ^ 2
    binetCentralForce m h (lameInvRadius 3 θ) (deriv (deriv (lameInvRadius 3)) θ) =
      -(C / 9) * ((1 - r ^ 6) ^ 2 / r ^ 3) := by
  obtain ⟨hr_pos, hu6, hF⟩ := lame_special_force_setup (by omega : 1 < 3) m h θ
  simp only [Nat.cast_ofNat] at hr_pos hu6 hF
  have hu_pow := lameInvRadius_nat_pow_eq 3 (by omega) θ
  norm_num at hu_pow
  have hu_poly : lameInvRadius 3 θ ^ 6 = 1 - 3 * (Real.sin θ * Real.cos θ) ^ 2 := by
    rw [hu_pow]
    have hpy : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    calc Real.cos θ ^ 6 + Real.sin θ ^ 6
        = (Real.cos θ ^ 2 + Real.sin θ ^ 2) ^ 3 -
            3 * (Real.sin θ * Real.cos θ) ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
      _ = 1 - 3 * (Real.sin θ * Real.cos θ) ^ 2 := by rw [hpy, one_pow, mul_one]
  have hw2 : (Real.sin θ * Real.cos θ) ^ 2 = (1 - (lamePolarRadius 3 θ ^ 6)⁻¹) / 3 := by
    linarith [hu6]
  dsimp only
  rw [hF, hw2]
  have hr_ne : lamePolarRadius 3 θ ≠ 0 := hr_pos.ne'
  norm_num
  field_simp [hr_ne]
  ring

/-- Section 6, Remark 11 (`n = 3` constant-absorbed form): absorbing `1/9` into the physical
proportionality constant `C = (5 / 9) m h^2` yields `F(r) = -C (1 - r^6)^2 / r^3`. -/
theorem central_force_n3_literal (m h θ : ℝ) :
    let r : ℝ := lamePolarRadius 3 θ
    let C : ℝ := (5 / 9 : ℝ) * m * h ^ 2
    binetCentralForce m h (lameInvRadius 3 θ) (deriv (deriv (lameInvRadius 3)) θ) =
      -C * ((1 - r ^ 6) ^ 2 / r ^ 3) := by
  have h0 := central_force_n3 m h θ
  dsimp only at h0 ⊢
  rw [h0]
  ring

/-- Section 6, Remark 11 (`n = 4` explicit radial central force law): along the octic Lamé
curve `x^8 + y^8 = 1`, the central force magnitude is `F(r) = (C / 8) r (√(2 r^8 + 2) - 2 r^4)^3`
where `C = 7 m h^2` (`C = (2n - 1) m h^2` at `n = 4`). -/
theorem central_force_n4 (m h θ : ℝ) :
    let r : ℝ := lamePolarRadius 4 θ
    let C : ℝ := (2 * (4 : ℝ) - 1) * m * h ^ 2
    binetCentralForce m h (lameInvRadius 4 θ) (deriv (deriv (lameInvRadius 4)) θ) =
      (C / 8) * r * (Real.sqrt (2 * r ^ 8 + 2) - 2 * r ^ 4) ^ 3 := by
  obtain ⟨hr_pos, hu8, hF⟩ := lame_special_force_setup (by omega : 1 < 4) m h θ
  simp only [Nat.cast_ofNat] at hr_pos hu8 hF
  set w2 : ℝ := (Real.sin θ * Real.cos θ) ^ 2
  set r : ℝ := lamePolarRadius 4 θ
  have hr_ne : r ≠ 0 := hr_pos.ne'
  have hu_pow := lameInvRadius_nat_pow_eq 4 (by omega) θ
  norm_num at hu_pow
  have hu_poly : lameInvRadius 4 θ ^ 8 = 1 - 4 * w2 + 2 * w2 ^ 2 := by
    rw [hu_pow]
    have hpy : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    calc Real.cos θ ^ 8 + Real.sin θ ^ 8
        = (Real.cos θ ^ 2 + Real.sin θ ^ 2) ^ 4 -
            4 * w2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) ^ 2 + 2 * w2 ^ 2 := by dsimp [w2]; ring
      _ = 1 - 4 * w2 + 2 * w2 ^ 2 := by rw [hpy]; ring
  have hr8_inv : (r ^ 8)⁻¹ = 1 - 4 * w2 + 2 * w2 ^ 2 := hu8.symm.trans hu_poly
  have hw2_ub : w2 ≤ 1 / 4 := (lame_w_sq_bounds θ).2
  have h1_w2 : 0 ≤ 1 - w2 := by linarith
  have hrad_nonneg : 0 ≤ 2 * r ^ 4 * (1 - w2) := by positivity
  have hrad_sq : 2 * r ^ 8 + 2 = (2 * r ^ 4 * (1 - w2)) ^ 2 := by
    calc 2 * r ^ 8 + 2 = 2 * r ^ 8 * (1 + (r ^ 8)⁻¹) := by field_simp [hr_ne]
      _ = 2 * r ^ 8 * (1 + (1 - 4 * w2 + 2 * w2 ^ 2)) := by rw [hr8_inv]
      _ = (2 * r ^ 4 * (1 - w2)) ^ 2 := by ring
  have hsqrt : Real.sqrt (2 * r ^ 8 + 2) = 2 * r ^ 4 * (1 - w2) := by
    rw [hrad_sq, Real.sqrt_sq hrad_nonneg]
  dsimp only
  rw [hF, hsqrt]
  norm_num
  ring

/-- Section 6, Remark 11 (`n = 4` constant-absorbed form): absorbing `1/8` into the physical
proportionality constant `C = (7 / 8) m h^2` yields `F(r) = C r (√(2 r^8 + 2) - 2 r^4)^3`. -/
theorem central_force_n4_literal (m h θ : ℝ) :
    let r : ℝ := lamePolarRadius 4 θ
    let C : ℝ := (7 / 8 : ℝ) * m * h ^ 2
    binetCentralForce m h (lameInvRadius 4 θ) (deriv (deriv (lameInvRadius 4)) θ) =
      C * r * (Real.sqrt (2 * r ^ 8 + 2) - 2 * r ^ 4) ^ 3 := by
  have h0 := central_force_n4 m h θ
  dsimp only at h0 ⊢
  rw [h0]
  ring

/-- Repaired Section 6, Remark 11 (`n = 5` explicit radial central force law): along the decic Lamé
curve `x^10 + y^10 = 1`, solving the quadratic `u^10 = 1 - 5 w^2 + 5 w^4` yields
`F(r) = -(C / 10000) r^(-3) (√(5 r^10 + 20) - 5 r^5)^4` where `C = 9 m h^2`. -/
theorem central_force_n5_repaired (m h θ : ℝ) :
    let r : ℝ := lamePolarRadius 5 θ
    let C : ℝ := (2 * (5 : ℝ) - 1) * m * h ^ 2
    binetCentralForce m h (lameInvRadius 5 θ) (deriv (deriv (lameInvRadius 5)) θ) =
      -(C / 10000) * r ^ (-3 : ℝ) * (Real.sqrt (5 * r ^ 10 + 20) - 5 * r ^ 5) ^ 4 := by
  obtain ⟨hr_pos, hu10, hF⟩ := lame_special_force_setup (by omega : 1 < 5) m h θ
  simp only [Nat.cast_ofNat] at hr_pos hu10 hF
  set w2 : ℝ := (Real.sin θ * Real.cos θ) ^ 2
  set r : ℝ := lamePolarRadius 5 θ
  have hr_pos' : 0 < r := hr_pos
  have hr_ne : r ≠ 0 := hr_pos'.ne'
  have hu_pow := lameInvRadius_nat_pow_eq 5 (by omega) θ
  norm_num at hu_pow
  have hu_poly : lameInvRadius 5 θ ^ 10 = 1 - 5 * w2 + 5 * w2 ^ 2 := by
    rw [hu_pow]
    have hpy : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    calc Real.cos θ ^ 10 + Real.sin θ ^ 10
        = (Real.cos θ ^ 2 + Real.sin θ ^ 2) ^ 5 -
            5 * w2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) ^ 3 +
            5 * w2 ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by dsimp [w2]; ring
      _ = 1 - 5 * w2 + 5 * w2 ^ 2 := by rw [hpy]; ring
  have hr10_inv : (r ^ 10)⁻¹ = 1 - 5 * w2 + 5 * w2 ^ 2 := hu10.symm.trans hu_poly
  have hw2_ub : w2 ≤ 1 / 4 := (lame_w_sq_bounds θ).2
  have h1_2w2 : 0 ≤ 1 - 2 * w2 := by linarith
  have hrad_nonneg : 0 ≤ 5 * r ^ 5 * (1 - 2 * w2) := by positivity
  have hrad_sq : 5 * r ^ 10 + 20 = (5 * r ^ 5 * (1 - 2 * w2)) ^ 2 := by
    calc 5 * r ^ 10 + 20 = 5 * r ^ 10 * (1 + 4 * (r ^ 10)⁻¹) := by field_simp [hr_ne]; ring
      _ = 5 * r ^ 10 * (1 + 4 * (1 - 5 * w2 + 5 * w2 ^ 2)) := by rw [hr10_inv]
      _ = (5 * r ^ 5 * (1 - 2 * w2)) ^ 2 := by ring
  have hsqrt : Real.sqrt (5 * r ^ 10 + 20) = 5 * r ^ 5 * (1 - 2 * w2) := by
    rw [hrad_sq, Real.sqrt_sq hrad_nonneg]
  have hr_neg3 : r ^ (-3 : ℝ) = (r ^ 3)⁻¹ := by
    rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hr_pos'.le, Real.rpow_natCast]
  dsimp only
  rw [hF, hsqrt, hr_neg3]
  norm_num
  field_simp [hr_ne]
  ring

/-- Repaired Section 6, Remark 11 (`n = 5` constant-absorbed form): absorbing `1/10000` into the
physical proportionality constant `C = (9 / 10000) m h^2` yields
`F(r) = -C r^(-3) (√(5 r^10 + 20) - 5 r^5)^4`. -/
theorem central_force_n5_repaired_literal (m h θ : ℝ) :
    let r : ℝ := lamePolarRadius 5 θ
    let C : ℝ := (9 / 10000 : ℝ) * m * h ^ 2
    binetCentralForce m h (lameInvRadius 5 θ) (deriv (deriv (lameInvRadius 5)) θ) =
      -C * r ^ (-3 : ℝ) * (Real.sqrt (5 * r ^ 10 + 20) - 5 * r ^ 5) ^ 4 := by
  have h0 := central_force_n5_repaired m h θ
  dsimp only at h0 ⊢
  rw [h0]
  ring

/-- Counterexample to the published `n = 5` formula in Section 6, Remark 11
(`generalized_lemnisquircle_v6.tex`, line 587, `arXiv:2601.17358v5`): for every nonzero physical
orbit (`m > 0`, `h ≠ 0`) and every proportionality constant `C' : ℝ`, there exists `θ : ℝ` on the
decic Lamé curve `x^10 + y^10 = 1` where the actual central force differs from
`C' * r^2 * (√(5 * r^10 + 2) - 5 * r^5)^3`. -/
theorem erratum_n5_force_counterexample {m h : ℝ} (hm : 0 < m) (hh : h ≠ 0) (C' : ℝ) :
    ∃ θ : ℝ,
      let r : ℝ := lamePolarRadius 5 θ
      binetCentralForce m h (lameInvRadius 5 θ) (deriv (deriv (lameInvRadius 5)) θ) ≠
        C' * r ^ 2 * (Real.sqrt (5 * r ^ 10 + 2) - 5 * r ^ 5) ^ 3 := by
  by_cases hC' : C' = 0
  · refine ⟨Real.pi / 4, ?_⟩
    subst hC'
    dsimp only
    rw [zero_mul, zero_mul]
    obtain ⟨hr_pos, _, hF⟩ := lame_special_force_setup (by omega : 1 < 5) m h (Real.pi / 4)
    simp only [Nat.cast_ofNat] at hr_pos hF
    rw [hF]
    have hsc : Real.sin (Real.pi / 4) * Real.cos (Real.pi / 4) = 1 / 2 := by
      rw [Real.sin_pi_div_four, Real.cos_pi_div_four]
      have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      linear_combination (1 / 4 : ℝ) * hsq2
    rw [hsc]
    norm_num
    exact ⟨⟨hm.ne', hh⟩, hr_pos.ne'⟩
  · exists (0 : ℝ)
    dsimp only
    have hr0 : lamePolarRadius 5 (0 : ℝ) = 1 := by
      rw [lamePolarRadius_def]
      norm_num
    obtain ⟨_, _, hF⟩ := lame_special_force_setup (by omega : 1 < 5) m h (0 : ℝ)
    simp only [Nat.cast_ofNat] at hF
    rw [hF, hr0]
    simp only [Real.sin_zero, zero_mul]
    norm_num
    refine ⟨hC', fun h0 ↦ ?_⟩
    have hsq : Real.sqrt 7 ^ 2 = 5 ^ 2 := by linear_combination (Real.sqrt 7 + 5) * h0
    rw [Real.sq_sqrt (by norm_num)] at hsq
    norm_num at hsq

/-- Dynamical Keplerian-orbit counterexample to the published `n = 5` formula in Section 6,
Remark 11 (`generalized_lemnisquircle_v6.tex`, line 587, `arXiv:2601.17358v5`): for every `m > 0`,
`h ≠ 0`, and `C' : ℝ`, there exists a local Keplerian trajectory `θ` on `lameCurveSet 5` whose
Newtonian central force magnitude `F₀` at `t = 0` disagrees with
`C' * r^2 * (√(5 * r^10 + 2) - 5 * r^5)^3`. -/
theorem n5_kepler_orbit_force_counterexample {m h : ℝ} (hm : 0 < m) (hh : h ≠ 0) (C' : ℝ) :
    ∃ θ : ℝ → ℝ,
      (∀ᶠ τ in nhds (0 : ℝ), HasDerivAt θ (h * lameInvRadius 5 (θ τ) ^ 2) τ) ∧
      let x : ℝ → EuclideanSpace ℝ (Fin 2) := fun τ ↦ lamePoint 5 (θ τ)
      let r : ℝ := lamePolarRadius 5 (θ 0)
      ∃ F₀ : ℝ,
        x 0 ∈ lameCurveSet 5 ∧
        (x 0 0 * deriv x 0 1 - x 0 1 * deriv x 0 0 = h) ∧
        m • deriv (deriv x) 0 = F₀ • polarPoint 1 (θ 0) ∧
        F₀ ≠ C' * r ^ 2 * (Real.sqrt (5 * r ^ 10 + 2) - 5 * r ^ 5) ^ 3 := by
  obtain ⟨θ₀, hne⟩ := erratum_n5_force_counterexample hm hh C'
  obtain ⟨θ, hθ0, hθ⟩ := exists_lame_kepler_orbit (n := 5) (by norm_num) h θ₀
  have hlaw := lame_kepler_newtonian_force_law (n := 5) (by norm_num) (t := 0) (m := m) (h := h) hθ
  have hF := central_force_formula (n := 5) (m := m) (h := h) (by norm_num) (θ 0)
  refine ⟨θ, hθ, binetCentralForce m h (lameInvRadius 5 (θ 0))
    (deriv (deriv (lameInvRadius 5)) (θ 0)), hlaw.1, hlaw.2.1, ?_, ?_⟩
  · rw [hlaw.2.2, hF]
  · simpa only [hθ0] using hne

end Papers.arxiv_2601_17358
