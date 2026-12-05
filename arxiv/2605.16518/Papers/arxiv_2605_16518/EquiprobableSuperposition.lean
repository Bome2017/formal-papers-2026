module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan A. Cañas, Daniel A. Bonilla, J.
   Bernal, A. Martín-Ruiz, "Exact classical emergence from high-energy quantum superpositions",
   arXiv:2605.16518 (v1), https://arxiv.org/abs/2605.16518, DOI:
   https://doi.org/10.1016/j.physleta.2026.131810. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_16518.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Equiprobable Superpositions and Appendix A (`arxiv-2605.16518`, Sec. 4, App. A)

Formalization of Appendix A (exact Fejér cosine-sum identity, Eq. 827–849) and Section 4
(equiprobable infinite square well superposition wave function, closed form, `L²` normalization,
and relative energy window, Eq. 553 and 561) from Cañas–Bonilla–Bernal–Martín-Ruiz
(`arXiv:2605.16518v1`).

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2605_16518

open Real Filter Topology MeasureTheory intervalIntegral

/-! ### Appendix A: Exact Evaluation of the Fejér Cosine Sum (Eq. 827–849) -/

/-- Double-sum rewrite `S(N, y) = ∑_{k=1}^N ∑_{α=1}^k cos(α y)` from Eq. (827). -/
theorem fejerCosineSum_eq_double_sum (N : ℕ) (y : ℝ) :
    fejerCosineSum N y =
      ∑ k ∈ Finset.Icc 1 N, ∑ alpha ∈ Finset.Icc 1 k, Real.cos ((alpha : ℝ) * y) := by
  induction N with
  | zero =>
    rw [fejerCosineSum_def]
    simp
  | succ N ih =>
    rw [fejerCosineSum_def]
    have hsplit :
        ∑ alpha ∈ Finset.Icc 1 (N + 1),
            (((N + 1 : ℕ) : ℝ) - (alpha : ℝ) + 1) * Real.cos ((alpha : ℝ) * y) =
          (∑ alpha ∈ Finset.Icc 1 (N + 1),
              ((N : ℝ) - (alpha : ℝ) + 1) * Real.cos ((alpha : ℝ) * y)) +
            ∑ alpha ∈ Finset.Icc 1 (N + 1), Real.cos ((alpha : ℝ) * y) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun alpha _ ↦ ?_
      push_cast
      ring
    rw [hsplit, Finset.sum_Icc_succ_top (by omega : 1 ≤ N + 1)
      (f := fun alpha ↦ ((N : ℝ) - (alpha : ℝ) + 1) * Real.cos ((alpha : ℝ) * y))]
    have hzero :
        ((N : ℝ) - ((N + 1 : ℕ) : ℝ) + 1) * Real.cos (((N + 1 : ℕ) : ℝ) * y) = 0 := by
      push_cast
      ring
    rw [hzero, add_zero, ← fejerCosineSum_def, ih,
      Finset.sum_Icc_succ_top (by omega : 1 ≤ N + 1)
        (f := fun k ↦ ∑ alpha ∈ Finset.Icc 1 k, Real.cos ((alpha : ℝ) * y))]

/-- Dirichlet-kernel telescoping sum `∑_{α=1}^k cos(α y)` from Eq. (831)–(833). -/
theorem sum_cos_Icc_eq {y : ℝ} (hy : Real.sin (y / 2) ≠ 0) (k : ℕ) :
    ∑ alpha ∈ Finset.Icc 1 k, Real.cos ((alpha : ℝ) * y) =
      (Real.sin (((k : ℝ) + 1 / 2) * y) - Real.sin (y / 2)) / (2 * Real.sin (y / 2)) := by
  induction k with
  | zero =>
    simp [inv_mul_eq_div]
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1), ih]
    have htrig :
        2 * Real.sin (y / 2) * Real.cos (((k + 1 : ℕ) : ℝ) * y) =
          Real.sin ((((k + 1 : ℕ) : ℝ) + 1 / 2) * y) - Real.sin (((k : ℝ) + 1 / 2) * y) := by
      have ha : (((k + 1 : ℕ) : ℝ) + 1 / 2) * y = ((k + 1 : ℕ) : ℝ) * y + y / 2 := by
        push_cast; ring
      have hb : ((k : ℝ) + 1 / 2) * y = ((k + 1 : ℕ) : ℝ) * y - y / 2 := by
        push_cast; ring
      rw [ha, hb, Real.sin_add, Real.sin_sub]
      ring
    have hden : 2 * Real.sin (y / 2) ≠ 0 := mul_ne_zero two_ne_zero hy
    rw [eq_div_iff hden, add_mul, div_mul_cancel₀ _ hden]
    linarith [htrig]

private lemma sum_sin_half_Icc_eq {y : ℝ} (hy : Real.sin (y / 2) ≠ 0) (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, Real.sin (((k : ℝ) + 1 / 2) * y) =
      (Real.cos y - Real.cos (((N : ℝ) + 1) * y)) / (2 * Real.sin (y / 2)) := by
  induction N with
  | zero =>
    norm_num
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ N + 1), ih]
    have htrig :
        2 * Real.sin (y / 2) * Real.sin ((((N + 1 : ℕ) : ℝ) + 1 / 2) * y) =
          Real.cos (((N : ℝ) + 1) * y) - Real.cos ((((N + 1 : ℕ) : ℝ) + 1) * y) := by
      have ha : ((N : ℝ) + 1) * y = (((N + 1 : ℕ) : ℝ) + 1 / 2) * y - y / 2 := by
        push_cast; ring
      have hb : (((N + 1 : ℕ) : ℝ) + 1) * y = (((N + 1 : ℕ) : ℝ) + 1 / 2) * y + y / 2 := by
        push_cast; ring
      rw [ha, hb, Real.cos_sub, Real.cos_add]
      ring
    have hden : 2 * Real.sin (y / 2) ≠ 0 := mul_ne_zero two_ne_zero hy
    rw [eq_div_iff hden, add_mul, div_mul_cancel₀ _ hden]
    linarith [htrig]

/-- Closed-form evaluation of `fejerCosineSum N y` from Eq. (847). -/
theorem fejerCosineSum_eq {y : ℝ} (hy : Real.sin (y / 2) ≠ 0) (N : ℕ) :
    fejerCosineSum N y =
      (Real.cos y - Real.cos (((N : ℝ) + 1) * y)) / (4 * Real.sin (y / 2) ^ 2) -
        (N : ℝ) / 2 := by
  rw [fejerCosineSum_eq_double_sum]
  have hinner :
      ∑ k ∈ Finset.Icc 1 N, ∑ alpha ∈ Finset.Icc 1 k, Real.cos ((alpha : ℝ) * y) =
        ∑ k ∈ Finset.Icc 1 N,
          (Real.sin (((k : ℝ) + 1 / 2) * y) / (2 * Real.sin (y / 2)) - 1 / 2) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [sum_cos_Icc_eq hy k]
    field_simp [hy]
  rw [hinner, Finset.sum_sub_distrib, ← Finset.sum_div, sum_sin_half_Icc_eq hy N,
    Finset.sum_const, Nat.card_Icc, show N + 1 - 1 = N by omega, nsmul_eq_mul]
  field_simp [hy]
  ring

/-- Normalized Fejér-kernel identity for `fejerCosineSum (2 * Delta) y`. -/
theorem fejerKernel_identity {y : ℝ} (hy : Real.sin (y / 2) ≠ 0) (Delta : ℕ) :
    1 + (2 / (2 * (Delta : ℝ) + 1)) * fejerCosineSum (2 * Delta) y =
      (Real.sin (((Delta : ℝ) + 1 / 2) * y) / Real.sin (y / 2)) ^ 2 / (2 * (Delta : ℝ) + 1) := by
  rw [fejerCosineSum_eq hy (2 * Delta)]
  have hcos1 : Real.cos y = 1 - 2 * Real.sin (y / 2) ^ 2 := by
    have h2 := Real.cos_two_mul (y / 2)
    have hsq := Real.sin_sq_add_cos_sq (y / 2)
    have hy2 : 2 * (y / 2) = y := by ring
    rw [hy2] at h2
    linarith
  have hcos2 :
      Real.cos ((((2 * Delta : ℕ) : ℝ) + 1) * y) =
        1 - 2 * Real.sin (((Delta : ℝ) + 1 / 2) * y) ^ 2 := by
    have h2 := Real.cos_two_mul (((Delta : ℝ) + 1 / 2) * y)
    have hsq := Real.sin_sq_add_cos_sq (((Delta : ℝ) + 1 / 2) * y)
    have harg : 2 * (((Delta : ℝ) + 1 / 2) * y) = (((2 * Delta : ℕ) : ℝ) + 1) * y := by
      push_cast; ring
    rw [harg] at h2
    linarith
  have hden : (2 * (Delta : ℝ) + 1) ≠ 0 := by positivity
  rw [hcos1, hcos2]
  field_simp [hy, hden]
  push_cast
  ring

/-! ### Section 4: Equiprobable Superpositions (Eq. 553, 561) -/

/-- Strict positivity of `sin (π x / (2 L))` for `x ∈ (0, L)`. -/
lemma sin_half_angle_pos {L x : ℝ} (hL : 0 < L) (hx : x ∈ Set.Ioo 0 L) :
    0 < Real.sin (Real.pi * x / (2 * L)) := by
  have hx0 : 0 < x := hx.1
  have hxL : x < L := hx.2
  refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
  have h1 : Real.pi * x / (2 * L) < Real.pi / 2 := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [Real.pi_pos]
  linarith [Real.pi_pos]

/-- Closed-form telescoping evaluation of `equiprobSuperposition` on `(0, L)` (Eq. 561). -/
theorem equiprobSuperposition_eq_closed_form {L x : ℝ} (hL : 0 < L) (hx : x ∈ Set.Ioo 0 L)
    {n Delta : ℕ} (hn : Delta < n) :
    equiprobSuperposition L n Delta x =
      Real.sqrt (2 / (L * (2 * (Delta : ℝ) + 1))) *
        Real.sin ((n : ℝ) * Real.pi * x / L) *
        Real.sin (((Delta : ℝ) + 1 / 2) * Real.pi * x / L) /
        Real.sin (Real.pi * x / (2 * L)) := by
  have hsin_ne : Real.sin (Real.pi * x / (2 * L)) ≠ 0 := (sin_half_angle_pos hL hx).ne'
  let θ : ℝ := Real.pi * x / L
  have hθ2 : θ / 2 = Real.pi * x / (2 * L) := by simp [θ]; ring
  have htele :
      ∑ j ∈ Finset.range (2 * Delta + 1),
          Real.sin (((n - Delta + j : ℕ) : ℝ) * θ) =
        Real.sin ((n : ℝ) * θ) * Real.sin (((Delta : ℝ) + 1 / 2) * θ) / Real.sin (θ / 2) := by
    have hmul :
        2 * Real.sin (θ / 2) *
            ∑ j ∈ Finset.range (2 * Delta + 1), Real.sin (((n - Delta + j : ℕ) : ℝ) * θ) =
          ∑ j ∈ Finset.range (2 * Delta + 1),
            (Real.cos (((n : ℝ) - (Delta : ℝ) + (j : ℝ) - 1 / 2) * θ) -
              Real.cos (((n : ℝ) - (Delta : ℝ) + (j : ℝ) + 1 / 2) * θ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hcast : ((n - Delta + j : ℕ) : ℝ) = (n : ℝ) - (Delta : ℝ) + (j : ℝ) := by
        rw [Nat.cast_add, Nat.cast_sub hn.le]
      have ha : (((n : ℝ) - (Delta : ℝ) + (j : ℝ) - 1 / 2) * θ) =
          ((n - Delta + j : ℕ) : ℝ) * θ - θ / 2 := by
        rw [hcast]; ring
      have hb : (((n : ℝ) - (Delta : ℝ) + (j : ℝ) + 1 / 2) * θ) =
          ((n - Delta + j : ℕ) : ℝ) * θ + θ / 2 := by
        rw [hcast]; ring
      rw [ha, hb, Real.cos_sub, Real.cos_add]
      ring
    let g : ℕ → ℝ := fun j ↦ Real.cos (((n : ℝ) - (Delta : ℝ) + (j : ℝ) - 1 / 2) * θ)
    have hsum_sub :
        ∑ j ∈ Finset.range (2 * Delta + 1),
            (Real.cos (((n : ℝ) - (Delta : ℝ) + (j : ℝ) - 1 / 2) * θ) -
              Real.cos (((n : ℝ) - (Delta : ℝ) + (j : ℝ) + 1 / 2) * θ)) =
          g 0 - g (2 * Delta + 1) := by
      have hg :
          ∀ j : ℕ,
            Real.cos (((n : ℝ) - (Delta : ℝ) + (j : ℝ) - 1 / 2) * θ) -
              Real.cos (((n : ℝ) - (Delta : ℝ) + (j : ℝ) + 1 / 2) * θ) = g j - g (j + 1) := by
        intro j
        simp only [g, Nat.cast_add, Nat.cast_one]
        ring_nf
      simp_rw [hg]
      exact Finset.sum_range_sub' g (2 * Delta + 1)
    have hprod :
        g 0 - g (2 * Delta + 1) =
          2 * Real.sin ((n : ℝ) * θ) * Real.sin (((Delta : ℝ) + 1 / 2) * θ) := by
      have h0 :
          ((n : ℝ) - (Delta : ℝ) + ((0 : ℕ) : ℝ) - 1 / 2) * θ =
            (n : ℝ) * θ - ((Delta : ℝ) + 1 / 2) * θ := by
        simp; ring
      have h1 :
          ((n : ℝ) - (Delta : ℝ) + ((2 * Delta + 1 : ℕ) : ℝ) - 1 / 2) * θ =
            (n : ℝ) * θ + ((Delta : ℝ) + 1 / 2) * θ := by
        push_cast; ring
      simp only [g, h0, h1, Real.cos_sub, Real.cos_add]
      ring
    have hsin_θ : Real.sin (θ / 2) ≠ 0 := by rwa [hθ2]
    rw [eq_div_iff hsin_θ]
    linarith [hmul, hsum_sub, hprod]
  rw [equiprobSuperposition_def]
  have hsum_eig :
      ∑ j ∈ Finset.range (2 * Delta + 1), iswEigenfn L (n - Delta + j) x =
        Real.sqrt (2 / L) * ∑ j ∈ Finset.range (2 * Delta + 1),
          Real.sin (((n - Delta + j : ℕ) : ℝ) * θ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [iswEigenfn_of_mem_Ioo hx.1 hx.2 (n - Delta + j)]
    simp only [θ]
    ring_nf
  have hsqrt :
      (1 / Real.sqrt (2 * (Delta : ℝ) + 1)) * Real.sqrt (2 / L) =
        Real.sqrt (2 / (L * (2 * (Delta : ℝ) + 1))) := by
    have h2 : 0 ≤ (2 * (Delta : ℝ) + 1)⁻¹ := by positivity
    rw [one_div, ← Real.sqrt_inv (2 * (Delta : ℝ) + 1), ← Real.sqrt_mul h2]
    congr 1
    field_simp [hL.ne']
  rw [hsum_eig, htele, ← mul_assoc, hsqrt, hθ2]
  have hn_arg : (n : ℝ) * θ = (n : ℝ) * Real.pi * x / L := by simp only [θ]; ring
  have hd_arg : ((Delta : ℝ) + 1 / 2) * θ = ((Delta : ℝ) + 1 / 2) * Real.pi * x / L := by
    simp only [θ]; ring
  rw [hn_arg, hd_arg]
  ring

private lemma sum_range_succ_sq (M : ℕ) (f : ℕ → ℝ) :
    (∑ j ∈ Finset.range (M + 1), f j) ^ 2 =
      (∑ j ∈ Finset.range (M + 1), (f j) ^ 2) +
        2 * ∑ alpha ∈ Finset.Icc 1 M, ∑ j ∈ Finset.range (M + 1 - alpha), f j * f (j + alpha) := by
  induction M with
  | zero =>
    simp
  | succ M ih =>
    rw [Finset.sum_range_succ f (M + 1), add_sq, ih]
    rw [Finset.sum_range_succ (fun j ↦ (f j) ^ 2) (M + 1)]
    have hcross :
        ∑ j ∈ Finset.range (M + 1), f j * f (M + 1) =
          f 0 * f (M + 1) +
            ∑ alpha ∈ Finset.Icc 1 M, f (M + 1 - alpha) * f (M + 1) := by
      rw [Finset.sum_range_succ' (fun j ↦ f j * f (M + 1)) M, add_comm]
      congr 1
      refine (Finset.sum_bij (fun alpha _ ↦ M - alpha) ?_ ?_ ?_ ?_).symm
      · intro alpha ha
        rw [Finset.mem_Icc] at ha
        rw [Finset.mem_range]
        omega
      · intro a1 ha1 a2 ha2 h
        rw [Finset.mem_Icc] at ha1 ha2
        omega
      · intro j hj
        rw [Finset.mem_range] at hj
        exact ⟨M - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro alpha ha
        rw [Finset.mem_Icc] at ha
        congr 2
        omega
    have hdouble :
        ∑ alpha ∈ Finset.Icc 1 (M + 1),
            ∑ j ∈ Finset.range (M + 1 + 1 - alpha), f j * f (j + alpha) =
          (∑ alpha ∈ Finset.Icc 1 M,
              ∑ j ∈ Finset.range (M + 1 - alpha), f j * f (j + alpha)) +
            (∑ alpha ∈ Finset.Icc 1 M, f (M + 1 - alpha) * f (M + 1)) +
              f 0 * f (M + 1) := by
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ M + 1)]
      have hlast :
          ∑ j ∈ Finset.range (M + 1 + 1 - (M + 1)), f j * f (j + (M + 1)) = f 0 * f (M + 1) := by
        have h1 : M + 1 + 1 - (M + 1) = 1 := by omega
        rw [h1, Finset.sum_range_one, zero_add]
      have hmid :
          ∑ alpha ∈ Finset.Icc 1 M,
              ∑ j ∈ Finset.range (M + 1 + 1 - alpha), f j * f (j + alpha) =
            (∑ alpha ∈ Finset.Icc 1 M,
                ∑ j ∈ Finset.range (M + 1 - alpha), f j * f (j + alpha)) +
              ∑ alpha ∈ Finset.Icc 1 M, f (M + 1 - alpha) * f (M + 1) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun alpha ha ↦ ?_
        rw [Finset.mem_Icc] at ha
        have hsub : M + 1 + 1 - alpha = (M + 1 - alpha) + 1 := by omega
        rw [hsub, Finset.sum_range_succ, Nat.sub_add_cancel (by omega : alpha ≤ M + 1)]
      rw [hlast, hmid]
    have hcross' :
        (∑ j ∈ Finset.range (M + 1), f j) * f (M + 1) =
          f 0 * f (M + 1) + ∑ alpha ∈ Finset.Icc 1 M, f (M + 1 - alpha) * f (M + 1) := by
      rw [Finset.sum_mul, hcross]
    rw [hdouble]
    linarith [hcross']

/-- Exact diagonal plus off-diagonal decomposition of `(equiprobSuperposition L n Delta x) ^ 2`. -/
theorem equiprobSuperposition_sq_expand (L : ℝ) (n Delta : ℕ) (x : ℝ) :
    (equiprobSuperposition L n Delta x) ^ 2 =
      (1 / (2 * (Delta : ℝ) + 1)) *
        (∑ j ∈ Finset.range (2 * Delta + 1), iswDiagonalQPD L (n - Delta + j) x +
          2 * ∑ alpha ∈ Finset.Icc 1 (2 * Delta),
            ∑ j ∈ Finset.range (2 * Delta + 1 - alpha),
              iswOffDiagQPD L (n - Delta + j) alpha x) := by
  rw [equiprobSuperposition_def, mul_pow, one_div, inv_pow,
    Real.sq_sqrt (by positivity : 0 ≤ 2 * (Delta : ℝ) + 1), ← one_div]
  rw [sum_range_succ_sq (2 * Delta) (fun j ↦ iswEigenfn L (n - Delta + j) x)]
  congr 1
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [iswDiagonalQPD_def]
  · congr 1
    refine Finset.sum_congr rfl fun alpha _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [iswOffDiagQPD_def, add_assoc]

/-- Cosine expansion of `(equiprobSuperposition L n Delta x) ^ 2` for `x ∈ (0, L)`. -/
theorem equiprobSuperposition_sq_eq_cos {L x : ℝ} (hx : x ∈ Set.Ioo 0 L) (n Delta : ℕ) :
    (equiprobSuperposition L n Delta x) ^ 2 =
      (1 / (2 * (Delta : ℝ) + 1)) *
        (∑ j ∈ Finset.range (2 * Delta + 1),
            (1 / L) * (1 - Real.cos (((2 * (n - Delta + j) : ℕ) : ℝ) * Real.pi * x / L)) +
          2 * ∑ alpha ∈ Finset.Icc 1 (2 * Delta),
            ∑ j ∈ Finset.range (2 * Delta + 1 - alpha),
              (1 / L) * (Real.cos ((alpha : ℝ) * Real.pi * x / L) -
                Real.cos (((2 * (n - Delta + j) + alpha : ℕ) : ℝ) * Real.pi * x / L))) := by
  have hL : 0 < L := hx.1.trans hx.2
  rw [equiprobSuperposition_sq_expand]
  congr 1
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [iswDiagonalQPD_def, iswEigenfn_of_mem_Ioo hx.1 hx.2 (n - Delta + j), mul_pow,
      Real.sq_sqrt (by positivity : 0 ≤ 2 / L)]
    have hcos := Real.cos_two_mul (((n - Delta + j : ℕ) : ℝ) * Real.pi * x / L)
    have hsq := Real.sin_sq_add_cos_sq (((n - Delta + j : ℕ) : ℝ) * Real.pi * x / L)
    have harg : 2 * (((n - Delta + j : ℕ) : ℝ) * Real.pi * x / L) =
        ((2 * (n - Delta + j) : ℕ) : ℝ) * Real.pi * x / L := by push_cast; ring
    rw [harg] at hcos
    have hsin : Real.sin (((n - Delta + j : ℕ) : ℝ) * Real.pi * x / L) ^ 2 =
        (1 - Real.cos (((2 * (n - Delta + j) : ℕ) : ℝ) * Real.pi * x / L)) / 2 := by linarith
    rw [hsin]
    ring
  · congr 1
    refine Finset.sum_congr rfl fun alpha _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [iswOffDiagQPD_def, iswEigenfn_of_mem_Ioo hx.1 hx.2 (n - Delta + j),
      iswEigenfn_of_mem_Ioo hx.1 hx.2 (n - Delta + j + alpha)]
    have hsq : Real.sqrt (2 / L) * Real.sqrt (2 / L) = 2 / L := Real.mul_self_sqrt (by positivity)
    have hprod := Real.two_mul_sin_mul_sin
      (((n - Delta + j + alpha : ℕ) : ℝ) * Real.pi * x / L)
      (((n - Delta + j : ℕ) : ℝ) * Real.pi * x / L)
    have hsub : (((n - Delta + j + alpha : ℕ) : ℝ) * Real.pi * x / L) -
        (((n - Delta + j : ℕ) : ℝ) * Real.pi * x / L) =
        (alpha : ℝ) * Real.pi * x / L := by push_cast; ring
    have hadd : (((n - Delta + j + alpha : ℕ) : ℝ) * Real.pi * x / L) +
        (((n - Delta + j : ℕ) : ℝ) * Real.pi * x / L) =
        ((2 * (n - Delta + j) + alpha : ℕ) : ℝ) * Real.pi * x / L := by push_cast; ring
    rw [hsub, hadd] at hprod
    calc Real.sqrt (2 / L) * Real.sin (((n - Delta + j : ℕ) : ℝ) * Real.pi * x / L) *
          (Real.sqrt (2 / L) * Real.sin (((n - Delta + j + alpha : ℕ) : ℝ) * Real.pi * x / L))
        = (1 / L) * (2 * Real.sin (((n - Delta + j + alpha : ℕ) : ℝ) * Real.pi * x / L) *
            Real.sin (((n - Delta + j : ℕ) : ℝ) * Real.pi * x / L)) := by
          rw [mul_mul_mul_comm, hsq]; ring
      _ = _ := by rw [hprod]

/-- Vanishing of `∫₀^L cos(k π x / L) dx` for any positive integer `k ≥ 1`. -/
lemma integral_cos_nat_mul_pi_div_eq_zero {L : ℝ} (hL : 0 < L) {k : ℕ} (hk : 1 ≤ k) :
    ∫ x in (0 : ℝ)..L, Real.cos ((k : ℝ) * Real.pi * x / L) = 0 := by
  have hc : (k : ℝ) * Real.pi / L ≠ 0 := by positivity
  have hcomp := intervalIntegral.integral_comp_mul_left Real.cos (a := (0 : ℝ)) (b := L) hc
  have hrew :
      ∫ x in (0 : ℝ)..L, Real.cos ((k : ℝ) * Real.pi * x / L) =
        ∫ x in (0 : ℝ)..L, Real.cos (((k : ℝ) * Real.pi / L) * x) :=
    intervalIntegral.integral_congr fun x _ ↦ by ring_nf
  rw [hrew, hcomp, smul_eq_mul, mul_zero,
    show (k : ℝ) * Real.pi / L * L = (k : ℝ) * Real.pi by field_simp [hL.ne'],
    integral_cos, Real.sin_zero, Real.sin_nat_mul_pi, sub_zero, mul_zero]

/-- Interval integrability of a finite sum of interval-integrable real functions. -/
lemma intervalIntegrable_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {a b : ℝ} (h : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x ↦ ∑ i ∈ s, f i x) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact intervalIntegrable_const
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

/-- Linearity of `intervalIntegral` over finite sums of interval-integrable functions. -/
lemma intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {a b : ℝ} (h : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ x in a..b, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    rw [intervalIntegral.integral_add (h i (Finset.mem_insert_self i s))
      (intervalIntegrable_finset_sum s fun j hj ↦ h j (Finset.mem_insert_of_mem hj)),
      ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj)]

/-- Unit normalization `∫₀^L |Ψ(x)|² dx = 1` for `0 < L` and `Delta < n`. -/
theorem equiprobSuperposition_integral_sq_eq_one {L : ℝ} (hL : 0 < L) {n Delta : ℕ}
    (hn : Delta < n) :
    ∫ x in (0 : ℝ)..L, (equiprobSuperposition L n Delta x) ^ 2 = 1 := by
  let smooth : ℝ → ℝ := fun x ↦
    (1 / (2 * (Delta : ℝ) + 1)) *
      (∑ j ∈ Finset.range (2 * Delta + 1),
          (1 / L) * (1 - Real.cos (((2 * (n - Delta + j) : ℕ) : ℝ) * Real.pi * x / L)) +
        2 * ∑ alpha ∈ Finset.Icc 1 (2 * Delta),
          ∑ j ∈ Finset.range (2 * Delta + 1 - alpha),
            (1 / L) * (Real.cos ((alpha : ℝ) * Real.pi * x / L) -
              Real.cos (((2 * (n - Delta + j) + alpha : ℕ) : ℝ) * Real.pi * x / L)))
  have hcongr :
      ∫ x in (0 : ℝ)..L, (equiprobSuperposition L n Delta x) ^ 2 =
        ∫ x in (0 : ℝ)..L, smooth x := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ)),
      compl_mem_ae_iff.2 (measure_singleton L)] with x hx0 hxL hmem
    rw [Set.uIoc_of_le hL.le] at hmem
    have hx_pos : 0 < x := lt_of_le_of_ne' hmem.1.le (by simpa using hx0)
    have hx_lt : x < L := lt_of_le_of_ne hmem.2 (by simpa using hxL)
    exact equiprobSuperposition_sq_eq_cos ⟨hx_pos, hx_lt⟩ n Delta
  have hdiag_int : ∀ j : ℕ,
      IntervalIntegrable
        (fun x ↦ (1 / L) * (1 - Real.cos (((2 * (n - Delta + j) : ℕ) : ℝ) * Real.pi * x / L)))
        volume 0 L :=
    fun j ↦ (by fun_prop : Continuous _).intervalIntegrable 0 L
  have hoff_int : ∀ alpha j : ℕ,
      IntervalIntegrable
        (fun x ↦ (1 / L) * (Real.cos ((alpha : ℝ) * Real.pi * x / L) -
          Real.cos (((2 * (n - Delta + j) + alpha : ℕ) : ℝ) * Real.pi * x / L)))
        volume 0 L :=
    fun alpha j ↦ (by fun_prop : Continuous _).intervalIntegrable 0 L
  have hsum_diag_int :
      IntervalIntegrable
        (fun x ↦ ∑ j ∈ Finset.range (2 * Delta + 1),
          (1 / L) * (1 - Real.cos (((2 * (n - Delta + j) : ℕ) : ℝ) * Real.pi * x / L)))
        volume 0 L :=
    intervalIntegrable_finset_sum _ fun j _ ↦ hdiag_int j
  have hsum_off_int :
      IntervalIntegrable
        (fun x ↦ 2 * ∑ alpha ∈ Finset.Icc 1 (2 * Delta),
          ∑ j ∈ Finset.range (2 * Delta + 1 - alpha),
            (1 / L) * (Real.cos ((alpha : ℝ) * Real.pi * x / L) -
              Real.cos (((2 * (n - Delta + j) + alpha : ℕ) : ℝ) * Real.pi * x / L)))
        volume 0 L :=
    (intervalIntegrable_finset_sum _ fun alpha _ ↦
      intervalIntegrable_finset_sum _ fun j _ ↦ hoff_int alpha j).const_mul 2
  rw [hcongr]
  dsimp only [smooth]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add hsum_diag_int hsum_off_int,
    intervalIntegral_finset_sum _ fun j _ ↦ hdiag_int j,
    intervalIntegral.integral_const_mul,
    intervalIntegral_finset_sum _ fun alpha _ ↦
      intervalIntegrable_finset_sum _ fun j _ ↦ hoff_int alpha j]
  have hdiag_val : ∀ j ∈ Finset.range (2 * Delta + 1),
      ∫ x in (0 : ℝ)..L,
        (1 / L) * (1 - Real.cos (((2 * (n - Delta + j) : ℕ) : ℝ) * Real.pi * x / L)) = 1 := by
    intro j _
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub intervalIntegrable_const
        ((by fun_prop : Continuous _).intervalIntegrable 0 L),
      intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one,
      integral_cos_nat_mul_pi_div_eq_zero hL (by omega : 1 ≤ 2 * (n - Delta + j)), sub_zero,
      one_div_mul_cancel hL.ne']
  have hoff_val : ∀ alpha ∈ Finset.Icc 1 (2 * Delta),
      ∫ x in (0 : ℝ)..L,
        ∑ j ∈ Finset.range (2 * Delta + 1 - alpha),
          (1 / L) * (Real.cos ((alpha : ℝ) * Real.pi * x / L) -
            Real.cos (((2 * (n - Delta + j) + alpha : ℕ) : ℝ) * Real.pi * x / L)) = 0 := by
    intro alpha ha
    rw [Finset.mem_Icc] at ha
    rw [intervalIntegral_finset_sum _ fun j _ ↦ hoff_int alpha j]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub
        ((by fun_prop : Continuous _).intervalIntegrable 0 L)
        ((by fun_prop : Continuous _).intervalIntegrable 0 L),
      integral_cos_nat_mul_pi_div_eq_zero hL ha.1,
      integral_cos_nat_mul_pi_div_eq_zero hL (by omega : 1 ≤ 2 * (n - Delta + j) + alpha),
      sub_zero, mul_zero]
  rw [Finset.sum_congr rfl hdiag_val, Finset.sum_congr rfl hoff_val]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, mul_zero, add_zero]
  have hden : (2 * (Delta : ℝ) + 1) ≠ 0 := by positivity
  push_cast
  field_simp [hden]

/-- Exact relative energy window `|E_{n+Δ} - E_n| / E_n = 2 Δ / n + (Δ / n)²` (Eq. 553). -/
theorem equiprobSuperposition_energy_window {m hbar L : ℝ} (hm : 0 < m) (hhbar : 0 < hbar)
    (hL : 0 < L) {n : ℕ} (hn : 1 ≤ n) (Delta : ℕ) :
    |iswEnergy m hbar L (n + Delta) - iswEnergy m hbar L n| / iswEnergy m hbar L n =
      2 * (Delta : ℝ) / (n : ℝ) + ((Delta : ℝ) / (n : ℝ)) ^ 2 := by
  rw [iswEnergy_def, iswEnergy_def]
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hE_pos : 0 < (n : ℝ) ^ 2 * Real.pi ^ 2 * hbar ^ 2 / (2 * m * L ^ 2) := by positivity
  have hnonneg :
      0 ≤ ((n + Delta : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 * hbar ^ 2 / (2 * m * L ^ 2) -
        (n : ℝ) ^ 2 * Real.pi ^ 2 * hbar ^ 2 / (2 * m * L ^ 2) := by
    refine sub_nonneg.mpr ?_
    gcongr
    exact_mod_cast Nat.le_add_right n Delta
  rw [abs_of_nonneg hnonneg]
  push_cast
  field_simp [hnpos.ne', hE_pos.ne', hm.ne', hhbar.ne', hL.ne', Real.pi_ne_zero]
  ring

end Papers.arxiv_2605_16518
