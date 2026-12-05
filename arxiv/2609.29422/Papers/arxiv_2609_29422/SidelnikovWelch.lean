module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Beata Deregowska, Barbara Lewandowska,
   "From Sidelnikov-Welch bounds to projection constants", arXiv:2609.29422,
   https://arxiv.org/abs/2609.29422. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_29422.FischerLaplacian
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Data.Nat.Choose.Central

/-!
# Recursive Sidelnikov–Welch Inequalities (Real and Complex)

This module formalizes Theorem 2.1 and Corollary 2.1 of Deregowska and Lewandowska's paper
*From Sidelnikov-Welch bounds to projection constants* (`arXiv:2609.29422`).

## Main results

- `Papers.arxiv_2609_29422.recursive_sidelnikov_welch_real`,
  `Papers.arxiv_2609_29422.recursive_sidelnikov_welch_real_eq_iff`,
  `Papers.arxiv_2609_29422.recursive_sidelnikov_welch_real_eq_lower`: the real case of
  Theorem 2.1, together with its equality characterization and lower-power identities.
- `Papers.arxiv_2609_29422.realify`, `Papers.arxiv_2609_29422.rotation_average_pow`:
  the isometric realification `ℂ^m → ℝ^{2m}` and the discrete rotation-averaging identity.
- `Papers.arxiv_2609_29422.recursive_sidelnikov_welch_complex`,
  `Papers.arxiv_2609_29422.recursive_sidelnikov_welch_complex_eq_iff`,
  `Papers.arxiv_2609_29422.recursive_sidelnikov_welch_complex_eq_lower`: the complex case of
  Theorem 2.1, together with its equality characterization and lower-power identities.
- `Papers.arxiv_2609_29422.weighted_sidelnikov_welch_real`,
  `Papers.arxiv_2609_29422.weighted_sidelnikov_welch_complex`: Corollary 2.1, obtained by
  iterating Theorem 2.1.
-/

public section

namespace Papers.arxiv_2609_29422

open scoped BigOperators InnerProductSpace

section RealCase

private theorem fischerInner_sq_le_mul_fischerNorm_sq {m : ℕ}
    (p q : MvPolynomial (Fin m) ℝ) :
    (MvPolynomial.fischerInner p q) ^ 2 ≤
      MvPolynomial.fischerNorm p ^ 2 * MvPolynomial.fischerNorm q ^ 2 := by
  have h := MvPolynomial.norm_fischerInner_le p q
  rw [Real.norm_eq_abs] at h
  simpa [sq_abs, mul_pow] using pow_le_pow_left₀ (abs_nonneg _) h 2

private theorem fischer_eq_smul_of_cauchy_schwarz_eq {m : ℕ}
    {p q : MvPolynomial (Fin m) ℝ} (hq : MvPolynomial.fischerNorm q ≠ 0)
    (heq : (MvPolynomial.fischerInner p q) ^ 2 =
      MvPolynomial.fischerNorm p ^ 2 * MvPolynomial.fischerNorm q ^ 2) :
    p = (MvPolynomial.fischerInner p q / MvPolynomial.fischerNorm q ^ 2) • q := by
  set c : ℝ := MvPolynomial.fischerInner p q / MvPolynomial.fischerNorm q ^ 2
  have hq2 : MvPolynomial.fischerNorm q ^ 2 ≠ 0 := pow_ne_zero 2 hq
  have hnorm0 : MvPolynomial.fischerNorm (p - c • q) ^ 2 = 0 := by
    have hself : ∀ r : MvPolynomial (Fin m) ℝ,
        MvPolynomial.fischerNorm r ^ 2 = MvPolynomial.fischerInner r r := fun r ↦ by
      simpa using (MvPolynomial.fischerInner_self_eq_fischerNorm_sq r).symm
    rw [hself (p - c • q), MvPolynomial.fischerInner_sub_left,
      MvPolynomial.fischerInner_sub_right, MvPolynomial.fischerInner_sub_right,
      MvPolynomial.fischerInner_smul_left, MvPolynomial.fischerInner_smul_right,
      MvPolynomial.fischerInner_smul_left, MvPolynomial.fischerInner_smul_right,
      star_trivial, MvPolynomial.fischerInner_comm_real q p, ← hself p, ← hself q]
    dsimp only [c]
    field_simp [hq2]
    linarith
  have h0 : MvPolynomial.fischerNorm (p - c • q) = 0 := by
    nlinarith [MvPolynomial.fischerNorm_nonneg (p - c • q)]
  exact sub_eq_zero.mp (MvPolynomial.fischerNorm_eq_zero_iff.mp h0)

private theorem powerSumPoly_zero {m N : ℕ} (u : Fin N → EuclideanSpace ℝ (Fin m))
    (w : Fin N → ℝ) :
    powerSumPoly u w 0 = (∑ i : Fin N, w i) • (1 : MvPolynomial (Fin m) ℝ) := by
  rw [powerSumPoly_def]
  simp only [mul_zero, pow_zero, Finset.sum_smul]

private theorem fischerNorm_sq_realNormSqPoly_mul_powerSumPoly_zero {m N : ℕ}
    (u : Fin N → EuclideanSpace ℝ (Fin m)) (w : Fin N → ℝ) :
    MvPolynomial.fischerNorm (realNormSqPoly m * powerSumPoly u w 0) ^ 2 =
      2 * (m : ℝ) * MvPolynomial.fischerNorm (powerSumPoly u w 0) ^ 2 := by
  have hlap0 : laplacianOp m (powerSumPoly u w 0) = 0 := by
    rw [powerSumPoly_zero, map_smul, laplacianOp_apply]
    simp
  rw [fischerNorm_sq_realNormSqPoly_mul (isHomogeneous_powerSumPoly u w 0), hlap0,
    MvPolynomial.fischerNorm_zero]
  simp

private theorem real_step_coef {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    (2 * ((k : ℝ) + 1) * (2 * (k : ℝ) + 1) ^ 2 / ((m : ℝ) + 2 * (k : ℝ))) *
        ((2 * k).factorial : ℝ) =
      ((2 * ((k + 1 : ℕ) : ℝ) - 1) / ((m : ℝ) + 2 * ((k + 1 : ℕ) : ℝ) - 2)) *
        ((2 * (k + 1)).factorial : ℝ) := by
  have hfac : (2 * (k + 1)).factorial = (2 * k + 2) * (2 * k + 1) * (2 * k).factorial := by
    have h1 : 2 * (k + 1) = 2 * k + 2 := by omega
    rw [h1, Nat.factorial_succ, Nat.factorial_succ]
    ring
  have hden : ((m : ℝ) + 2 * (k : ℝ)) ≠ 0 := by
    have hm' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hden' : (m : ℝ) + 2 * ((k + 1 : ℕ) : ℝ) - 2 = (m : ℝ) + 2 * (k : ℝ) := by
    push_cast; ring
  rw [hfac, hden']
  push_cast
  field_simp [hden]
  ring

private theorem fischerNorm_sq_powerSumPoly_step {m N : ℕ} (hm : 1 ≤ m)
    {u : Fin N → EuclideanSpace ℝ (Fin m)} (hu : ∀ i, ‖u i‖ = 1)
    (w : Fin N → ℝ) (k : ℕ) :
    (2 * ((k : ℝ) + 1) * (2 * (k : ℝ) + 1) ^ 2 / ((m : ℝ) + 2 * (k : ℝ))) *
        MvPolynomial.fischerNorm (powerSumPoly u w k) ^ 2 ≤
      MvPolynomial.fischerNorm (powerSumPoly u w (k + 1)) ^ 2 := by
  induction k with
  | zero =>
      have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
      have hcs := fischerInner_sq_le_mul_fischerNorm_sq
        (powerSumPoly u w 1) (realNormSqPoly m * powerSumPoly u w 0)
      rw [fischerInner_powerSumPoly_succ_mul hu w 0,
        fischerNorm_sq_realNormSqPoly_mul_powerSumPoly_zero] at hcs
      simp only [Nat.cast_zero, mul_zero, zero_add] at hcs
      by_cases h0 : MvPolynomial.fischerNorm (powerSumPoly u w 0) ^ 2 = 0
      · rw [h0, mul_zero]; exact sq_nonneg _
      · have h0pos : 0 < MvPolynomial.fischerNorm (powerSumPoly u w 0) ^ 2 :=
          lt_of_le_of_ne (sq_nonneg _) (Ne.symm h0)
        have hlin : 4 * MvPolynomial.fischerNorm (powerSumPoly u w 0) ^ 2 ≤
            2 * (m : ℝ) * MvPolynomial.fischerNorm (powerSumPoly u w 1) ^ 2 := by nlinarith
        rw [Nat.cast_zero, zero_add, mul_zero, zero_add, add_zero, one_pow, mul_one, mul_one,
          div_mul_eq_mul_div, div_le_iff₀ hmpos]
        linarith
  | succ k ih =>
      have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
      have hden0 : (0 : ℝ) < (m : ℝ) + 2 * (k : ℝ) := by positivity
      have hden1 : (0 : ℝ) < (m : ℝ) + 2 * ((k : ℝ) + 1) := by positivity
      have hmul_ih :
          (2 * ((k : ℝ) + 1) * (2 * (k : ℝ) + 1)) ^ 2 *
              MvPolynomial.fischerNorm (powerSumPoly u w k) ^ 2 ≤
            2 * ((k : ℝ) + 1) * ((m : ℝ) + 2 * (k : ℝ)) *
              MvPolynomial.fischerNorm (powerSumPoly u w (k + 1)) ^ 2 := by
        have h1 := mul_le_mul_of_nonneg_left ih (by positivity :
          0 ≤ 2 * ((k : ℝ) + 1) * ((m : ℝ) + 2 * (k : ℝ)))
        have hEq : 2 * ((k : ℝ) + 1) * ((m : ℝ) + 2 * (k : ℝ)) *
            ((2 * ((k : ℝ) + 1) * (2 * (k : ℝ) + 1) ^ 2 / ((m : ℝ) + 2 * (k : ℝ))) *
              MvPolynomial.fischerNorm (powerSumPoly u w k) ^ 2) =
            (2 * ((k : ℝ) + 1) * (2 * (k : ℝ) + 1)) ^ 2 *
              MvPolynomial.fischerNorm (powerSumPoly u w k) ^ 2 := by
          field_simp [hden0.ne']
        linarith
      have hnorm_mul :
          MvPolynomial.fischerNorm (realNormSqPoly m * powerSumPoly u w (k + 1)) ^ 2 ≤
            2 * ((k : ℝ) + 2) * ((m : ℝ) + 2 * ((k : ℝ) + 1)) *
              MvPolynomial.fischerNorm (powerSumPoly u w (k + 1)) ^ 2 := by
        have hlap := fischerNorm_sq_realNormSqPoly_mul_powerSumPoly hu w (by omega : 1 ≤ k + 1)
        rw [Nat.add_sub_cancel] at hlap
        push_cast at hlap
        have hring1 : (2 * ((k : ℝ) + 1) * (2 * ((k : ℝ) + 1) - 1)) ^ 2 =
            (2 * ((k : ℝ) + 1) * (2 * (k : ℝ) + 1)) ^ 2 := by ring
        rw [hring1] at hlap
        linarith
      have hcs := fischerInner_sq_le_mul_fischerNorm_sq
        (powerSumPoly u w (k + 2)) (realNormSqPoly m * powerSumPoly u w (k + 1))
      rw [fischerInner_powerSumPoly_succ_mul hu w (k + 1), mul_pow] at hcs
      push_cast at hcs
      have hcomb :
          ((2 * ((k : ℝ) + 1) + 2) * (2 * ((k : ℝ) + 1) + 1)) ^ 2 *
              (MvPolynomial.fischerNorm (powerSumPoly u w (k + 1)) ^ 2) ^ 2 ≤
            MvPolynomial.fischerNorm (powerSumPoly u w (k + 2)) ^ 2 *
              (2 * ((k : ℝ) + 2) * ((m : ℝ) + 2 * ((k : ℝ) + 1)) *
                MvPolynomial.fischerNorm (powerSumPoly u w (k + 1)) ^ 2) := by
        have h1 := mul_le_mul_of_nonneg_left hnorm_mul
          (sq_nonneg (MvPolynomial.fischerNorm (powerSumPoly u w (k + 2))))
        linarith
      by_cases h0 : MvPolynomial.fischerNorm (powerSumPoly u w (k + 1)) ^ 2 = 0
      · rw [h0, mul_zero]; exact sq_nonneg _
      · have h0pos : 0 < MvPolynomial.fischerNorm (powerSumPoly u w (k + 1)) ^ 2 :=
          lt_of_le_of_ne (sq_nonneg _) (Ne.symm h0)
        have hcancel :
            ((2 * ((k : ℝ) + 1) + 2) * (2 * ((k : ℝ) + 1) + 1)) ^ 2 *
                MvPolynomial.fischerNorm (powerSumPoly u w (k + 1)) ^ 2 ≤
              MvPolynomial.fischerNorm (powerSumPoly u w (k + 2)) ^ 2 *
                (2 * ((k : ℝ) + 2) * ((m : ℝ) + 2 * ((k : ℝ) + 1))) := by nlinarith
        have h2pos : 0 < 2 * ((k : ℝ) + 2) := by positivity
        push_cast
        rw [div_mul_eq_mul_div, div_le_iff₀ hden1]
        have hfac :
            2 * ((k : ℝ) + 2) *
                (2 * ((k : ℝ) + 1 + 1) * (2 * ((k : ℝ) + 1) + 1) ^ 2 *
                  MvPolynomial.fischerNorm (powerSumPoly u w (k + 1)) ^ 2) =
              ((2 * ((k : ℝ) + 1) + 2) * (2 * ((k : ℝ) + 1) + 1)) ^ 2 *
                MvPolynomial.fischerNorm (powerSumPoly u w (k + 1)) ^ 2 := by ring
        nlinarith

private theorem powerSumPoly_eq_zero_of_le {m N : ℕ}
    {u : Fin N → EuclideanSpace ℝ (Fin m)} (hu : ∀ i, ‖u i‖ = 1)
    (w : Fin N → ℝ) {s t : ℕ} (hst : s ≤ t) (ht : powerSumPoly u w t = 0) :
    powerSumPoly u w s = 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hst
  clear hst
  induction d with
  | zero => simpa using ht
  | succ d ih =>
      apply ih
      have hlap := laplacian_powerSumPoly hu w (by omega : 1 ≤ s + d + 1)
      rw [show s + (d + 1) = s + d + 1 by omega] at ht
      rw [ht, map_zero, Nat.add_sub_cancel] at hlap
      have hc : (((2 * (s + d + 1) * (2 * (s + d + 1) - 1) : ℕ) : ℝ)) ≠ 0 := by
        exact_mod_cast Nat.mul_ne_zero (by omega) (by omega)
      exact (smul_eq_zero.mp hlap.symm).resolve_left hc

private theorem powerSumPoly_eq_radial_of_fischerNorm_eq {m N : ℕ} (hm : 1 ≤ m)
    {u : Fin N → EuclideanSpace ℝ (Fin m)} (hu : ∀ i, ‖u i‖ = 1)
    (w : Fin N → ℝ) (k : ℕ)
    (heq : (2 * ((k : ℝ) + 1) * (2 * (k : ℝ) + 1) ^ 2 / ((m : ℝ) + 2 * (k : ℝ))) *
        MvPolynomial.fischerNorm (powerSumPoly u w k) ^ 2 =
      MvPolynomial.fischerNorm (powerSumPoly u w (k + 1)) ^ 2) :
    ∀ s ≤ k + 1,
      powerSumPoly u w s =
        (sidelnikovConstReal s m * ∑ i : Fin N, w i) • (realNormSqPoly m) ^ s := by
  induction k with
  | zero =>
      have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
      by_cases h0 : MvPolynomial.fischerNorm (powerSumPoly u w 0) = 0
      · have hP0 : powerSumPoly u w 0 = 0 := MvPolynomial.fischerNorm_eq_zero_iff.mp h0
        have hP1 : powerSumPoly u w 1 = 0 := by
          rw [h0, zero_pow two_ne_zero, mul_zero] at heq
          exact MvPolynomial.fischerNorm_eq_zero_iff.mp
            (by nlinarith [MvPolynomial.fischerNorm_nonneg (powerSumPoly u w 1)])
        have hw0 : ∑ i : Fin N, w i = 0 := by
          simpa [powerSumPoly_zero] using
            congrArg (MvPolynomial.eval (fun _ : Fin m ↦ (0 : ℝ))) hP0
        intro s hs
        rw [hw0, mul_zero, zero_smul]
        interval_cases s <;> assumption
      · have h0sq : MvPolynomial.fischerNorm (powerSumPoly u w 0) ^ 2 ≠ 0 := pow_ne_zero 2 h0
        have hq : MvPolynomial.fischerNorm (realNormSqPoly m * powerSumPoly u w 0) ≠ 0 := by
          intro hq0
          have hsq := fischerNorm_sq_realNormSqPoly_mul_powerSumPoly_zero u w
          rw [hq0, zero_pow two_ne_zero] at hsq
          exact h0sq (by nlinarith)
        have hcs_eq :
            (MvPolynomial.fischerInner (powerSumPoly u w 1)
                (realNormSqPoly m * powerSumPoly u w 0)) ^ 2 =
              MvPolynomial.fischerNorm (powerSumPoly u w 1) ^ 2 *
                MvPolynomial.fischerNorm (realNormSqPoly m * powerSumPoly u w 0) ^ 2 := by
          rw [fischerInner_powerSumPoly_succ_mul hu w 0,
            fischerNorm_sq_realNormSqPoly_mul_powerSumPoly_zero, ← heq]
          field_simp [hmpos.ne']
          ring
        have hsmul := fischer_eq_smul_of_cauchy_schwarz_eq hq hcs_eq
        rw [fischerInner_powerSumPoly_succ_mul hu w 0,
          fischerNorm_sq_realNormSqPoly_mul_powerSumPoly_zero, Nat.cast_zero] at hsmul
        have hcoeff :
            (2 * (0 : ℝ) + 2) * (2 * (0 : ℝ) + 1) *
                MvPolynomial.fischerNorm (powerSumPoly u w 0) ^ 2 /
              (2 * (m : ℝ) * MvPolynomial.fischerNorm (powerSumPoly u w 0) ^ 2) =
            sidelnikovConstReal 1 m := by
          rw [sidelnikovConstReal_succ, sidelnikovConstReal_zero]
          field_simp [hmpos.ne', h0sq]
          ring
        rw [hcoeff, powerSumPoly_zero, mul_smul_comm, mul_one, smul_smul] at hsmul
        intro s hs
        interval_cases s
        · rw [sidelnikovConstReal_zero, one_mul, pow_zero, powerSumPoly_zero]
        · simpa [pow_one] using hsmul
  | succ k ih =>
      have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
      have hden0 : (0 : ℝ) < (m : ℝ) + 2 * (k : ℝ) := by positivity
      have hden1 : (0 : ℝ) < (m : ℝ) + 2 * ((k : ℝ) + 1) := by positivity
      by_cases hP : powerSumPoly u w (k + 2) = 0
      · have hzero : ∀ s ≤ k + 2, powerSumPoly u w s = 0 := fun s hs ↦
          powerSumPoly_eq_zero_of_le hu w hs hP
        have hw0 : ∑ i : Fin N, w i = 0 := by
          simpa [powerSumPoly_zero] using
            congrArg (MvPolynomial.eval (fun _ : Fin m ↦ (0 : ℝ))) (hzero 0 (Nat.zero_le _))
        intro s hs
        rw [hw0, mul_zero, zero_smul]
        exact hzero s hs
      · have hnorm2_pos : 0 < MvPolynomial.fischerNorm (powerSumPoly u w (k + 2)) ^ 2 :=
          sq_pos_of_ne_zero fun h ↦ hP (MvPolynomial.fischerNorm_eq_zero_iff.mp h)
        have hnorm1_ne : MvPolynomial.fischerNorm (powerSumPoly u w (k + 1)) ≠ 0 := by
          intro h1
          rw [h1, zero_pow two_ne_zero, mul_zero] at heq
          exact hnorm2_pos.ne heq
        have hnorm1_pos : 0 < MvPolynomial.fischerNorm (powerSumPoly u w (k + 1)) ^ 2 :=
          sq_pos_of_ne_zero hnorm1_ne
        have hmul_ih :
            (2 * ((k : ℝ) + 1) * (2 * (k : ℝ) + 1)) ^ 2 *
                MvPolynomial.fischerNorm (powerSumPoly u w k) ^ 2 ≤
              2 * ((k : ℝ) + 1) * ((m : ℝ) + 2 * (k : ℝ)) *
                MvPolynomial.fischerNorm (powerSumPoly u w (k + 1)) ^ 2 := by
          have h1 := mul_le_mul_of_nonneg_left (fischerNorm_sq_powerSumPoly_step hm hu w k)
            (by positivity : 0 ≤ 2 * ((k : ℝ) + 1) * ((m : ℝ) + 2 * (k : ℝ)))
          have hEq : 2 * ((k : ℝ) + 1) * ((m : ℝ) + 2 * (k : ℝ)) *
              ((2 * ((k : ℝ) + 1) * (2 * (k : ℝ) + 1) ^ 2 / ((m : ℝ) + 2 * (k : ℝ))) *
                MvPolynomial.fischerNorm (powerSumPoly u w k) ^ 2) =
              (2 * ((k : ℝ) + 1) * (2 * (k : ℝ) + 1)) ^ 2 *
                MvPolynomial.fischerNorm (powerSumPoly u w k) ^ 2 := by
            field_simp [hden0.ne']
          linarith
        have hlap := fischerNorm_sq_realNormSqPoly_mul_powerSumPoly hu w (by omega : 1 ≤ k + 1)
        rw [Nat.add_sub_cancel] at hlap
        push_cast at hlap
        have hring1 : (2 * ((k : ℝ) + 1) * (2 * ((k : ℝ) + 1) - 1)) ^ 2 =
            (2 * ((k : ℝ) + 1) * (2 * (k : ℝ) + 1)) ^ 2 := by ring
        rw [hring1] at hlap
        have hnorm_mul_le :
            MvPolynomial.fischerNorm (realNormSqPoly m * powerSumPoly u w (k + 1)) ^ 2 ≤
              2 * ((k : ℝ) + 2) * ((m : ℝ) + 2 * ((k : ℝ) + 1)) *
                MvPolynomial.fischerNorm (powerSumPoly u w (k + 1)) ^ 2 := by linarith
        have hcs := fischerInner_sq_le_mul_fischerNorm_sq
          (powerSumPoly u w (k + 2)) (realNormSqPoly m * powerSumPoly u w (k + 1))
        rw [fischerInner_powerSumPoly_succ_mul hu w (k + 1)] at hcs
        push_cast at hcs
        have hcs_rhs_eq :
            ((2 * ((k : ℝ) + 1) + 2) * (2 * ((k : ℝ) + 1) + 1) *
                MvPolynomial.fischerNorm (powerSumPoly u w (k + 1)) ^ 2) ^ 2 =
              MvPolynomial.fischerNorm (powerSumPoly u w (k + 2)) ^ 2 *
                (2 * ((k : ℝ) + 2) * ((m : ℝ) + 2 * ((k : ℝ) + 1)) *
                  MvPolynomial.fischerNorm (powerSumPoly u w (k + 1)) ^ 2) := by
          rw [← heq]; push_cast; field_simp [hden1.ne']; ring
        have hprod_le := mul_le_mul_of_nonneg_left hnorm_mul_le
          (sq_nonneg (MvPolynomial.fischerNorm (powerSumPoly u w (k + 2))))
        have hnorm_mul_eq :
            MvPolynomial.fischerNorm (realNormSqPoly m * powerSumPoly u w (k + 1)) ^ 2 =
              2 * ((k : ℝ) + 2) * ((m : ℝ) + 2 * ((k : ℝ) + 1)) *
                MvPolynomial.fischerNorm (powerSumPoly u w (k + 1)) ^ 2 := by nlinarith
        have hcs_eq :
            (MvPolynomial.fischerInner (powerSumPoly u w (k + 2))
                (realNormSqPoly m * powerSumPoly u w (k + 1))) ^ 2 =
              MvPolynomial.fischerNorm (powerSumPoly u w (k + 2)) ^ 2 *
                MvPolynomial.fischerNorm (realNormSqPoly m * powerSumPoly u w (k + 1)) ^ 2 := by
          rw [fischerInner_powerSumPoly_succ_mul hu w (k + 1), hnorm_mul_eq]
          push_cast
          exact hcs_rhs_eq
        have heq_prev :
            (2 * ((k : ℝ) + 1) * (2 * (k : ℝ) + 1) ^ 2 / ((m : ℝ) + 2 * (k : ℝ))) *
                MvPolynomial.fischerNorm (powerSumPoly u w k) ^ 2 =
              MvPolynomial.fischerNorm (powerSumPoly u w (k + 1)) ^ 2 := by
          have hmul_eq :
              (2 * ((k : ℝ) + 1) * (2 * (k : ℝ) + 1)) ^ 2 *
                  MvPolynomial.fischerNorm (powerSumPoly u w k) ^ 2 =
                2 * ((k : ℝ) + 1) * ((m : ℝ) + 2 * (k : ℝ)) *
                  MvPolynomial.fischerNorm (powerSumPoly u w (k + 1)) ^ 2 := by linarith
          have h2kpos : (0 : ℝ) < 2 * ((k : ℝ) + 1) := by positivity
          field_simp [hden0.ne']
          nlinarith
        have hprev := ih heq_prev
        have hq_ne :
            MvPolynomial.fischerNorm (realNormSqPoly m * powerSumPoly u w (k + 1)) ≠ 0 := by
          intro hq0
          rw [hq0, zero_pow two_ne_zero] at hnorm_mul_eq
          have : 0 < 2 * ((k : ℝ) + 2) * ((m : ℝ) + 2 * ((k : ℝ) + 1)) *
              MvPolynomial.fischerNorm (powerSumPoly u w (k + 1)) ^ 2 := by positivity
          linarith
        have hsmul := fischer_eq_smul_of_cauchy_schwarz_eq hq_ne hcs_eq
        rw [fischerInner_powerSumPoly_succ_mul hu w (k + 1), hnorm_mul_eq] at hsmul
        have hratio :
            ((2 * ((k + 1 : ℕ) : ℝ) + 2) * (2 * ((k + 1 : ℕ) : ℝ) + 1) *
                MvPolynomial.fischerNorm (powerSumPoly u w (k + 1)) ^ 2) /
              (2 * ((k : ℝ) + 2) * ((m : ℝ) + 2 * ((k : ℝ) + 1)) *
                MvPolynomial.fischerNorm (powerSumPoly u w (k + 1)) ^ 2) =
            (2 * ((k + 1 : ℕ) : ℝ) + 1) / ((m : ℝ) + 2 * ((k + 1 : ℕ) : ℝ)) := by
          push_cast
          have h2k2 : (2 * ((k : ℝ) + 2)) ≠ 0 := by positivity
          field_simp [hden1.ne', hnorm1_pos.ne', h2k2]
          ring
        rw [hratio, hprev (k + 1) le_rfl, mul_smul_comm, smul_smul, ← pow_succ'] at hsmul
        have hconst :
            ((2 * ((k + 1 : ℕ) : ℝ) + 1) / ((m : ℝ) + 2 * ((k + 1 : ℕ) : ℝ))) *
                (sidelnikovConstReal (k + 1) m * ∑ i : Fin N, w i) =
              sidelnikovConstReal (k + 2) m * ∑ i : Fin N, w i := by
          rw [sidelnikovConstReal_succ (k + 1) m]; ring
        rw [hconst] at hsmul
        intro s hs
        by_cases hlt : s ≤ k + 1
        · exact hprev s hlt
        · rw [show s = k + 2 by omega]; exact hsmul

private theorem fischerNorm_eq_of_powerSumPoly_radial {m N : ℕ} (hm : 1 ≤ m)
    {u : Fin N → EuclideanSpace ℝ (Fin m)} (hu : ∀ i, ‖u i‖ = 1)
    (w : Fin N → ℝ) {t : ℕ} (ht : 1 ≤ t)
    (hrad : powerSumPoly u w t =
      (sidelnikovConstReal t m * ∑ i : Fin N, w i) • (realNormSqPoly m) ^ t) :
    (2 * (t : ℝ) * (2 * (t : ℝ) - 1) ^ 2 / ((m : ℝ) + 2 * (t : ℝ) - 2)) *
        MvPolynomial.fischerNorm (powerSumPoly u w (t - 1)) ^ 2 =
      MvPolynomial.fischerNorm (powerSumPoly u w t) ^ 2 := by
  have hden : (0 : ℝ) < (m : ℝ) + 2 * (t : ℝ) - 2 := by
    have hm' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have ht' : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    linarith
  have h2t : (0 : ℝ) < 2 * (t : ℝ) := by
    have ht' : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    linarith
  have hmul_lap :
      realNormSqPoly m * laplacianOp m (powerSumPoly u w t) =
        (2 * (t : ℝ) * ((m : ℝ) + 2 * (t : ℝ) - 2)) • powerSumPoly u w t := by
    conv_lhs => rw [hrad]
    rw [map_smul, laplacian_realNormSqPoly_pow ht, smul_smul, mul_smul_comm,
      ← pow_succ', Nat.sub_add_cancel ht, mul_comm (sidelnikovConstReal t m * _),
      ← smul_smul, ← hrad]
  have hnorm_lap :
      MvPolynomial.fischerNorm (laplacianOp m (powerSumPoly u w t)) ^ 2 =
        (2 * (t : ℝ) * (2 * (t : ℝ) - 1)) ^ 2 *
          MvPolynomial.fischerNorm (powerSumPoly u w (t - 1)) ^ 2 := by
    rw [laplacian_powerSumPoly hu w ht, MvPolynomial.fischerNorm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs]
    have hsub : ((2 * t - 1 : ℕ) : ℝ) = 2 * (t : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    congr 1; push_cast [hsub]; ring
  have hinner_lap :
      MvPolynomial.fischerNorm (laplacianOp m (powerSumPoly u w t)) ^ 2 =
        2 * (t : ℝ) * ((m : ℝ) + 2 * (t : ℝ) - 2) *
          MvPolynomial.fischerNorm (powerSumPoly u w t) ^ 2 := by
    have hself : ∀ r : MvPolynomial (Fin m) ℝ,
        MvPolynomial.fischerNorm r ^ 2 = MvPolynomial.fischerInner r r := fun r ↦ by
      simpa using (MvPolynomial.fischerInner_self_eq_fischerNorm_sq r).symm
    rw [hself (laplacianOp m (powerSumPoly u w t)),
      ← fischerInner_realNormSqPoly_mul_right, hmul_lap,
      MvPolynomial.fischerInner_smul_right, ← hself (powerSumPoly u w t)]
  rw [hnorm_lap] at hinner_lap
  field_simp [hden.ne']
  nlinarith

private theorem real_eq_iff_fischerNorm_eq {m N k : ℕ} (hm : 1 ≤ m)
    (u : Fin N → EuclideanSpace ℝ (Fin m)) (w : Fin N → ℝ) :
    (((2 * ((k + 1 : ℕ) : ℝ) - 1) / ((m : ℝ) + 2 * ((k + 1 : ℕ) : ℝ) - 2)) *
        ∑ i : Fin N, ∑ j : Fin N, w i * w j * |⟪u i, u j⟫_ℝ| ^ (2 * (k + 1) - 2) =
      ∑ i : Fin N, ∑ j : Fin N, w i * w j * |⟪u i, u j⟫_ℝ| ^ (2 * (k + 1))) ↔
    (2 * ((k : ℝ) + 1) * (2 * (k : ℝ) + 1) ^ 2 / ((m : ℝ) + 2 * (k : ℝ))) *
        MvPolynomial.fischerNorm (powerSumPoly u w k) ^ 2 =
      MvPolynomial.fischerNorm (powerSumPoly u w (k + 1)) ^ 2 := by
  have hfac_ne : ((2 * (k + 1)).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hsub : 2 * (k + 1) - 2 = 2 * k := by omega
  rw [fischerNorm_sq_powerSumPoly, fischerNorm_sq_powerSumPoly, hsub, ← mul_assoc,
    real_step_coef hm k, mul_comm _ ((2 * (k + 1)).factorial : ℝ), mul_assoc]
  exact (mul_right_inj' hfac_ne).symm

private theorem eval_powerSumPoly_eq_radial_of_poly_eq {m N s : ℕ}
    {u : Fin N → EuclideanSpace ℝ (Fin m)} {w : Fin N → ℝ}
    (hpoly : powerSumPoly u w s =
      (sidelnikovConstReal s m * ∑ i : Fin N, w i) • (realNormSqPoly m) ^ s)
    (x : EuclideanSpace ℝ (Fin m)) :
    ∑ i : Fin N, w i * |⟪u i, x⟫_ℝ| ^ (2 * s) =
      sidelnikovConstReal s m * (∑ i : Fin N, w i) * ‖x‖ ^ (2 * s) := by
  have heval := congrArg (MvPolynomial.eval (fun j ↦ x j)) hpoly
  rw [eval_powerSumPoly, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C, map_pow,
    eval_realNormSqPoly, ← pow_mul] at heval
  have habs : ∀ i : Fin N, |⟪u i, x⟫_ℝ| ^ (2 * s) = (⟪u i, x⟫_ℝ) ^ (2 * s) := fun i ↦ by
    rw [pow_mul, sq_abs, ← pow_mul]
  simp_rw [habs]
  exact heval

/-- Real case of Theorem 2.1: for unit vectors `u_1, ..., u_N ∈ ℝ^m`, real weights
`w_1, ..., w_N`, and `t ≥ 1`,
`((2t - 1) / (m + 2t - 2)) ∑ w_i w_j |⟪u_i, u_j⟫|^{2t - 2} ≤ ∑ w_i w_j |⟪u_i, u_j⟫|^{2t}`. -/
theorem recursive_sidelnikov_welch_real {m N t : ℕ} (hm : 1 ≤ m) (ht : 1 ≤ t)
    (u : Fin N → EuclideanSpace ℝ (Fin m)) (hu : ∀ i, ‖u i‖ = 1) (w : Fin N → ℝ) :
    ((2 * (t : ℝ) - 1) / ((m : ℝ) + 2 * (t : ℝ) - 2)) *
        ∑ i : Fin N, ∑ j : Fin N, w i * w j * |⟪u i, u j⟫_ℝ| ^ (2 * t - 2) ≤
      ∑ i : Fin N, ∑ j : Fin N, w i * w j * |⟪u i, u j⟫_ℝ| ^ (2 * t) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  have hstep := fischerNorm_sq_powerSumPoly_step hm hu w k
  rw [fischerNorm_sq_powerSumPoly, fischerNorm_sq_powerSumPoly, ← mul_assoc, real_step_coef hm k,
    mul_comm _ ((2 * (k + 1)).factorial : ℝ), mul_assoc] at hstep
  have hfac_pos : (0 : ℝ) < ((2 * (k + 1)).factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  rw [show 2 * (k + 1) - 2 = 2 * k by omega]
  exact le_of_mul_le_mul_left hstep hfac_pos

/-- Equality characterization in the real case of Theorem 2.1: equality holds in the recursive
Sidelnikov–Welch inequality at order `t ≥ 1` if and only if
`∑ i, w_i |⟪u_i, x⟫|^{2t} = c_t(m, ℝ) (∑ i, w_i) ‖x‖^{2t}` for all `x ∈ ℝ^m`. -/
theorem recursive_sidelnikov_welch_real_eq_iff {m N t : ℕ} (hm : 1 ≤ m)
    (ht : 1 ≤ t) (u : Fin N → EuclideanSpace ℝ (Fin m)) (hu : ∀ i, ‖u i‖ = 1)
    (w : Fin N → ℝ) :
    (((2 * (t : ℝ) - 1) / ((m : ℝ) + 2 * (t : ℝ) - 2)) *
        ∑ i : Fin N, ∑ j : Fin N, w i * w j * |⟪u i, u j⟫_ℝ| ^ (2 * t - 2) =
      ∑ i : Fin N, ∑ j : Fin N, w i * w j * |⟪u i, u j⟫_ℝ| ^ (2 * t)) ↔
    ∀ x : EuclideanSpace ℝ (Fin m),
      ∑ i : Fin N, w i * |⟪u i, x⟫_ℝ| ^ (2 * t) =
        sidelnikovConstReal t m * (∑ i : Fin N, w i) * ‖x‖ ^ (2 * t) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  rw [real_eq_iff_fischerNorm_eq hm u w]
  constructor
  · intro heq x
    exact eval_powerSumPoly_eq_radial_of_poly_eq
      (powerSumPoly_eq_radial_of_fischerNorm_eq hm hu w k heq (k + 1) le_rfl) x
  · intro hpt
    have hpoly : powerSumPoly u w (k + 1) =
        (sidelnikovConstReal (k + 1) m * ∑ i : Fin N, w i) • (realNormSqPoly m) ^ (k + 1) := by
      apply MvPolynomial.funext
      intro y
      let x : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 y
      have hx := hpt x
      have habs : ∀ i : Fin N, |⟪u i, x⟫_ℝ| ^ (2 * (k + 1)) = (⟪u i, x⟫_ℝ) ^ (2 * (k + 1)) :=
        fun i ↦ by rw [pow_mul, sq_abs, ← pow_mul]
      simp_rw [habs] at hx
      have hy : (fun j : Fin m ↦ x j) = y := rfl
      rw [← hy, eval_powerSumPoly, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C,
        map_pow, eval_realNormSqPoly, ← pow_mul]
      exact hx
    have hrad := fischerNorm_eq_of_powerSumPoly_radial hm hu w (by omega : 1 ≤ k + 1) hpoly
    rw [Nat.add_sub_cancel] at hrad
    convert hrad using 2
    push_cast
    ring

/-- Lower-power identities in the real case of Theorem 2.1: if equality holds at order `t ≥ 1`,
then `∑ i, w_i |⟪u_i, x⟫|^{2s} = c_s(m, ℝ) (∑ i, w_i) ‖x‖^{2s}` holds for every `s ≤ t`
and every `x ∈ ℝ^m`. -/
theorem recursive_sidelnikov_welch_real_eq_lower {m N t : ℕ} (hm : 1 ≤ m)
    (ht : 1 ≤ t) (u : Fin N → EuclideanSpace ℝ (Fin m)) (hu : ∀ i, ‖u i‖ = 1)
    (w : Fin N → ℝ)
    (heq : ((2 * (t : ℝ) - 1) / ((m : ℝ) + 2 * (t : ℝ) - 2)) *
        ∑ i : Fin N, ∑ j : Fin N, w i * w j * |⟪u i, u j⟫_ℝ| ^ (2 * t - 2) =
      ∑ i : Fin N, ∑ j : Fin N, w i * w j * |⟪u i, u j⟫_ℝ| ^ (2 * t))
    {s : ℕ} (hst : s ≤ t) :
    ∀ x : EuclideanSpace ℝ (Fin m),
      ∑ i : Fin N, w i * |⟪u i, x⟫_ℝ| ^ (2 * s) =
        sidelnikovConstReal s m * (∑ i : Fin N, w i) * ‖x‖ ^ (2 * s) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  have hnorm_eq := (real_eq_iff_fischerNorm_eq hm u w).mp heq
  intro x
  exact eval_powerSumPoly_eq_radial_of_poly_eq
    (powerSumPoly_eq_radial_of_fischerNorm_eq hm hu w k hnorm_eq s hst) x

end RealCase

section RealificationAndRotation

/-- The realification map `ρ : ℂ^m → ℝ^{2m}`, placing the real parts in the first `m`
coordinates and the imaginary parts in the last `m` coordinates. -/
noncomputable def realify {m : ℕ} (z : EuclideanSpace ℂ (Fin m)) :
    EuclideanSpace ℝ (Fin (2 * m)) :=
  WithLp.toLp 2 fun i : Fin (2 * m) ↦
    if h : i.val < m then (z ⟨i.val, h⟩).re else (z ⟨i.val - m, by omega⟩).im

/-- Defining equation for `realify`. -/
theorem realify_def {m : ℕ} (z : EuclideanSpace ℂ (Fin m)) :
    realify z =
      WithLp.toLp 2 fun i : Fin (2 * m) ↦
        if h : i.val < m then (z ⟨i.val, h⟩).re else (z ⟨i.val - m, by omega⟩).im := by rfl

/-- Coordinate formula for `realify`. -/
@[simp] theorem realify_apply {m : ℕ} (z : EuclideanSpace ℂ (Fin m)) (i : Fin (2 * m)) :
    realify z i =
      if h : i.val < m then (z ⟨i.val, h⟩).re else (z ⟨i.val - m, by omega⟩).im := by rfl

/-- The realification map preserves the real part of the inner product:
`⟪realify z, realify y⟫_ℝ = (⟪z, y⟫_ℂ).re`. -/
theorem inner_realify {m : ℕ} (z y : EuclideanSpace ℂ (Fin m)) :
    ⟪realify z, realify y⟫_ℝ = (⟪z, y⟫_ℂ).re := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Complex.re_sum]
  have hsplit :
      (∑ i : Fin (2 * m), ⟪realify z i, realify y i⟫_ℝ) =
        (∑ j : Fin m, (z j).re * (y j).re) + ∑ j : Fin m, (z j).im * (y j).im := by
    let e : Fin m ⊕ Fin m ≃ Fin (2 * m) := finSumFinEquiv.trans (finCongr (by omega))
    rw [← Fintype.sum_equiv e (fun a ↦ ⟪realify z (e a), realify y (e a)⟫_ℝ) _ (fun _ ↦ rfl),
      Fintype.sum_sum_type]
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj : (e (Sum.inl j)).val = j.val := by simp [e]
      have hlt : (e (Sum.inl j)).val < m := hj ▸ j.isLt
      simp only [RCLike.inner_apply, conj_trivial, realify_apply, hlt, ↓reduceDIte]
      rw [show (⟨(e (Sum.inl j)).val, hlt⟩ : Fin m) = j from Fin.ext hj, mul_comm]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj : (e (Sum.inr j)).val = m + j.val := by simp [e]; omega
      have hge : ¬ (e (Sum.inr j)).val < m := by omega
      simp only [RCLike.inner_apply, conj_trivial, realify_apply, hge, ↓reduceDIte]
      have hfin : (⟨(e (Sum.inr j)).val - m, by omega⟩ : Fin m) = j := Fin.ext (by dsimp; omega)
      rw [hfin, mul_comm]
  rw [hsplit, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [RCLike.inner_apply]
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-- The realification map is an isometry: `‖realify z‖ = ‖z‖`. -/
theorem norm_realify {m : ℕ} (z : EuclideanSpace ℂ (Fin m)) :
    ‖realify z‖ = ‖z‖ := by
  have hsq : ‖realify z‖ ^ 2 = ‖z‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_realify, inner_self_eq_norm_sq_to_K]
    simp [← Complex.ofReal_pow]
  nlinarith [norm_nonneg (realify z), norm_nonneg z]

/-- The realification map `ℂ^m → ℝ^{2m}` is surjective. -/
theorem realify_surjective (m : ℕ) :
    Function.Surjective (realify (m := m)) := by
  intro y
  refine ⟨WithLp.toLp 2 fun j : Fin m ↦
    ⟨y ⟨j.val, by omega⟩, y ⟨j.val + m, by omega⟩⟩, ?_⟩
  ext i
  simp only [realify_apply]
  split_ifs with h
  · rfl
  · have hlt : i.val - m + m < 2 * m := by omega
    exact congrArg y (Fin.ext (show i.val - m + m = i.val by omega))

/-- Discrete rotation-averaging identity: for `k ≤ t` and `a ∈ ℂ`,
`(2t + 1)⁻¹ ∑_{s = 0}^{2t} (Re(e^{2π i s / (2t + 1)} a))^{2k} = 4^{-k} C(2k, k) ‖a‖^{2k}`. -/
theorem rotation_average_pow {t k : ℕ} (hk : k ≤ t) (a : ℂ) :
    ((2 * t + 1 : ℝ))⁻¹ *
      ∑ s : Fin (2 * t + 1),
        (Complex.re
            (Complex.exp (2 * Real.pi * Complex.I * (s : ℂ) / (2 * t + 1 : ℂ)) * a)) ^
          (2 * k) =
      (4 : ℝ) ^ (-(k : ℤ)) * (Nat.choose (2 * k) k : ℝ) * ‖a‖ ^ (2 * k) := by
  set n : ℕ := 2 * t + 1
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (n : ℂ))
  have hζ_pow : ∀ s : ℕ,
      Complex.exp (2 * Real.pi * Complex.I * (s : ℂ) / (n : ℂ)) = ζ ^ s := fun s ↦ by
    rw [← Complex.exp_nat_mul]; congr 1; ring
  have hζ_pow_n : ζ ^ n = 1 := by
    rw [← Complex.exp_nat_mul]
    rw [show (n : ℂ) * (2 * Real.pi * Complex.I / (n : ℂ)) = 2 * Real.pi * Complex.I by
      field_simp [hn_ne], Complex.exp_two_pi_mul_I]
  have hζ_ne : ζ ≠ 0 := Complex.exp_ne_zero _
  have hζ_conj : star ζ = ζ⁻¹ := by
    have hnorm : ‖ζ‖ = 1 := by
      rw [show ζ = Complex.exp ((((2 * Real.pi / (n : ℝ)) : ℝ) : ℂ) * Complex.I) by
        dsimp only [ζ]; push_cast; ring_nf, Complex.norm_exp_ofReal_mul_I]
    exact eq_inv_of_mul_eq_one_right (by
      simp [Complex.mul_conj', hnorm])
  have hre_term : ∀ s : Fin n,
      (((Complex.re (ζ ^ (s : ℕ) * a) : ℝ) : ℂ)) ^ (2 * k) =
        (4 : ℂ) ^ (-(k : ℤ)) *
          ∑ l ∈ Finset.range (2 * k + 1),
            ((Nat.choose (2 * k) l : ℂ) * a ^ l * (star a) ^ (2 * k - l)) *
              (ζ ^ (2 * (l : ℤ) - 2 * (k : ℤ))) ^ (s : ℕ) := by
    intro s
    have hre1 : ((Complex.re (ζ ^ (s : ℕ) * a) : ℝ) : ℂ) =
        (2 : ℂ)⁻¹ * (ζ ^ (s : ℕ) * a + (ζ ^ (s : ℕ))⁻¹ * star a) := by
      have hconj : (starRingEnd ℂ) (ζ ^ (s : ℕ) * a) = (ζ ^ (s : ℕ))⁻¹ * star a := by
        rw [← Complex.star_def, star_mul', star_pow, hζ_conj, inv_pow]
      have hadd := Complex.add_conj (ζ ^ (s : ℕ) * a)
      rw [hconj, Complex.ofReal_mul, Complex.ofReal_ofNat] at hadd
      linear_combination -((2 : ℂ)⁻¹) * hadd
    rw [hre1, mul_pow, add_pow]
    have h4 : ((2 : ℂ)⁻¹) ^ (2 * k) = (4 : ℂ) ^ (-(k : ℤ)) := by
      rw [zpow_neg, zpow_natCast, inv_pow, pow_mul]; norm_num
    rw [h4]
    congr 1
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hle : l ≤ 2 * k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    have hζs : (ζ ^ (s : ℕ)) ^ l * ((ζ ^ (s : ℕ))⁻¹) ^ (2 * k - l) =
        (ζ ^ (2 * (l : ℤ) - 2 * (k : ℤ))) ^ (s : ℕ) := by
      rw [← zpow_natCast (ζ ^ (s : ℕ)) l, ← zpow_natCast ((ζ ^ (s : ℕ))⁻¹) (2 * k - l),
        inv_zpow, ← zpow_neg, ← zpow_add₀ (pow_ne_zero _ hζ_ne),
        ← zpow_natCast ζ (s : ℕ), ← zpow_mul, ← zpow_natCast (ζ ^ _), ← zpow_mul]
      congr 1
      have hsub : ((2 * k - l : ℕ) : ℤ) = 2 * (k : ℤ) - (l : ℤ) := by omega
      rw [hsub]; ring
    rw [mul_pow, mul_pow]
    calc
      (ζ ^ (s : ℕ)) ^ l * a ^ l * (((ζ ^ (s : ℕ))⁻¹) ^ (2 * k - l) * (star a) ^ (2 * k - l)) *
          ((Nat.choose (2 * k) l : ℂ))
          = ((Nat.choose (2 * k) l : ℂ) * a ^ l * (star a) ^ (2 * k - l)) *
              ((ζ ^ (s : ℕ)) ^ l * ((ζ ^ (s : ℕ))⁻¹) ^ (2 * k - l)) := by ring
      _ = ((Nat.choose (2 * k) l : ℂ) * a ^ l * (star a) ^ (2 * k - l)) *
            (ζ ^ (2 * (l : ℤ) - 2 * (k : ℤ))) ^ (s : ℕ) := by rw [hζs]
  have hgeom : ∀ l ∈ Finset.range (2 * k + 1),
      ∑ s : Fin n, (ζ ^ (2 * (l : ℤ) - 2 * (k : ℤ))) ^ (s : ℕ) =
        if l = k then (n : ℂ) else 0 := by
    intro l hl
    have hle : l ≤ 2 * k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    split_ifs with hlk
    · subst hlk; simp
    · set d : ℤ := 2 * (l : ℤ) - 2 * (k : ℤ)
      have hd_ne : d ≠ 0 := by omega
      have hd_lt : |d| < (n : ℤ) := by rw [abs_lt]; omega
      have hζd_ne : ζ ^ d ≠ 1 := by
        intro h1
        have hexp : ζ ^ d = Complex.exp (2 * Real.pi * Complex.I * (d : ℂ) / (n : ℂ)) := by
          rw [show ζ = Complex.exp (2 * Real.pi * Complex.I / (n : ℂ)) from rfl,
            ← Complex.exp_int_mul]; congr 1; ring
        rw [hexp, Complex.exp_eq_one_iff] at h1
        obtain ⟨q, hq⟩ := h1
        have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
          mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
            Complex.I_ne_zero
        have hdqC : (d : ℂ) = (q : ℂ) * (n : ℂ) := by
          have hq' : (2 * Real.pi * Complex.I : ℂ) * ((d : ℂ) / (n : ℂ)) =
              (2 * Real.pi * Complex.I : ℂ) * (q : ℂ) := by
            calc
              (2 * Real.pi * Complex.I : ℂ) * ((d : ℂ) / (n : ℂ))
                  = 2 * Real.pi * Complex.I * (d : ℂ) / (n : ℂ) := by ring
              _ = (q : ℂ) * (2 * Real.pi * Complex.I) := hq
              _ = (2 * Real.pi * Complex.I : ℂ) * (q : ℂ) := by ring
          exact (div_eq_iff hn_ne).mp (mul_left_cancel₀ h2piI hq')
        have hdq : d = q * (n : ℤ) := by exact_mod_cast hdqC
        rw [abs_lt] at hd_lt
        rcases lt_trichotomy q 0 with hqn | rfl | hqp
        · nlinarith
        · exact hd_ne (by simpa using hdq)
        · nlinarith
      have hpow_n : (ζ ^ d) ^ n = 1 := by
        rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hζ_pow_n, one_zpow]
      rw [Fin.sum_univ_eq_sum_range]
      have hgeom_eq := geom_sum_mul (ζ ^ d) n
      rw [hpow_n, sub_self] at hgeom_eq
      exact (mul_eq_zero.mp hgeom_eq).resolve_right (sub_ne_zero.mpr hζd_ne)
  apply Complex.ofReal_injective
  push_cast
  rw [show (2 * (t : ℂ) + 1) = (n : ℂ) by dsimp only [n]; push_cast; ring]
  simp_rw [hζ_pow, hre_term]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hinner :
      ∑ l ∈ Finset.range (2 * k + 1),
          ∑ s : Fin n,
            ((Nat.choose (2 * k) l : ℂ) * a ^ l * (star a) ^ (2 * k - l)) *
              (ζ ^ (2 * (l : ℤ) - 2 * (k : ℤ))) ^ (s : ℕ) =
        ((Nat.choose (2 * k) k : ℂ) * a ^ k * (star a) ^ k) * (n : ℂ) := by
    have hpull : ∀ l ∈ Finset.range (2 * k + 1),
        ∑ s : Fin n,
            ((Nat.choose (2 * k) l : ℂ) * a ^ l * (star a) ^ (2 * k - l)) *
              (ζ ^ (2 * (l : ℤ) - 2 * (k : ℤ))) ^ (s : ℕ) =
          if l = k then ((Nat.choose (2 * k) l : ℂ) * a ^ l * (star a) ^ (2 * k - l)) * (n : ℂ)
          else 0 := fun l hl ↦ by rw [← Finset.mul_sum, hgeom l hl]; split_ifs <;> simp
    rw [Finset.sum_congr rfl hpull, Finset.sum_ite_eq' _ k]
    have hk_mem : k ∈ Finset.range (2 * k + 1) := Finset.mem_range.mpr (by omega)
    simp [hk_mem, show 2 * k - k = k by omega]
  rw [hinner]
  have hnorm_a : a ^ k * (star a) ^ k = ((‖a‖ : ℂ)) ^ (2 * k) := by
    rw [← mul_pow, Complex.star_def, Complex.mul_conj', pow_mul]
  calc
    (n : ℂ)⁻¹ * ((4 : ℂ) ^ (-(k : ℤ)) *
        ((Nat.choose (2 * k) k : ℂ) * a ^ k * (star a) ^ k * (n : ℂ)))
        = (4 : ℂ) ^ (-(k : ℤ)) * (Nat.choose (2 * k) k : ℂ) * (a ^ k * (star a) ^ k) := by
          field_simp [hn_ne]
    _ = (4 : ℂ) ^ (-(k : ℤ)) * (Nat.choose (2 * k) k : ℂ) * ((‖a‖ : ℂ)) ^ (2 * k) := by
          rw [hnorm_a]

end RealificationAndRotation

section ComplexCase

private noncomputable def rotVec {m N : ℕ} (t : ℕ) (u : Fin N → EuclideanSpace ℂ (Fin m))
    (p : Fin (N * (2 * t + 1))) : EuclideanSpace ℝ (Fin (2 * m)) :=
  realify (Complex.exp (2 * Real.pi * Complex.I *
    ((finProdFinEquiv.symm p).2 : ℂ) / (2 * t + 1 : ℂ)) •
    u (finProdFinEquiv.symm p).1)

private noncomputable def rotWeight {N : ℕ} (t : ℕ) (w : Fin N → ℝ)
    (p : Fin (N * (2 * t + 1))) : ℝ :=
  w (finProdFinEquiv.symm p).1 / (2 * t + 1 : ℝ)

private theorem centralBinom_ratio (k : ℕ) :
    (4 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) * (Nat.choose (2 * (k + 1)) (k + 1) : ℝ) * ((k : ℝ) + 1) =
      (4 : ℝ) ^ (-(k : ℤ)) * (Nat.choose (2 * k) k : ℝ) * ((2 * (k : ℝ) + 1) / 2) := by
  have hcb : Nat.choose (2 * (k + 1)) (k + 1) * (k + 1) =
      2 * (2 * k + 1) * Nat.choose (2 * k) k := by
    simpa [Nat.centralBinom, mul_comm, mul_left_comm, mul_assoc] using
      Nat.succ_mul_centralBinom_succ k
  have hcbR : (Nat.choose (2 * (k + 1)) (k + 1) : ℝ) * ((k : ℝ) + 1) =
      2 * (2 * (k : ℝ) + 1) * (Nat.choose (2 * k) k : ℝ) := by exact_mod_cast hcb
  have h4 : (4 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) = (4 : ℝ) ^ (-(k : ℤ)) * (4 : ℝ)⁻¹ := by
    rw [Nat.cast_add, Nat.cast_one, neg_add, zpow_add₀ (by norm_num : (4 : ℝ) ≠ 0), zpow_neg_one]
  rw [h4, mul_assoc, hcbR]
  ring

private theorem complex_step_coef {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    ((2 * ((k + 1 : ℕ) : ℝ) - 1) / ((2 * m : ℕ) + 2 * ((k + 1 : ℕ) : ℝ) - 2)) *
        ((4 : ℝ) ^ (-(k : ℤ)) * (Nat.choose (2 * k) k : ℝ)) =
      ((4 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) * (Nat.choose (2 * (k + 1)) (k + 1) : ℝ)) *
        (((k + 1 : ℕ) : ℝ) / ((m : ℝ) + ((k + 1 : ℕ) : ℝ) - 1)) := by
  have hmk : (m : ℝ) + (k : ℝ) ≠ 0 := by
    have hm' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hrat := centralBinom_ratio k
  push_cast
  have hden1 : 2 * (m : ℝ) + 2 * ((k : ℝ) + 1) - 2 = 2 * ((m : ℝ) + (k : ℝ)) := by ring
  have hden2 : (m : ℝ) + ((k : ℝ) + 1) - 1 = (m : ℝ) + (k : ℝ) := by ring
  rw [hden1, hden2]
  calc
    (2 * ((k : ℝ) + 1) - 1) / (2 * ((m : ℝ) + (k : ℝ))) *
        ((4 : ℝ) ^ (-(k : ℤ)) * (Nat.choose (2 * k) k : ℝ))
        = ((4 : ℝ) ^ (-(k : ℤ)) * (Nat.choose (2 * k) k : ℝ) * ((2 * (k : ℝ) + 1) / 2)) /
            ((m : ℝ) + (k : ℝ)) := by field_simp [hmk]; ring
    _ = ((4 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) * (Nat.choose (2 * (k + 1)) (k + 1) : ℝ) *
          ((k : ℝ) + 1)) / ((m : ℝ) + (k : ℝ)) := by rw [← hrat]
    _ = (4 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) * (Nat.choose (2 * (k + 1)) (k + 1) : ℝ) *
          (((k : ℝ) + 1) / ((m : ℝ) + (k : ℝ))) := by ring

private theorem sidelnikovConstReal_two_mul_eq {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    sidelnikovConstReal k (2 * m) =
      (4 : ℝ) ^ (-(k : ℤ)) * (Nat.choose (2 * k) k : ℝ) * sidelnikovConstComplex k m := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [sidelnikovConstReal_succ, sidelnikovConstComplex_succ hm, ih]
      have hmk : (m : ℝ) + (k : ℝ) ≠ 0 := by
        have hm' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        linarith
      have hrat := centralBinom_ratio k
      push_cast
      rw [show 2 * (m : ℝ) + 2 * (k : ℝ) = 2 * ((m : ℝ) + (k : ℝ)) by ring]
      calc
        (4 : ℝ) ^ (-(k : ℤ)) * (Nat.choose (2 * k) k : ℝ) * sidelnikovConstComplex k m *
            ((2 * (k : ℝ) + 1) / (2 * ((m : ℝ) + (k : ℝ))))
            = ((4 : ℝ) ^ (-(k : ℤ)) * (Nat.choose (2 * k) k : ℝ) * ((2 * (k : ℝ) + 1) / 2)) *
                (sidelnikovConstComplex k m / ((m : ℝ) + (k : ℝ))) := by field_simp [hmk]
        _ = ((4 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) * (Nat.choose (2 * (k + 1)) (k + 1) : ℝ) *
              ((k : ℝ) + 1)) * (sidelnikovConstComplex k m / ((m : ℝ) + (k : ℝ))) := by
              rw [← hrat]
        _ = (4 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) * (Nat.choose (2 * (k + 1)) (k + 1) : ℝ) *
              (sidelnikovConstComplex k m * (((k : ℝ) + 1) / ((m : ℝ) + (k : ℝ)))) := by
              field_simp [hmk]

private theorem norm_rotVec {m N t : ℕ}
    (u : Fin N → EuclideanSpace ℂ (Fin m)) (hu : ∀ i, ‖u i‖ = 1)
    (p : Fin (N * (2 * t + 1))) :
    ‖rotVec t u p‖ = 1 := by
  rw [rotVec, norm_realify, norm_smul, hu, mul_one]
  rw [show 2 * Real.pi * Complex.I * ((finProdFinEquiv.symm p).2 : ℂ) / (2 * t + 1 : ℂ) =
      (((2 * Real.pi * ((finProdFinEquiv.symm p).2 : ℝ) / (2 * t + 1 : ℝ)) : ℝ) : ℂ) *
        Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]

private theorem rot_double_sum {m N t k : ℕ} (hk : k ≤ t)
    (u : Fin N → EuclideanSpace ℂ (Fin m)) (w : Fin N → ℝ) :
    ∑ p : Fin (N * (2 * t + 1)), ∑ q : Fin (N * (2 * t + 1)),
        rotWeight t w p * rotWeight t w q * |⟪rotVec t u p, rotVec t u q⟫_ℝ| ^ (2 * k) =
      (4 : ℝ) ^ (-(k : ℤ)) * (Nat.choose (2 * k) k : ℝ) *
        ∑ i : Fin N, ∑ j : Fin N, w i * w j * ‖⟪u i, u j⟫_ℂ‖ ^ (2 * k) := by
  set n : ℕ := 2 * t + 1
  have hn_neR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
  have hn_neC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
  have hre_inner : ∀ (i j : Fin N) (r s : Fin n),
      ⟪rotVec t u (finProdFinEquiv (i, r)), rotVec t u (finProdFinEquiv (j, s))⟫_ℝ =
        Complex.re (Complex.exp (2 * Real.pi * Complex.I *
          (((s - r : Fin n) : ℕ) : ℂ) / (n : ℂ)) * ⟪u i, u j⟫_ℂ) := by
    intro i j r s
    simp only [rotVec, Equiv.symm_apply_apply, inner_realify, inner_smul_left, inner_smul_right]
    congr 1
    have hconj : (starRingEnd ℂ) (Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) / (n : ℂ))) =
        Complex.exp (-(2 * Real.pi * Complex.I * (r : ℂ) / (n : ℂ))) := by
      rw [← Complex.exp_conj]
      congr 1
      simp only [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, map_natCast, map_ofNat]
      ring
    have hnC : (2 * (t : ℂ) + 1) = (n : ℂ) := by dsimp only [n]; push_cast; ring
    rw [hnC, hconj, ← mul_assoc, ← Complex.exp_add]
    congr 1
    have hq_exists : ∃ q : ℤ, (s : ℤ) - (r : ℤ) =
        (((s - r : Fin n) : ℕ) : ℤ) + (n : ℤ) * q := by
      have hsub := Fin.val_sub s r
      by_cases hrs : r.val ≤ s.val
      · refine ⟨0, ?_⟩
        have hval : (s - r : Fin n).val = s.val - r.val := by
          rw [hsub, show n - r.val + s.val = n + (s.val - r.val) by omega,
            Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        omega
      · refine ⟨-1, ?_⟩
        have hval : (s - r : Fin n).val = n - r.val + s.val := by
          rw [hsub, Nat.mod_eq_of_lt (by omega)]
        omega
    obtain ⟨q, hq⟩ := hq_exists
    have hqC : (s : ℂ) - (r : ℂ) = (((s - r : Fin n) : ℕ) : ℂ) + (n : ℂ) * (q : ℂ) := by
      exact_mod_cast hq
    have hexp_eq :
        2 * Real.pi * Complex.I * (s : ℂ) / (n : ℂ) +
          -(2 * Real.pi * Complex.I * (r : ℂ) / (n : ℂ)) =
        2 * Real.pi * Complex.I * (((s - r : Fin n) : ℕ) : ℂ) / (n : ℂ) +
          (q : ℂ) * (2 * Real.pi * Complex.I) := by
      calc
        2 * Real.pi * Complex.I * (s : ℂ) / (n : ℂ) +
            -(2 * Real.pi * Complex.I * (r : ℂ) / (n : ℂ))
            = 2 * Real.pi * Complex.I * ((s : ℂ) - (r : ℂ)) / (n : ℂ) := by ring
        _ = 2 * Real.pi * Complex.I *
              ((((s - r : Fin n) : ℕ) : ℂ) + (n : ℂ) * (q : ℂ)) / (n : ℂ) := by rw [hqC]
        _ = 2 * Real.pi * Complex.I * (((s - r : Fin n) : ℕ) : ℂ) / (n : ℂ) +
              (q : ℂ) * (2 * Real.pi * Complex.I) := by field_simp [hn_neC]
    rw [hexp_eq, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [← Fintype.sum_equiv (finProdFinEquiv (m := N) (n := n))
      (fun a ↦ ∑ q, rotWeight t w (finProdFinEquiv a) * rotWeight t w q *
        |⟪rotVec t u (finProdFinEquiv a), rotVec t u q⟫_ℝ| ^ (2 * k)) _ (fun _ ↦ rfl)]
  have hinner_q : ∀ a : Fin N × Fin n,
      (∑ q, rotWeight t w (finProdFinEquiv a) * rotWeight t w q *
        |⟪rotVec t u (finProdFinEquiv a), rotVec t u q⟫_ℝ| ^ (2 * k)) =
      ∑ b : Fin N × Fin n, rotWeight t w (finProdFinEquiv a) *
        rotWeight t w (finProdFinEquiv b) *
        |⟪rotVec t u (finProdFinEquiv a), rotVec t u (finProdFinEquiv b)⟫_ℝ| ^ (2 * k) :=
    fun a ↦ (Fintype.sum_equiv (finProdFinEquiv (m := N) (n := n))
      (fun b ↦ rotWeight t w (finProdFinEquiv a) * rotWeight t w (finProdFinEquiv b) *
        |⟪rotVec t u (finProdFinEquiv a), rotVec t u (finProdFinEquiv b)⟫_ℝ| ^ (2 * k))
      _ (fun _ ↦ rfl)).symm
  simp_rw [hinner_q]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hterm : ∀ r s : Fin n,
      rotWeight t w (finProdFinEquiv (i, r)) * rotWeight t w (finProdFinEquiv (j, s)) *
          |⟪rotVec t u (finProdFinEquiv (i, r)), rotVec t u (finProdFinEquiv (j, s))⟫_ℝ| ^ (2 * k) =
        (w i * w j / ((n : ℝ) * (n : ℝ))) *
          (Complex.re (Complex.exp (2 * Real.pi * Complex.I *
            (((s - r : Fin n) : ℕ) : ℂ) / (n : ℂ)) * ⟪u i, u j⟫_ℂ)) ^ (2 * k) := by
    intro r s
    rw [hre_inner i j r s, pow_mul, sq_abs, ← pow_mul]
    simp only [rotWeight, Equiv.symm_apply_apply]
    rw [show (2 * (t : ℝ) + 1) = (n : ℝ) by dsimp only [n]; push_cast; ring]
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  have hshift : ∀ r : Fin n,
      ∑ s : Fin n,
          (Complex.re (Complex.exp (2 * Real.pi * Complex.I *
            (((s - r : Fin n) : ℕ) : ℂ) / (n : ℂ)) * ⟪u i, u j⟫_ℂ)) ^ (2 * k) =
        ∑ h : Fin n,
          (Complex.re (Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) / (n : ℂ)) *
            ⟪u i, u j⟫_ℂ)) ^ (2 * k) := fun r ↦
    Fintype.sum_equiv (Equiv.subRight r) _ _ (fun _ ↦ rfl)
  simp_rw [hshift, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hrot := rotation_average_pow hk ⟪u i, u j⟫_ℂ
  rw [show (2 * (t : ℝ) + 1) = (n : ℝ) by dsimp only [n]; push_cast; ring,
    show (2 * (t : ℂ) + 1) = (n : ℂ) by dsimp only [n]; push_cast; ring] at hrot
  set S : ℝ := ∑ h : Fin n,
    (Complex.re (Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) / (n : ℂ)) *
      ⟪u i, u j⟫_ℂ)) ^ (2 * k)
  calc
    w i * w j / ((n : ℝ) * (n : ℝ)) * ((n : ℝ) * S)
        = w i * w j * (((n : ℝ))⁻¹ * S) := by field_simp [hn_neR]
    _ = (4 : ℝ) ^ (-(k : ℤ)) * (Nat.choose (2 * k) k : ℝ) *
          (w i * w j * ‖⟪u i, u j⟫_ℂ‖ ^ (2 * k)) := by rw [hrot]; ring

private theorem rot_single_sum {m N t k : ℕ} (hk : k ≤ t)
    (u : Fin N → EuclideanSpace ℂ (Fin m)) (w : Fin N → ℝ)
    (x : EuclideanSpace ℂ (Fin m)) :
    ∑ p : Fin (N * (2 * t + 1)), rotWeight t w p * |⟪rotVec t u p, realify x⟫_ℝ| ^ (2 * k) =
      (4 : ℝ) ^ (-(k : ℤ)) * (Nat.choose (2 * k) k : ℝ) *
        ∑ i : Fin N, w i * ‖⟪u i, x⟫_ℂ‖ ^ (2 * k) := by
  rw [← Fintype.sum_equiv (finProdFinEquiv (m := N) (n := 2 * t + 1))
      (fun a ↦ rotWeight t w (finProdFinEquiv a) *
        |⟪rotVec t u (finProdFinEquiv a), realify x⟫_ℝ| ^ (2 * k)) _ (fun _ ↦ rfl),
    Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hterm : ∀ r : Fin (2 * t + 1),
      rotWeight t w (finProdFinEquiv (i, r)) *
          |⟪rotVec t u (finProdFinEquiv (i, r)), realify x⟫_ℝ| ^ (2 * k) =
        w i * (((2 * t + 1 : ℝ))⁻¹ *
          (Complex.re (Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) / (2 * t + 1 : ℂ)) *
            ⟪x, u i⟫_ℂ)) ^ (2 * k)) := by
    intro r
    simp only [rotVec, rotWeight, Equiv.symm_apply_apply]
    rw [real_inner_comm, inner_realify, inner_smul_right, pow_mul, sq_abs, ← pow_mul]
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  rw [rotation_average_pow hk ⟪x, u i⟫_ℂ, norm_inner_symm]
  ring

private theorem rot_weight_sum {N t : ℕ} (w : Fin N → ℝ) :
    ∑ p : Fin (N * (2 * t + 1)), rotWeight t w p = ∑ i : Fin N, w i := by
  rw [← Fintype.sum_equiv (finProdFinEquiv (m := N) (n := 2 * t + 1))
      (fun a ↦ rotWeight t w (finProdFinEquiv a)) _ (fun _ ↦ rfl),
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [rotWeight, Equiv.symm_apply_apply, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have hne : (2 * (t : ℝ) + 1) ≠ 0 := by positivity
  push_cast
  field_simp [hne]

/-- Complex case of Theorem 2.1: for unit vectors `u_1, ..., u_N ∈ ℂ^m`, real weights
`w_1, ..., w_N`, and `t ≥ 1`,
`(t / (m + t - 1)) ∑_{i,j} w_i w_j ‖⟪u_i, u_j⟫‖^{2t - 2} ≤ ∑_{i,j} w_i w_j ‖⟪u_i, u_j⟫‖^{2t}`. -/
theorem recursive_sidelnikov_welch_complex {m N t : ℕ} (hm : 1 ≤ m) (ht : 1 ≤ t)
    (u : Fin N → EuclideanSpace ℂ (Fin m)) (hu : ∀ i, ‖u i‖ = 1) (w : Fin N → ℝ) :
    ((t : ℝ) / ((m : ℝ) + (t : ℝ) - 1)) *
        ∑ i : Fin N, ∑ j : Fin N, w i * w j * ‖⟪u i, u j⟫_ℂ‖ ^ (2 * t - 2) ≤
      ∑ i : Fin N, ∑ j : Fin N, w i * w j * ‖⟪u i, u j⟫_ℂ‖ ^ (2 * t) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  have hreal := recursive_sidelnikov_welch_real (m := 2 * m) (N := N * (2 * (k + 1) + 1))
    (t := k + 1) (by omega) (by omega)
    (rotVec (k + 1) u) (norm_rotVec u hu) (rotWeight (k + 1) w)
  have hsub : 2 * (k + 1) - 2 = 2 * k := by omega
  rw [hsub, rot_double_sum le_rfl u w, rot_double_sum (Nat.le_succ k) u w,
    ← mul_assoc, complex_step_coef hm k, mul_assoc] at hreal
  rw [hsub]
  have hcpos : (0 : ℝ) <
      (4 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) * (Nat.choose (2 * (k + 1)) (k + 1) : ℝ) :=
    mul_pos (zpow_pos (by norm_num) _) (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
  exact le_of_mul_le_mul_left hreal hcpos

/-- Equality characterization in the complex case of Theorem 2.1: equality holds in the
recursive Sidelnikov–Welch inequality at order `t ≥ 1` if and only if
`∑ i, w_i ‖⟪u_i, x⟫‖^{2t} = c_t(m, ℂ) (∑ i, w_i) ‖x‖^{2t}` for all `x ∈ ℂ^m`. -/
theorem recursive_sidelnikov_welch_complex_eq_iff {m N t : ℕ} (hm : 1 ≤ m)
    (ht : 1 ≤ t) (u : Fin N → EuclideanSpace ℂ (Fin m)) (hu : ∀ i, ‖u i‖ = 1)
    (w : Fin N → ℝ) :
    (((t : ℝ) / ((m : ℝ) + (t : ℝ) - 1)) *
        ∑ i : Fin N, ∑ j : Fin N, w i * w j * ‖⟪u i, u j⟫_ℂ‖ ^ (2 * t - 2) =
      ∑ i : Fin N, ∑ j : Fin N, w i * w j * ‖⟪u i, u j⟫_ℂ‖ ^ (2 * t)) ↔
    ∀ x : EuclideanSpace ℂ (Fin m),
      ∑ i : Fin N, w i * ‖⟪u i, x⟫_ℂ‖ ^ (2 * t) =
        sidelnikovConstComplex t m * (∑ i : Fin N, w i) * ‖x‖ ^ (2 * t) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  have hc_ne :
      ((4 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) * (Nat.choose (2 * (k + 1)) (k + 1) : ℝ)) ≠ 0 :=
    (mul_pos (zpow_pos (by norm_num) _) (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))).ne'
  have hreal_iff := recursive_sidelnikov_welch_real_eq_iff
    (m := 2 * m) (N := N * (2 * (k + 1) + 1)) (t := k + 1) (by omega) (by omega)
    (rotVec (k + 1) u) (norm_rotVec u hu) (rotWeight (k + 1) w)
  have hsub : 2 * (k + 1) - 2 = 2 * k := by omega
  have heq_iff_real :
      ((((k + 1 : ℕ) : ℝ) / ((m : ℝ) + ((k + 1 : ℕ) : ℝ) - 1)) *
          ∑ i : Fin N, ∑ j : Fin N, w i * w j * ‖⟪u i, u j⟫_ℂ‖ ^ (2 * (k + 1) - 2) =
        ∑ i : Fin N, ∑ j : Fin N, w i * w j * ‖⟪u i, u j⟫_ℂ‖ ^ (2 * (k + 1))) ↔
      ((2 * ((k + 1 : ℕ) : ℝ) - 1) / ((2 * m : ℕ) + 2 * ((k + 1 : ℕ) : ℝ) - 2)) *
          ∑ p, ∑ q, rotWeight (k + 1) w p * rotWeight (k + 1) w q *
            |⟪rotVec (k + 1) u p, rotVec (k + 1) u q⟫_ℝ| ^ (2 * (k + 1) - 2) =
        ∑ p, ∑ q, rotWeight (k + 1) w p * rotWeight (k + 1) w q *
          |⟪rotVec (k + 1) u p, rotVec (k + 1) u q⟫_ℝ| ^ (2 * (k + 1)) := by
    rw [hsub, rot_double_sum le_rfl u w, rot_double_sum (Nat.le_succ k) u w,
      ← mul_assoc, complex_step_coef hm k, mul_assoc]
    exact (mul_right_inj' hc_ne).symm
  rw [heq_iff_real, hreal_iff]
  constructor
  · intro hy x
    have hx := hy (realify x)
    rw [rot_single_sum le_rfl u w x, rot_weight_sum, norm_realify,
      sidelnikovConstReal_two_mul_eq hm (k + 1)] at hx
    exact mul_left_cancel₀ hc_ne (by linarith)
  · intro hx y
    obtain ⟨x, rfl⟩ := realify_surjective m y
    rw [rot_single_sum le_rfl u w x, rot_weight_sum, norm_realify,
      sidelnikovConstReal_two_mul_eq hm (k + 1), hx x]
    ring

/-- Lower-power identities in the complex case of Theorem 2.1: if equality holds at order `t ≥ 1`,
then `∑ i, w_i ‖⟪u_i, x⟫‖^{2s} = c_s(m, ℂ) (∑ i, w_i) ‖x‖^{2s}` holds for every `s ≤ t`
and every `x ∈ ℂ^m`. -/
theorem recursive_sidelnikov_welch_complex_eq_lower {m N t : ℕ} (hm : 1 ≤ m)
    (ht : 1 ≤ t) (u : Fin N → EuclideanSpace ℂ (Fin m)) (hu : ∀ i, ‖u i‖ = 1)
    (w : Fin N → ℝ)
    (heq : ((t : ℝ) / ((m : ℝ) + (t : ℝ) - 1)) *
        ∑ i : Fin N, ∑ j : Fin N, w i * w j * ‖⟪u i, u j⟫_ℂ‖ ^ (2 * t - 2) =
      ∑ i : Fin N, ∑ j : Fin N, w i * w j * ‖⟪u i, u j⟫_ℂ‖ ^ (2 * t))
    {s : ℕ} (hst : s ≤ t) :
    ∀ x : EuclideanSpace ℂ (Fin m),
      ∑ i : Fin N, w i * ‖⟪u i, x⟫_ℂ‖ ^ (2 * s) =
        sidelnikovConstComplex s m * (∑ i : Fin N, w i) * ‖x‖ ^ (2 * s) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  have hsub : 2 * (k + 1) - 2 = 2 * k := by omega
  have hreal_eq :
      ((2 * ((k + 1 : ℕ) : ℝ) - 1) / ((2 * m : ℕ) + 2 * ((k + 1 : ℕ) : ℝ) - 2)) *
          ∑ p, ∑ q, rotWeight (k + 1) w p * rotWeight (k + 1) w q *
            |⟪rotVec (k + 1) u p, rotVec (k + 1) u q⟫_ℝ| ^ (2 * (k + 1) - 2) =
        ∑ p, ∑ q, rotWeight (k + 1) w p * rotWeight (k + 1) w q *
          |⟪rotVec (k + 1) u p, rotVec (k + 1) u q⟫_ℝ| ^ (2 * (k + 1)) := by
    rw [hsub] at heq ⊢
    rw [rot_double_sum le_rfl u w, rot_double_sum (Nat.le_succ k) u w,
      ← mul_assoc, complex_step_coef hm k, mul_assoc, heq]
  have hlower := recursive_sidelnikov_welch_real_eq_lower
    (m := 2 * m) (N := N * (2 * (k + 1) + 1)) (t := k + 1) (by omega) (by omega)
    (rotVec (k + 1) u) (norm_rotVec u hu) (rotWeight (k + 1) w) hreal_eq hst
  intro x
  have hx := hlower (realify x)
  rw [rot_single_sum hst u w x, rot_weight_sum, norm_realify,
    sidelnikovConstReal_two_mul_eq hm s] at hx
  have hcs_ne : ((4 : ℝ) ^ (-(s : ℤ)) * (Nat.choose (2 * s) s : ℝ)) ≠ 0 :=
    (mul_pos (zpow_pos (by norm_num) _) (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))).ne'
  exact mul_left_cancel₀ hcs_ne (by linarith)

end ComplexCase

section Corollary

/-- Corollary 2.1 (real case): iterating Theorem 2.1 recovers the weighted Sidelnikov–Welch
inequality `c_t(m, ℝ) (∑ i, w_i)^2 ≤ ∑_{i,j} w_i w_j |⟪u_i, u_j⟫|^{2t}`. -/
theorem weighted_sidelnikov_welch_real {m N t : ℕ} (hm : 1 ≤ m)
    (u : Fin N → EuclideanSpace ℝ (Fin m)) (hu : ∀ i, ‖u i‖ = 1) (w : Fin N → ℝ) :
    sidelnikovConstReal t m * (∑ i : Fin N, w i) ^ 2 ≤
      ∑ i : Fin N, ∑ j : Fin N, w i * w j * |⟪u i, u j⟫_ℝ| ^ (2 * t) := by
  have hall : ∀ k : ℕ, sidelnikovConstReal k m * (∑ i : Fin N, w i) ^ 2 ≤
      ∑ i : Fin N, ∑ j : Fin N, w i * w j * |⟪u i, u j⟫_ℝ| ^ (2 * k) := by
    intro k
    induction k with
    | zero =>
        refine le_of_eq ?_
        simp only [sidelnikovConstReal_zero, one_mul, mul_zero, pow_zero, mul_one, sq,
          Finset.sum_mul]
        simp_rw [Finset.mul_sum]
    | succ k ih =>
        have hstep := recursive_sidelnikov_welch_real hm (by omega : 1 ≤ k + 1) u hu w
        rw [show 2 * (k + 1) - 2 = 2 * k by omega] at hstep
        have hm' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        have hnonneg : (0 : ℝ) ≤
            (2 * ((k + 1 : ℕ) : ℝ) - 1) / ((m : ℝ) + 2 * ((k + 1 : ℕ) : ℝ) - 2) :=
          div_nonneg (by push_cast; linarith) (by push_cast; linarith)
        have hrec : sidelnikovConstReal (k + 1) m =
            ((2 * ((k + 1 : ℕ) : ℝ) - 1) / ((m : ℝ) + 2 * ((k + 1 : ℕ) : ℝ) - 2)) *
              sidelnikovConstReal k m := by
          rw [sidelnikovConstReal_succ, mul_comm]
          congr 1; push_cast; ring_nf
        rw [hrec, mul_assoc]
        exact (mul_le_mul_of_nonneg_left ih hnonneg).trans hstep
  exact hall t

/-- Corollary 2.1 (complex case): iterating Theorem 2.1 recovers the complex weighted
Sidelnikov–Welch inequality `c_t(m, ℂ) (∑ i, w_i)^2 ≤ ∑_{i,j} w_i w_j ‖⟪u_i, u_j⟫‖^{2t}`. -/
theorem weighted_sidelnikov_welch_complex {m N t : ℕ} (hm : 1 ≤ m)
    (u : Fin N → EuclideanSpace ℂ (Fin m)) (hu : ∀ i, ‖u i‖ = 1) (w : Fin N → ℝ) :
    sidelnikovConstComplex t m * (∑ i : Fin N, w i) ^ 2 ≤
      ∑ i : Fin N, ∑ j : Fin N, w i * w j * ‖⟪u i, u j⟫_ℂ‖ ^ (2 * t) := by
  have hall : ∀ k : ℕ, sidelnikovConstComplex k m * (∑ i : Fin N, w i) ^ 2 ≤
      ∑ i : Fin N, ∑ j : Fin N, w i * w j * ‖⟪u i, u j⟫_ℂ‖ ^ (2 * k) := by
    intro k
    induction k with
    | zero =>
        refine le_of_eq ?_
        simp only [sidelnikovConstComplex_zero, one_mul, mul_zero, pow_zero, mul_one, sq,
          Finset.sum_mul]
        simp_rw [Finset.mul_sum]
    | succ k ih =>
        have hstep := recursive_sidelnikov_welch_complex hm (by omega : 1 ≤ k + 1) u hu w
        rw [show 2 * (k + 1) - 2 = 2 * k by omega] at hstep
        have hm' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        have hnonneg : (0 : ℝ) ≤
            ((k + 1 : ℕ) : ℝ) / ((m : ℝ) + ((k + 1 : ℕ) : ℝ) - 1) :=
          div_nonneg (by positivity) (by push_cast; linarith)
        have hrec : sidelnikovConstComplex (k + 1) m =
            (((k + 1 : ℕ) : ℝ) / ((m : ℝ) + ((k + 1 : ℕ) : ℝ) - 1)) *
              sidelnikovConstComplex k m := by
          rw [sidelnikovConstComplex_succ hm, mul_comm]
          congr 1; push_cast; ring_nf
        rw [hrec, mul_assoc]
        exact (mul_le_mul_of_nonneg_left ih hnonneg).trans hstep
  exact hall t

end Corollary

end Papers.arxiv_2609_29422
