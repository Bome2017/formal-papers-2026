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

public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.NumberTheory.ModularForms.Discriminant
public import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable
public import Papers.arxiv_2608_16501.LatticeUnits

import Mathlib.Analysis.Normed.Ring.InfiniteProd

/-!
# Jacobi Theta Function $\vartheta_1$, Triple Product, and Special Values

This module provides the theta-function infrastructure for Section 3.2
of Michel Planat's paper *Symmetry-Fixed Holonomies and Spectral Isolation in Two-Cycle Photonic
Geometries: A Square Parent Manifold for a Qubit and a Hexagonal Qutrit Manifold*
(`arXiv:2608.16501v1`).

## Main declarations

- `Papers.arxiv_2608_16501.jacobiTheta1`:
  the odd Jacobi theta function $\vartheta_1(\zeta \mid \tau)$ expressed via Mathlib's
  `jacobiTheta₂`.
- `Papers.arxiv_2608_16501.jacobiTheta1_add_one`,
  `Papers.arxiv_2608_16501.jacobiTheta1_add_tau`,
  `Papers.arxiv_2608_16501.jacobiTheta1_neg`:
  quasi-periodicity and odd parity of $\vartheta_1(\zeta \mid \tau)$.
- `Papers.arxiv_2608_16501.jacobi_triple_product`,
  `Papers.arxiv_2608_16501.jacobiTheta₂_eq_tprod`,
  `Papers.arxiv_2608_16501.jacobiTheta1_eq_tprod`:
  Jacobi's triple product identity proved via finite Laurent product expansions.
- `Papers.arxiv_2608_16501.norm_jacobiTheta1_div_eta_squareModulus_half`,
  `Papers.arxiv_2608_16501.norm_jacobiTheta1_div_eta_hexModulus_deepHole`:
  exact special values of $|\vartheta_1(\zeta \mid \tau) / \eta(\tau)|^2$ at the square and
  hexagonal deep holes.
-/

public section

open Complex Real Filter Topology UpperHalfPlane
open scoped Real

namespace Papers.arxiv_2608_16501

/-! ### 1. Definition, Quasi-Periodicity, and Holomorphy of $\vartheta_1(\zeta \mid \tau)$ -/

/-- The odd Jacobi theta function
$\vartheta_1(\zeta \mid \tau) = -i e^{i\pi(\tau/4 + \zeta)} \vartheta(\zeta + (\tau + 1)/2, \tau)$.
-/
@[expose] noncomputable def jacobiTheta1 (ζ : ℂ) (τ : ℍ) : ℂ :=
  -Complex.I * Complex.exp (Complex.I * Real.pi * ((τ : ℂ) / 4 + ζ)) *
    jacobiTheta₂ (ζ + ((τ : ℂ) + 1) / 2) (τ : ℂ)

lemma jacobiTheta1_def (ζ : ℂ) (τ : ℍ) :
    jacobiTheta1 ζ τ = -Complex.I * Complex.exp (Complex.I * Real.pi * ((τ : ℂ) / 4 + ζ)) *
      jacobiTheta₂ (ζ + ((τ : ℂ) + 1) / 2) (τ : ℂ) := rfl

/-- Translation by $1$: $\vartheta_1(\zeta + 1 \mid \tau) = -\vartheta_1(\zeta \mid \tau)$. -/
theorem jacobiTheta1_add_one (ζ : ℂ) (τ : ℍ) :
    jacobiTheta1 (ζ + 1) τ = -jacobiTheta1 ζ τ := by
  simp only [jacobiTheta1_def]
  have hz : ζ + 1 + ((τ : ℂ) + 1) / 2 = (ζ + ((τ : ℂ) + 1) / 2) + 1 := by ring
  have hexp : Complex.I * Real.pi * ((τ : ℂ) / 4 + (ζ + 1)) =
      Complex.I * Real.pi * ((τ : ℂ) / 4 + ζ) + Real.pi * Complex.I := by ring
  rw [hz, jacobiTheta₂_add_left, hexp, Complex.exp_add, Complex.exp_pi_mul_I]
  ring

/-- Translation by $-1$: $\vartheta_1(\zeta - 1 \mid \tau) = -\vartheta_1(\zeta \mid \tau)$. -/
theorem jacobiTheta1_sub_one (ζ : ℂ) (τ : ℍ) :
    jacobiTheta1 (ζ - 1) τ = -jacobiTheta1 ζ τ := by
  have h := jacobiTheta1_add_one (ζ - 1) τ
  rw [sub_add_cancel] at h
  calc jacobiTheta1 (ζ - 1) τ
    _ = -(-jacobiTheta1 (ζ - 1) τ) := (neg_neg _).symm
    _ = -jacobiTheta1 ζ τ := by rw [← h]

/-- Quasi-periodicity under $\zeta \mapsto \zeta + \tau$:
$\vartheta_1(\zeta + \tau \mid \tau) = -\exp(-\pi i (\tau + 2\zeta)) \vartheta_1(\zeta \mid \tau)$.
-/
theorem jacobiTheta1_add_tau (ζ : ℂ) (τ : ℍ) :
    jacobiTheta1 (ζ + (τ : ℂ)) τ =
      -Complex.exp (-Real.pi * Complex.I * ((τ : ℂ) + 2 * ζ)) * jacobiTheta1 ζ τ := by
  simp only [jacobiTheta1_def]
  have hz : ζ + (τ : ℂ) + ((τ : ℂ) + 1) / 2 = (ζ + ((τ : ℂ) + 1) / 2) + (τ : ℂ) := by ring
  rw [hz, jacobiTheta₂_add_left']
  have hexp : Complex.exp (Complex.I * Real.pi * ((τ : ℂ) / 4 + (ζ + (τ : ℂ)))) *
      Complex.exp (-Real.pi * Complex.I * ((τ : ℂ) + 2 * (ζ + ((τ : ℂ) + 1) / 2))) =
      -Complex.exp (-Real.pi * Complex.I * ((τ : ℂ) + 2 * ζ)) *
        Complex.exp (Complex.I * Real.pi * ((τ : ℂ) / 4 + ζ)) := by
    have hrhs_exp : -Complex.exp (-Real.pi * Complex.I * ((τ : ℂ) + 2 * ζ)) *
        Complex.exp (Complex.I * Real.pi * ((τ : ℂ) / 4 + ζ)) =
        -Complex.exp ((-Real.pi * Complex.I * ((τ : ℂ) + 2 * ζ)) +
          (Complex.I * Real.pi * ((τ : ℂ) / 4 + ζ))) := by
      rw [Complex.exp_add]; ring
    rw [← Complex.exp_add, hrhs_exp]
    have harg : Complex.I * Real.pi * ((τ : ℂ) / 4 + (ζ + (τ : ℂ))) +
        -Real.pi * Complex.I * ((τ : ℂ) + 2 * (ζ + ((τ : ℂ) + 1) / 2)) =
        (-Real.pi * Complex.I * ((τ : ℂ) + 2 * ζ) +
          Complex.I * Real.pi * ((τ : ℂ) / 4 + ζ)) + -(Real.pi * Complex.I) := by ring
    rw [harg, Complex.exp_add, Complex.exp_neg, Complex.exp_pi_mul_I]
    ring
  calc -Complex.I * Complex.exp (Complex.I * Real.pi * ((τ : ℂ) / 4 + (ζ + (τ : ℂ)))) *
        (Complex.exp (-Real.pi * Complex.I * ((τ : ℂ) + 2 * (ζ + ((τ : ℂ) + 1) / 2))) *
          jacobiTheta₂ (ζ + ((τ : ℂ) + 1) / 2) (τ : ℂ))
    _ = -Complex.I * (Complex.exp (Complex.I * Real.pi * ((τ : ℂ) / 4 + (ζ + (τ : ℂ)))) *
          Complex.exp (-Real.pi * Complex.I * ((τ : ℂ) + 2 * (ζ + ((τ : ℂ) + 1) / 2)))) *
          jacobiTheta₂ (ζ + ((τ : ℂ) + 1) / 2) (τ : ℂ) := by ring
    _ = -Complex.I * (-Complex.exp (-Real.pi * Complex.I * ((τ : ℂ) + 2 * ζ)) *
          Complex.exp (Complex.I * Real.pi * ((τ : ℂ) / 4 + ζ))) *
          jacobiTheta₂ (ζ + ((τ : ℂ) + 1) / 2) (τ : ℂ) := by rw [hexp]
    _ = -Complex.exp (-Real.pi * Complex.I * ((τ : ℂ) + 2 * ζ)) *
          (-Complex.I * Complex.exp (Complex.I * Real.pi * ((τ : ℂ) / 4 + ζ)) *
            jacobiTheta₂ (ζ + ((τ : ℂ) + 1) / 2) (τ : ℂ)) := by ring

/-- Quasi-periodicity under $\zeta \mapsto \zeta - \tau$. -/
theorem jacobiTheta1_sub_tau (ζ : ℂ) (τ : ℍ) :
    jacobiTheta1 (ζ - (τ : ℂ)) τ =
      -Complex.exp (-Real.pi * Complex.I * ((τ : ℂ) - 2 * ζ)) * jacobiTheta1 ζ τ := by
  have h := jacobiTheta1_add_tau (ζ - (τ : ℂ)) τ
  rw [sub_add_cancel] at h
  have hexp_ne : -Complex.exp (-Real.pi * Complex.I * ((τ : ℂ) + 2 * (ζ - (τ : ℂ)))) ≠ 0 :=
    neg_ne_zero.mpr (Complex.exp_ne_zero _)
  apply mul_left_cancel₀ hexp_ne
  rw [← h]
  have harg : -Real.pi * Complex.I * ((τ : ℂ) + 2 * (ζ - (τ : ℂ))) +
      -Real.pi * Complex.I * ((τ : ℂ) - 2 * ζ) = 0 := by ring
  symm
  calc -Complex.exp (-Real.pi * Complex.I * ((τ : ℂ) + 2 * (ζ - (τ : ℂ)))) *
        (-Complex.exp (-Real.pi * Complex.I * ((τ : ℂ) - 2 * ζ)) * jacobiTheta1 ζ τ)
    _ = (Complex.exp (-Real.pi * Complex.I * ((τ : ℂ) + 2 * (ζ - (τ : ℂ)))) *
          Complex.exp (-Real.pi * Complex.I * ((τ : ℂ) - 2 * ζ))) * jacobiTheta1 ζ τ := by ring
    _ = Complex.exp 0 * jacobiTheta1 ζ τ := by rw [← Complex.exp_add, harg]
    _ = jacobiTheta1 ζ τ := by simp

/-- Odd parity: $\vartheta_1(-\zeta \mid \tau) = -\vartheta_1(\zeta \mid \tau)$. -/
theorem jacobiTheta1_neg (ζ : ℂ) (τ : ℍ) :
    jacobiTheta1 (-ζ) τ = -jacobiTheta1 ζ τ := by
  simp only [jacobiTheta1_def]
  set z : ℂ := ζ + ((τ : ℂ) + 1) / 2
  have hz : -ζ + ((τ : ℂ) + 1) / 2 = (-z + (τ : ℂ)) + 1 := by simp only [z]; ring
  rw [hz, jacobiTheta₂_add_left, jacobiTheta₂_add_left', jacobiTheta₂_neg_left]
  have hexp : Complex.exp (Complex.I * Real.pi * ((τ : ℂ) / 4 + -ζ)) *
      Complex.exp (-Real.pi * Complex.I * ((τ : ℂ) + 2 * -z)) =
      -Complex.exp (Complex.I * Real.pi * ((τ : ℂ) / 4 + ζ)) := by
    rw [← Complex.exp_add]
    have harg : Complex.I * Real.pi * ((τ : ℂ) / 4 + -ζ) +
        -Real.pi * Complex.I * ((τ : ℂ) + 2 * -z) =
        Complex.I * Real.pi * ((τ : ℂ) / 4 + ζ) + Real.pi * Complex.I := by
      simp only [z]; ring
    rw [harg, Complex.exp_add, Complex.exp_pi_mul_I]
    ring
  calc -Complex.I * Complex.exp (Complex.I * Real.pi * ((τ : ℂ) / 4 + -ζ)) *
        (Complex.exp (-Real.pi * Complex.I * ((τ : ℂ) + 2 * -z)) * jacobiTheta₂ z (τ : ℂ))
    _ = -Complex.I * (Complex.exp (Complex.I * Real.pi * ((τ : ℂ) / 4 + -ζ)) *
          Complex.exp (-Real.pi * Complex.I * ((τ : ℂ) + 2 * -z))) *
          jacobiTheta₂ z (τ : ℂ) := by ring
    _ = -Complex.I * (-Complex.exp (Complex.I * Real.pi * ((τ : ℂ) / 4 + ζ))) *
          jacobiTheta₂ z (τ : ℂ) := by rw [hexp]
    _ = -(-Complex.I * Complex.exp (Complex.I * Real.pi * ((τ : ℂ) / 4 + ζ)) *
          jacobiTheta₂ z (τ : ℂ)) := by ring

@[simp]
theorem jacobiTheta1_zero (τ : ℍ) : jacobiTheta1 0 τ = 0 := by
  have h := jacobiTheta1_neg 0 τ
  rw [neg_zero] at h
  exact CharZero.eq_neg_self_iff.mp h

/-- For fixed $\tau \in \mathbb{H}$, $\zeta \mapsto \vartheta_1(\zeta \mid \tau)$ is entire. -/
theorem differentiable_jacobiTheta1 (τ : ℍ) : Differentiable ℂ (fun ζ ↦ jacobiTheta1 ζ τ) := by
  intro ζ
  unfold jacobiTheta1
  refine (((differentiableAt_id.const_add _).const_mul _).cexp.const_mul _).mul ?_
  exact (differentiableAt_jacobiTheta₂_fst _ τ.2).comp ζ (differentiableAt_id.add_const _)

/-! ### 2. Jacobi's Triple Product Identity -/

private noncomputable def qBinomNumer (N m : ℕ) (x : ℂ) : ℂ :=
  if m ≤ N then
    (∏ k ∈ Finset.Icc 1 (N - m), (1 - x ^ (N + m + k))) *
      (∏ k ∈ Finset.Icc 1 m, (1 - x ^ (N - m + k)))
  else 0

private lemma qBinomNumer_eq_of_le {N m : ℕ} (hm : m ≤ N) (x : ℂ) :
    qBinomNumer N m x =
      (∏ k ∈ Finset.Icc 1 (N - m), (1 - x ^ (N + m + k))) *
        (∏ k ∈ Finset.Icc 1 m, (1 - x ^ (N - m + k))) := by
  simp [qBinomNumer, hm]

private lemma qBinomNumer_eq_zero_of_gt {N m : ℕ} (hm : N < m) (x : ℂ) :
    qBinomNumer N m x = 0 := by
  simp [qBinomNumer, not_le.mpr hm]

private lemma qBinomNumer_zero (N : ℕ) (x : ℂ) :
    qBinomNumer N 0 x = ∏ k ∈ Finset.Icc 1 N, (1 - x ^ (N + k)) := by
  simp [qBinomNumer]

private lemma qBinomNumer_self (N : ℕ) (x : ℂ) :
    qBinomNumer N N x = ∏ k ∈ Finset.Icc 1 N, (1 - x ^ k) := by
  simp [qBinomNumer]

private lemma prod_Icc_succ_right (f : ℕ → ℂ) (n : ℕ) :
    ∏ k ∈ Finset.Icc 1 (n + 1), f k = (∏ k ∈ Finset.Icc 1 n, f k) * f (n + 1) :=
  Finset.prod_Icc_succ_top (by omega : 1 ≤ n + 1) f

private lemma prod_Icc_shift_one (f : ℕ → ℂ) (n : ℕ) :
    ∏ k ∈ Finset.Icc 1 (n + 1), f k = f 1 * ∏ k ∈ Finset.Icc 1 n, f (k + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_Icc_succ_right, ih, prod_Icc_succ_right, mul_assoc]

private lemma qBinomNumer_rec_zero (N : ℕ) (x : ℂ) :
    qBinomNumer (N + 1) 0 x =
      (1 - x ^ (N + 1)) * (2 * x ^ (N + 1) * qBinomNumer N 1 x +
        (1 + x ^ (2 * N + 1)) * qBinomNumer N 0 x) := by
  rcases N with _ | N
  · simp [qBinomNumer]; ring
  · rw [qBinomNumer_zero, qBinomNumer_zero, qBinomNumer_eq_of_le (by omega)]
    have h1 : ∏ k ∈ Finset.Icc 1 (N + 2), (1 - x ^ (N + 2 + k)) =
        (∏ k ∈ Finset.Icc 1 N, (1 - x ^ (N + 2 + k))) *
          (1 - x ^ (2 * N + 3)) * (1 - x ^ (2 * N + 4)) := by
      rw [prod_Icc_succ_right, prod_Icc_succ_right]
      ring_nf
    have h2 : ∏ k ∈ Finset.Icc 1 (N + 1), (1 - x ^ (N + 1 + k)) =
        (∏ k ∈ Finset.Icc 1 N, (1 - x ^ (N + 2 + k))) * (1 - x ^ (N + 2)) := by
      rw [prod_Icc_shift_one]
      have hcongr : ∏ k ∈ Finset.Icc 1 N, (1 - x ^ (N + 1 + (k + 1))) =
          ∏ k ∈ Finset.Icc 1 N, (1 - x ^ (N + 2 + k)) :=
        Finset.prod_congr rfl fun k _ ↦ by ring_nf
      rw [hcongr, mul_comm]
    have h3 : (∏ k ∈ Finset.Icc 1 (N + 1 - 1), (1 - x ^ (N + 1 + 1 + k))) *
        (∏ k ∈ Finset.Icc 1 1, (1 - x ^ (N + 1 - 1 + k))) =
        (∏ k ∈ Finset.Icc 1 N, (1 - x ^ (N + 2 + k))) * (1 - x ^ (N + 1)) := by
      have hcongr : ∏ k ∈ Finset.Icc 1 N, (1 - x ^ (N + 1 + 1 + k)) =
          ∏ k ∈ Finset.Icc 1 N, (1 - x ^ (N + 2 + k)) :=
        Finset.prod_congr rfl fun k _ ↦ by ring_nf
      simp only [Nat.add_sub_cancel, Finset.Icc_self, Finset.prod_singleton, hcongr]
    rw [h1, h2, h3]
    set P := ∏ k ∈ Finset.Icc 1 N, (1 - x ^ (N + 2 + k))
    have hpow : x ^ (2 * N + 3) = x ^ (N + 1) * x ^ (N + 2) ∧
        x ^ (2 * N + 4) = x ^ (N + 2) * x ^ (N + 2) := by
      refine ⟨?_, ?_⟩ <;> rw [← pow_add] <;> congr 1 <;> omega
    rcases hpow with ⟨hp1, hp2⟩
    calc P * (1 - x ^ (2 * N + 3)) * (1 - x ^ (2 * N + 4))
      _ = P * ((1 - x ^ (N + 1) * x ^ (N + 2)) * (1 - x ^ (N + 2) * x ^ (N + 2))) := by
        rw [hp1, hp2]; ring
      _ = (1 - x ^ (N + 1 + 1)) * (2 * x ^ (N + 1 + 1) * (P * (1 - x ^ (N + 1))) +
            (1 + x ^ (2 * (N + 1) + 1)) * (P * (1 - x ^ (N + 2)))) := by
        rw [show 2 * (N + 1) + 1 = 2 * N + 3 by omega, hp1]
        ring

private lemma qBinomNumer_rec_succ (N n : ℕ) (hn : 1 ≤ n) (hnN : n ≤ N + 1) (x : ℂ) :
    qBinomNumer (N + 1) n x =
      (1 - x ^ (N + 1)) * (x ^ (N + 1 - n) * qBinomNumer N (n - 1) x +
        (1 + x ^ (2 * N + 1)) * qBinomNumer N n x +
        x ^ (N + n + 1) * qBinomNumer N (n + 1) x) := by
  by_cases hn_top : n = N + 1
  · subst hn_top
    rw [Nat.sub_self, pow_zero, one_mul, Nat.add_sub_cancel, qBinomNumer_self, qBinomNumer_self,
      qBinomNumer_eq_zero_of_gt (by omega), qBinomNumer_eq_zero_of_gt (by omega),
      prod_Icc_succ_right]
    ring
  · by_cases hn_sub : n = N
    · subst hn_sub
      rw [qBinomNumer_eq_of_le (by omega), qBinomNumer_eq_of_le (by omega), qBinomNumer_self,
        qBinomNumer_eq_zero_of_gt (by omega)]
      simp only [Nat.add_sub_cancel_left, Finset.Icc_self, Finset.prod_singleton,
        mul_zero, add_zero]
      have ha : ∏ k ∈ Finset.Icc 1 n, (1 - x ^ (1 + k)) =
          ∏ k ∈ Finset.Icc 1 n, (1 - x ^ (k + 1)) :=
        Finset.prod_congr rfl fun k _ ↦ by ring_nf
      have hb : ∏ k ∈ Finset.Icc 1 (n - 1), (1 - x ^ (n - (n - 1) + k)) =
          ∏ k ∈ Finset.Icc 1 (n - 1), (1 - x ^ (k + 1)) :=
        Finset.prod_congr rfl fun k _ ↦ by
          have he : n - (n - 1) + k = k + 1 := by omega
          rw [he]
      have hc : ∏ k ∈ Finset.Icc 1 n, (1 - x ^ (k + 1)) =
          (∏ k ∈ Finset.Icc 1 (n - 1), (1 - x ^ (k + 1))) * (1 - x ^ (n + 1)) := by
        have hIcc : Finset.Icc 1 n = Finset.Icc 1 ((n - 1) + 1) := by congr 1; omega
        rw [hIcc, prod_Icc_succ_right]
        have he : n - 1 + 1 + 1 = n + 1 := by omega
        rw [he]
      have hd : ∏ k ∈ Finset.Icc 1 n, (1 - x ^ k) =
          (1 - x ^ 1) * ∏ k ∈ Finset.Icc 1 (n - 1), (1 - x ^ (k + 1)) := by
        have hIcc : Finset.Icc 1 n = Finset.Icc 1 ((n - 1) + 1) := by congr 1; omega
        rw [hIcc, prod_Icc_shift_one]
      have he : n - (n - 1) = 1 := by omega
      rw [ha, hb, hc, hd, he]
      simp only [Finset.Icc_self, Finset.prod_singleton]
      set Q := ∏ k ∈ Finset.Icc 1 (n - 1), (1 - x ^ (k + 1))
      have hp2 : x ^ (2 * n + 1) = x ^ 1 * x ^ n * x ^ n := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      have hp3 : x ^ (n + 1 + n + 1) = x ^ 1 * x ^ 1 * x ^ n * x ^ n := by
        rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
      have hp4 : x ^ (n + (n - 1) + 1) = x ^ n * x ^ n := by rw [← pow_add]; congr 1; omega
      rw [hp2, hp3, hp4]
      ring
    · have hn_lt : n < N := by omega
      rw [qBinomNumer_eq_of_le (by omega), qBinomNumer_eq_of_le (by omega),
        qBinomNumer_eq_of_le (by omega), qBinomNumer_eq_of_le (by omega)]
      set P₁ := ∏ k ∈ Finset.Icc 1 (N - n - 1), (1 - x ^ (N + n + 1 + k))
      set P₂ := ∏ k ∈ Finset.Icc 1 (n - 1), (1 - x ^ (N - n + 1 + k))
      have hA1 : ∏ k ∈ Finset.Icc 1 (N + 1 - n), (1 - x ^ (N + 1 + n + k)) =
          P₁ * (1 - x ^ (2 * N + 1)) * (1 - x ^ (2 * N + 2)) := by
        have hIcc : Finset.Icc 1 (N + 1 - n) = Finset.Icc 1 ((N - n - 1) + 2) := by congr 1; omega
        rw [hIcc, prod_Icc_succ_right, prod_Icc_succ_right]
        have hc : ∏ k ∈ Finset.Icc 1 (N - n - 1), (1 - x ^ (N + 1 + n + k)) = P₁ :=
          Finset.prod_congr rfl fun k hk ↦ by
            rw [Finset.mem_Icc] at hk
            have he : N + 1 + n + k = N + n + 1 + k := by omega
            rw [he]
        have he1 : N + 1 + n + (N - n - 1 + 1) = 2 * N + 1 := by omega
        have he2 : N + 1 + n + (N - n - 1 + 2) = 2 * N + 2 := by omega
        rw [hc, he1, he2]
      have hA2 : ∏ k ∈ Finset.Icc 1 n, (1 - x ^ (N + 1 - n + k)) = P₂ * (1 - x ^ (N + 1)) := by
        have hIcc : Finset.Icc 1 n = Finset.Icc 1 ((n - 1) + 1) := by congr 1; omega
        rw [hIcc, prod_Icc_succ_right]
        have hc : ∏ k ∈ Finset.Icc 1 (n - 1), (1 - x ^ (N + 1 - n + k)) = P₂ :=
          Finset.prod_congr rfl fun k _ ↦ by
            have he0 : N + 1 - n + k = N - n + 1 + k := by omega
            rw [he0]
        have he : N + 1 - n + (n - 1 + 1) = N + 1 := by omega
        rw [hc, he]
      have hB1 : ∏ k ∈ Finset.Icc 1 (N - (n - 1)), (1 - x ^ (N + (n - 1) + k)) =
          (1 - x ^ (N + n)) * (1 - x ^ (N + n + 1)) * P₁ := by
        have hIcc : Finset.Icc 1 (N - (n - 1)) = Finset.Icc 1 ((N - n - 1) + 2) := by congr 1; omega
        rw [hIcc, prod_Icc_shift_one, prod_Icc_shift_one]
        have hc : ∏ k ∈ Finset.Icc 1 (N - n - 1), (1 - x ^ (N + (n - 1) + (k + 1 + 1))) = P₁ :=
          Finset.prod_congr rfl fun k hk ↦ by
            rw [Finset.mem_Icc] at hk
            have he : N + (n - 1) + (k + 1 + 1) = N + n + 1 + k := by omega
            rw [he]
        have he1 : N + (n - 1) + 1 = N + n := by omega
        have he2 : N + (n - 1) + (1 + 1) = N + n + 1 := by omega
        rw [hc, he1, he2, mul_assoc]
      have hB2 : ∏ k ∈ Finset.Icc 1 (n - 1), (1 - x ^ (N - (n - 1) + k)) = P₂ :=
        Finset.prod_congr rfl fun k hk ↦ by
          rw [Finset.mem_Icc] at hk
          have he : N - (n - 1) + k = N - n + 1 + k := by omega
          rw [he]
      have hC1 : ∏ k ∈ Finset.Icc 1 (N - n), (1 - x ^ (N + n + k)) =
          (1 - x ^ (N + n + 1)) * P₁ := by
        have hIcc : Finset.Icc 1 (N - n) = Finset.Icc 1 ((N - n - 1) + 1) := by congr 1; omega
        rw [hIcc, prod_Icc_shift_one]
        congr 1
        exact Finset.prod_congr rfl fun k hk ↦ by
          rw [Finset.mem_Icc] at hk
          have he : N + n + (k + 1) = N + n + 1 + k := by omega
          rw [he]
      have hC2 : ∏ k ∈ Finset.Icc 1 n, (1 - x ^ (N - n + k)) = (1 - x ^ (N - n + 1)) * P₂ := by
        have hIcc : Finset.Icc 1 n = Finset.Icc 1 ((n - 1) + 1) := by congr 1; omega
        rw [hIcc, prod_Icc_shift_one]
        congr 1
        exact Finset.prod_congr rfl fun k hk ↦ by
          rw [Finset.mem_Icc] at hk
          have he : N - n + (k + 1) = N - n + 1 + k := by omega
          rw [he]
      have hD1 : ∏ k ∈ Finset.Icc 1 (N - (n + 1)), (1 - x ^ (N + (n + 1) + k)) = P₁ := by
        rw [show N - (n + 1) = N - n - 1 by omega]
        exact Finset.prod_congr rfl fun k hk ↦ by
          rw [Finset.mem_Icc] at hk
          have he : N + (n + 1) + k = N + n + 1 + k := by omega
          rw [he]
      have hD2 : ∏ k ∈ Finset.Icc 1 (n + 1), (1 - x ^ (N - (n + 1) + k)) =
          (1 - x ^ (N - n)) * (1 - x ^ (N - n + 1)) * P₂ := by
        have hIcc : Finset.Icc 1 (n + 1) = Finset.Icc 1 ((n - 1) + 2) := by congr 1; omega
        rw [hIcc, prod_Icc_shift_one, prod_Icc_shift_one]
        have hc : ∏ k ∈ Finset.Icc 1 (n - 1), (1 - x ^ (N - (n + 1) + (k + 1 + 1))) = P₂ :=
          Finset.prod_congr rfl fun k hk ↦ by
            rw [Finset.mem_Icc] at hk
            have he : N - (n + 1) + (k + 1 + 1) = N - n + 1 + k := by omega
            rw [he]
        have he1 : N - (n + 1) + 1 = N - n := by omega
        have he2 : N - (n + 1) + (1 + 1) = N - n + 1 := by omega
        rw [hc, he1, he2, mul_assoc]
      rw [hA1, hA2, hB1, hB2, hC1, hC2, hD1, hD2]
      have hae : x ^ (N + 1 - n) = x ^ (N - n + 1) := by congr 1; omega
      have hp1 : x ^ (N + 1 - n) * x ^ (N + n) = x ^ (2 * N + 1) := by
        rw [← pow_add]; congr 1; omega
      have hp2 : x ^ (N + 1 - n) * x ^ (N + n + 1) = x ^ (2 * N + 2) := by
        rw [← pow_add]; congr 1; omega
      have hp3 : x ^ (N + n + 1) * x ^ (N - n) = x ^ (2 * N + 1) := by
        rw [← pow_add]; congr 1; omega
      have hp4 : x ^ (N + n + 1) * x ^ (N - n + 1) = x ^ (2 * N + 2) := by
        rw [← pow_add]; congr 1; omega
      set a := x ^ (N + 1 - n)
      set b := x ^ (N + n)
      set c := x ^ (N + n + 1)
      set d := x ^ (N - n)
      set e := x ^ (N - n + 1)
      set q1 := x ^ (N + 1)
      set q2 := x ^ (2 * N + 1)
      set q3 := x ^ (2 * N + 2)
      have ht1 : a * ((1 - b) * (1 - c) * P₁ * P₂) = (a - q2 - q3 + q2 * c) * P₁ * P₂ := by
        calc a * ((1 - b) * (1 - c) * P₁ * P₂)
          _ = (a - (a * b) - (a * c) + (a * b) * c) * P₁ * P₂ := by ring
          _ = (a - q2 - q3 + q2 * c) * P₁ * P₂ := by rw [hp1, hp2]
      have ht2 : (1 + q2) * ((1 - c) * P₁ * ((1 - e) * P₂)) =
          (1 - c - e + q3 + q2 - q2 * c - q2 * e + q2 * q3) * P₁ * P₂ := by
        calc (1 + q2) * ((1 - c) * P₁ * ((1 - e) * P₂))
          _ = (1 - c - e + (c * e) + q2 - q2 * c - q2 * e + q2 * (c * e)) * P₁ * P₂ := by ring
          _ = (1 - c - e + q3 + q2 - q2 * c - q2 * e + q2 * q3) * P₁ * P₂ := by rw [hp4]
      have ht3 : c * (P₁ * ((1 - d) * (1 - e) * P₂)) = (c - q2 - q3 + q2 * e) * P₁ * P₂ := by
        calc c * (P₁ * ((1 - d) * (1 - e) * P₂))
          _ = (c - (c * d) - (c * e) + (c * d) * e) * P₁ * P₂ := by ring
          _ = (c - q2 - q3 + q2 * e) * P₁ * P₂ := by rw [hp3, hp4]
      rw [ht1, ht2, ht3, hae]
      ring

private lemma finset_triple_prod_eq_sum (N : ℕ) {u : ℂ} (hu : u ≠ 0) {w : ℂ} (hw : w ≠ 0) :
    (∏ j ∈ Finset.Icc 1 N, (1 - u ^ (2 * j))) *
      (∏ k ∈ Finset.range N, (1 + u ^ (2 * k + 1) * w) * (1 + u ^ (2 * k + 1) * w⁻¹)) =
      ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        qBinomNumer N n.natAbs (u ^ 2) * u ^ (n ^ 2) * w ^ n := by
  induction N with
  | zero => simp [qBinomNumer]
  | succ N ih =>
    have hprod1 : ∏ j ∈ Finset.Icc 1 (N + 1), (1 - u ^ (2 * j)) =
        (∏ j ∈ Finset.Icc 1 N, (1 - u ^ (2 * j))) * (1 - u ^ (2 * (N + 1))) :=
      prod_Icc_succ_right _ N
    rw [hprod1, Finset.prod_range_succ]
    have hfac : (1 + u ^ (2 * N + 1) * w) * (1 + u ^ (2 * N + 1) * w⁻¹) =
        u ^ (2 * N + 1) * w + (1 + u ^ (4 * N + 2)) + u ^ (2 * N + 1) * w⁻¹ := by
      have hp : u ^ (2 * N + 1) * u ^ (2 * N + 1) = u ^ (4 * N + 2) := by
        rw [← pow_add]; congr 1; omega
      calc (1 + u ^ (2 * N + 1) * w) * (1 + u ^ (2 * N + 1) * w⁻¹)
        _ = u ^ (2 * N + 1) * w + (1 + u ^ (2 * N + 1) * u ^ (2 * N + 1) * (w * w⁻¹)) +
              u ^ (2 * N + 1) * w⁻¹ := by ring
        _ = u ^ (2 * N + 1) * w + (1 + u ^ (4 * N + 2)) + u ^ (2 * N + 1) * w⁻¹ := by
          rw [hp, mul_inv_cancel₀ hw, mul_one]
    have hstep : (∏ j ∈ Finset.Icc 1 N, (1 - u ^ (2 * j))) * (1 - u ^ (2 * (N + 1))) *
        ((∏ k ∈ Finset.range N, (1 + u ^ (2 * k + 1) * w) * (1 + u ^ (2 * k + 1) * w⁻¹)) *
          ((1 + u ^ (2 * N + 1) * w) * (1 + u ^ (2 * N + 1) * w⁻¹))) =
        (1 - u ^ (2 * (N + 1))) *
          (u ^ (2 * N + 1) * w + (1 + u ^ (4 * N + 2)) + u ^ (2 * N + 1) * w⁻¹) *
          (∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
            qBinomNumer N n.natAbs (u ^ 2) * u ^ (n ^ 2) * w ^ n) := by
      rw [← ih, ← hfac]
      set A := ∏ j ∈ Finset.Icc 1 N, (1 - u ^ (2 * j))
      set B := ∏ k ∈ Finset.range N, (1 + u ^ (2 * k + 1) * w) * (1 + u ^ (2 * k + 1) * w⁻¹)
      set C1 := 1 - u ^ (2 * (N + 1))
      set C2 := (1 + u ^ (2 * N + 1) * w) * (1 + u ^ (2 * N + 1) * w⁻¹)
      ring
    rw [hstep]
    set S : ℤ → ℂ := fun n ↦ qBinomNumer N n.natAbs (u ^ 2) * u ^ (n ^ 2) * w ^ n
    have hS_out : ∀ n : ℤ, (N : ℤ) < |n| → S n = 0 := by
      intro n hn
      have hgt : N < n.natAbs := by
        rcases abs_cases n with ⟨habs, _⟩ | ⟨habs, _⟩ <;> omega
      simp [S, qBinomNumer_eq_zero_of_gt hgt]
    have hsum_ext (a b : ℤ) (ha : a ≤ -(N : ℤ)) (hb : (N : ℤ) ≤ b) :
        ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), S n = ∑ n ∈ Finset.Icc a b, S n := by
      refine Finset.sum_subset (Finset.Icc_subset_Icc ha hb) fun n _ hnmem ↦ hS_out n ?_
      rw [Finset.mem_Icc] at hnmem
      rcases abs_cases n with ⟨habs, _⟩ | ⟨habs, _⟩ <;> omega
    have hshift_pos : (u ^ (2 * N + 1) * w) * ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), S n =
        ∑ n ∈ Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ),
          (u ^ 2) ^ (N + 1 - n).toNat * qBinomNumer N (n - 1).natAbs (u ^ 2) *
            u ^ (n ^ 2) * w ^ n := by
      rw [hsum_ext (-((N + 1 : ℕ) : ℤ) - 1) (((N + 1 : ℕ) : ℤ) - 1) (by omega) (by omega),
        Finset.mul_sum]
      refine Finset.sum_bij (fun n _ ↦ n + 1) (fun n hn ↦ ?_) (fun _ _ _ _ h ↦ by omega)
        (fun m hm ↦ ⟨m - 1, ?_, sub_add_cancel m 1⟩) (fun n hn ↦ ?_)
      · rw [Finset.mem_Icc] at hn ⊢; omega
      · rw [Finset.mem_Icc] at hm ⊢; omega
      · rw [Finset.mem_Icc] at hn
        simp only [S, add_sub_cancel_right]
        by_cases hle : n ≤ (N : ℤ)
        · have hp : u ^ (2 * N + 1) * u ^ (n ^ 2) =
              ((u ^ 2) ^ (N + 1 - (n + 1)).toNat) * u ^ ((n + 1) ^ 2) := by
            rw [← zpow_natCast u (2 * N + 1), ← zpow_natCast (u ^ 2), ← zpow_natCast u 2,
              ← zpow_mul, ← zpow_add₀ hu, ← zpow_add₀ hu]
            congr 1
            have hnonneg : 0 ≤ (N + 1 - (n + 1)) := by omega
            zify [Int.toNat_of_nonneg hnonneg]
            ring
          calc u ^ (2 * N + 1) * w * (qBinomNumer N n.natAbs (u ^ 2) * u ^ (n ^ 2) * w ^ n)
            _ = qBinomNumer N n.natAbs (u ^ 2) * (u ^ (2 * N + 1) * u ^ (n ^ 2)) *
                  (w ^ n * w) := by ring
            _ = (u ^ 2) ^ (N + 1 - (n + 1)).toNat * qBinomNumer N n.natAbs (u ^ 2) *
                  u ^ ((n + 1) ^ 2) * w ^ (n + 1) := by
              rw [hp, ← zpow_add_one₀ hw]
              ring
        · have hgt : N < n.natAbs := by omega
          simp [qBinomNumer_eq_zero_of_gt hgt]
    have hshift_neg : (u ^ (2 * N + 1) * w⁻¹) * ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), S n =
        ∑ n ∈ Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ),
          (u ^ 2) ^ (N + 1 + n).toNat * qBinomNumer N (n + 1).natAbs (u ^ 2) *
            u ^ (n ^ 2) * w ^ n := by
      rw [hsum_ext (-((N + 1 : ℕ) : ℤ) + 1) (((N + 1 : ℕ) : ℤ) + 1) (by omega) (by omega),
        Finset.mul_sum]
      refine Finset.sum_bij (fun n _ ↦ n - 1) (fun n hn ↦ ?_) (fun _ _ _ _ h ↦ by omega)
        (fun m hm ↦ ⟨m + 1, ?_, add_sub_cancel_right m 1⟩) (fun n hn ↦ ?_)
      · rw [Finset.mem_Icc] at hn ⊢; omega
      · rw [Finset.mem_Icc] at hm ⊢; omega
      · rw [Finset.mem_Icc] at hn
        simp only [S, sub_add_cancel]
        by_cases hge : -(N : ℤ) ≤ n
        · have hp : u ^ (2 * N + 1) * u ^ (n ^ 2) =
              ((u ^ 2) ^ (N + 1 + (n - 1)).toNat) * u ^ ((n - 1) ^ 2) := by
            rw [← zpow_natCast u (2 * N + 1), ← zpow_natCast (u ^ 2), ← zpow_natCast u 2,
              ← zpow_mul, ← zpow_add₀ hu, ← zpow_add₀ hu]
            congr 1
            have hnonneg : 0 ≤ (N + 1 + (n - 1)) := by omega
            zify [Int.toNat_of_nonneg hnonneg]
            ring
          calc u ^ (2 * N + 1) * w⁻¹ * (qBinomNumer N n.natAbs (u ^ 2) * u ^ (n ^ 2) * w ^ n)
            _ = qBinomNumer N n.natAbs (u ^ 2) * (u ^ (2 * N + 1) * u ^ (n ^ 2)) *
                  (w ^ n * w⁻¹) := by ring
            _ = (u ^ 2) ^ (N + 1 + (n - 1)).toNat * qBinomNumer N n.natAbs (u ^ 2) *
                  u ^ ((n - 1) ^ 2) * w ^ (n - 1) := by
              rw [hp, ← zpow_sub_one₀ hw]
              ring
        · have hgt : N < n.natAbs := by omega
          simp [qBinomNumer_eq_zero_of_gt hgt]
    have hmid : (1 + u ^ (4 * N + 2)) * ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), S n =
        ∑ n ∈ Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ),
          (1 + (u ^ 2) ^ (2 * N + 1)) * qBinomNumer N n.natAbs (u ^ 2) * u ^ (n ^ 2) * w ^ n := by
      rw [hsum_ext (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ) (by omega) (by omega), Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      have hp : u ^ (4 * N + 2) = (u ^ 2) ^ (2 * N + 1) := by rw [← pow_mul]; congr 1; omega
      simp only [S, hp]
      ring
    have hdist : (1 - u ^ (2 * (N + 1))) *
        (u ^ (2 * N + 1) * w + (1 + u ^ (4 * N + 2)) + u ^ (2 * N + 1) * w⁻¹) *
        (Finset.Icc (-(N : ℤ)) (N : ℤ)).sum S =
        (1 - u ^ (2 * (N + 1))) * ((u ^ (2 * N + 1) * w) * (Finset.Icc (-(N : ℤ)) (N : ℤ)).sum S +
          (1 + u ^ (4 * N + 2)) * (Finset.Icc (-(N : ℤ)) (N : ℤ)).sum S +
          (u ^ (2 * N + 1) * w⁻¹) * (Finset.Icc (-(N : ℤ)) (N : ℤ)).sum S) := by ring
    rw [hdist, hshift_pos, hmid, hshift_neg, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [Finset.mem_Icc] at hn
    have h1x : 1 - u ^ (2 * (N + 1)) = 1 - (u ^ 2) ^ (N + 1) := by rw [← pow_mul]
    rw [h1x]
    rcases lt_trichotomy n 0 with hneg | rfl | hpos
    · set m := (-n).toNat
      have hm1 : 1 ≤ m := by omega
      have hmN : m ≤ N + 1 := by omega
      have hna : n.natAbs = m := by omega
      have hna_sub : (n - 1).natAbs = m + 1 := by omega
      have hna_add : (n + 1).natAbs = m - 1 := by omega
      have he1 : (N + 1 - n).toNat = N + m + 1 := by omega
      have he2 : (N + 1 + n).toNat = N + 1 - m := by omega
      rw [hna, hna_sub, hna_add, he1, he2, qBinomNumer_rec_succ N m hm1 hmN (u ^ 2)]
      ring
    · have he1 : ((N : ℤ) + 1 - 0).toNat = N + 1 := by omega
      have he2 : ((N : ℤ) + 1 + 0).toNat = N + 1 := by omega
      simp only [Int.natAbs_zero, zero_sub, zero_add, Int.natAbs_neg, Int.natAbs_one,
        he1, he2, qBinomNumer_rec_zero N (u ^ 2)]
      ring
    · set m := n.toNat
      have hm1 : 1 ≤ m := by omega
      have hmN : m ≤ N + 1 := by omega
      have hna : n.natAbs = m := by omega
      have hna_sub : (n - 1).natAbs = m - 1 := by omega
      have hna_add : (n + 1).natAbs = m + 1 := by omega
      have he1 : (N + 1 - n).toNat = N + 1 - m := by omega
      have he2 : (N + 1 + n).toNat = N + m + 1 := by omega
      rw [hna, hna_sub, hna_add, he1, he2, qBinomNumer_rec_succ N m hm1 hmN (u ^ 2)]
      ring

private lemma multipliable_one_add_odd_pow {u : ℂ} (hu : ‖u‖ < 1) (w : ℂ) :
    Multipliable (fun k : ℕ ↦ 1 + u ^ (2 * k + 1) * w) := by
  apply multipliable_one_add_of_summable
  have hgeom : Summable (fun k : ℕ ↦ (‖u‖ ^ 2) ^ k) :=
    summable_geometric_of_lt_one (by positivity) (pow_lt_one₀ (norm_nonneg _) hu (by decide))
  refine (hgeom.mul_left (‖u‖ * ‖w‖)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_
  rw [norm_mul, norm_pow, pow_add, pow_one, ← pow_mul]
  exact (by ring : ‖u‖ ^ (2 * k) * ‖u‖ * ‖w‖ = ‖u‖ * ‖w‖ * ‖u‖ ^ (2 * k)).le

private lemma finset_prod_le_prod {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      (le_trans (hf a (Finset.mem_insert_self a s)) (hfg a (Finset.mem_insert_self a s)))

private lemma norm_prod_one_add_sub_one_le {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    ‖∏ i ∈ s, (1 + f i) - 1‖ ≤ Real.exp (∑ i ∈ s, ‖f i‖) - 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Real.exp_add]
    set P := ∏ i ∈ s, (1 + f i)
    set S := ∑ i ∈ s, ‖f i‖
    have hid : (1 + f a) * P - 1 = (P - 1) + f a * (P - 1) + f a := by ring
    have h1 : ‖(1 + f a) * P - 1‖ ≤ (1 + ‖f a‖) * ‖P - 1‖ + ‖f a‖ := by
      rw [hid]
      calc ‖(P - 1) + f a * (P - 1) + f a‖
        _ ≤ ‖(P - 1) + f a * (P - 1)‖ + ‖f a‖ := norm_add_le _ _
        _ ≤ (‖P - 1‖ + ‖f a * (P - 1)‖) + ‖f a‖ := by gcongr; exact norm_add_le _ _
        _ = (1 + ‖f a‖) * ‖P - 1‖ + ‖f a‖ := by rw [norm_mul]; ring
    have h2 : (1 + ‖f a‖) * ‖P - 1‖ + ‖f a‖ ≤ (1 + ‖f a‖) * (Real.exp S - 1) + ‖f a‖ := by
      gcongr
    have h3 : (1 + ‖f a‖) * (Real.exp S - 1) + ‖f a‖ = (1 + ‖f a‖) * Real.exp S - 1 := by ring
    have h4 : (1 + ‖f a‖) * Real.exp S - 1 ≤ Real.exp ‖f a‖ * Real.exp S - 1 := by
      gcongr
      linarith [Real.add_one_le_exp ‖f a‖]
    linarith

private lemma multipliable_tprod_eq_mul_tprod_succ {f : ℕ → ℂ} (hf : Multipliable f)
    (hf' : Multipliable (fun k : ℕ ↦ f (k + 1))) :
    (∏' k : ℕ, f k) = f 0 * ∏' k : ℕ, f (k + 1) := by
  have h1 : Tendsto (fun N : ℕ ↦ ∏ k ∈ Finset.range (N + 1), f k) atTop (𝓝 (∏' k : ℕ, f k)) :=
    hf.hasProd.tendsto_prod_nat.comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun N : ℕ ↦ f 0 * ∏ k ∈ Finset.range N, f (k + 1))
      atTop (𝓝 (f 0 * ∏' k : ℕ, f (k + 1))) :=
    tendsto_const_nhds.mul hf'.hasProd.tendsto_prod_nat
  have heq : (fun N : ℕ ↦ ∏ k ∈ Finset.range (N + 1), f k) =
      fun N : ℕ ↦ f 0 * ∏ k ∈ Finset.range N, f (k + 1) := by
    ext N
    rw [Finset.prod_range_succ', mul_comm]
  rw [heq] at h1
  exact tendsto_nhds_unique h1 h2

private lemma tendsto_qBinomNumer {x : ℂ} (hx : ‖x‖ < 1) (m : ℕ) :
    Tendsto (fun N : ℕ ↦ qBinomNumer N m x) atTop (𝓝 1) := by
  have hnum2 : Tendsto (fun N : ℕ ↦ ∏ k ∈ Finset.Icc 1 m, (1 - x ^ (N - m + k)))
      atTop (𝓝 1) := by
    induction m with
    | zero => simp
    | succ r ih =>
      have hsplit : (fun N : ℕ ↦ ∏ k ∈ Finset.Icc 1 (r + 1), (1 - x ^ (N - (r + 1) + k))) =
          fun N : ℕ ↦ (∏ k ∈ Finset.Icc 1 r, (1 - x ^ (N - (r + 1) + k))) *
            (1 - x ^ (N - (r + 1) + (r + 1))) := by
        ext N; exact prod_Icc_succ_right _ r
      rw [hsplit]
      have h1 : Tendsto (fun N : ℕ ↦ ∏ k ∈ Finset.Icc 1 r, (1 - x ^ (N - (r + 1) + k)))
          atTop (𝓝 1) := by
        have hcomp := ih.comp (tendsto_sub_atTop_nat 1)
        refine hcomp.congr fun N ↦ ?_
        refine Finset.prod_congr rfl fun k _ ↦ ?_
        have he : N - 1 - r + k = N - (r + 1) + k := by omega
        rw [he]
      have h2 : Tendsto (fun N : ℕ ↦ (1 - x ^ (N - (r + 1) + (r + 1)))) atTop (𝓝 1) := by
        have hpow0 : Tendsto (fun N : ℕ ↦ x ^ (N - (r + 1) + (r + 1))) atTop (𝓝 0) := by
          rw [tendsto_zero_iff_norm_tendsto_zero]
          simp_rw [norm_pow]
          have hcomp : Tendsto (fun N : ℕ ↦ N - (r + 1) + (r + 1)) atTop atTop :=
            (tendsto_add_atTop_nat (r + 1)).comp (tendsto_sub_atTop_nat (r + 1))
          exact (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hx).comp hcomp
        simpa using tendsto_const_nhds.sub hpow0
      simpa using h1.mul h2
  have hnum1 : Tendsto (fun N : ℕ ↦ ∏ k ∈ Finset.Icc 1 (N - m), (1 - x ^ (N + m + k)))
      atTop (𝓝 1) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hgeom : Summable (fun j : ℕ ↦ ‖x‖ ^ j) := summable_geometric_of_lt_one (norm_nonneg _) hx
    have htail : Tendsto (fun N : ℕ ↦ ∑' k : ℕ, ‖x‖ ^ (N + m + 1 + k)) atTop (𝓝 0) := by
      have hfactor : (fun N : ℕ ↦ ∑' k : ℕ, ‖x‖ ^ (N + m + 1 + k)) =
          fun N : ℕ ↦ ‖x‖ ^ (N + m + 1) * ∑' k : ℕ, ‖x‖ ^ k := by
        ext N
        simp_rw [pow_add]
        rw [tsum_mul_left]
      rw [hfactor]
      have hpow0 : Tendsto (fun N : ℕ ↦ ‖x‖ ^ (N + m + 1)) atTop (𝓝 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hx).comp
          (tendsto_add_atTop_nat (m + 1))
      simpa using hpow0.mul_const (∑' k : ℕ, ‖x‖ ^ k)
    have hlog_pos : 0 < Real.log (1 + min (ε / 2) (1 / 2)) :=
      Real.log_pos (lt_add_of_pos_right 1 (lt_min (half_pos hε) (by norm_num)))
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp htail _ hlog_pos
    refine ⟨max N₀ m, fun N hN ↦ ?_⟩
    have hN' := hN₀ N (le_trans (le_max_left _ _) hN)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ ↦ by positivity)] at hN'
    have hsum_le : ∑ k ∈ Finset.Icc 1 (N - m), ‖-x ^ (N + m + k)‖ ≤
        ∑' k : ℕ, ‖x‖ ^ (N + m + 1 + k) := by
      have hre : ∑ k ∈ Finset.Icc 1 (N - m), ‖-x ^ (N + m + k)‖ =
          ∑ k ∈ Finset.range (N - m), ‖x‖ ^ (N + m + 1 + k) := by
        refine Finset.sum_bij (fun k _ ↦ k - 1) (fun k hk ↦ ?_) (fun a ha b hb h ↦ ?_)
          (fun j hj ↦ ⟨j + 1, ?_, by omega⟩) (fun k hk ↦ ?_)
        · rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
        · rw [Finset.mem_Icc] at ha hb; omega
        · rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega
        · rw [Finset.mem_Icc] at hk
          rw [norm_neg, norm_pow]
          congr 1
          omega
      rw [hre]
      exact (hgeom.comp_injective (fun a b h ↦ by omega)).sum_le_tsum _ (fun _ _ ↦ by positivity)
    have hbound := norm_prod_one_add_sub_one_le (s := Finset.Icc 1 (N - m))
      (f := fun k ↦ -x ^ (N + m + k))
    have hexp_lt : Real.exp (∑ k ∈ Finset.Icc 1 (N - m), ‖-x ^ (N + m + k)‖) - 1 < ε := by
      have h1 : Real.exp (∑ k ∈ Finset.Icc 1 (N - m), ‖-x ^ (N + m + k)‖) ≤
          Real.exp (∑' k : ℕ, ‖x‖ ^ (N + m + 1 + k)) := Real.exp_le_exp.mpr hsum_le
      have h2 : Real.exp (∑' k : ℕ, ‖x‖ ^ (N + m + 1 + k)) <
          1 + min (ε / 2) (1 / 2) := by
        rwa [← Real.lt_log_iff_exp_lt (by positivity)]
      linarith [min_le_left (ε / 2) (1 / 2)]
    simp_rw [sub_eq_add_neg]
    rw [Complex.dist_eq]
    exact lt_of_le_of_lt hbound hexp_lt
  have hev : ∀ᶠ N : ℕ in atTop,
      qBinomNumer N m x =
        (∏ k ∈ Finset.Icc 1 (N - m), (1 - x ^ (N + m + k))) *
          (∏ k ∈ Finset.Icc 1 m, (1 - x ^ (N - m + k))) := by
    filter_upwards [eventually_ge_atTop m] with N hmN
    exact qBinomNumer_eq_of_le hmN x
  simpa using (hnum1.mul hnum2).congr' (hev.mono fun _ h ↦ h.symm)

private lemma norm_qBinom_ratio_le {x : ℂ} (hx : ‖x‖ < 1) (N m : ℕ) :
    ‖qBinomNumer N m x / ∏ j ∈ Finset.Icc 1 N, (1 - x ^ j)‖ ≤
      Real.exp (∑' j : ℕ, 2 / (1 - ‖x‖) * ‖x‖ ^ (j + 1)) := by
  by_cases hmN : m ≤ N
  · rw [qBinomNumer_eq_of_le hmN]
    have hsplit : ∏ j ∈ Finset.Icc 1 N, (1 - x ^ j) =
        (∏ j ∈ Finset.Icc 1 (N - m), (1 - x ^ j)) *
          (∏ k ∈ Finset.Icc 1 m, (1 - x ^ (N - m + k))) := by
      have hunion : Finset.Icc 1 N = Finset.Icc 1 (N - m) ∪ Finset.Icc (N - m + 1) N := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Icc 1 (N - m)) (Finset.Icc (N - m + 1) N) := by
        rw [Finset.disjoint_left]; intro j hj1 hj2; simp only [Finset.mem_Icc] at hj1 hj2; omega
      rw [hunion, Finset.prod_union hdisj]
      congr 1
      refine Finset.prod_bij (fun j _ ↦ j - (N - m)) (fun j hj ↦ ?_) (fun a ha b hb h ↦ ?_)
        (fun k hk ↦ ⟨N - m + k, ?_, by omega⟩) (fun j hj ↦ ?_)
      · rw [Finset.mem_Icc] at hj ⊢; omega
      · rw [Finset.mem_Icc] at ha hb; omega
      · rw [Finset.mem_Icc] at hk ⊢; omega
      · rw [Finset.mem_Icc] at hj; congr 2; omega
    have hden_ne : ∏ k ∈ Finset.Icc 1 m, (1 - x ^ (N - m + k)) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun k hk ↦ ?_
      rw [Finset.mem_Icc] at hk
      rw [sub_ne_zero]
      intro h
      have h1 : ‖x ^ (N - m + k)‖ = 1 := by rw [← h, norm_one]
      rw [norm_pow] at h1
      have hpos : 0 < N - m + k := by omega
      exact absurd (pow_lt_one₀ (norm_nonneg _) hx hpos.ne') (by linarith)
    rw [hsplit, mul_div_mul_right _ _ hden_ne, norm_div, norm_prod, norm_prod,
      ← Finset.prod_div_distrib]
    have h1_sub : 0 < 1 - ‖x‖ := by linarith
    have hprod_rhs : ∏ j ∈ Finset.range (N - m), Real.exp (2 / (1 - ‖x‖) * ‖x‖ ^ (j + 1)) =
        ∏ j ∈ Finset.Icc 1 (N - m), Real.exp (2 / (1 - ‖x‖) * ‖x‖ ^ ((j - 1) + 1)) := by
      refine (Finset.prod_bij (fun j _ ↦ j - 1) (fun j hj ↦ ?_)
        (fun a ha b hb h ↦ ?_) (fun k hk ↦ ⟨k + 1, ?_, by omega⟩) (fun _ _ ↦ rfl)).symm
      · rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega
      · rw [Finset.mem_Icc] at ha hb; omega
      · rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega
    have hle_exp : ∏ j ∈ Finset.Icc 1 (N - m), ‖1 - x ^ (N + m + j)‖ / ‖1 - x ^ j‖ ≤
        ∏ j ∈ Finset.range (N - m), Real.exp (2 / (1 - ‖x‖) * ‖x‖ ^ (j + 1)) := by
      rw [hprod_rhs]
      refine finset_prod_le_prod _ _ _ (fun _ _ ↦ by positivity) fun j hj ↦ ?_
      rw [Finset.mem_Icc] at hj
      have hexp_j : (j - 1) + 1 = j := by omega
      rw [hexp_j]
      have hpos_den : 0 < 1 - ‖x‖ ^ j := by
        have : ‖x‖ ^ j < 1 := pow_lt_one₀ (norm_nonneg _) hx (by omega)
        linarith
      have hden_ge : 1 - ‖x‖ ≤ 1 - ‖x‖ ^ j := by
        have : ‖x‖ ^ j ≤ ‖x‖ ^ 1 := pow_le_pow_of_le_one (norm_nonneg _) hx.le (by omega)
        linarith [pow_one ‖x‖]
      have hnum : ‖1 - x ^ (N + m + j)‖ ≤ 1 + ‖x‖ ^ j := by
        calc ‖1 - x ^ (N + m + j)‖
          _ ≤ ‖(1 : ℂ)‖ + ‖x ^ (N + m + j)‖ := norm_sub_le _ _
          _ = 1 + ‖x‖ ^ (N + m + j) := by rw [norm_one, norm_pow]
          _ ≤ 1 + ‖x‖ ^ j := by
            have hp := pow_le_pow_of_le_one (norm_nonneg x) hx.le (by omega : j ≤ N + m + j)
            linarith
      have hden : 1 - ‖x‖ ^ j ≤ ‖1 - x ^ j‖ := by
        calc 1 - ‖x‖ ^ j = ‖(1 : ℂ)‖ - ‖x ^ j‖ := by rw [norm_one, norm_pow]
          _ ≤ ‖1 - x ^ j‖ := norm_sub_norm_le _ _
      have hstep1 : ‖1 - x ^ (N + m + j)‖ / ‖1 - x ^ j‖ ≤ (1 + ‖x‖ ^ j) / (1 - ‖x‖ ^ j) :=
        div_le_div₀ (by positivity) hnum hpos_den hden
      have hstep2 : (1 + ‖x‖ ^ j) / (1 - ‖x‖ ^ j) = 1 + 2 * ‖x‖ ^ j / (1 - ‖x‖ ^ j) := by
        field_simp; ring
      have hstep3 : 2 * ‖x‖ ^ j / (1 - ‖x‖ ^ j) ≤ 2 * ‖x‖ ^ j / (1 - ‖x‖) :=
        div_le_div_of_nonneg_left (by positivity) h1_sub hden_ge
      have hdiv : ‖1 - x ^ (N + m + j)‖ / ‖1 - x ^ j‖ ≤ 1 + 2 / (1 - ‖x‖) * ‖x‖ ^ j := by
        have heq : 2 * ‖x‖ ^ j / (1 - ‖x‖) = 2 / (1 - ‖x‖) * ‖x‖ ^ j := by ring
        linarith
      exact hdiv.trans (by linarith [Real.add_one_le_exp (2 / (1 - ‖x‖) * ‖x‖ ^ j)])
    have hsum : Summable (fun j : ℕ ↦ 2 / (1 - ‖x‖) * ‖x‖ ^ (j + 1)) :=
      ((summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (norm_nonneg _) hx)).mul_left _
    refine hle_exp.trans ?_
    rw [← Real.exp_sum, Real.exp_le_exp]
    exact hsum.sum_le_tsum _ (fun _ _ ↦ by positivity)
  · rw [qBinomNumer_eq_zero_of_gt (not_le.mp hmN), zero_div, norm_zero]
    positivity

private lemma norm_prod_one_sub_le {x : ℂ} (hx : ‖x‖ < 1) (N : ℕ) :
    ‖∏ j ∈ Finset.Icc 1 N, (1 - x ^ j)‖ ≤ Real.exp (∑' j : ℕ, ‖x‖ ^ (j + 1)) := by
  rw [norm_prod]
  have hprod_rhs : ∏ j ∈ Finset.range N, Real.exp (‖x‖ ^ (j + 1)) =
      ∏ j ∈ Finset.Icc 1 N, Real.exp (‖x‖ ^ ((j - 1) + 1)) := by
    refine (Finset.prod_bij (fun j _ ↦ j - 1) (fun j hj ↦ ?_)
      (fun a ha b hb h ↦ ?_) (fun k hk ↦ ⟨k + 1, ?_, by omega⟩) (fun _ _ ↦ rfl)).symm
    · rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega
    · rw [Finset.mem_Icc] at ha hb; omega
    · rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega
  have hle : ∏ j ∈ Finset.Icc 1 N, ‖1 - x ^ j‖ ≤
      ∏ j ∈ Finset.range N, Real.exp (‖x‖ ^ (j + 1)) := by
    rw [hprod_rhs]
    refine finset_prod_le_prod _ _ _ (fun _ _ ↦ norm_nonneg _) fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    have hexp_j : (j - 1) + 1 = j := by omega
    rw [hexp_j]
    calc ‖1 - x ^ j‖
      _ ≤ ‖(1 : ℂ)‖ + ‖x ^ j‖ := norm_sub_le _ _
      _ = 1 + ‖x‖ ^ j := by rw [norm_one, norm_pow]
      _ ≤ Real.exp (‖x‖ ^ j) := by linarith [Real.add_one_le_exp (‖x‖ ^ j)]
  have hsum : Summable (fun j : ℕ ↦ ‖x‖ ^ (j + 1)) :=
    (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (norm_nonneg _) hx)
  refine hle.trans ?_
  rw [← Real.exp_sum, Real.exp_le_exp]
  exact hsum.sum_le_tsum _ (fun _ _ ↦ by positivity)

/-- **Jacobi's triple product identity** in complex parameters $u, w$ with $\|u\| < 1$ and
$w \ne 0$:
$$\prod_{k=0}^\infty (1 - u^{2(k+1)})(1 + u^{2k+1} w)(1 + u^{2k+1} w^{-1})
= \sum_{n \in \mathbb{Z}} u^{n^2} w^n.$$ -/
theorem jacobi_triple_product {u : ℂ} (hu : ‖u‖ < 1) {w : ℂ} (hw : w ≠ 0) :
    (∏' k : ℕ, (1 - u ^ (2 * (k + 1))) * (1 + u ^ (2 * k + 1) * w) *
        (1 + u ^ (2 * k + 1) * w⁻¹)) =
      ∑' n : ℤ, u ^ (n ^ 2) * w ^ n := by
  by_cases hu0 : u = 0
  · subst hu0
    have hlhs : (∏' k : ℕ, (1 - (0 : ℂ) ^ (2 * (k + 1))) * (1 + (0 : ℂ) ^ (2 * k + 1) * w) *
        (1 + (0 : ℂ) ^ (2 * k + 1) * w⁻¹)) = 1 := by
      have hterm : (fun k : ℕ ↦ (1 - (0 : ℂ) ^ (2 * (k + 1))) * (1 + (0 : ℂ) ^ (2 * k + 1) * w) *
          (1 + (0 : ℂ) ^ (2 * k + 1) * w⁻¹)) = fun _ ↦ 1 := by
        ext k; simp
      rw [hterm, tprod_one]
    have hrhs : (∑' n : ℤ, (0 : ℂ) ^ (n ^ 2) * w ^ n) = 1 := by
      rw [tsum_eq_single (0 : ℤ)]
      · simp
      · intro n hn
        have hnz : n ^ 2 ≠ 0 := pow_ne_zero 2 hn
        simp [zero_zpow _ hnz]
    rw [hlhs, hrhs]
  have hu2 : ‖u ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hu (by decide)
  have hm1 : Multipliable (fun k : ℕ ↦ 1 - (u ^ 2) ^ (k + 1)) :=
    ModularForm.multipliable_one_sub_pow hu2
  have hm1' : Multipliable (fun k : ℕ ↦ 1 - u ^ (2 * (k + 1))) := by
    simpa [← pow_mul] using hm1
  have hm2 : Multipliable (fun k : ℕ ↦ 1 + u ^ (2 * k + 1) * w) := multipliable_one_add_odd_pow hu w
  have hm3 : Multipliable (fun k : ℕ ↦ 1 + u ^ (2 * k + 1) * w⁻¹) :=
    multipliable_one_add_odd_pow hu w⁻¹
  have hlhs_tendsto : Tendsto (fun N : ℕ ↦
      (∏ j ∈ Finset.Icc 1 N, (1 - (u ^ 2) ^ j)) *
        (∏ k ∈ Finset.range N, (1 + u ^ (2 * k + 1) * w) * (1 + u ^ (2 * k + 1) * w⁻¹)))
      atTop (𝓝 ((∏' j : ℕ, (1 - (u ^ 2) ^ (j + 1))) *
        ∏' k : ℕ, (1 + u ^ (2 * k + 1) * w) * (1 + u ^ (2 * k + 1) * w⁻¹))) := by
    have hp1 : Tendsto (fun N : ℕ ↦ ∏ j ∈ Finset.Icc 1 N, (1 - (u ^ 2) ^ j))
        atTop (𝓝 (∏' j : ℕ, (1 - (u ^ 2) ^ (j + 1)))) := by
      refine hm1.hasProd.tendsto_prod_nat.congr fun N ↦ ?_
      refine Finset.prod_bij (fun j _ ↦ j + 1) (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ Nat.succ.inj h)
        (fun k hk ↦ ⟨k - 1, ?_, ?_⟩) (fun _ _ ↦ rfl)
      · rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega
      · rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
      · rw [Finset.mem_Icc] at hk; omega
    have hp2 : Multipliable (fun k : ℕ ↦
        (1 + u ^ (2 * k + 1) * w) * (1 + u ^ (2 * k + 1) * w⁻¹)) := hm2.mul hm3
    exact hp1.mul hp2.hasProd.tendsto_prod_nat
  let C1 := Real.exp (∑' j : ℕ, 2 / (1 - ‖u ^ 2‖) * ‖u ^ 2‖ ^ (j + 1))
  let C2 := Real.exp (∑' j : ℕ, ‖u ^ 2‖ ^ (j + 1))
  let C := C1 * C2
  have hupos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
  have hsum_nat {r : ℝ} (hr : 0 ≤ r) : Summable (fun n : ℕ ↦ ‖u‖ ^ (n ^ 2) * r ^ n) := by
    refine summable_of_isBigO_nat (summable_pow_mul_exp_neg_nat_mul 0 zero_lt_one) ?_
    rw [Asymptotics.isBigO_iff]
    let α := -Real.log ‖u‖
    have hα : 0 < α := neg_pos.mpr (Real.log_neg hupos hu)
    have hlim : Tendsto (fun n : ℕ ↦ Real.exp (-α * (n : ℝ) ^ 2 + Real.log (max r 1) * n + n))
        atTop (𝓝 0) := by
      refine Real.tendsto_exp_atBot.comp ?_
      have heq : (fun n : ℕ ↦ -α * (n : ℝ) ^ 2 + Real.log (max r 1) * n + n) =
          fun n : ℕ ↦ (n : ℝ) * (-α * n + (Real.log (max r 1) + 1)) := by ext n; ring
      rw [heq]
      refine tendsto_natCast_atTop_atTop.atTop_mul_atBot₀ ?_
      exact tendsto_atBot_add_const_right _ _
        (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (neg_lt_zero.mpr hα))
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hlim 1 zero_lt_one
    refine ⟨1, Filter.eventually_atTop.mpr ⟨N₀, fun n hn ↦ ?_⟩⟩
    have hn' := hN₀ n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.exp_pos _).le] at hn'
    have hle1 : ‖u‖ ^ (n ^ 2) * r ^ n ≤ ‖u‖ ^ (n ^ 2) * (max r 1) ^ n := by
      gcongr
      exact le_max_left _ _
    have hle2 : ‖u‖ ^ (n ^ 2) * (max r 1) ^ n =
        Real.exp (-α * (n : ℝ) ^ 2 + Real.log (max r 1) * n) := by
      rw [Real.exp_add, ← Real.rpow_natCast ‖u‖, Real.rpow_def_of_pos hupos,
        ← Real.rpow_natCast (max r 1),
        Real.rpow_def_of_pos (lt_of_lt_of_le zero_lt_one (le_max_right _ _))]
      simp only [α, Nat.cast_pow]
      ring_nf
    rw [pow_zero, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    have hexp_le : Real.exp (-α * (n : ℝ) ^ 2 + Real.log (max r 1) * n) ≤
        Real.exp (-1 * (n : ℝ)) := by
      rw [Real.exp_le_exp]
      have hlog_lt : -α * (n : ℝ) ^ 2 + Real.log (max r 1) * n + n < 0 := by
        rwa [← Real.exp_lt_one_iff]
      linarith
    simp only [one_mul]
    exact (hle1.trans_eq hle2).trans hexp_le
  have hbound_sum : Summable (fun n : ℤ ↦ C * ‖u ^ (n ^ 2) * w ^ n‖) := by
    refine Summable.mul_left C ?_
    apply Summable.of_nat_of_neg
    · refine (hsum_nat (norm_nonneg w)).congr fun n ↦ ?_
      rw [norm_mul, norm_zpow, norm_zpow, ← Nat.cast_pow, zpow_natCast, zpow_natCast]
    · have hinv : Summable (fun n : ℕ ↦ ‖u‖ ^ (n ^ 2) * (‖w‖⁻¹) ^ n) :=
        hsum_nat (inv_nonneg.mpr (norm_nonneg w))
      refine hinv.congr fun n ↦ ?_
      rw [norm_mul, norm_zpow, norm_zpow, neg_sq, zpow_neg, ← Nat.cast_pow, zpow_natCast,
        zpow_natCast, inv_pow]
  have hrhs_tendsto : Tendsto (fun N : ℕ ↦
      ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        qBinomNumer N n.natAbs (u ^ 2) * u ^ (n ^ 2) * w ^ n)
      atTop (𝓝 (∑' n : ℤ, u ^ (n ^ 2) * w ^ n)) := by
    have hsum_ite : (fun N : ℕ ↦
        ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          qBinomNumer N n.natAbs (u ^ 2) * u ^ (n ^ 2) * w ^ n) =
        fun N : ℕ ↦ ∑' n : ℤ,
          if n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) then
            qBinomNumer N n.natAbs (u ^ 2) * u ^ (n ^ 2) * w ^ n
          else 0 := by
      ext N
      rw [tsum_eq_sum (s := Finset.Icc (-(N : ℤ)) (N : ℤ)) fun n hn ↦ ite_eq_right_iff.mpr
        (fun h ↦ False.elim (hn h))]
      exact Finset.sum_congr rfl fun n hn ↦ (ite_eq_left_iff.mpr fun h ↦ False.elim (h hn)).symm
    rw [hsum_ite]
    refine tendsto_tsum_of_dominated_convergence hbound_sum (fun n ↦ ?_) ?_
    · have ht := (tendsto_qBinomNumer hu2 n.natAbs).mul_const (u ^ (n ^ 2) * w ^ n)
      rw [one_mul] at ht
      refine ht.congr' ?_
      filter_upwards [eventually_ge_atTop n.natAbs] with N hN
      have hmem : n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
        rw [Finset.mem_Icc]; omega
      simp only [hmem, ↓reduceIte]
      ring
    · refine Filter.eventually_atTop.mpr ⟨0, fun N _ n ↦ ?_⟩
      by_cases hmem : n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ)
      · simp only [hmem, ↓reduceIte]
        have hden_ne : ∏ j ∈ Finset.Icc 1 N, (1 - (u ^ 2) ^ j) ≠ 0 := by
          refine Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
          rw [Finset.mem_Icc] at hj
          rw [sub_ne_zero]
          intro h
          have h1 : ‖(u ^ 2) ^ j‖ = 1 := by rw [← h, norm_one]
          rw [norm_pow] at h1
          exact absurd h1 (pow_lt_one₀ (norm_nonneg _) hu2 (by omega)).ne
        have hq_eq : qBinomNumer N n.natAbs (u ^ 2) =
            (qBinomNumer N n.natAbs (u ^ 2) / ∏ j ∈ Finset.Icc 1 N, (1 - (u ^ 2) ^ j)) *
              (∏ j ∈ Finset.Icc 1 N, (1 - (u ^ 2) ^ j)) :=
          (div_mul_cancel₀ _ hden_ne).symm
        have hq_le : ‖qBinomNumer N n.natAbs (u ^ 2)‖ ≤ C := by
          rw [hq_eq, norm_mul]
          exact mul_le_mul (norm_qBinom_ratio_le hu2 N n.natAbs) (norm_prod_one_sub_le hu2 N)
            (norm_nonneg _) (Real.exp_pos _).le
        rw [mul_assoc, norm_mul]
        exact mul_le_mul_of_nonneg_right hq_le (norm_nonneg _)
      · simp only [hmem, ↓reduceIte, norm_zero]
        positivity
  have heq_seq : (fun N : ℕ ↦
      (∏ j ∈ Finset.Icc 1 N, (1 - (u ^ 2) ^ j)) *
        (∏ k ∈ Finset.range N, (1 + u ^ (2 * k + 1) * w) * (1 + u ^ (2 * k + 1) * w⁻¹))) =
      (fun N : ℕ ↦
        ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          qBinomNumer N n.natAbs (u ^ 2) * u ^ (n ^ 2) * w ^ n) := by
    ext N
    have hpow2 : (fun j : ℕ ↦ 1 - (u ^ 2) ^ j) = fun j : ℕ ↦ 1 - u ^ (2 * j) := by
      ext j; rw [← pow_mul]
    rw [hpow2]
    exact finset_triple_prod_eq_sum N hu0 hw
  rw [heq_seq] at hlhs_tendsto
  have hlim_eq := tendsto_nhds_unique hlhs_tendsto hrhs_tendsto
  have htprod_split : (∏' k : ℕ, (1 - u ^ (2 * (k + 1))) * (1 + u ^ (2 * k + 1) * w) *
      (1 + u ^ (2 * k + 1) * w⁻¹)) =
      (∏' j : ℕ, (1 - (u ^ 2) ^ (j + 1))) *
        ∏' k : ℕ, (1 + u ^ (2 * k + 1) * w) * (1 + u ^ (2 * k + 1) * w⁻¹) := by
    have hassoc : (fun k : ℕ ↦ (1 - u ^ (2 * (k + 1))) * (1 + u ^ (2 * k + 1) * w) *
        (1 + u ^ (2 * k + 1) * w⁻¹)) =
        fun k : ℕ ↦ (1 - (u ^ 2) ^ (k + 1)) *
          ((1 + u ^ (2 * k + 1) * w) * (1 + u ^ (2 * k + 1) * w⁻¹)) := by
      ext k; rw [← pow_mul]; ring
    rw [hassoc, hm1.tprod_mul (hm2.mul hm3)]
  rw [htprod_split, hlim_eq]

/-- **Jacobi's triple product identity** for `jacobiTheta₂`: for `0 < τ.im`,
$$\vartheta(z, \tau) = \prod_{k=0}^\infty (1 - e^{2\pi i (k+1)\tau})
(1 + e^{\pi i (2k+1)\tau + 2\pi i z})(1 + e^{\pi i (2k+1)\tau - 2\pi i z}).$$ -/
theorem jacobiTheta₂_eq_tprod (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    jacobiTheta₂ z τ =
      ∏' k : ℕ, (1 - Complex.exp (2 * Real.pi * Complex.I * (k + 1) * τ)) *
        (1 + Complex.exp (Real.pi * Complex.I * (2 * k + 1) * τ +
          2 * Real.pi * Complex.I * z)) *
        (1 + Complex.exp (Real.pi * Complex.I * (2 * k + 1) * τ -
          2 * Real.pi * Complex.I * z)) := by
  let u := Complex.exp (Real.pi * Complex.I * τ)
  let w := Complex.exp (2 * Real.pi * Complex.I * z)
  have hu : ‖u‖ < 1 := by
    rw [Complex.norm_exp]
    have hre : (Real.pi * Complex.I * τ).re = -Real.pi * τ.im := by simp
    rw [hre, Real.exp_lt_one_iff]
    nlinarith [Real.pi_pos]
  have hw : w ≠ 0 := Complex.exp_ne_zero _
  have htp := jacobi_triple_product hu hw
  have hlhs : (∏' k : ℕ, (1 - u ^ (2 * (k + 1))) * (1 + u ^ (2 * k + 1) * w) *
      (1 + u ^ (2 * k + 1) * w⁻¹)) =
      ∏' k : ℕ, (1 - Complex.exp (2 * Real.pi * Complex.I * (k + 1) * τ)) *
        (1 + Complex.exp (Real.pi * Complex.I * (2 * k + 1) * τ +
          2 * Real.pi * Complex.I * z)) *
        (1 + Complex.exp (Real.pi * Complex.I * (2 * k + 1) * τ -
          2 * Real.pi * Complex.I * z)) := by
    congr 1 with k
    have h1 : u ^ (2 * (k + 1)) = Complex.exp (2 * Real.pi * Complex.I * (k + 1) * τ) := by
      simp only [u, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have h2 : u ^ (2 * k + 1) * w =
        Complex.exp (Real.pi * Complex.I * (2 * k + 1) * τ + 2 * Real.pi * Complex.I * z) := by
      simp only [u, w, ← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1; push_cast; ring
    have h3 : u ^ (2 * k + 1) * w⁻¹ =
        Complex.exp (Real.pi * Complex.I * (2 * k + 1) * τ - 2 * Real.pi * Complex.I * z) := by
      simp only [u, w, ← Complex.exp_nat_mul, ← Complex.exp_neg, ← Complex.exp_add]
      congr 1; push_cast; ring
    rw [h1, h2, h3]
  have hrhs : (∑' n : ℤ, u ^ (n ^ 2) * w ^ n) = jacobiTheta₂ z τ := by
    rw [jacobiTheta₂]
    congr 1 with n
    simp only [u, w, jacobiTheta₂_term, ← Complex.exp_int_mul, ← Complex.exp_add]
    congr 1; push_cast; ring
  rw [← hrhs, ← hlhs, htp]

/-- **Jacobi's triple product identity** for $\vartheta_1(\zeta \mid \tau)$: with
$q = e^{2\pi i \tau}$ and $w = e^{2\pi i \zeta}$,
$$\vartheta_1(\zeta \mid \tau) = -i e^{i\pi(\tau/4 + \zeta)}(1 - w^{-1})
\prod_{k=0}^\infty (1 - q^{k+1})(1 - q^{k+1} w)(1 - q^{k+1} w^{-1}).$$ -/
theorem jacobiTheta1_eq_tprod (ζ : ℂ) (τ : ℍ) :
    jacobiTheta1 ζ τ =
      -Complex.I * Complex.exp (Complex.I * Real.pi * ((τ : ℂ) / 4 + ζ)) *
        (1 - Complex.exp (-2 * Real.pi * Complex.I * ζ)) *
        ∏' k : ℕ, (1 - Complex.exp (2 * Real.pi * Complex.I * (k + 1) * (τ : ℂ))) *
          (1 - Complex.exp (2 * Real.pi * Complex.I * (k + 1) * (τ : ℂ) +
            2 * Real.pi * Complex.I * ζ)) *
          (1 - Complex.exp (2 * Real.pi * Complex.I * (k + 1) * (τ : ℂ) -
            2 * Real.pi * Complex.I * ζ)) := by
  rw [jacobiTheta1_def, jacobiTheta₂_eq_tprod _ τ.2]
  have hshift : ∀ k : ℕ,
      (1 - Complex.exp (2 * Real.pi * Complex.I * (k + 1) * (τ : ℂ))) *
        (1 + Complex.exp (Real.pi * Complex.I * (2 * k + 1) * (τ : ℂ) +
          2 * Real.pi * Complex.I * (ζ + ((τ : ℂ) + 1) / 2))) *
        (1 + Complex.exp (Real.pi * Complex.I * (2 * k + 1) * (τ : ℂ) -
          2 * Real.pi * Complex.I * (ζ + ((τ : ℂ) + 1) / 2))) =
      (1 - Complex.exp (2 * Real.pi * Complex.I * (k + 1) * (τ : ℂ))) *
        (1 - Complex.exp (2 * Real.pi * Complex.I * (k + 1) * (τ : ℂ) +
          2 * Real.pi * Complex.I * ζ)) *
        (1 - Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (τ : ℂ) -
          2 * Real.pi * Complex.I * ζ)) := by
    intro k
    have ha1 : Real.pi * Complex.I * (2 * k + 1) * (τ : ℂ) +
        2 * Real.pi * Complex.I * (ζ + ((τ : ℂ) + 1) / 2) =
        (2 * Real.pi * Complex.I * (k + 1) * (τ : ℂ) + 2 * Real.pi * Complex.I * ζ) +
          Real.pi * Complex.I := by ring
    have ha2 : Real.pi * Complex.I * (2 * k + 1) * (τ : ℂ) -
        2 * Real.pi * Complex.I * (ζ + ((τ : ℂ) + 1) / 2) =
        (2 * Real.pi * Complex.I * (k : ℂ) * (τ : ℂ) - 2 * Real.pi * Complex.I * ζ) -
          Real.pi * Complex.I := by ring
    rw [ha1, ha2, Complex.exp_add, Complex.exp_sub, Complex.exp_pi_mul_I]
    ring
  simp_rw [hshift]
  let q := Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ))
  let w := Complex.exp (2 * Real.pi * Complex.I * ζ)
  have hq : ‖q‖ < 1 := by
    rw [Complex.norm_exp]
    have hre : (2 * Real.pi * Complex.I * (τ : ℂ)).re = -2 * Real.pi * τ.im := by simp
    rw [hre, Real.exp_lt_one_iff]
    nlinarith [Real.pi_pos, τ.im_pos]
  have hmA : Multipliable (fun k : ℕ ↦ 1 - q ^ (k + 1)) := ModularForm.multipliable_one_sub_pow hq
  have hmB : Multipliable (fun k : ℕ ↦ 1 - q ^ (k + 1) * w) := by
    have hsub : (fun k : ℕ ↦ 1 - q ^ (k + 1) * w) = fun k : ℕ ↦ 1 + (-q ^ (k + 1) * w) := by
      ext k; ring
    rw [hsub]
    apply multipliable_one_add_of_summable
    have hgeom : Summable (fun k : ℕ ↦ ‖q‖ ^ (k + 1)) :=
      (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (norm_nonneg q) hq)
    have hfun : (fun k : ℕ ↦ ‖-q ^ (k + 1) * w‖) = fun k : ℕ ↦ ‖q‖ ^ (k + 1) * ‖w‖ := by
      ext k; rw [norm_mul, norm_neg, norm_pow]
    rw [hfun]
    exact hgeom.mul_right ‖w‖
  have hmC : Multipliable (fun k : ℕ ↦ 1 - q ^ k * w⁻¹) := by
    have hsub : (fun k : ℕ ↦ 1 - q ^ k * w⁻¹) = fun k : ℕ ↦ 1 + (-q ^ k * w⁻¹) := by
      ext k; ring
    rw [hsub]
    apply multipliable_one_add_of_summable
    have hgeom : Summable (fun k : ℕ ↦ ‖q‖ ^ k) :=
      summable_geometric_of_lt_one (norm_nonneg q) hq
    have hfun : (fun k : ℕ ↦ ‖-q ^ k * w⁻¹‖) = fun k : ℕ ↦ ‖q‖ ^ k * ‖w⁻¹‖ := by
      ext k; rw [norm_mul, norm_neg, norm_pow]
    rw [hfun]
    exact hgeom.mul_right ‖w⁻¹‖
  have hmC' : Multipliable (fun k : ℕ ↦ 1 - q ^ (k + 1) * w⁻¹) := by
    have hsub : (fun k : ℕ ↦ 1 - q ^ (k + 1) * w⁻¹) = fun k : ℕ ↦ 1 + (-q ^ (k + 1) * w⁻¹) := by
      ext k; ring
    rw [hsub]
    apply multipliable_one_add_of_summable
    have hgeom : Summable (fun k : ℕ ↦ ‖q‖ ^ (k + 1)) :=
      (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (norm_nonneg q) hq)
    have hfun : (fun k : ℕ ↦ ‖-q ^ (k + 1) * w⁻¹‖) = fun k : ℕ ↦ ‖q‖ ^ (k + 1) * ‖w⁻¹‖ := by
      ext k; rw [norm_mul, norm_neg, norm_pow]
    rw [hfun]
    exact hgeom.mul_right ‖w⁻¹‖
  have hrewrite : (∏' k : ℕ,
      (1 - Complex.exp (2 * Real.pi * Complex.I * (k + 1) * (τ : ℂ))) *
        (1 - Complex.exp (2 * Real.pi * Complex.I * (k + 1) * (τ : ℂ) +
          2 * Real.pi * Complex.I * ζ)) *
        (1 - Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (τ : ℂ) -
          2 * Real.pi * Complex.I * ζ))) =
      (∏' k : ℕ, (1 - q ^ (k + 1))) * (∏' k : ℕ, (1 - q ^ (k + 1) * w)) *
        (∏' k : ℕ, (1 - q ^ k * w⁻¹)) := by
    have hterm : (fun k : ℕ ↦
        (1 - Complex.exp (2 * Real.pi * Complex.I * (k + 1) * (τ : ℂ))) *
          (1 - Complex.exp (2 * Real.pi * Complex.I * (k + 1) * (τ : ℂ) +
            2 * Real.pi * Complex.I * ζ)) *
          (1 - Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (τ : ℂ) -
            2 * Real.pi * Complex.I * ζ))) =
        fun k : ℕ ↦ (1 - q ^ (k + 1)) * (1 - q ^ (k + 1) * w) * (1 - q ^ k * w⁻¹) := by
      ext k
      simp only [q, w, ← Complex.exp_nat_mul, ← Complex.exp_neg, ← Complex.exp_add]
      refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_
      · congr 1; congr 1; push_cast; ring
      · congr 1; congr 1; push_cast; ring
      · congr 1; congr 1; ring
    rw [hterm, (hmA.mul hmB).tprod_mul hmC, hmA.tprod_mul hmB]
  rw [hrewrite, multipliable_tprod_eq_mul_tprod_succ hmC hmC']
  simp only [pow_zero, one_mul]
  have hrewrite2 : (∏' k : ℕ,
      (1 - Complex.exp (2 * Real.pi * Complex.I * (k + 1) * (τ : ℂ))) *
        (1 - Complex.exp (2 * Real.pi * Complex.I * (k + 1) * (τ : ℂ) +
          2 * Real.pi * Complex.I * ζ)) *
        (1 - Complex.exp (2 * Real.pi * Complex.I * (k + 1) * (τ : ℂ) -
          2 * Real.pi * Complex.I * ζ))) =
      (∏' k : ℕ, (1 - q ^ (k + 1))) * (∏' k : ℕ, (1 - q ^ (k + 1) * w)) *
        (∏' k : ℕ, (1 - q ^ (k + 1) * w⁻¹)) := by
    have hterm : (fun k : ℕ ↦
        (1 - Complex.exp (2 * Real.pi * Complex.I * (k + 1) * (τ : ℂ))) *
          (1 - Complex.exp (2 * Real.pi * Complex.I * (k + 1) * (τ : ℂ) +
            2 * Real.pi * Complex.I * ζ)) *
          (1 - Complex.exp (2 * Real.pi * Complex.I * (k + 1) * (τ : ℂ) -
            2 * Real.pi * Complex.I * ζ))) =
        fun k : ℕ ↦ (1 - q ^ (k + 1)) * (1 - q ^ (k + 1) * w) * (1 - q ^ (k + 1) * w⁻¹) := by
      ext k
      simp only [q, w, ← Complex.exp_nat_mul, ← Complex.exp_neg, ← Complex.exp_add]
      refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_
      · congr 1; congr 1; push_cast; ring
      · congr 1; congr 1; push_cast; ring
      · congr 1; congr 1; push_cast; ring
    rw [hterm, (hmA.mul hmB).tprod_mul hmC', hmA.tprod_mul hmB]
  rw [hrewrite2]
  have hw_inv : w⁻¹ = Complex.exp (-2 * Real.pi * Complex.I * ζ) := by
    simp only [w, ← Complex.exp_neg]; congr 1; ring
  rw [hw_inv]
  ring

/-- Away from the period lattice $\Gamma_\tau = \mathbb{Z} + \tau\mathbb{Z}$,
$\vartheta_1(\zeta \mid \tau) \ne 0$. -/
theorem jacobiTheta1_ne_zero_of_not_mem_lattice {ζ : ℂ} {τ : ℍ}
    (hlat : ∀ m n : ℤ, ζ ≠ (m : ℂ) + (n : ℂ) * (τ : ℂ)) :
    jacobiTheta1 ζ τ ≠ 0 := by
  rw [jacobiTheta1_eq_tprod]
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
    (Complex.exp_ne_zero _)) ?_) ?_
  · rw [sub_ne_zero]
    intro h
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp h.symm
    have hζ : ζ = ((-m : ℤ) : ℂ) + (0 : ℤ) * (τ : ℂ) := by
      have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      apply mul_left_cancel₀ hpi
      simp only [Int.cast_neg, Int.cast_zero, zero_mul, add_zero]
      linear_combination -hm
    exact hlat (-m) 0 hζ
  · have hprod_eq : (∏' k : ℕ,
        (1 - Complex.exp (2 * Real.pi * Complex.I * (k + 1) * (τ : ℂ))) *
          (1 - Complex.exp (2 * Real.pi * Complex.I * (k + 1) * (τ : ℂ) +
            2 * Real.pi * Complex.I * ζ)) *
          (1 - Complex.exp (2 * Real.pi * Complex.I * (k + 1) * (τ : ℂ) -
            2 * Real.pi * Complex.I * ζ))) =
        ∏' k : ℕ, (1 +
          ((1 - Complex.exp (2 * Real.pi * Complex.I * (k + 1) * (τ : ℂ))) *
            (1 - Complex.exp (2 * Real.pi * Complex.I * (k + 1) * (τ : ℂ) +
              2 * Real.pi * Complex.I * ζ)) *
            (1 - Complex.exp (2 * Real.pi * Complex.I * (k + 1) * (τ : ℂ) -
              2 * Real.pi * Complex.I * ζ)) - 1)) := by
      congr 1 with k
      ring
    rw [hprod_eq]
    refine tprod_one_add_ne_zero_of_summable
      (f := fun k : ℕ ↦
        (1 - Complex.exp (2 * Real.pi * Complex.I * (k + 1) * (τ : ℂ))) *
          (1 - Complex.exp (2 * Real.pi * Complex.I * (k + 1) * (τ : ℂ) +
            2 * Real.pi * Complex.I * ζ)) *
          (1 - Complex.exp (2 * Real.pi * Complex.I * (k + 1) * (τ : ℂ) -
            2 * Real.pi * Complex.I * ζ)) - 1) ?_ ?_
    · intro k
      rw [add_sub_cancel]
      refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
      · rw [sub_ne_zero]
        intro h
        have h1 : ‖Complex.exp (2 * Real.pi * Complex.I * (k + 1) * (τ : ℂ))‖ = 1 := by
          rw [← h, norm_one]
        rw [Complex.norm_exp] at h1
        have hre : (2 * Real.pi * Complex.I * (k + 1) * (τ : ℂ)).re =
            -2 * Real.pi * (k + 1) * τ.im := by simp
        rw [hre, Real.exp_eq_one_iff] at h1
        have hpos : (0 : ℝ) < 2 * Real.pi * ((k : ℝ) + 1) * τ.im := by positivity
        linarith
      · rw [sub_ne_zero]
        intro h
        obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp h.symm
        have hζ : ζ = (m : ℤ) + ((-(k + 1 : ℕ) : ℤ) : ℂ) * (τ : ℂ) := by
          have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
            simp [Real.pi_ne_zero, Complex.I_ne_zero]
          apply mul_left_cancel₀ hpi
          push_cast at hm ⊢
          linear_combination hm
        exact hlat m (-(k + 1 : ℕ)) hζ
      · rw [sub_ne_zero]
        intro h
        obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp h.symm
        have hζ : ζ = ((-m : ℤ) : ℂ) + ((k + 1 : ℕ) : ℤ) * (τ : ℂ) := by
          have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
            simp [Real.pi_ne_zero, Complex.I_ne_zero]
          apply mul_left_cancel₀ hpi
          push_cast at hm ⊢
          linear_combination -hm
        exact hlat (-m) (k + 1 : ℕ) hζ
    · let q := Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ))
      let w := Complex.exp (2 * Real.pi * Complex.I * ζ)
      have hq : ‖q‖ < 1 := by
        rw [Complex.norm_exp]
        have hre : (2 * Real.pi * Complex.I * (τ : ℂ)).re = -2 * Real.pi * τ.im := by simp
        rw [hre, Real.exp_lt_one_iff]
        nlinarith [Real.pi_pos, τ.im_pos]
      have hgeom : Summable (fun k : ℕ ↦ ‖q‖ ^ (k + 1)) :=
        (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (norm_nonneg _) hq)
      have hbound : Summable
          (fun k : ℕ ↦ ((1 + ‖w‖ + ‖w⁻¹‖) + (‖w‖ + ‖w⁻¹‖ + 1) + ‖w‖ * ‖w⁻¹‖) * ‖q‖ ^ (k + 1)) :=
        hgeom.mul_left _
      refine hbound.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_
      have hfac : (1 - Complex.exp (2 * Real.pi * Complex.I * (k + 1) * (τ : ℂ))) *
          (1 - Complex.exp (2 * Real.pi * Complex.I * (k + 1) * (τ : ℂ) +
            2 * Real.pi * Complex.I * ζ)) *
          (1 - Complex.exp (2 * Real.pi * Complex.I * (k + 1) * (τ : ℂ) -
            2 * Real.pi * Complex.I * ζ)) - 1 =
          q ^ (k + 1) * (-(1 + w + w⁻¹) + q ^ (k + 1) * (w + w⁻¹ + 1) -
            q ^ (k + 1) * q ^ (k + 1) * (w * w⁻¹)) := by
        have h1 : Complex.exp (2 * Real.pi * Complex.I * (k + 1) * (τ : ℂ)) = q ^ (k + 1) := by
          simp only [q, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
        have h2 : Complex.exp (2 * Real.pi * Complex.I * (k + 1) * (τ : ℂ) +
            2 * Real.pi * Complex.I * ζ) = q ^ (k + 1) * w := by
          simp only [q, w, ← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1; push_cast; ring
        have h3 : Complex.exp (2 * Real.pi * Complex.I * (k + 1) * (τ : ℂ) -
            2 * Real.pi * Complex.I * ζ) = q ^ (k + 1) * w⁻¹ := by
          simp only [q, w, ← Complex.exp_nat_mul, ← Complex.exp_neg, ← Complex.exp_add]
          congr 1; push_cast; ring
        rw [h1, h2, h3]
        set Q := q ^ (k + 1)
        have hw1 : w * w⁻¹ = 1 := mul_inv_cancel₀ (Complex.exp_ne_zero _)
        calc (1 - Q) * (1 - Q * w) * (1 - Q * w⁻¹) - 1
          _ = Q * (-(1 + w + w⁻¹) + Q * (w + w⁻¹ + 1) - Q * Q * (w * w⁻¹)) +
                Q ^ 2 * (w * w⁻¹ - 1) := by ring
          _ = Q * (-(1 + w + w⁻¹) + Q * (w + w⁻¹ + 1) - Q * Q * (w * w⁻¹)) := by
            rw [hw1]; ring
      rw [hfac, norm_mul, norm_pow, mul_comm]
      have hq_le : ‖q‖ ^ (k + 1) ≤ 1 := pow_le_one₀ (norm_nonneg _) hq.le
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      calc ‖-(1 + w + w⁻¹) + q ^ (k + 1) * (w + w⁻¹ + 1) -
            q ^ (k + 1) * q ^ (k + 1) * (w * w⁻¹)‖
        _ ≤ ‖-(1 + w + w⁻¹) + q ^ (k + 1) * (w + w⁻¹ + 1)‖ +
              ‖q ^ (k + 1) * q ^ (k + 1) * (w * w⁻¹)‖ := norm_sub_le _ _
        _ ≤ (‖-(1 + w + w⁻¹)‖ + ‖q ^ (k + 1) * (w + w⁻¹ + 1)‖) +
              ‖q ^ (k + 1) * q ^ (k + 1) * (w * w⁻¹)‖ := by gcongr; exact norm_add_le _ _
        _ ≤ (1 + ‖w‖ + ‖w⁻¹‖) + 1 * (‖w‖ + ‖w⁻¹‖ + 1) + 1 * 1 * (‖w‖ * ‖w⁻¹‖) := by
          rw [norm_neg]
          have hn1 : ‖1 + w + w⁻¹‖ ≤ 1 + ‖w‖ + ‖w⁻¹‖ :=
            (norm_add_le _ _).trans (by gcongr; exact (norm_add_le _ _).trans (by simp))
          have hn2 : ‖q ^ (k + 1) * (w + w⁻¹ + 1)‖ ≤ 1 * (‖w‖ + ‖w⁻¹‖ + 1) := by
            rw [norm_mul, norm_pow]
            refine mul_le_mul hq_le ?_ (norm_nonneg _) zero_le_one
            refine (norm_add_le _ _).trans ?_
            gcongr
            · exact norm_add_le _ _
            · simp
          have hn3 : ‖q ^ (k + 1) * q ^ (k + 1) * (w * w⁻¹)‖ ≤ 1 * 1 * (‖w‖ * ‖w⁻¹‖) := by
            rw [norm_mul, norm_mul, norm_pow, norm_mul]
            exact mul_le_mul (mul_le_mul hq_le hq_le (by positivity) zero_le_one) le_rfl
              (by positivity) (by norm_num)
          linarith
        _ = (1 + ‖w‖ + ‖w⁻¹‖) + (‖w‖ + ‖w⁻¹‖ + 1) + ‖w‖ * ‖w⁻¹‖ := by ring

end Papers.arxiv_2608_16501
