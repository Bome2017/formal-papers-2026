module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu-Xuan Zhang, Jing-Ling Chen, "The Quantum
   Hamming Bound in Arbitrary Local Dimension", arXiv:2606.22538,
   https://arxiv.org/abs/2606.22538. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_22538.Defs

import Mathlib.Analysis.Real.Sqrt
import Papers.arxiv_2606_22538.NodeEdgeBounds

/-!
# Qutrit Bridge Split-Bucket Separation Certificates (`arXiv:2606.22538`)

This module proves the generic one-variable split-charging reduction
`bridge_split_ratio_of_bucket` together with the 20 exact nonnegative homogeneous polynomial
certificates (10 buckets across the two sub-intervals `R2: 1 ≤ t / r ≤ 10 / 3` and
`R3b: max(3 / 5, 1 - a_hi) ≤ t / r ≤ 1`) certifying
`c_t^{(9)}(n, r + 1) / c_t^{(9)}(n, r) ≤ v(t, r)^2` for every separation `r ≥ 3` (`r ≠ 4, 9`) in
the qutrit bridge window (`72 * t < 17 * n`).

## Main results

* `Papers.arxiv_2606_22538.bridge_split_ratio_of_bucket`
* The 20 bucket certificates `bridge_split_R2_*` and `bridge_split_R3b_*`
-/

public section

namespace Papers.arxiv_2606_22538

section GenericBucket

private lemma bucket_algebra_core {v thm_ub th0_ub f_edge eta_c phi_c γ δ β edgeW η₀ : ℝ}
    {OmV2 Dv Ntm Dtm Nt0 Dt0 A1 B1 D0_1 B2 D0_2 : ℝ}
    (h1mv2 : 0 < 1 - v ^ 2) (h1mthm : 0 < 1 - thm_ub) (hf_nn : 0 ≤ f_edge)
    (hNt0_p : 0 ≤ Nt0) (hDv_p : 0 < Dv) (hDtm_p : 0 < Dtm) (hDt0_p : 0 < Dt0)
    (hδ_nn : 0 ≤ 1 + δ) (hβ_eq : β = max edgeW (edgeW / 2 + η₀))
    (hedge_le : edgeW ≤ Real.sqrt (f_edge * th0_ub)) (hη0_le : η₀ ≤ eta_c)
    (h1pδ : 1 + δ ≤ (1 - thm_ub + 9 * (th0_ub + phi_c)) / (1 - thm_ub))
    (hγ_le_of : ∀ B : ℝ, β ≤ B → 0 ≤ B →
      γ ≤ 2 * (th0_ub + phi_c + B) / (1 - thm_ub))
    (hv_eq : 1 - v ^ 2 = OmV2 / Dv ^ 2) (hthm_eq : thm_ub = Ntm / Dtm)
    (hth0_eq : th0_ub = Nt0 / Dt0) (heta_nn : 0 ≤ eta_c) (hphi_nn : 0 ≤ phi_c)
    (hth0_nn : 0 ≤ th0_ub)
    (hA1 : A1 = (Dtm - Ntm) * Dt0 + 9 * Dtm * (Nt0 + phi_c * Dt0))
    (hB1 : B1 = (Dtm - Ntm) * Dt0 + 2 * Dtm * (Nt0 + phi_c * Dt0))
    (hD01_eq : D0_1 = (Dtm - Ntm) ^ 2 * Dv ^ 2 * Dt0 ^ 2 - OmV2 * B1 * A1)
    (hB2 : B2 = (Dtm - Ntm) * Dt0 + 2 * Dtm * (Nt0 + (phi_c + eta_c) * Dt0))
    (hD02_eq : D0_2 = (Dtm - Ntm) ^ 2 * Dv ^ 2 * Dt0 ^ 2 - OmV2 * B2 * A1)
    (hD0_1 : 0 ≤ D0_1) (hSq_1 : 0 ≤ D0_1 ^ 2 - (OmV2 * A1 * 2 * Dtm) ^ 2 * f_edge * Nt0 * Dt0)
    (hD0_2 : 0 ≤ D0_2) (hSq_2 : 0 ≤ D0_2 ^ 2 - (OmV2 * A1 * Dtm) ^ 2 * f_edge * Nt0 * Dt0) :
    (1 - v ^ 2) * ((1 + γ) * (1 + δ)) ≤ 1 := by
  have h1mthm_sq : 0 < (1 - thm_ub) ^ 2 := sq_pos_of_pos h1mthm
  have hsqrt_eq : Real.sqrt (f_edge * th0_ub) = Real.sqrt (f_edge * Nt0 * Dt0) / Dt0 := by
    rw [hth0_eq, ← mul_div_assoc, Real.sqrt_div (by positivity), eq_div_iff hDt0_p.ne',
      div_mul_eq_mul_div, div_eq_iff (Real.sqrt_pos.mpr hDt0_p).ne',
      Real.sqrt_mul (by positivity : 0 ≤ f_edge * Nt0), mul_assoc, Real.mul_self_sqrt hDt0_p.le]
  have hden_p : 0 < Dv ^ 2 * Dtm ^ 2 * Dt0 ^ 2 := by positivity
  rcases le_total (edgeW / 2 + η₀) edgeW with hbr | hbr
  · have hβ_le : β ≤ Real.sqrt (f_edge * th0_ub) := by
      rw [hβ_eq, max_eq_left hbr]; exact hedge_le
    have hγ_le := hγ_le_of (Real.sqrt (f_edge * th0_ub)) hβ_le (Real.sqrt_nonneg _)
    have h1pγ : 1 + γ ≤ (1 - thm_ub + 2 * (th0_ub + phi_c) + 2 * Real.sqrt (f_edge * th0_ub)) /
        (1 - thm_ub) := by
      have heq : 1 + 2 * (th0_ub + phi_c + Real.sqrt (f_edge * th0_ub)) / (1 - thm_ub) =
          (1 - thm_ub + 2 * (th0_ub + phi_c) + 2 * Real.sqrt (f_edge * th0_ub)) / (1 - thm_ub) := by
        field_simp [h1mthm.ne']; ring
      linarith only [hγ_le, heq]
    have hrad : OmV2 * A1 * 2 * Dtm * Real.sqrt (f_edge * Nt0 * Dt0) ≤ D0_1 := by
      have hsq' : (OmV2 * A1 * 2 * Dtm * Real.sqrt (f_edge * Nt0 * Dt0)) ^ 2 ≤ D0_1 ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]; linarith only [hSq_1]
      nlinarith only [hD0_1, hsq',
        sq_nonneg (D0_1 - OmV2 * A1 * 2 * Dtm * Real.sqrt (f_edge * Nt0 * Dt0))]
    have hcore : (1 - v ^ 2) * ((1 - thm_ub + 2 * (th0_ub + phi_c) +
        2 * Real.sqrt (f_edge * th0_ub)) * (1 - thm_ub + 9 * (th0_ub + phi_c))) ≤
        (1 - thm_ub) ^ 2 := by
      have hdiff : (1 - v ^ 2) * ((1 - thm_ub + 2 * (th0_ub + phi_c) +
            2 * Real.sqrt (f_edge * th0_ub)) * (1 - thm_ub + 9 * (th0_ub + phi_c))) -
          (1 - thm_ub) ^ 2 =
          (OmV2 * A1 * 2 * Dtm * Real.sqrt (f_edge * Nt0 * Dt0) - D0_1) /
            (Dv ^ 2 * Dtm ^ 2 * Dt0 ^ 2) := by
        rw [hv_eq, hthm_eq, hsqrt_eq, hth0_eq, hD01_eq, hA1, hB1]
        field_simp [hDv_p.ne', hDtm_p.ne', hDt0_p.ne']; ring
      have hnp : (OmV2 * A1 * 2 * Dtm * Real.sqrt (f_edge * Nt0 * Dt0) - D0_1) /
          (Dv ^ 2 * Dtm ^ 2 * Dt0 ^ 2) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith only [hrad]) hden_p.le
      linarith only [hdiff, hnp]
    have hmul := mul_le_mul h1pγ h1pδ hδ_nn (by positivity)
    calc (1 - v ^ 2) * ((1 + γ) * (1 + δ))
        ≤ (1 - v ^ 2) * (((1 - thm_ub + 2 * (th0_ub + phi_c) +
            2 * Real.sqrt (f_edge * th0_ub)) / (1 - thm_ub)) *
            ((1 - thm_ub + 9 * (th0_ub + phi_c)) / (1 - thm_ub))) :=
          mul_le_mul_of_nonneg_left hmul h1mv2.le
      _ = (1 - v ^ 2) * ((1 - thm_ub + 2 * (th0_ub + phi_c) +
            2 * Real.sqrt (f_edge * th0_ub)) * (1 - thm_ub + 9 * (th0_ub + phi_c))) /
            (1 - thm_ub) ^ 2 := by rw [div_mul_div_comm, ← sq, ← mul_div_assoc]
      _ ≤ (1 - thm_ub) ^ 2 / (1 - thm_ub) ^ 2 := div_le_div_of_nonneg_right hcore h1mthm_sq.le
      _ = 1 := div_self h1mthm_sq.ne'
  · have hβ_le : β ≤ Real.sqrt (f_edge * th0_ub) / 2 + eta_c := by
      rw [hβ_eq, max_eq_right hbr]; linarith only [hedge_le, hη0_le]
    have hγ_le := hγ_le_of (Real.sqrt (f_edge * th0_ub) / 2 + eta_c) hβ_le (by positivity)
    have h1pγ : 1 + γ ≤ (1 - thm_ub + 2 * (th0_ub + phi_c + eta_c) +
        Real.sqrt (f_edge * th0_ub)) / (1 - thm_ub) := by
      have heq : 1 + 2 * (th0_ub + phi_c + (Real.sqrt (f_edge * th0_ub) / 2 + eta_c)) /
          (1 - thm_ub) =
          (1 - thm_ub + 2 * (th0_ub + phi_c + eta_c) + Real.sqrt (f_edge * th0_ub)) /
            (1 - thm_ub) := by
        field_simp [h1mthm.ne']; ring
      linarith only [hγ_le, heq]
    have hrad : OmV2 * A1 * Dtm * Real.sqrt (f_edge * Nt0 * Dt0) ≤ D0_2 := by
      have hsq' : (OmV2 * A1 * Dtm * Real.sqrt (f_edge * Nt0 * Dt0)) ^ 2 ≤ D0_2 ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]; linarith only [hSq_2]
      nlinarith only [hD0_2, hsq',
        sq_nonneg (D0_2 - OmV2 * A1 * Dtm * Real.sqrt (f_edge * Nt0 * Dt0))]
    have hcore : (1 - v ^ 2) * ((1 - thm_ub + 2 * (th0_ub + phi_c + eta_c) +
        Real.sqrt (f_edge * th0_ub)) * (1 - thm_ub + 9 * (th0_ub + phi_c))) ≤
        (1 - thm_ub) ^ 2 := by
      have hdiff : (1 - v ^ 2) * ((1 - thm_ub + 2 * (th0_ub + phi_c + eta_c) +
            Real.sqrt (f_edge * th0_ub)) * (1 - thm_ub + 9 * (th0_ub + phi_c))) -
          (1 - thm_ub) ^ 2 =
          (OmV2 * A1 * Dtm * Real.sqrt (f_edge * Nt0 * Dt0) - D0_2) /
            (Dv ^ 2 * Dtm ^ 2 * Dt0 ^ 2) := by
        rw [hv_eq, hthm_eq, hsqrt_eq, hth0_eq, hD02_eq, hA1, hB2]
        field_simp [hDv_p.ne', hDtm_p.ne', hDt0_p.ne']; ring
      have hnp : (OmV2 * A1 * Dtm * Real.sqrt (f_edge * Nt0 * Dt0) - D0_2) /
          (Dv ^ 2 * Dtm ^ 2 * Dt0 ^ 2) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith only [hrad]) hden_p.le
      linarith only [hdiff, hnp]
    have hmul := mul_le_mul h1pγ h1pδ hδ_nn (by positivity)
    calc (1 - v ^ 2) * ((1 + γ) * (1 + δ))
        ≤ (1 - v ^ 2) * (((1 - thm_ub + 2 * (th0_ub + phi_c + eta_c) +
            Real.sqrt (f_edge * th0_ub)) / (1 - thm_ub)) *
            ((1 - thm_ub + 9 * (th0_ub + phi_c)) / (1 - thm_ub))) :=
          mul_le_mul_of_nonneg_left hmul h1mv2.le
      _ = (1 - v ^ 2) * ((1 - thm_ub + 2 * (th0_ub + phi_c + eta_c) +
            Real.sqrt (f_edge * th0_ub)) * (1 - thm_ub + 9 * (th0_ub + phi_c))) /
            (1 - thm_ub) ^ 2 := by rw [div_mul_div_comm, ← sq, ← mul_div_assoc]
      _ ≤ (1 - thm_ub) ^ 2 / (1 - thm_ub) ^ 2 := div_le_div_of_nonneg_right hcore h1mthm_sq.le
      _ = 1 := div_self h1mthm_sq.ne'

/-- Homogeneous 4-tuple positivity certificate for a split-bucket separation step
with anchor slope `ah_n / ah_d`, interval `[xlo_n / xlo_d, xhi_n / xhi_d]`, Riccati linear
parameters `(av, bv, cv, dv)`, and constants `(f_edge, eta_c, phi_c)`. -/
@[expose] def BucketCert (ah_n ah_d xlo_n xlo_d xhi_n xhi_d
    av bv cv dv f_edge eta_c phi_c p q : ℝ) : Prop :=
  let Dx := xlo_d * xhi_d * (p + q)
  let Nx := xlo_n * xhi_d * p + xhi_n * xlo_d * q
  let Nv := av * Nx - bv * Dx
  let Dv := cv * Nx - dv * Dx
  let OmV2 := Dv ^ 2 - Nv ^ 2
  let Ntm := 17 * (2 * Nx - Dx)
  let Dtm := 8 * (110 * Nx - 17 * Dx)
  let Nt0 := 17 * (ah_d * Nx + (ah_n - ah_d) * Dx)
  let Dt0 := 8 * (55 * ah_d * Nx - 17 * ah_n * Dx)
  let A1 := (Dtm - Ntm) * Dt0 + 9 * Dtm * (Nt0 + phi_c * Dt0)
  let B1 := (Dtm - Ntm) * Dt0 + 2 * Dtm * (Nt0 + phi_c * Dt0)
  let D0_1 := (Dtm - Ntm) ^ 2 * Dv ^ 2 * Dt0 ^ 2 - OmV2 * B1 * A1
  let Sq_1 := D0_1 ^ 2 - (OmV2 * A1 * 2 * Dtm) ^ 2 * f_edge * Nt0 * Dt0
  let B2 := (Dtm - Ntm) * Dt0 + 2 * Dtm * (Nt0 + (phi_c + eta_c) * Dt0)
  let D0_2 := (Dtm - Ntm) ^ 2 * Dv ^ 2 * Dt0 ^ 2 - OmV2 * B2 * A1
  let Sq_2 := D0_2 ^ 2 - (OmV2 * A1 * Dtm) ^ 2 * f_edge * Nt0 * Dt0
  0 ≤ D0_1 ∧ 0 ≤ Sq_1 ∧ 0 ≤ D0_2 ∧ 0 ≤ Sq_2

/-- Explicit algebraic characterization of `BucketCert`. -/
theorem bucketCert_iff (ah_n ah_d xlo_n xlo_d xhi_n xhi_d
    av bv cv dv f_edge eta_c phi_c p q : ℝ) :
    BucketCert ah_n ah_d xlo_n xlo_d xhi_n xhi_d av bv cv dv f_edge eta_c phi_c p q ↔
      let Dx := xlo_d * xhi_d * (p + q)
      let Nx := xlo_n * xhi_d * p + xhi_n * xlo_d * q
      let Nv := av * Nx - bv * Dx
      let Dv := cv * Nx - dv * Dx
      let OmV2 := Dv ^ 2 - Nv ^ 2
      let Ntm := 17 * (2 * Nx - Dx)
      let Dtm := 8 * (110 * Nx - 17 * Dx)
      let Nt0 := 17 * (ah_d * Nx + (ah_n - ah_d) * Dx)
      let Dt0 := 8 * (55 * ah_d * Nx - 17 * ah_n * Dx)
      let A1 := (Dtm - Ntm) * Dt0 + 9 * Dtm * (Nt0 + phi_c * Dt0)
      let B1 := (Dtm - Ntm) * Dt0 + 2 * Dtm * (Nt0 + phi_c * Dt0)
      let D0_1 := (Dtm - Ntm) ^ 2 * Dv ^ 2 * Dt0 ^ 2 - OmV2 * B1 * A1
      let Sq_1 := D0_1 ^ 2 - (OmV2 * A1 * 2 * Dtm) ^ 2 * f_edge * Nt0 * Dt0
      let B2 := (Dtm - Ntm) * Dt0 + 2 * Dtm * (Nt0 + (phi_c + eta_c) * Dt0)
      let D0_2 := (Dtm - Ntm) ^ 2 * Dv ^ 2 * Dt0 ^ 2 - OmV2 * B2 * A1
      let Sq_2 := D0_2 ^ 2 - (OmV2 * A1 * Dtm) ^ 2 * f_edge * Nt0 * Dt0
      0 ≤ D0_1 ∧ 0 ≤ Sq_1 ∧ 0 ≤ D0_2 ∧ 0 ≤ Sq_2 :=
  Iff.rfl

/-- Generic one-variable split-charging certificate in the qutrit bridge window (`72 * t < 17 * n`):
reduces `twoBallInter 9 n t (r + 1) / twoBallInter 9 n t r ≤ ((av*t - bv*r)/(cv*t - dv*r))^2` to
four homogeneous polynomial nonnegativity inequalities in `(p, q) ≥ 0`. -/
theorem bridge_split_ratio_of_bucket
    {n t r a₀ ah_n ah_d xlo_n xlo_d xhi_n xhi_d : ℕ}
    {f_edge eta_c phi_c av bv cv dv : ℝ}
    (ht : 2 ≤ t) (hr2 : 2 ≤ r) (hrt : r < 2 * t) (hbridge : 72 * t < 17 * n)
    (ha0_hi : 2 * a₀ ≤ r)
    (hah_d : 0 < ah_d) (hah_lt : ah_n < ah_d) (ha0_rat : ah_d * a₀ ≤ ah_n * r)
    (hxlo_d : 0 < xlo_d) (hxhi_d : 0 < xhi_d) (hx_lt : xlo_n * xhi_d < xhi_n * xlo_d)
    (hxlo : xlo_n * r ≤ xlo_d * t) (hxhi : xhi_d * t ≤ xhi_n * r)
    (ht0_nn : (ah_d - ah_n) * r ≤ ah_d * t)
    (hf_nn : 0 ≤ f_edge)
    (hf_le : ((r - 2 * a₀ + 2 : ℕ) : ℝ) / ((r - 2 * a₀ + 1 : ℕ) : ℝ) ≤ f_edge)
    (heta_nn : 0 ≤ eta_c)
    (heta_le : ((r - 2 * a₀ : ℕ) : ℝ) / (((a₀ + 1 : ℕ) : ℝ) * 7) ≤ eta_c)
    (hphi_nn : 0 ≤ phi_c)
    (hphi_le : ((r - 2 * a₀ : ℕ) : ℝ) * ((r - 2 * a₀ - 1 : ℕ) : ℝ) /
      ((((a₀ + 1 : ℕ) : ℝ) ^ 2) * 49) ≤ phi_c)
    (hNv_pos : 0 < av * (t : ℝ) - bv * (r : ℝ))
    (hDv_pos : 0 < cv * (t : ℝ) - dv * (r : ℝ))
    (hv_lt1 : av * (t : ℝ) - bv * (r : ℝ) < cv * (t : ℝ) - dv * (r : ℝ))
    (hcerts : ∀ p q : ℝ, 0 ≤ p → 0 ≤ q →
      BucketCert (ah_n : ℝ) (ah_d : ℝ) (xlo_n : ℝ) (xlo_d : ℝ) (xhi_n : ℝ) (xhi_d : ℝ)
        av bv cv dv f_edge eta_c phi_c p q) :
    0 < (twoBallInter 9 n t r : ℝ) ∧
      (twoBallInter 9 n t (r + 1) : ℝ) / (twoBallInter 9 n t r : ℝ) ≤
        ((av * (t : ℝ) - bv * (r : ℝ)) / (cv * (t : ℝ) - dv * (r : ℝ))) ^ 2 := by
  have hbridge_R : 72 * (t : ℝ) < 17 * (n : ℝ) := by exact_mod_cast hbridge
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hrt_R : (r : ℝ) < 2 * (t : ℝ) := by exact_mod_cast hrt
  have hah_d_pos : (0 : ℝ) < (ah_d : ℝ) := Nat.cast_pos.mpr hah_d
  have ha0_R : (ah_d : ℝ) * (a₀ : ℝ) ≤ (ah_n : ℝ) * (r : ℝ) := by exact_mod_cast ha0_rat
  -- Bound `θmax ≤ thm_ub`
  set kmax : ℕ := t - (r + 1) / 2
  set θmax : ℝ := (kmax : ℝ) / (((n - 1 - r - kmax + 1 : ℕ) : ℝ) * ((9 : ℝ) - 1))
  set thm_ub : ℝ := 17 * (2 * (t : ℝ) - (r : ℝ)) / (8 * (110 * (t : ℝ) - 17 * (r : ℝ)))
  have hDtm_pos : 0 < 8 * (110 * (t : ℝ) - 17 * (r : ℝ)) := by linarith
  have hθmax_le : θmax ≤ thm_ub := by
    have hden1 : (0 : ℝ) < ((n - 1 - r - kmax + 1 : ℕ) : ℝ) * ((9 : ℝ) - 1) :=
      mul_pos (Nat.cast_pos.mpr (by dsimp [kmax]; omega)) (by norm_num)
    dsimp [θmax, thm_ub]
    rw [div_le_div_iff₀ hden1 hDtm_pos]
    have hk_le : 2 * (kmax : ℝ) ≤ 2 * (t : ℝ) - (r : ℝ) := by
      have : 2 * kmax ≤ 2 * t - r := by dsimp [kmax]; omega
      have hR : ((2 * kmax : ℕ) : ℝ) ≤ ((2 * t - r : ℕ) : ℝ) := Nat.cast_le.mpr this
      push_cast [Nat.cast_sub (show r ≤ 2 * t by omega)] at hR; linarith
    have hsub : ((n - 1 - r - kmax + 1 : ℕ) : ℝ) = (n : ℝ) - (r : ℝ) - (kmax : ℝ) := by
      have : n - 1 - r - kmax + 1 = n - r - kmax := by dsimp [kmax]; omega
      rw [this, Nat.cast_sub (by dsimp [kmax]; omega), Nat.cast_sub (by omega)]
    rw [hsub]
    nlinarith [Nat.cast_nonneg (α := ℝ) kmax]
  have hthm_lt1 : thm_ub < 1 := by dsimp [thm_ub]; rw [div_lt_one hDtm_pos]; linarith
  have hθmax_lt1 : θmax < 1 := hθmax_le.trans_lt hthm_lt1
  have hsplit := twoBallInter_ratio_split (Q := 9) (n := n) (t := t) (s := r) (a₀ := a₀)
    (by omega) (by omega) hrt (by omega) ha0_hi (by simpa only [Nat.cast_ofNat] using hθmax_lt1)
  simp only [Nat.cast_ofNat] at hsplit
  refine ⟨hsplit.1, hsplit.2.trans ?_⟩
  -- Bound `θ₀ ≤ th0_ub`
  set k₀ : ℕ := t + a₀ - r
  set θ₀ : ℝ := if r < t + a₀ then
    (k₀ : ℝ) / (((n - 1 - r - k₀ + 1 : ℕ) : ℝ) * ((9 : ℝ) - 1)) else 0
  set edgeW : ℝ := if r < t + a₀ then
    Real.sqrt (((r - 2 * a₀ + 2 : ℕ) : ℝ) / ((r - 2 * a₀ + 1 : ℕ) : ℝ)) * Real.sqrt θ₀ else 0
  set η₀ : ℝ := ((r - 2 * a₀ : ℕ) : ℝ) / (((a₀ + 1 : ℕ) : ℝ) * ((9 : ℝ) - 2))
  set φ₀ : ℝ := ((r - 2 * a₀ : ℕ) : ℝ) * ((r - 2 * a₀ - 1 : ℕ) : ℝ) /
    ((((a₀ + 1 : ℕ) : ℝ) ^ 2) * ((9 : ℝ) - 2) ^ 2)
  set β : ℝ := max edgeW (edgeW / 2 + η₀)
  set ψ : ℝ := θ₀ + φ₀
  set γ : ℝ := 2 * (ψ + β) / (1 - θmax)
  set δ : ℝ := (9 : ℝ) * ψ / (1 - θmax)
  set th0_ub : ℝ := 17 * ((ah_d : ℝ) * (t : ℝ) + ((ah_n : ℝ) - (ah_d : ℝ)) * (r : ℝ)) /
    (8 * (55 * (ah_d : ℝ) * (t : ℝ) - 17 * (ah_n : ℝ) * (r : ℝ)))
  have hDt0_pos : 0 < 8 * (55 * (ah_d : ℝ) * (t : ℝ) - 17 * (ah_n : ℝ) * (r : ℝ)) := by
    have : (ah_n : ℝ) < (ah_d : ℝ) := Nat.cast_lt.mpr hah_lt
    nlinarith
  have hNt0_nn : 0 ≤ (ah_d : ℝ) * (t : ℝ) + ((ah_n : ℝ) - (ah_d : ℝ)) * (r : ℝ) := by
    have hR : (((ah_d - ah_n) * r : ℕ) : ℝ) ≤ ((ah_d * t : ℕ) : ℝ) := Nat.cast_le.mpr ht0_nn
    push_cast [Nat.cast_sub hah_lt.le] at hR; linarith
  have hth0_ub_nn : 0 ≤ th0_ub := div_nonneg (by positivity) hDt0_pos.le
  have hθ0_le : θ₀ ≤ th0_ub := by
    dsimp [θ₀]
    split_ifs with hlt
    · have hden0 : (0 : ℝ) < ((n - 1 - r - k₀ + 1 : ℕ) : ℝ) * ((9 : ℝ) - 1) :=
        mul_pos (Nat.cast_pos.mpr (by dsimp [k₀]; omega)) (by norm_num)
      dsimp [th0_ub]
      rw [div_le_div_iff₀ hden0 hDt0_pos]
      have hk0_eq : (k₀ : ℝ) = (t : ℝ) + (a₀ : ℝ) - (r : ℝ) := by
        dsimp [k₀]; rw [Nat.cast_sub (by omega), Nat.cast_add]
      have hden0_eq : ((n - 1 - r - k₀ + 1 : ℕ) : ℝ) = (n : ℝ) - (t : ℝ) - (a₀ : ℝ) := by
        have : n - 1 - r - k₀ + 1 = n - t - a₀ := by dsimp [k₀]; omega
        rw [this, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      rw [hk0_eq, hden0_eq]
      have h1 : (t : ℝ) + (a₀ : ℝ) - (r : ℝ) ≥ 0 := by
        have : r ≤ t + a₀ := by omega
        have hR : (r : ℝ) ≤ ((t + a₀ : ℕ) : ℝ) := Nat.cast_le.mpr this
        push_cast at hR; linarith
      have h2 : 17 * ((n : ℝ) - (t : ℝ) - (a₀ : ℝ)) ≥ 55 * (t : ℝ) - 17 * (a₀ : ℝ) := by linarith
      nlinarith
    · exact hth0_ub_nn
  have hedge_le : edgeW ≤ Real.sqrt (f_edge * th0_ub) := by
    dsimp [edgeW]
    split_ifs
    · rw [← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt
        (mul_le_mul hf_le hθ0_le (by dsimp [θ₀]; split_ifs; positivity) hf_nn)
    · exact Real.sqrt_nonneg _
  have hη0_le : η₀ ≤ eta_c := by
    simpa [η₀, show (9 : ℝ) - 2 = 7 by norm_num] using heta_le
  have hφ0_le : φ₀ ≤ phi_c := by
    simpa [φ₀, show ((9 : ℝ) - 2) ^ 2 = 49 by norm_num] using hphi_le
  set v : ℝ := (av * (t : ℝ) - bv * (r : ℝ)) / (cv * (t : ℝ) - dv * (r : ℝ))
  have hv_pos : 0 < v := div_pos hNv_pos hDv_pos
  have hv_lt1' : v < 1 := (div_lt_one hDv_pos).mpr hv_lt1
  have h1mv2 : 0 < 1 - v ^ 2 := by nlinarith only [hv_pos, hv_lt1']
  have h1mθ : 0 < 1 - θmax := by linarith only [hθmax_lt1]
  have h1mthm : 0 < 1 - thm_ub := by linarith only [hthm_lt1]
  have hθ0_nn : 0 ≤ θ₀ := by dsimp [θ₀]; split_ifs <;> positivity
  have hψ_nn : 0 ≤ ψ := add_nonneg hθ0_nn (by dsimp [φ₀]; positivity)
  have hβ_nn : 0 ≤ β := le_trans (by dsimp [edgeW]; split_ifs <;> positivity) (le_max_left _ _)
  suffices hprod : (1 - v ^ 2) * ((1 + γ) * (1 + δ)) ≤ 1 by
    have hγ_nn : 0 ≤ γ := div_nonneg (by linarith only [hψ_nn, hβ_nn]) h1mθ.le
    have hδ_nn' : 0 ≤ δ := div_nonneg (by linarith only [hψ_nn]) h1mθ.le
    have hgd : 0 < (1 + γ) * (1 + δ) :=
      mul_pos (by linarith only [hγ_nn]) (by linarith only [hδ_nn'])
    have h1 : 1 - v ^ 2 ≤ 1 / ((1 + γ) * (1 + δ)) := by rw [le_div_iff₀ hgd]; linarith only [hprod]
    linarith only [h1]
  -- Instantiate `(p, q)` so that `Nx / Dx = t / r`
  set p : ℝ := (xlo_d : ℝ) * ((xhi_n : ℝ) * (r : ℝ) - (xhi_d : ℝ) * (t : ℝ))
  set q : ℝ := (xhi_d : ℝ) * ((xlo_d : ℝ) * (t : ℝ) - (xlo_n : ℝ) * (r : ℝ))
  have hp : 0 ≤ p := mul_nonneg (Nat.cast_nonneg _) (by
    have hR : ((xhi_d * t : ℕ) : ℝ) ≤ ((xhi_n * r : ℕ) : ℝ) := Nat.cast_le.mpr hxhi
    push_cast at hR; linarith)
  have hq : 0 ≤ q := mul_nonneg (Nat.cast_nonneg _) (by
    have hR : ((xlo_n * r : ℕ) : ℝ) ≤ ((xlo_d * t : ℕ) : ℝ) := Nat.cast_le.mpr hxlo
    push_cast at hR; linarith)
  obtain ⟨hD0_1, hSq_1, hD0_2, hSq_2⟩ := (bucketCert_iff ..).mp (hcerts p q hp hq)
  -- Scale factor `K = xlo_d * xhi_d * (xhi_n * xlo_d - xlo_n * xhi_d) > 0`
  set K : ℝ := (xlo_d : ℝ) * (xhi_d : ℝ) *
    ((xhi_n : ℝ) * (xlo_d : ℝ) - (xlo_n : ℝ) * (xhi_d : ℝ))
  have hK_pos : 0 < K := by
    have h1 : (0 : ℝ) < (xlo_d : ℝ) := Nat.cast_pos.mpr hxlo_d
    have h2 : (0 : ℝ) < (xhi_d : ℝ) := Nat.cast_pos.mpr hxhi_d
    have h3 : (xlo_n : ℝ) * (xhi_d : ℝ) < (xhi_n : ℝ) * (xlo_d : ℝ) := by exact_mod_cast hx_lt
    exact mul_pos (mul_pos h1 h2) (sub_pos.mpr h3)
  have hDx_eq : (xlo_d : ℝ) * (xhi_d : ℝ) * (p + q) = K * (r : ℝ) := by dsimp [K, p, q]; ring
  have hNx_eq : (xlo_n : ℝ) * (xhi_d : ℝ) * p + (xhi_n : ℝ) * (xlo_d : ℝ) * q = K * (t : ℝ) := by
    dsimp [K, p, q]; ring
  set Dx := (xlo_d : ℝ) * (xhi_d : ℝ) * (p + q)
  set Nx := (xlo_n : ℝ) * (xhi_d : ℝ) * p + (xhi_n : ℝ) * (xlo_d : ℝ) * q
  set Nv := av * Nx - bv * Dx
  set Dv := cv * Nx - dv * Dx
  set OmV2 := Dv ^ 2 - Nv ^ 2
  set Ntm := 17 * (2 * Nx - Dx)
  set Dtm := 8 * (110 * Nx - 17 * Dx)
  set Nt0 := 17 * ((ah_d : ℝ) * Nx + ((ah_n : ℝ) - (ah_d : ℝ)) * Dx)
  set Dt0 := 8 * (55 * (ah_d : ℝ) * Nx - 17 * (ah_n : ℝ) * Dx)
  have hDv_scale : Dv = K * (cv * (t : ℝ) - dv * (r : ℝ)) := by
    dsimp [Dv]; rw [hNx_eq, hDx_eq]; ring
  have hNv_scale : Nv = K * (av * (t : ℝ) - bv * (r : ℝ)) := by
    dsimp [Nv]; rw [hNx_eq, hDx_eq]; ring
  have hDtm_scale : Dtm = K * (8 * (110 * (t : ℝ) - 17 * (r : ℝ))) := by
    dsimp [Dtm]; rw [hNx_eq, hDx_eq]; ring
  have hNtm_scale : Ntm = K * (17 * (2 * (t : ℝ) - (r : ℝ))) := by
    dsimp [Ntm]; rw [hNx_eq, hDx_eq]; ring
  have hDt0_scale : Dt0 = K * (8 * (55 * (ah_d : ℝ) * (t : ℝ) - 17 * (ah_n : ℝ) * (r : ℝ))) := by
    dsimp [Dt0]; rw [hNx_eq, hDx_eq]; ring
  have hNt0_scale : Nt0 =
      K * (17 * ((ah_d : ℝ) * (t : ℝ) + ((ah_n : ℝ) - (ah_d : ℝ)) * (r : ℝ))) := by
    dsimp [Nt0]; rw [hNx_eq, hDx_eq]; ring
  have hDv_p : 0 < Dv := by rw [hDv_scale]; exact mul_pos hK_pos hDv_pos
  have hDtm_p : 0 < Dtm := by rw [hDtm_scale]; exact mul_pos hK_pos hDtm_pos
  have hDt0_p : 0 < Dt0 := by rw [hDt0_scale]; exact mul_pos hK_pos hDt0_pos
  have hNt0_p : 0 ≤ Nt0 := by rw [hNt0_scale]; positivity
  have hv_eq : 1 - v ^ 2 = OmV2 / Dv ^ 2 := by
    have hvv : v = Nv / Dv := by
      dsimp [v]; rw [hNv_scale, hDv_scale, mul_div_mul_left _ _ hK_pos.ne']
    rw [hvv, div_pow, eq_div_iff (sq_pos_of_pos hDv_p).ne', sub_mul, one_mul,
      div_mul_cancel₀ _ (sq_pos_of_pos hDv_p).ne']
  have hthm_eq : thm_ub = Ntm / Dtm := by
    dsimp [thm_ub]; rw [hNtm_scale, hDtm_scale, mul_div_mul_left _ _ hK_pos.ne']
  have hth0_eq : th0_ub = Nt0 / Dt0 := by
    dsimp [th0_ub]; rw [hNt0_scale, hDt0_scale, mul_div_mul_left _ _ hK_pos.ne']
  have h1pδ : 1 + δ ≤ (1 - thm_ub + 9 * (th0_ub + phi_c)) / (1 - thm_ub) := by
    have hδ_le : δ ≤ 9 * (th0_ub + phi_c) / (1 - thm_ub) :=
      div_le_div₀ (by linarith only [hth0_ub_nn, hphi_nn])
        (by linarith only [hθ0_le, hφ0_le]) h1mthm (by linarith only [hθmax_le])
    have heq : 1 + 9 * (th0_ub + phi_c) / (1 - thm_ub) =
        (1 - thm_ub + 9 * (th0_ub + phi_c)) / (1 - thm_ub) := by
      field_simp [h1mthm.ne']
    linarith only [hδ_le, heq]
  have hδ_nn : 0 ≤ 1 + δ := by
    linarith only [div_nonneg (by linarith only [hψ_nn] : 0 ≤ 9 * ψ) h1mθ.le]
  have hγ_le_of : ∀ B : ℝ, β ≤ B → 0 ≤ B → γ ≤ 2 * (th0_ub + phi_c + B) / (1 - thm_ub) :=
    fun B hB hBnn ↦ div_le_div₀ (by linarith only [hth0_ub_nn, hphi_nn, hBnn])
      (by dsimp [ψ]; linarith only [hθ0_le, hφ0_le, hB]) h1mthm (by linarith only [hθmax_le])
  exact bucket_algebra_core h1mv2 h1mthm hf_nn hNt0_p hDv_p hDtm_p hDt0_p hδ_nn rfl hedge_le
    hη0_le h1pδ hγ_le_of hv_eq hthm_eq hth0_eq heta_nn hphi_nn hth0_ub_nn rfl rfl rfl rfl rfl
    hD0_1 hSq_1 hD0_2 hSq_2

end GenericBucket

/-! ### 1. Exact Homogeneous Bucket Certificates for `R2` and `R3b` -/

section BucketCerts

/-- Nonnegative homogeneous polynomial certificate `R2_B1` for
`bridge_split_ratio_of_bucket` on `t / r ∈ [1, 10/3]`. -/
theorem bridge_cert_R2_B1 (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    BucketCert 3 7 1 1 10 3 19 9 26 10 (3 / 2) (1 / 14) 0 p q := by
  rw [bucketCert_iff]
  intro Dx Nx Nv Dv OmV2 Ntm Dtm Nt0 Dt0 A1 B1 D0_1 Sq_1 B2 D0_2 Sq_2
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h : D0_1 = (1728 : ℝ) * (
        531917698540736881 * q ^ 6 + 779736750175526421 * p * q ^ 5 +
        473795059444145735 * p ^ 2 * q ^ 4 + 152705502017109375 * p ^ 3 * q ^ 3 +
        27526449015833112 * p ^ 4 * q ^ 2 + 2630680911797580 * p ^ 5 * q +
        104128103302848 * p ^ 6) := by
      dsimp only [D0_1, Sq_1, D0_2, Sq_2, B1, B2, A1, OmV2, Nv, Dv, Ntm, Dtm,
        Nt0, Dt0, Nx, Dx]; ring
    rw [h]; positivity
  · have h : Sq_1 = (995328 : ℝ) * (
        1831832292178160656618794459672835 * q ^ 12 +
        18467785123422952258638833817797902 * p * q ^ 11 +
        41185173529097296000221957554784789 * p ^ 2 * q ^ 10 +
        45893093121159672513930000496107868 * p ^ 3 * q ^ 9 +
        31508820420260491501339510533318949 * p ^ 4 * q ^ 8 +
        14590634132700480927289258442916990 * p ^ 5 * q ^ 7 +
        4762013406607249910510566056396219 * p ^ 6 * q ^ 6 +
        1115951593464284728715040108820824 * p ^ 7 * q ^ 5 +
        187703834550159414898235898209880 * p ^ 8 * q ^ 4 +
        22211896349866043499732965138112 * p ^ 9 * q ^ 3 +
        1761956678979186326798948202672 * p ^ 10 * q ^ 2 +
        84369225226508858695007842560 * p ^ 11 * q +
        1848420950333539321405158912 * p ^ 12) := by
      dsimp only [D0_1, Sq_1, D0_2, Sq_2, B1, B2, A1, OmV2, Nv, Dv, Ntm, Dtm,
        Nt0, Dt0, Nx, Dx]; ring
    rw [h]; positivity
  · have h : D0_2 = (576 / 7 : ℝ) * (
        7606152673096475629 * q ^ 6 + 10970929867447040465 * p * q ^ 5 +
        6543201968983177531 * p ^ 2 * q ^ 4 + 2063993166343781619 * p ^ 3 * q ^ 3 +
        362908479646969128 * p ^ 4 * q ^ 2 + 33698550275045532 * p ^ 5 * q +
        1290205766694528 * p ^ 6) := by
      dsimp only [D0_1, Sq_1, D0_2, Sq_2, B1, B2, A1, OmV2, Nv, Dv, Ntm, Dtm,
        Nt0, Dt0, Nx, Dx]; ring
    rw [h]; positivity
  · have h : Sq_2 = (331776 / 49 : ℝ) * (
        26727136031388824295867764262668622577 * q ^ 12 +
        76118177213127937309165110296771173198 * p * q ^ 11 +
        98810807213863175659919054337250423431 * p ^ 2 * q ^ 10 +
        77283674782765283365651515735325474576 * p ^ 3 * q ^ 9 +
        40547377102047205494511541659400848111 * p ^ 4 * q ^ 8 +
        15027330347767881866211374316513163638 * p ^ 5 * q ^ 7 +
        4032109089512500775764908476615560569 * p ^ 6 * q ^ 6 +
        788801306287656956916548222203441356 * p ^ 7 * q ^ 5 +
        111597379412989197636434641721841360 * p ^ 8 * q ^ 4 +
        11127928713648584902092377005653792 * p ^ 9 * q ^ 3 +
        741800215623267438653994929200080 * p ^ 10 * q ^ 2 +
        29655613885514861019987830233152 * p ^ 11 * q +
        537156916142865938594763283584 * p ^ 12) := by
      dsimp only [D0_1, Sq_1, D0_2, Sq_2, B1, B2, A1, OmV2, Nv, Dv, Ntm, Dtm,
        Nt0, Dt0, Nx, Dx]; ring
    rw [h]; positivity

/-- Nonnegative homogeneous polynomial certificate `R2_Br8` for
`bridge_split_ratio_of_bucket` on `t / r ∈ [1, 10/3]`. -/
theorem bridge_cert_R2_Br8 (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    BucketCert 3 8 1 1 10 3 19 9 26 10 (4 / 3) (1 / 14) (1 / 392) p q := by
  rw [bucketCert_iff]
  intro Dx Nx Nv Dv OmV2 Ntm Dtm Nt0 Dt0 A1 B1 D0_1 Sq_1 B2 D0_2 Sq_2
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h : D0_1 = (576 / 2401 : ℝ) * (
        4872575321358345831625 * q ^ 6 + 7227629608466609311820 * p * q ^ 5 +
        4443115883022063415066 * p ^ 2 * q ^ 4 +
        1448538162045480118176 * p ^ 3 * q ^ 3 +
        264087385064569218393 * p ^ 4 * q ^ 2 + 25524036900590003892 * p ^ 5 * q +
        1021679747210530404 * p ^ 6) := by
      dsimp only [D0_1, Sq_1, D0_2, Sq_2, B1, B2, A1, OmV2, Nv, Dv, Ntm, Dtm,
        Nt0, Dt0, Nx, Dx]; ring
    rw [h]; positivity
  · have h : Sq_1 = (110592 / 5764801 : ℝ) * (
        3213591168919594086511878009805786883178995 * q ^ 12 +
        13831621302924345831446982948040571260706312 * p * q ^ 11 +
        24481253183816623478940559081982955439681068 * p ^ 2 * q ^ 10 +
        24696513093853056152211390219632355214878224 * p ^ 3 * q ^ 9 +
        16161092622458279584489720805646392810234162 * p ^ 4 * q ^ 8 +
        7313075871284792605552921019607472022418432 * p ^ 5 * q ^ 7 +
        2363359291034861893652092269597524635135476 * p ^ 6 * q ^ 6 +
        552186030882813848009480264864564677669776 * p ^ 7 * q ^ 5 +
        92877622491027513243840383818112350242627 * p ^ 8 * q ^ 4 +
        10993963897564424166992558378514914563704 * p ^ 9 * q ^ 3 +
        870892941341923307625878140495109833800 * p ^ 10 * q ^ 2 +
        41511102745362416663228461544915752416 * p ^ 11 * q +
        901370506388437365674970036681362736 * p ^ 12) := by
      dsimp only [D0_1, Sq_1, D0_2, Sq_2, B1, B2, A1, OmV2, Nv, Dv, Ntm, Dtm,
        Nt0, Dt0, Nx, Dx]; ring
    rw [h]; positivity
  · have h : D0_2 = (576 / 2401 : ℝ) * (
        3239369426657922507953 * q ^ 6 + 4745333685124464256780 * p * q ^ 5 +
        2874401794624145766410 * p ^ 2 * q ^ 4 +
        921005318210612135232 * p ^ 3 * q ^ 3 + 164543969603272465377 * p ^ 4 * q ^ 2 +
        15532887214417777236 * p ^ 5 * q + 605059284061071108 * p ^ 6) := by
      dsimp only [D0_1, Sq_1, D0_2, Sq_2, B1, B2, A1, OmV2, Nv, Dv, Ntm, Dtm,
        Nt0, Dt0, Nx, Dx]; ring
    rw [h]; positivity
  · have h : Sq_2 = (110592 / 5764801 : ℝ) * (
        14477447942595340928382592560513183127939907 * q ^ 12 +
        42863483985824134409195503009685205256743368 * p * q ^ 11 +
        57889286885891379803734602592213598739200172 * p ^ 2 * q ^ 10 +
        47158000239130470980661665707241965708284752 * p ^ 3 * q ^ 9 +
        25807424238690002583822060559201828506603602 * p ^ 4 * q ^ 8 +
        9995427048365209760660303684350145160987072 * p ^ 5 * q ^ 7 +
        2809459428905151962548729900369020992293236 * p ^ 6 * q ^ 6 +
        577438688861128744467129553110847219687248 * p ^ 7 * q ^ 5 +
        86139306031872420838669810570492701144915 * p ^ 8 * q ^ 4 +
        9096348018182399322795652098135322138104 * p ^ 9 * q ^ 3 +
        645561685652887947859925125379031881928 * p ^ 10 * q ^ 2 +
        27651594037901948898012687891810624480 * p ^ 11 * q +
        540760708887467173082297611611081264 * p ^ 12) := by
      dsimp only [D0_1, Sq_1, D0_2, Sq_2, B1, B2, A1, OmV2, Nv, Dv, Ntm, Dtm,
        Nt0, Dt0, Nx, Dx]; ring
    rw [h]; positivity

/-- Nonnegative homogeneous polynomial certificate `R2_Br10_12` for
`bridge_split_ratio_of_bucket` on `t / r ∈ [1, 10/3]`. -/
theorem bridge_cert_R2_Br10_12 (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    BucketCert 5 12 1 1 10 3 19 9 26 10 (4 / 3) (2 / 35) (2 / 1225) p q := by
  rw [bucketCert_iff]
  intro Dx Nx Nv Dv OmV2 Ntm Dtm Nt0 Dt0 A1 B1 D0_1 Sq_1 B2 D0_2 Sq_2
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h : D0_1 = (10368 / 60025 : ℝ) * (
        15198885618850723701411 * q ^ 6 + 22315925270739850170222 * p * q ^ 5 +
        13579746847313716197320 * p ^ 2 * q ^ 4 +
        4382487311521238906158 * p ^ 3 * q ^ 3 +
        790874516721109065689 * p ^ 4 * q ^ 2 + 75655461887647729140 * p ^ 5 * q +
        2996931673893905100 * p ^ 6) := by
      dsimp only [D0_1, Sq_1, D0_2, Sq_2, B1, B2, A1, OmV2, Nv, Dv, Ntm, Dtm,
        Nt0, Dt0, Nx, Dx]; ring
    rw [h]; positivity
  · have h : Sq_1 = (35831808 / 3603000625 : ℝ) * (
        29351018972227658455784710326492773476364763 * q ^ 12 +
        101206070771030580352056632005530106736827452 * p * q ^ 11 +
        155143687597339292923772362792588255556586972 * p ^ 2 * q ^ 10 +
        140941703528088519644219624788649817859115868 * p ^ 3 * q ^ 9 +
        84958349548906351243239574941593649165712730 * p ^ 4 * q ^ 8 +
        35932197749580216997787583115443213769388348 * p ^ 5 * q ^ 7 +
        10964030519293574386093039771162891352202852 * p ^ 6 * q ^ 6 +
        2437229368125182524493611493962950766987172 * p ^ 7 * q ^ 5 +
        392433269856078333370652931400702523902883 * p ^ 8 * q ^ 4 +
        44705121056951695832101636809382696099560 * p ^ 9 * q ^ 3 +
        3424692855559247605872233735917619302200 * p ^ 10 * q ^ 2 +
        158594921123519701581059856239235684000 * p ^ 11 * q +
        3361124822671313778217268669658030000 * p ^ 12) := by
      dsimp only [D0_1, Sq_1, D0_2, Sq_2, B1, B2, A1, OmV2, Nv, Dv, Ntm, Dtm,
        Nt0, Dt0, Nx, Dx]; ring
    rw [h]; positivity
  · have h : D0_2 = (31104 / 60025 : ℝ) * (
        3718869970543531024257 * q ^ 6 + 5394430833903043856314 * p * q ^ 5 +
        3237011768888735186840 * p ^ 2 * q ^ 4 +
        1027915218839347914746 * p ^ 3 * q ^ 3 +
        182072228090300703443 * p ^ 4 * q ^ 2 + 17046305572586989180 * p ^ 5 * q +
        658736823879413700 * p ^ 6) := by
      dsimp only [D0_1, Sq_1, D0_2, Sq_2, B1, B2, A1, OmV2, Nv, Dv, Ntm, Dtm,
        Nt0, Dt0, Nx, Dx]; ring
    rw [h]; positivity
  · have h : Sq_2 = (35831808 / 3603000625 : ℝ) * (
        207492995862758374142104558029585684261403323 * q ^ 12 +
        599839813353875540895214182230628635363701692 * p * q ^ 11 +
        791440267899401844699670171492044467774475612 * p ^ 2 * q ^ 10 +
        630119150372846314402502858949447421168568028 * p ^ 3 * q ^ 9 +
        337110064851409810292290777326514636530578330 * p ^ 4 * q ^ 8 +
        127653889650642537301833992979747452633042108 * p ^ 5 * q ^ 7 +
        35078042281550390924118106213238390259685092 * p ^ 6 * q ^ 6 +
        7046839528455503763511985371777478461899812 * p ^ 7 * q ^ 5 +
        1027012199087968204233435315907672472531843 * p ^ 8 * q ^ 4 +
        105886652336541783213073096534719863414760 * p ^ 9 * q ^ 3 +
        7330267391595614022999306636628367686200 * p ^ 10 * q ^ 2 +
        305914931584883755287990053906075364000 * p ^ 11 * q +
        5820305096814353480213072676747630000 * p ^ 12) := by
      dsimp only [D0_1, Sq_1, D0_2, Sq_2, B1, B2, A1, OmV2, Nv, Dv, Ntm, Dtm,
        Nt0, Dt0, Nx, Dx]; ring
    rw [h]; positivity

/-- Nonnegative homogeneous polynomial certificate `R2_B2b` for
`bridge_split_ratio_of_bucket` on `t / r ∈ [1, 10/3]`. -/
theorem bridge_cert_R2_B2b (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    BucketCert 4 9 1 1 10 3 19 9 26 10 (4 / 3) (2 / 49) (2 / 2401) p q := by
  rw [bucketCert_iff]
  intro Dx Nx Nv Dv OmV2 Ntm Dtm Nt0 Dt0 A1 B1 D0_1 Sq_1 B2 D0_2 Sq_2
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h : D0_1 = (5184 / 117649 : ℝ) * (
        33604019258293620301324 * q ^ 6 + 49010125197331390282543 * p * q ^ 5 +
        29623815746528696874435 * p ^ 2 * q ^ 4 +
        9495622695826203172153 * p ^ 3 * q ^ 3 +
        1701864922941866840173 * p ^ 4 * q ^ 2 + 161665737719788475736 * p ^ 5 * q +
        6358322437045074900 * p ^ 6) := by
      dsimp only [D0_1, Sq_1, D0_2, Sq_2, B1, B2, A1, OmV2, Nv, Dv, Ntm, Dtm,
        Nt0, Dt0, Nx, Dx]; ring
    rw [h]; positivity
  · have h : Sq_1 = (8957952 / 13841287201 : ℝ) * (
        171493325798081920769637526045698873517527728 * q ^ 12 +
        488388850906603817498021374221728675033155000 * p * q ^ 11 +
        629078660806556397946601247174942059736208571 * p ^ 2 * q ^ 10 +
        484202081502775016179969115571233436717483094 * p ^ 3 * q ^ 9 +
        247744779777808644653837666258257801352074253 * p ^ 4 * q ^ 8 +
        88630464969259061912532142029103678950507220 * p ^ 5 * q ^ 7 +
        22684752704627000545945831744316040032615117 * p ^ 6 * q ^ 6 +
        4173572684297069665439452541271673603184086 * p ^ 7 * q ^ 5 +
        545694945967238537988086093197834306069427 * p ^ 8 * q ^ 4 +
        49183951103163105186240722844538082762760 * p ^ 9 * q ^ 3 +
        2877880703783571356011670102164222771800 * p ^ 10 * q ^ 2 +
        96969048545865103002266023359268824384 * p ^ 11 * q +
        1394256253945762169521299511593129648 * p ^ 12) := by
      dsimp only [D0_1, Sq_1, D0_2, Sq_2, B1, B2, A1, OmV2, Nv, Dv, Ntm, Dtm,
        Nt0, Dt0, Nx, Dx]; ring
    rw [h]; positivity
  · have h : D0_2 = (5184 / 117649 : ℝ) * (
        27288209940779724883532 * q ^ 6 + 39440049646260999716879 * p * q ^ 5 +
        23593886666033380089507 * p ^ 2 * q ^ 4 +
        7473726215299961843801 * p ^ 3 * q ^ 3 +
        1321413448019860760525 * p ^ 4 * q ^ 2 + 123583875204512939352 * p ^ 5 * q +
        4774520585882966868 * p ^ 6) := by
      dsimp only [D0_1, Sq_1, D0_2, Sq_2, B1, B2, A1, OmV2, Nv, Dv, Ntm, Dtm,
        Nt0, Dt0, Nx, Dx]; ring
    rw [h]; positivity
  · have h : Sq_2 = (8957952 / 13841287201 : ℝ) * (
        1429889954031902282584401034434501493856652272 * q ^ 12 +
        4109181555184564475440631898357289166520028120 * p * q ^ 11 +
        5392118618301018896313175797698891629702058363 * p ^ 2 * q ^ 10 +
        4271545539383328713464716623984557331234635318 * p ^ 3 * q ^ 9 +
        2274854919615969787562228395253738012729577869 * p ^ 4 * q ^ 8 +
        857890367404238943290834967109774503221995444 * p ^ 5 * q ^ 7 +
        234877145357936653303120540365569097462070925 * p ^ 6 * q ^ 6 +
        47031906693573513710809656947971625527522294 * p ^ 7 * q ^ 5 +
        6835043418471507913840444189209316007666291 * p ^ 8 * q ^ 4 +
        702964895045796572619278638489043070178056 * p ^ 9 * q ^ 3 +
        48559720116935811250837449277958323454040 * p ^ 10 * q ^ 2 +
        2022680468451534735417162895215044603712 * p ^ 11 * q +
        38415506378474012793778262267897963184 * p ^ 12) := by
      dsimp only [D0_1, Sq_1, D0_2, Sq_2, B1, B2, A1, OmV2, Nv, Dv, Ntm, Dtm,
        Nt0, Dt0, Nx, Dx]; ring
    rw [h]; positivity

/-- Nonnegative homogeneous polynomial certificate `R2_B3a` for
`bridge_split_ratio_of_bucket` on `t / r ∈ [1, 10/3]`. -/
theorem bridge_cert_R2_B3a (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    BucketCert 7 17 1 1 10 3 19 9 26 10 (5 / 4) (1 / 14) (1 / 294) p q := by
  rw [bucketCert_iff]
  intro Dx Nx Nv Dv OmV2 Ntm Dtm Nt0 Dt0 A1 B1 D0_1 Sq_1 B2 D0_2 Sq_2
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h : D0_1 = (55488 / 2401 : ℝ) * (
        219824007982107951675 * q ^ 6 + 322623450284530863229 * p * q ^ 5 +
        196200676209004532479 * p ^ 2 * q ^ 4 + 63264115470955903335 * p ^ 3 * q ^ 3 +
        11404121790286553238 * p ^ 4 * q ^ 2 + 1089409644917680932 * p ^ 5 * q +
        43081938366833304 * p ^ 6) := by
      dsimp only [D0_1, Sq_1, D0_2, Sq_2, B1, B2, A1, OmV2, Nv, Dv, Ntm, Dtm,
        Nt0, Dt0, Nx, Dx]; ring
    rw [h]; positivity
  · have h : Sq_1 = (3078918144 / 5764801 : ℝ) * (
        556568461922990455653784279809283805625 * q ^ 12 +
        2684620502397615271631909102773633872150 * p * q ^ 11 +
        4938611589296782718090659571166275982691 * p ^ 2 * q ^ 10 +
        5037679883397597127411238132718022736072 * p ^ 3 * q ^ 9 +
        3290957395413179773051291078023806472571 * p ^ 4 * q ^ 8 +
        1476835226105511531625037544644297271054 * p ^ 5 * q ^ 7 +
        471704467426870730172087883930878716685 * p ^ 6 * q ^ 6 +
        108774652256231289029103420523795821588 * p ^ 7 * q ^ 5 +
        18057686355447768410135789050661922156 * p ^ 8 * q ^ 4 +
        2112039781069590799353561794020552512 * p ^ 9 * q ^ 3 +
        165653430226557130557342818874643248 * p ^ 10 * q ^ 2 +
        7840149415931820219277379753365056 * p ^ 11 * q +
        169635124794448721336141640315456 * p ^ 12) := by
      dsimp only [D0_1, Sq_1, D0_2, Sq_2, B1, B2, A1, OmV2, Nv, Dv, Ntm, Dtm,
        Nt0, Dt0, Nx, Dx]; ring
    rw [h]; positivity
  · have h : D0_2 = (55488 / 2401 : ℝ) * (
        143055106712973081075 * q ^ 6 + 206107502188194278965 * p * q ^ 5 +
        122667611358580607047 * p ^ 2 * q ^ 4 + 38568743852921441487 * p ^ 3 * q ^ 3 +
        6750119748904073046 * p ^ 4 * q ^ 2 + 622858751548566084 * p ^ 5 * q +
        23649996539708568 * p ^ 6) := by
      dsimp only [D0_1, Sq_1, D0_2, Sq_2, B1, B2, A1, OmV2, Nv, Dv, Ntm, Dtm,
        Nt0, Dt0, Nx, Dx]; ring
    rw [h]; positivity
  · have h : Sq_2 = (3078918144 / 5764801 : ℝ) * (
        8523257050811398385891060259214810280625 * q ^ 12 +
        24180426610071374409634856670845249413500 * p * q ^ 11 +
        31225129646929835906222072916203879085175 * p ^ 2 * q ^ 10 +
        24256806193710077336744504875792476208370 * p ^ 3 * q ^ 9 +
        12617605521241047256409653019040877086619 * p ^ 4 * q ^ 8 +
        4626598187232664131981420687308491128888 * p ^ 5 * q ^ 7 +
        1225229428384180510318214919107928952113 * p ^ 6 * q ^ 6 +
        235882100973807663936107592794051997450 * p ^ 7 * q ^ 5 +
        32726354714261946816516241892942944284 * p ^ 8 * q ^ 4 +
        3186403084950812081898901890783539760 * p ^ 9 * q ^ 3 +
        206287819687267351525349904509055792 * p ^ 10 * q ^ 2 +
        7954312402395885933166480084677024 * p ^ 11 * q +
        137717764165933557077585551800384 * p ^ 12) := by
      dsimp only [D0_1, Sq_1, D0_2, Sq_2, B1, B2, A1, OmV2, Nv, Dv, Ntm, Dtm,
        Nt0, Dt0, Nx, Dx]; ring
    rw [h]; positivity

/-- Nonnegative homogeneous polynomial certificate `R2_B3b` for
`bridge_split_ratio_of_bucket` on `t / r ∈ [1, 10/3]`. -/
theorem bridge_cert_R2_B3b (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    BucketCert 4 9 1 1 10 3 19 9 26 10 (5 / 4) (1 / 21) (2 / 1323) p q := by
  rw [bucketCert_iff]
  intro Dx Nx Nv Dv OmV2 Ntm Dtm Nt0 Dt0 A1 B1 D0_1 Sq_1 B2 D0_2 Sq_2
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h : D0_1 = (64 / 147 : ℝ) * (
        3351512925783248627300 * q ^ 6 + 4884481390032362181309 * p * q ^ 5 +
        2949964335577972536729 * p ^ 2 * q ^ 4 +
        944706122072364658235 * p ^ 3 * q ^ 3 + 169139071710726783543 * p ^ 4 * q ^ 2 +
        16048109632342864392 * p ^ 5 * q + 630334051052853564 * p ^ 6) := by
      dsimp only [D0_1, Sq_1, D0_2, Sq_2, B1, B2, A1, OmV2, Nv, Dv, Ntm, Dtm,
        Nt0, Dt0, Nx, Dx]; ring
    rw [h]; positivity
  · have h : Sq_1 = (4096 / 21609 : ℝ) * (
        838908224527515315756778699103180626540000 * q ^ 12 +
        2382503374963469641121218571283607501496400 * p * q ^ 11 +
        3068686486536115915810445947201592532232881 * p ^ 2 * q ^ 10 +
        2368621742624643684430051629860150849125562 * p ^ 3 * q ^ 9 +
        1219156130776383926070156989098048318102071 * p ^ 4 * q ^ 8 +
        440338959753852892166231997205962616391124 * p ^ 5 * q ^ 7 +
        114276133096206048704973795531463624791175 * p ^ 6 * q ^ 6 +
        21432543475435686286044876125752560403338 * p ^ 7 * q ^ 5 +
        2876630631413247480358573973713778450841 * p ^ 8 * q ^ 4 +
        268682431683655276230247379680824015192 * p ^ 9 * q ^ 3 +
        16514250952700973949610708518330746888 * p ^ 10 * q ^ 2 +
        596698432175860787278193634990374976 * p ^ 11 * q +
        9518813633550805664415042378782736 * p ^ 12) := by
      dsimp only [D0_1, Sq_1, D0_2, Sq_2, B1, B2, A1, OmV2, Nv, Dv, Ntm, Dtm,
        Nt0, Dt0, Nx, Dx]; ring
    rw [h]; positivity
  · have h : D0_2 = (64 / 147 : ℝ) * (
        2602196597811814808900 * q ^ 6 + 3748990016202977028813 * p * q ^ 5 +
        2234458150720625607081 * p ^ 2 * q ^ 4 +
        704771359855990904363 * p ^ 3 * q ^ 3 + 123988125376611976455 * p ^ 4 * q ^ 2 +
        11528309574036301320 * p ^ 5 * q + 442343808187579260 * p ^ 6) := by
      dsimp only [D0_1, Sq_1, D0_2, Sq_2, B1, B2, A1, OmV2, Nv, Dv, Ntm, Dtm,
        Nt0, Dt0, Nx, Dx]; ring
    rw [h]; positivity
  · have h : Sq_2 = (4096 / 21609 : ℝ) * (
        4172994466872214849480210056033305099522500 * q ^ 12 +
        11921642717307966327339903892100878669477650 * p * q ^ 11 +
        15543135145702106311691560449390655380599769 * p ^ 2 * q ^ 10 +
        12226364963920133652376402797167521287085616 * p ^ 3 * q ^ 9 +
        6461028775677623212194245861817994533855699 * p ^ 4 * q ^ 8 +
        2415911571680646968971006402527377346822066 * p ^ 5 * q ^ 7 +
        655261262024995966755127941345877015056199 * p ^ 6 * q ^ 6 +
        129856969680175484331402121687759782119940 * p ^ 7 * q ^ 5 +
        18656543589653503869330852804391036059825 * p ^ 8 * q ^ 4 +
        1894498686600032672117089597041767467560 * p ^ 9 * q ^ 3 +
        129028729646956729173996637269971644680 * p ^ 10 * q ^ 2 +
        5290292347785560605622759735689893600 * p ^ 11 * q +
        98717494071102262988081642569967760 * p ^ 12) := by
      dsimp only [D0_1, Sq_1, D0_2, Sq_2, B1, B2, A1, OmV2, Nv, Dv, Ntm, Dtm,
        Nt0, Dt0, Nx, Dx]; ring
    rw [h]; positivity

/-- Nonnegative homogeneous polynomial certificate `R2_B4a` for
`bridge_split_ratio_of_bucket` on `t / r ∈ [1, 10/3]`. -/
theorem bridge_cert_R2_B4a (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    BucketCert 5 12 1 1 10 3 19 9 26 10 (6 / 5) (4 / 63) (4 / 1323) p q := by
  rw [bucketCert_iff]
  intro Dx Nx Nv Dv OmV2 Ntm Dtm Nt0 Dt0 A1 B1 D0_1 Sq_1 B2 D0_2 Sq_2
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h : D0_1 = (128 / 7203 : ℝ) * (
        143283790166301770732217 * q ^ 6 + 210087332198272739834874 * p * q ^ 5 +
        127643756434166934001000 * p ^ 2 * q ^ 4 +
        41121070814968502482906 * p ^ 3 * q ^ 3 +
        7406088795138616460523 * p ^ 4 * q ^ 2 + 706886496591947277660 * p ^ 5 * q +
        27931545136115835300 * p ^ 6) := by
      dsimp only [D0_1, Sq_1, D0_2, Sq_2, B1, B2, A1, OmV2, Nv, Dv, Ntm, Dtm,
        Nt0, Dt0, Nx, Dx]; ring
    rw [h]; positivity
  · have h : Sq_1 = (16384 / 51883209 : ℝ) * (
        1349491930761723556437454652218627820511393393 * q ^ 12 +
        4303967100419257453808636877172071827791277652 * p * q ^ 11 +
        6204569745829398101012273225597735856698227572 * p ^ 2 * q ^ 10 +
        5358732546607710635723294460364838727598205748 * p ^ 3 * q ^ 9 +
        3093976732565885053126492682529557221248781870 * p ^ 4 * q ^ 8 +
        1260027540041272867528996474162588929168811028 * p ^ 5 * q ^ 7 +
        371640508832987822108321490282374301328267852 * p ^ 6 * q ^ 6 +
        80085909797826861921491748041652525486480972 * p ^ 7 * q ^ 5 +
        12528563212084411754450829714100173271569513 * p ^ 8 * q ^ 4 +
        1389174626803296035979107942609856280275000 * p ^ 9 * q ^ 3 +
        103745779631994236313375021457521431836200 * p ^ 10 * q ^ 2 +
        4690619181469228843934801811028839276000 * p ^ 11 * q +
        97200024571847805808836056387019210000 * p ^ 12) := by
      dsimp only [D0_1, Sq_1, D0_2, Sq_2, B1, B2, A1, OmV2, Nv, Dv, Ntm, Dtm,
        Nt0, Dt0, Nx, Dx]; ring
    rw [h]; positivity
  · have h : D0_2 = (128 / 7203 : ℝ) * (
        99199851514234255654137 * q ^ 6 + 143195565549341531886714 * p * q ^ 5 +
        85438720401993942961000 * p ^ 2 * q ^ 4 +
        26950291910159811314266 * p ^ 3 * q ^ 3 +
        4736135341363425945003 * p ^ 4 * q ^ 2 + 439291645067362144860 * p ^ 5 * q +
        16788613563068379300 * p ^ 6) := by
      dsimp only [D0_1, Sq_1, D0_2, Sq_2, B1, B2, A1, OmV2, Nv, Dv, Ntm, Dtm,
        Nt0, Dt0, Nx, Dx]; ring
    rw [h]; positivity
  · have h : Sq_2 = (81920 / 51883209 : ℝ) * (
        1009084478406271245898639210002054282562525869 * q ^ 12 +
        2886978968688009645474974877536127057064144644 * p * q ^ 11 +
        3765663358063672848422065345259015323232366244 * p ^ 2 * q ^ 10 +
        2960269050433286776502936391029448646242293604 * p ^ 3 * q ^ 9 +
        1561583029594103070402670969376842556009541494 * p ^ 4 * q ^ 8 +
        582143380896399732012863551180442052542865604 * p ^ 5 * q ^ 7 +
        157201200681598028938784480073445568286151964 * p ^ 6 * q ^ 6 +
        30970614560292313159796961441755209532758044 * p ^ 7 * q ^ 5 +
        4416168781368726070638887467798559370291909 * p ^ 8 * q ^ 4 +
        444275899268661994636362643782553554185304 * p ^ 9 * q ^ 3 +
        29917200978662712861983868062872035190920 * p ^ 10 * q ^ 2 +
        1210126818714799288853579490323059183200 * p ^ 11 * q +
        22222949618057289925776235354248354000 * p ^ 12) := by
      dsimp only [D0_1, Sq_1, D0_2, Sq_2, B1, B2, A1, OmV2, Nv, Dv, Ntm, Dtm,
        Nt0, Dt0, Nx, Dx]; ring
    rw [h]; positivity

/-- Nonnegative homogeneous polynomial certificate `R2_Binf` for
`bridge_split_ratio_of_bucket` on `t / r ∈ [1, 10/3]`. -/
theorem bridge_cert_R2_Binf (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    BucketCert 4 9 1 1 10 3 19 9 26 10 (6 / 5) (52 / 1015) (2236 / 1030225) p q := by
  rw [bucketCert_iff]
  intro Dx Nx Nv Dv OmV2 Ntm Dtm Nt0 Dt0 A1 B1 D0_1 Sq_1 B2 D0_2 Sq_2
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h : D0_1 = (5184 / 21660480625 : ℝ) * (
        6009341482063490170348516172 * q ^ 6 +
        8751585584519410949706373583 * p * q ^ 5 +
        5281130002428839951463987315 * p ^ 2 * q ^ 4 +
        1689670991865423352875466745 * p ^ 3 * q ^ 3 +
        302197984977877204456818845 * p ^ 4 * q ^ 2 +
        28638718441254408348695832 * p ^ 5 * q + 1123351656564085432263828 * p ^ 6) := by
      dsimp only [D0_1, Sq_1, D0_2, Sq_2, B1, B2, A1, OmV2, Nv, Dv, Ntm, Dtm,
        Nt0, Dt0, Nx, Dx]; ring
    rw [h]; positivity
  · have h : Sq_1 = (26873856 / 469176420906000390625 : ℝ) * (
        2786178843556071512015236529469516211500599051161133584 * q ^ 12 +
        7835775227266536890291739106988410935427449779390864552 * p * q ^ 11 +
        9983224048234918066230998321011208359493474313255406249 * p ^ 2 * q ^ 10 +
        7610403992500604260223078724045733904175655981603703570 * p ^ 3 * q ^ 9 +
        3860365336202218593017649959420313823522623123365762575 * p ^ 4 * q ^ 8 +
        1369967770116225746046445269659714246754671489271116828 * p ^ 5 * q ^ 7 +
        347852701759354669789356015423504233762056694489550319 * p ^ 6 * q ^ 6 +
        63442449296320138314968360037762096973138617724240658 * p ^ 7 * q ^ 5 +
        8205618657793769129499016806216514193904996682735345 * p ^ 8 * q ^ 4 +
        728205627532957727433168205293108724045661985043800 * p ^ 9 * q ^ 3 +
        41546810836011571298523337533260840030454137753544 * p ^ 10 * q ^ 2 +
        1336201530133090904903166622971752665876150521792 * p ^ 11 * q +
        17395292540893832560095333607783072875533149584 * p ^ 12) := by
      dsimp only [D0_1, Sq_1, D0_2, Sq_2, B1, B2, A1, OmV2, Nv, Dv, Ntm, Dtm,
        Nt0, Dt0, Nx, Dx]; ring
    rw [h]; positivity
  · have h : D0_2 = (5184 / 21660480625 : ℝ) * (
        4536038452712509584595990732 * q ^ 6 +
        6518827027128826813679281423 * p * q ^ 5 +
        3874101936648563128894318515 * p ^ 2 * q ^ 4 +
        1217809731412589379600604345 * p ^ 3 * q ^ 3 +
        213396540346408737238644445 * p ^ 4 * q ^ 2 +
        19748661526774120076967192 * p ^ 5 * q + 753563727584598022949268 * p ^ 6) := by
      dsimp only [D0_1, Sq_1, D0_2, Sq_2, B1, B2, A1, OmV2, Nv, Dv, Ntm, Dtm,
        Nt0, Dt0, Nx, Dx]; ring
    rw [h]; positivity
  · have h : Sq_2 = (26873856 / 469176420906000390625 : ℝ) * (
        12244143293363259790615100666077339701746325190883795824 * q ^ 12 +
        34802610786651822408945869051639446120692699128328717272 * p * q ^ 11 +
        45121443171740923712402428809727494304275282487108518889 * p ^ 2 * q ^ 10 +
        35273829767785991314599638082930226342055077511385780770 * p ^ 3 * q ^ 9 +
        18512849840439410096571794359786871624707211574872822575 * p ^ 4 * q ^ 8 +
        6869589897411253371095783032578828185747506088110140908 * p ^ 5 * q ^ 7 +
        1847363385586649104990870316180109084600767398672066159 * p ^ 6 * q ^ 6 +
        362609202027394145033962361533676248664989397082385538 * p ^ 7 * q ^ 5 +
        51536283371723801506459816993888262698119467964026545 * p ^ 8 * q ^ 4 +
        5169709124310944781396538429858287521649081927619800 * p ^ 9 * q ^ 3 +
        347230767595310068499227206557520606328901194173384 * p ^ 10 * q ^ 2 +
        14012124470950381016196114071350975867032896478912 * p ^ 11 * q +
        256727378590098981113670933769159221721535719824 * p ^ 12) := by
      dsimp only [D0_1, Sq_1, D0_2, Sq_2, B1, B2, A1, OmV2, Nv, Dv, Ntm, Dtm,
        Nt0, Dt0, Nx, Dx]; ring
    rw [h]; positivity

/-- Nonnegative homogeneous polynomial certificate `R2_Br6` for
`bridge_split_ratio_of_bucket` on `t / r ∈ [1, 3]`. -/
theorem bridge_cert_R2_Br6 (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    BucketCert 1 3 1 1 3 1 19 9 26 10 (4 / 3) (2 / 21) (2 / 441) p q := by
  rw [bucketCert_iff]
  intro Dx Nx Nv Dv OmV2 Ntm Dtm Nt0 Dt0 A1 B1 D0_1 Sq_1 B2 D0_2 Sq_2
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h : D0_1 = (512 / 21609 : ℝ) * (
        4713722236550608408 * q ^ 6 + 7896579649397453444 * p * q ^ 5 +
        5483015803350334368 * p ^ 2 * q ^ 4 + 2019417625139689423 * p ^ 3 * q ^ 3 +
        416013474153737033 * p ^ 4 * q ^ 2 + 45445637084308257 * p ^ 5 * q +
        2056711362550515 * p ^ 6) := by
      dsimp only [D0_1, Sq_1, D0_2, Sq_2, B1, B2, A1, OmV2, Nv, Dv, Ntm, Dtm,
        Nt0, Dt0, Nx, Dx]; ring
    rw [h]; positivity
  · have h : Sq_1 = (262144 / 466948881 : ℝ) * (
        64714180574726300120906003802969664 * q ^ 12 +
        2641068381239854289817354059071685824 * p * q ^ 11 +
        7679326646159715552943870728091247632 * p ^ 2 * q ^ 10 +
        10416963495938632259313703398988545488 * p ^ 3 * q ^ 9 +
        8528103566039832632866080164289524840 * p ^ 4 * q ^ 8 +
        4662484685864728528137010109561786360 * p ^ 5 * q ^ 7 +
        1784967837700971068422225404871510777 * p ^ 6 * q ^ 6 +
        488000801615963255417361115381806502 * p ^ 7 * q ^ 5 +
        95252521669067072408872914165367087 * p ^ 8 * q ^ 4 +
        13006880901938281738362476555752716 * p ^ 9 * q ^ 3 +
        1183315397187421976844723961868055 * p ^ 10 * q ^ 2 +
        64550058729739806379405467115494 * p ^ 11 * q +
        1599528992597542221429156844329 * p ^ 12) := by
      dsimp only [D0_1, Sq_1, D0_2, Sq_2, B1, B2, A1, OmV2, Nv, Dv, Ntm, Dtm,
        Nt0, Dt0, Nx, Dx]; ring
    rw [h]; positivity
  · have h : D0_2 = (512 / 21609 : ℝ) * (
        2513039640040242328 * q ^ 6 + 4146829824667100420 * p * q ^ 5 +
        2826172978961447808 * p ^ 2 * q ^ 4 + 1017591228464496943 * p ^ 3 * q ^ 3 +
        204015570103395113 * p ^ 4 * q ^ 2 + 21579911898712257 * p ^ 5 * q +
        940324877483571 * p ^ 6) := by
      dsimp only [D0_1, Sq_1, D0_2, Sq_2, B1, B2, A1, OmV2, Nv, Dv, Ntm, Dtm,
        Nt0, Dt0, Nx, Dx]; ring
    rw [h]; positivity
  · have h : Sq_2 = (262144 / 466948881 : ℝ) * (
        776752446719354833836737237173528384 * q ^ 12 +
        2891421012060174337945752614561598400 * p * q ^ 11 +
        4808899410145039311351007768122874000 * p ^ 2 * q ^ 10 +
        4750029473330880408400712429504485712 * p ^ 3 * q ^ 9 +
        3114635721249429848184704581733566328 * p ^ 4 * q ^ 8 +
        1431996690077213839350335490131068904 * p ^ 5 * q ^ 7 +
        474307000338338995070363509478378089 * p ^ 6 * q ^ 6 +
        114222435196237767555938316621144598 * p ^ 7 * q ^ 5 +
        19877429522451305206555736761366591 * p ^ 8 * q ^ 4 +
        2441050705580400209869588128743004 * p ^ 9 * q ^ 3 +
        201066976644753695795514036922599 * p ^ 10 * q ^ 2 +
        9987491622138745301338517387190 * p ^ 11 * q +
        226577716152779377981182431817 * p ^ 12) := by
      dsimp only [D0_1, Sq_1, D0_2, Sq_2, B1, B2, A1, OmV2, Nv, Dv, Ntm, Dtm,
        Nt0, Dt0, Nx, Dx]; ring
    rw [h]; positivity

/-- Nonnegative homogeneous polynomial certificate `R2_Br11` for
`bridge_split_ratio_of_bucket` on `t / r ∈ [1, 32/11]`. -/
theorem bridge_cert_R2_Br11 (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    BucketCert 4 11 1 1 32 11 19 9 26 10 (5 / 4) (3 / 35) (6 / 1225) p q := by
  rw [bucketCert_iff]
  intro Dx Nx Nv Dv OmV2 Ntm Dtm Nt0 Dt0 A1 B1 D0_1 Sq_1 B2 D0_2 Sq_2
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h : D0_1 = (69696 / 1500625 : ℝ) * (
        45646809733303065475141446 * q ^ 6 + 78416720675666362215198837 * p * q ^ 5 +
        55843379720066028061276105 * p ^ 2 * q ^ 4 +
        21096331961101265331955195 * p ^ 3 * q ^ 3 +
        4458090068451009266556885 * p ^ 4 * q ^ 2 +
        499587133203011843767096 * p ^ 5 * q + 23193744396494288396692 * p ^ 6) := by
      dsimp only [D0_1, Sq_1, D0_2, Sq_2, B1, B2, A1, OmV2, Nv, Dv, Ntm, Dtm,
        Nt0, Dt0, Nx, Dx]; ring
    rw [h]; positivity
  · have h : Sq_1 = (4857532416 / 2251875390625 : ℝ) * (
        5772810039507859902744562180087201281869409470916 * q ^ 12 +
        176028575724428507053598441625838320996531971171604 * p * q ^ 11 +
        517561934753441235362916941525909753786291388998229 * p ^ 2 * q ^ 10 +
        717417586067131160582459853552220820778420097828710 * p ^ 3 * q ^ 9 +
        601984010743687136999910869109511030483237927598875 * p ^ 4 * q ^ 8 +
        337809914308011900689671968408642377317051266263072 * p ^ 5 * q ^ 7 +
        132862986528743264534192046967774571023713940231843 * p ^ 6 * q ^ 6 +
        37344144606361079747820367771057663530649515886718 * p ^ 7 * q ^ 5 +
        7498655245712076876339639873881194655976863619985 * p ^ 8 * q ^ 4 +
        1054028486978311373425690090148441680217231541800 * p ^ 9 * q ^ 3 +
        98769266225127410653349157640892237896318322056 * p ^ 10 * q ^ 2 +
        5553133336406334369264908814101354247255692864 * p ^ 11 * q +
        141919538211856660670507213480718333990142864 * p ^ 12) := by
      dsimp only [D0_1, Sq_1, D0_2, Sq_2, B1, B2, A1, OmV2, Nv, Dv, Ntm, Dtm,
        Nt0, Dt0, Nx, Dx]; ring
    rw [h]; positivity
  · have h : D0_2 = (69696 / 1500625 : ℝ) * (
        25924540241255137113573126 * q ^ 6 + 43725170137258438628809797 * p * q ^ 5 +
        30466098517831426911396505 * p ^ 2 * q ^ 4 +
        11216085021062945020858795 * p ^ 3 * q ^ 3 +
        2299132124922452572679685 * p ^ 4 * q ^ 2 +
        248589733497930409118776 * p ^ 5 * q + 11067116295564777588052 * p ^ 6) := by
      dsimp only [D0_1, Sq_1, D0_2, Sq_2, B1, B2, A1, OmV2, Nv, Dv, Ntm, Dtm,
        Nt0, Dt0, Nx, Dx]; ring
    rw [h]; positivity
  · have h : Sq_2 = (4857532416 / 2251875390625 : ℝ) * (
        152617179523241058929865044475268321910002875036876 * q ^ 12 +
        521380445193417205592821130292577857997303807374594 * p * q ^ 11 +
        809088596405091508037995483592295184485830918067969 * p ^ 2 * q ^ 10 +
        754151293597576384823096729289242014542334275361560 * p ^ 3 * q ^ 9 +
        470215355267496091791500250151711820474551050509875 * p ^ 4 * q ^ 8 +
        206580297377182326870737140555298561981487517004642 * p ^ 5 * q ^ 7 +
        65561991695227310666099747573156433322669466569423 * p ^ 6 * q ^ 6 +
        15142120958104131541332760156499984787423276249548 * p ^ 7 * q ^ 5 +
        2525444917458732658840778486429908471165362010585 * p ^ 8 * q ^ 4 +
        296594156750857970129242207294871641312431915800 * p ^ 9 * q ^ 3 +
        23281970680023222230173078831587646929308585416 * p ^ 10 * q ^ 2 +
        1096978179467684569197183463829304016294428704 * p ^ 11 * q +
        23473502870042060119055419885033331121554704 * p ^ 12) := by
      dsimp only [D0_1, Sq_1, D0_2, Sq_2, B1, B2, A1, OmV2, Nv, Dv, Ntm, Dtm,
        Nt0, Dt0, Nx, Dx]; ring
    rw [h]; positivity

end BucketCerts

end Papers.arxiv_2606_22538
