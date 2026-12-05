module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samir Adly, Vinh Thanh Ho, Huu Nhan Nguyen,
   "Accelerated Inertial Gradient Algorithms with Vanishing Tikhonov Regularization",
   arXiv:2601.23035, https://arxiv.org/abs/2601.23035. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2601_23035.LyapunovEstimates

/-!
# Discrete Lyapunov Descent and Energy Bound for TRIGA

Formalization of the discrete Lyapunov step inequality and integrated energy bound
(, `\eqref{theorem:grad-algo_main_inequa}`) for the Tikhonov
Regularized Inertial Gradient Algorithm (`TRIGA`) from Samir Adly, Vinh Thanh Ho, and Huu Nhan
Nguyen, *Accelerated Inertial Gradient Algorithms with Vanishing Tikhonov Regularization*
(`AHN_12-01-2026.tex`, `arXiv:2601.23035`).

## Main declarations

* `Papers.arxiv_2601_23035.triga_lyapunov_step`: one-step discrete Lyapunov inequality
  `\eqref{theorem:grad-algo_main_inequa}` at index `k ≥ k₀` under `2 ≤ k₀`, `s * ε k < 1`, and
  `δ * √(s * ε k) < 1`.
* `Papers.arxiv_2601_23035.triga_lyapunov_bound`: integrated energy bound from `k₀` to `k + 1`
  under `2 ≤ k₀`, `∀ j ≥ k₀, s * ε j < 1 ∧ δ * √(s * ε j) < 1`, and `1 + trigaMu s δ lam ε k₀ ≠ 0`.
* `Papers.arxiv_2601_23035.triga_lyapunov_bound_of_pred_lt`: specialization assuming
  `δ * √(s * ε (k₀ - 1)) < 1` (guaranteeing positive `trigaGamma` weights).
* `Papers.arxiv_2601_23035.exists_triga_lyapunov_bound`: unconditional asymptotic version yielding
  `N ≥ max k₀ 2` from `IsTikhonovSchedule ε` and `TrigaK0` alone.

## Source correspondence

Anchored to `AHN_12-01-2026.tex` (`arXiv:2601.23035`):
*  / `\eqref{theorem:grad-algo_main_inequa}` (lines 482–759):
  `triga_lyapunov_step`, `triga_lyapunov_bound`, `triga_lyapunov_bound_of_pred_lt`,
  `exists_triga_lyapunov_bound`.

## Formalization Notes

See `Papers/arxiv_2601_23035/LyapunovErratum.lean` (`errata_theorem_grad_algo_fixed_k0_false`)
and `README.md#formalization-notes` for the fixed-`k₀` denominator sign discrepancy at
`k = k₀` resolved here by `exists_triga_lyapunov_bound` and `triga_lyapunov_bound`.
-/

public section

namespace Papers.arxiv_2601_23035

noncomputable section

open Filter Finset Set Topology
open scoped BigOperators InnerProductSpace

/-! ### Coefficient nonpositivity from $(\mathcal{K}_0)$ -/

section CoefficientBounds

private lemma triga_zeta_nonpos {s L a b q δ lam : ℝ} {ε : ℕ → ℝ} {k₀ k : ℕ}
    (hε : IsTikhonovSchedule ε) (hk₀ : 1 ≤ k₀) (hk : k₀ ≤ k)
    (hs : 0 < s) (hδ : 0 < δ) (hlam : lam < δ)
    (hsε : s * ε k < 1) (hδsε : δ * Real.sqrt (s * ε k) < 1)
    (hK0 : TrigaK0 δ s L ε k₀ a b q lam) :
    trigaMu s δ lam ε (k + 1) * trigaAlpha s q δ ε (k + 1) -
      s * trigaTau s lam ε (k + 1) /
        ((1 - δ * Real.sqrt (s * ε k)) * (1 - s * ε k)) ≤ 0 := by
  have hk1 : 1 ≤ k := hk₀.trans hk
  have hεk : 0 < ε k := hε.pos hk1
  have hεk1 : 0 < ε (k + 1) := hε.pos (by omega)
  have hμ_pos : 0 < trigaMu s δ lam ε (k + 1) :=
    trigaMu_succ_pos hε hk1 hs hδ hlam hδsε
  have hα_le : trigaAlpha s q δ ε (k + 1) ≤ trigaAlpha s q δ ε k :=
    trigaAlpha_antitoneOn hs.le (by linarith [hK0.q_pos]) hδ.le
      (hε.antitoneOn.mono fun _ (hj : k ≤ _) ↦ hk1.trans hj)
      (fun j (hj : k ≤ j) ↦ (mul_le_mul_of_nonneg_left (hε.le_of_le hk1 hj) hs.le).trans_lt hsε)
      (fun j (hj : k ≤ j) ↦ (mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hε.le_of_le hk1 hj) hs.le))
        hδ.le).trans_lt hδsε)
      (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (Nat.le_succ k)) (Nat.le_succ k)
  have hstep1 := mul_le_mul_of_nonneg_left hα_le hμ_pos.le
  have hden2 : 1 - s * ε k ≠ 0 := (sub_pos.mpr hsε).ne'
  have hσ_pos : 0 < (1 - δ * Real.sqrt (s * ε k)) * (1 - s * ε k) :=
    mul_pos (sub_pos.mpr hδsε) (sub_pos.mpr hsε)
  have hε_ne : Real.sqrt (ε k) ≠ 0 := (Real.sqrt_pos.mpr hεk).ne'
  have hε1_ne : Real.sqrt (ε (k + 1)) ≠ 0 := (Real.sqrt_pos.mpr hεk1).ne'
  have hid :
      trigaMu s δ lam ε (k + 1) * trigaAlpha s q δ ε k -
          s * trigaTau s lam ε (k + 1) / ((1 - δ * Real.sqrt (s * ε k)) * (1 - s * ε k)) =
        s * Real.sqrt (s * ε k) / ((1 - δ * Real.sqrt (s * ε k)) * (1 - s * ε k)) *
          ((1 + q) * (1 / Real.sqrt (s * ε (k + 1)) - 1 / Real.sqrt (s * ε k) +
            δ / (1 - δ * Real.sqrt (s * ε k)) - lam) - lam * Real.sqrt (ε (k + 1) / ε k)) := by
    rw [trigaMu_succ, trigaAlpha_def, trigaTau_def, Real.sqrt_mul hs.le,
      Real.sqrt_mul hs.le, Real.sqrt_div hεk1.le]
    have hsk_ne : Real.sqrt s ≠ 0 := (Real.sqrt_pos.mpr hs).ne'
    have hden1 : 1 - δ * Real.sqrt (s * ε k) ≠ 0 := (sub_pos.mpr hδsε).ne'
    have hden1' : 1 - δ * (Real.sqrt s * Real.sqrt (ε k)) ≠ 0 := by
      rwa [← Real.sqrt_mul hs.le]
    field_simp [hden1, hden1', hden2, hsk_ne, hε_ne, hε1_ne]
    ring
  have hci := hK0.cond_i hk
  have hcoef_nn : 0 ≤ s * Real.sqrt (s * ε k) / ((1 - δ * Real.sqrt (s * ε k)) * (1 - s * ε k)) :=
    div_nonneg (mul_nonneg hs.le (Real.sqrt_nonneg _)) hσ_pos.le
  linarith [mul_nonpos_of_nonneg_of_nonpos hcoef_nn hci]

private lemma triga_eta_nonpos {s L a b q δ lam : ℝ} {ε : ℕ → ℝ} {k₀ k : ℕ}
    (hε : IsTikhonovSchedule ε) (hk₀ : 1 ≤ k₀) (hk : k₀ ≤ k)
    (hs : 0 < s) (hδ : 0 < δ) (hsε : s * ε k < 1) (hδsε : δ * Real.sqrt (s * ε k) < 1)
    (hK0 : TrigaK0 δ s L ε k₀ a b q lam) :
    trigaTau s lam ε (k + 1) * (trigaTau s lam ε (k + 1) - trigaTau s lam ε k) +
      trigaTau s lam ε k * trigaTau s lam ε (k + 1) ^ 2 / (2 * b) +
      trigaMu s δ lam ε (k + 1) * trigaTau s lam ε (k + 1) ^ 2 / 2 -
      s * ε k * trigaTau s lam ε (k + 1) /
        (2 * ((1 - δ * Real.sqrt (s * ε k)) * (1 - s * ε k))) ≤ 0 := by
  have hk1 : 1 ≤ k := hk₀.trans hk
  have hεk : 0 < ε k := hε.pos hk1
  have hεk1 : 0 < ε (k + 1) := hε.pos (by omega)
  have hε_le : ε (k + 1) ≤ ε k := hε.le_of_le hk1 (Nat.le_succ k)
  have hlam : 0 < lam := hK0.lam_pos
  have hτk1 : 0 < trigaTau s lam ε (k + 1) := trigaTau_pos hlam hs hεk1
  have hτ_le : trigaTau s lam ε (k + 1) ≤ trigaTau s lam ε k :=
    trigaTau_antitoneOn hlam.le hs.le (hε.antitoneOn.mono fun _ (hj : k ≤ _) ↦ hk1.trans hj)
      (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (Nat.le_succ k)) (Nat.le_succ k)
  have hdτ : trigaTau s lam ε (k + 1) - trigaTau s lam ε k ≤ 0 := sub_nonpos.mpr hτ_le
  have hden1 : 0 < 1 - δ * Real.sqrt (s * ε k) := sub_pos.mpr hδsε
  have hden2 : 0 < 1 - s * ε k := sub_pos.mpr hsε
  have hσ_pos : 0 < (1 - δ * Real.sqrt (s * ε k)) * (1 - s * ε k) := mul_pos hden1 hden2
  have hσ_lt : (1 - δ * Real.sqrt (s * ε k)) * (1 - s * ε k) < 1 := by
    have h1 : 1 - δ * Real.sqrt (s * ε k) < 1 :=
      sub_lt_self 1 (mul_pos hδ (Real.sqrt_pos.mpr (mul_pos hs hεk)))
    have h2 : 1 - s * ε k < 1 := sub_lt_self 1 (mul_pos hs hεk)
    nlinarith
  have hμ_id :
      trigaMu s δ lam ε (k + 1) * trigaTau s lam ε (k + 1) ^ 2 / 2 =
        -((trigaTau s lam ε (k + 1) - trigaTau s lam ε k) * trigaTau s lam ε (k + 1) / 2) -
          trigaTau s lam ε k * trigaTau s lam ε (k + 1) ^ 2 / 2 +
          trigaTau s lam ε (k + 1) ^ 2 / 2 *
            (δ * Real.sqrt (s * ε k) / (1 - δ * Real.sqrt (s * ε k))) := by
    have hvan := trigaTau_mul_add_mu_eq s δ lam hs.le hεk1 hden1.ne'
    have hmul :
        trigaMu s δ lam ε (k + 1) * trigaTau s lam ε (k + 1) =
          -(trigaTau s lam ε (k + 1) - trigaTau s lam ε k) -
            trigaTau s lam ε (k + 1) * trigaTau s lam ε k +
            trigaTau s lam ε (k + 1) * (δ * Real.sqrt (s * ε k)) /
              (1 - δ * Real.sqrt (s * ε k)) := by linarith
    calc
      trigaMu s δ lam ε (k + 1) * trigaTau s lam ε (k + 1) ^ 2 / 2 =
          (trigaMu s δ lam ε (k + 1) * trigaTau s lam ε (k + 1)) *
            trigaTau s lam ε (k + 1) / 2 := by ring
      _ = (-(trigaTau s lam ε (k + 1) - trigaTau s lam ε k) -
            trigaTau s lam ε (k + 1) * trigaTau s lam ε k +
            trigaTau s lam ε (k + 1) * (δ * Real.sqrt (s * ε k)) /
              (1 - δ * Real.sqrt (s * ε k))) * trigaTau s lam ε (k + 1) / 2 := by rw [hmul]
      _ = _ := by ring
  have hdtau_neg :
      trigaTau s lam ε (k + 1) * (trigaTau s lam ε (k + 1) - trigaTau s lam ε k) / 2 ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hτk1.le hdτ) two_pos.le
  have hσ_bd :
      s * ε k * trigaTau s lam ε (k + 1) / 2 ≤
        s * ε k * trigaTau s lam ε (k + 1) /
          (2 * ((1 - δ * Real.sqrt (s * ε k)) * (1 - s * ε k))) := by
    have hnum_nn : 0 ≤ s * ε k * trigaTau s lam ε (k + 1) := by positivity
    simpa [div_div, mul_comm 2] using
      div_le_div_of_nonneg_left (div_nonneg hnum_nn two_pos.le) hσ_pos hσ_lt.le
  have hτk_bd :
      trigaTau s lam ε (k + 1) ^ 2 * Real.sqrt (s * ε k) / (2 * lam) ≤
        s * ε k * trigaTau s lam ε (k + 1) / 2 := by
    rw [trigaTau_def]
    have hsq : Real.sqrt (s * ε k) ^ 2 = s * ε k := Real.sq_sqrt (mul_pos hs hεk).le
    have hle_sqrt : Real.sqrt (s * ε (k + 1)) ≤ Real.sqrt (s * ε k) :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hε_le hs.le)
    have h1 : lam * Real.sqrt (s * ε (k + 1)) * Real.sqrt (s * ε k) ≤ lam * (s * ε k) := by
      have hm := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hle_sqrt (Real.sqrt_nonneg (s * ε k))) hlam.le
      rwa [← sq, hsq, ← mul_assoc] at hm
    have h3 :
        (lam * Real.sqrt (s * ε (k + 1))) ^ 2 * Real.sqrt (s * ε k) / (2 * lam) ≤
          (lam * (s * ε k)) * (lam * Real.sqrt (s * ε (k + 1))) / (2 * lam) := by
      have hmul := mul_le_mul_of_nonneg_right h1 hτk1.le
      rw [trigaTau_def] at hmul
      have hdiv := div_le_div_of_nonneg_right hmul (by positivity : 0 ≤ 2 * lam)
      refine hdiv.trans_eq' ?_
      ring
    have h4 :
        (lam * (s * ε k)) * (lam * Real.sqrt (s * ε (k + 1))) / (2 * lam) =
          s * ε k * (lam * Real.sqrt (s * ε (k + 1))) / 2 := by
      field_simp [hlam.ne']
    linarith
  have hci_scaled :
      trigaTau s lam ε (k + 1) ^ 2 / 2 *
          ((1 - b) / b * trigaTau s lam ε k +
            δ * Real.sqrt (s * ε k) / (1 - δ * Real.sqrt (s * ε k))) -
        trigaTau s lam ε (k + 1) ^ 2 * Real.sqrt (s * ε k) / (2 * lam) =
        trigaTau s lam ε (k + 1) ^ 2 * Real.sqrt (s * ε k) / (2 * lam) *
          ((1 - b) / b * lam ^ 2 + δ * lam / (1 - δ * Real.sqrt (s * ε k)) - 1) := by
    simp only [trigaTau_def]
    field_simp [hK0.b_pos.ne', hlam.ne', hden1.ne']
  have hcii := hK0.cond_ii hk
  have hcoef_nn : 0 ≤ trigaTau s lam ε (k + 1) ^ 2 * Real.sqrt (s * ε k) / (2 * lam) := by
    positivity
  have hneg := mul_nonpos_of_nonneg_of_nonpos hcoef_nn hcii
  have hsum_id :
      trigaTau s lam ε (k + 1) * (trigaTau s lam ε (k + 1) - trigaTau s lam ε k) +
          trigaTau s lam ε k * trigaTau s lam ε (k + 1) ^ 2 / (2 * b) +
          trigaMu s δ lam ε (k + 1) * trigaTau s lam ε (k + 1) ^ 2 / 2 -
          s * ε k * trigaTau s lam ε (k + 1) /
            (2 * ((1 - δ * Real.sqrt (s * ε k)) * (1 - s * ε k))) =
        trigaTau s lam ε (k + 1) * (trigaTau s lam ε (k + 1) - trigaTau s lam ε k) / 2 +
          (trigaTau s lam ε (k + 1) ^ 2 / 2 *
            ((1 - b) / b * trigaTau s lam ε k +
              δ * Real.sqrt (s * ε k) / (1 - δ * Real.sqrt (s * ε k))) -
            s * ε k * trigaTau s lam ε (k + 1) /
              (2 * ((1 - δ * Real.sqrt (s * ε k)) * (1 - s * ε k)))) := by
    rw [hμ_id]
    field_simp [hK0.b_pos.ne']
    ring
  linarith

private lemma triga_nu_nonpos {s L a b q δ lam : ℝ} {ε : ℕ → ℝ} {k₀ k : ℕ}
    (hε : IsTikhonovSchedule ε) (hk₀ : 1 ≤ k₀) (hk : k₀ ≤ k)
    (hs : 0 < s) (hδ : 0 < δ) (hsε : s * ε k < 1) (hδsε : δ * Real.sqrt (s * ε k) < 1)
    (hK0 : TrigaK0 δ s L ε k₀ a b q lam) :
    trigaTau s lam ε k - δ * Real.sqrt (s * ε k) / (1 - δ * Real.sqrt (s * ε k)) +
      trigaTau s lam ε k / (2 * a) +
      (trigaMu s δ lam ε (k + 1) + trigaBeta s q δ ε (k + 1)) / 2 -
      trigaBeta s q δ ε k / (2 * (1 - δ * Real.sqrt (s * ε k)) ^ 2) +
      trigaMu s δ lam ε (k + 1) * trigaBeta s q δ ε (k + 1) / 2 -
      trigaAlpha s q δ ε k * ε k / 2 ≤ 0 := by
  have hk1 : 1 ≤ k := hk₀.trans hk
  have hεk : 0 < ε k := hε.pos hk1
  have hεk1 : 0 < ε (k + 1) := hε.pos (by omega)
  have hq : 0 < q := hK0.q_pos
  have hlam : 0 < lam := hK0.lam_pos
  have hden1 : 0 < 1 - δ * Real.sqrt (s * ε k) := sub_pos.mpr hδsε
  have hα_pos : 0 < trigaAlpha s q δ ε k := trigaAlpha_pos hs hq hsε hδsε
  have hμ_pos : 0 < trigaMu s δ lam ε (k + 1) :=
    trigaMu_succ_pos hε hk1 hs hδ hK0.lam_lt_delta hδsε
  have h1μ_pos : 0 < 1 + trigaMu s δ lam ε (k + 1) := by linarith
  have huk : 0 < δ * Real.sqrt (s * ε k) := mul_pos hδ (Real.sqrt_pos.mpr (mul_pos hs hεk))
  have huk1 : 0 < δ * Real.sqrt (s * ε (k + 1)) :=
    mul_pos hδ (Real.sqrt_pos.mpr (mul_pos hs hεk1))
  have hdrop1 : 0 ≤ q * (1 + trigaMu s δ lam ε (k + 1)) * (δ * Real.sqrt (s * ε (k + 1))) / 2 :=
    by positivity
  have hdrop2 : 0 ≤ trigaAlpha s q δ ε k * ε k / 2 := by positivity
  have hdrop3 : 0 ≤ q * δ ^ 2 * Real.sqrt (s * ε k) * Real.sqrt (s * ε (k + 1)) /
      (2 * (1 - δ * Real.sqrt (s * ε k))) := by positivity
  have hu_le :
      -(δ * Real.sqrt (s * ε k) / (2 * (1 - δ * Real.sqrt (s * ε k)))) ≤
        -(δ * Real.sqrt (s * ε k) / 2) := by
    have hlt : 1 - δ * Real.sqrt (s * ε k) ≤ 1 := sub_le_self 1 huk.le
    have hdiv : δ * Real.sqrt (s * ε k) ≤ δ * Real.sqrt (s * ε k) / (1 - δ * Real.sqrt (s * ε k)) :=
      (le_div_iff₀ hden1).mpr (mul_le_of_le_one_right huk.le hlt)
    have hdiv2 := div_le_div_of_nonneg_right hdiv two_pos.le
    rw [div_div, mul_comm _ 2] at hdiv2
    linarith
  have hid :
      trigaTau s lam ε k - δ * Real.sqrt (s * ε k) / (1 - δ * Real.sqrt (s * ε k)) +
          trigaTau s lam ε k / (2 * a) +
          (trigaMu s δ lam ε (k + 1) + trigaBeta s q δ ε (k + 1)) / 2 -
          trigaBeta s q δ ε k / (2 * (1 - δ * Real.sqrt (s * ε k)) ^ 2) +
          trigaMu s δ lam ε (k + 1) * trigaBeta s q δ ε (k + 1) / 2 -
          trigaAlpha s q δ ε k * ε k / 2 +
          q * (1 + trigaMu s δ lam ε (k + 1)) * (δ * Real.sqrt (s * ε (k + 1))) / 2 +
          trigaAlpha s q δ ε k * ε k / 2 =
        (1 + a * (1 - q)) * lam / (2 * a) * Real.sqrt (s * ε k) -
          δ * Real.sqrt (s * ε k) / (2 * (1 - δ * Real.sqrt (s * ε k))) +
          (1 + q) / 2 * Real.sqrt (s * ε k) *
            (1 / Real.sqrt (s * ε (k + 1)) - 1 / Real.sqrt (s * ε k)) := by
    simp only [trigaTau_def, trigaBeta_def, trigaMu_succ, Real.sqrt_mul hs.le]
    have hsne : Real.sqrt s ≠ 0 := (Real.sqrt_pos.mpr hs).ne'
    have hene : Real.sqrt (ε k) ≠ 0 := (Real.sqrt_pos.mpr hεk).ne'
    have he1ne : Real.sqrt (ε (k + 1)) ≠ 0 := (Real.sqrt_pos.mpr hεk1).ne'
    have hden' : 1 - δ * (Real.sqrt s * Real.sqrt (ε k)) ≠ 0 := by
      simpa only [Real.sqrt_mul hs.le] using hden1.ne'
    have hden'' : 1 - Real.sqrt s * Real.sqrt (ε k) * δ ≠ 0 := by
      rw [mul_comm (Real.sqrt s * Real.sqrt (ε k)) δ]
      exact hden'
    have ha_ne : a ≠ 0 := hK0.a_pos.ne'
    field_simp
    ring
  have hpsi := hK0.cond_iii hk
  have hcoef : 0 ≤ Real.sqrt (s * ε k) / 2 := by positivity
  have hrhs_le :
      (1 + a * (1 - q)) * lam / (2 * a) * Real.sqrt (s * ε k) -
          δ * Real.sqrt (s * ε k) / 2 +
          (1 + q) / 2 * Real.sqrt (s * ε k) *
            (1 / Real.sqrt (s * ε (k + 1)) - 1 / Real.sqrt (s * ε k)) +
          q * δ ^ 2 * Real.sqrt (s * ε k) * Real.sqrt (s * ε (k + 1)) /
            (2 * (1 - δ * Real.sqrt (s * ε k))) =
        Real.sqrt (s * ε k) / 2 *
          ((1 + a * (1 - q)) * lam / a - δ +
            (1 + q) * (1 / Real.sqrt (s * ε (k + 1)) - 1 / Real.sqrt (s * ε k)) +
            q * δ ^ 2 * Real.sqrt (s * ε (k + 1)) / (1 - δ * Real.sqrt (s * ε k))) := by
    field_simp [hden1.ne']
  linarith [mul_nonpos_of_nonneg_of_nonpos hcoef hpsi]

private lemma triga_xi_nonpos {s L a b q δ lam : ℝ} {ε : ℕ → ℝ} {k₀ k : ℕ}
    (hs : 0 < s) (hsε : s * ε k < 1) (hδsε : δ * Real.sqrt (s * ε k) < 1)
    (hk : k₀ ≤ k) (hK0 : TrigaK0 δ s L ε k₀ a b q lam) :
    L * s ^ 2 * trigaAlpha s q δ ε k / 2 +
      L * s ^ 3 * trigaTau s lam ε (k + 1) /
        (2 * ((1 - δ * Real.sqrt (s * ε k)) * (1 - s * ε k))) -
      trigaBeta s q δ ε k * s ^ 2 / (2 * (1 - δ * Real.sqrt (s * ε k)) ^ 2) ≤ 0 := by
  have hden1 : 0 < 1 - δ * Real.sqrt (s * ε k) := sub_pos.mpr hδsε
  have hden2 : 0 < 1 - s * ε k := sub_pos.mpr hsε
  have hσ_pos : 0 < (1 - δ * Real.sqrt (s * ε k)) * (1 - s * ε k) := mul_pos hden1 hden2
  have hid :
      L * s ^ 2 * trigaAlpha s q δ ε k / 2 +
          L * s ^ 3 * trigaTau s lam ε (k + 1) /
            (2 * ((1 - δ * Real.sqrt (s * ε k)) * (1 - s * ε k))) -
          trigaBeta s q δ ε k * s ^ 2 / (2 * (1 - δ * Real.sqrt (s * ε k)) ^ 2) =
        s ^ 2 / (2 * ((1 - δ * Real.sqrt (s * ε k)) * (1 - s * ε k))) *
          (L * s * (1 + lam * Real.sqrt (s * ε (k + 1))) + q * ((L + ε k) * s - 1)) := by
    rw [trigaAlpha_def, trigaTau_def, trigaBeta_def]
    field_simp [hden1.ne', hden2.ne']
    ring
  rw [hid]
  exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg (sq_nonneg s) (by linarith)) (hK0.cond_iv hk)

end CoefficientBounds

/-! ### Main Lyapunov theorems and Erratum 1 -/

section LyapunovTheorems

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **One-step discrete Lyapunov inequality**:
at any index `k ≥ k₀` with `2 ≤ k₀`, `s * ε k < 1`, and `δ * √(s * ε k) < 1`,
`E_{k+1} - E_k + μ_{k+1} E_{k+1} ≤ (θ_k / 2) * ‖x*‖^2`. -/
theorem triga_lyapunov_step {L s a b q δ lam : ℝ} {f : H → ℝ} {g : H → H}
    {ε : ℕ → ℝ} {x y : ℕ → H} {k₀ k : ℕ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_lip : TauCeti.HasLipschitzGrad L f g)
    (hne : (minimizerSet f).Nonempty) (hε : IsTikhonovSchedule ε)
    (hs : 0 < s) (htriga : IsTrigaSeq g ε δ s x y) (hK0 : TrigaK0 δ s L ε k₀ a b q lam)
    (hk₀ : 2 ≤ k₀) (hk : k₀ ≤ k)
    (hsε : s * ε k < 1) (hδsε : δ * Real.sqrt (s * ε k) < 1) :
    trigaStdEnergy f ε s q δ lam x (k + 1) - trigaStdEnergy f ε s q δ lam x k +
        trigaMu s δ lam ε (k + 1) * trigaStdEnergy f ε s q δ lam x (k + 1) ≤
      trigaTheta s a b q δ lam ε k / 2 * ‖minNormMinimizer f‖ ^ 2 := by
  have hk1 : 1 ≤ k := by omega
  have hεk : 0 < ε k := hε.pos hk1
  have hmix := triga_mix_step_le hf_conv hf_lip hne hε (by omega) hK0.a_pos hK0.b_pos hs
    hK0.lam_pos hsε hδsε htriga
  have hkin := triga_kin_step_eq (q := q) (lam := lam) htriga hk1 (sub_pos.mpr hδsε).ne'
  have hpot := triga_pot_step_le hf_conv hf_lip hne hε hk1 hs hK0.q_pos hK0.delta_pos
    hK0.lam_lt_delta hsε hδsε htriga
  have hzeta := triga_zeta_nonpos hε (by omega) hk hs hK0.delta_pos hK0.lam_lt_delta hsε hδsε hK0
  have heta := triga_eta_nonpos hε (by omega) hk hs hK0.delta_pos hsε hδsε hK0
  have hnu := triga_nu_nonpos hε (by omega) hk hs hK0.delta_pos hsε hδsε hK0
  have hxi := triga_xi_nonpos hs hsε hδsε hk hK0
  have hphi_nn : 0 ≤ tikhonovObj f (ε k) (x (k + 1)) -
      tikhonovObj f (ε k) (viscosityPoint f (ε k)) :=
    sub_nonneg.mpr (isMinOn_iff.mp (viscosityPoint_isMinOn hf_conv hf_lip.continuous hεk)
      (x (k + 1)) (Set.mem_univ _))
  have ht1 : (trigaMu s δ lam ε (k + 1) * trigaAlpha s q δ ε (k + 1) -
      s * trigaTau s lam ε (k + 1) / ((1 - δ * Real.sqrt (s * ε k)) * (1 - s * ε k))) *
      (tikhonovObj f (ε k) (x (k + 1)) - tikhonovObj f (ε k) (viscosityPoint f (ε k))) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hzeta hphi_nn
  have ht2 : _ * ‖x (k + 1) - viscosityPoint f (ε k)‖ ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg heta (sq_nonneg _)
  have ht3 : _ * ‖x (k + 1) - x k‖ ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hnu (sq_nonneg _)
  have ht4 : _ * ‖tikhonovGrad g (ε k) (y k)‖ ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hxi (sq_nonneg _)
  have hcancel := trigaAlpha_cancel_eq s q δ ε k (sub_pos.mpr hδsε).ne' (sub_pos.mpr hsε).ne'
  have hinner_zero :
      (-s / (1 - δ * Real.sqrt (s * ε k)) -
          trigaBeta s q δ ε k * s / (1 - δ * Real.sqrt (s * ε k)) ^ 2 +
          trigaAlpha s q δ ε k * (1 - s * ε k)) *
        ⟪tikhonovGrad g (ε k) (y k), x (k + 1) - x k⟫_ℝ = 0 := by
    rw [hcancel, zero_mul]
  have hstep_eq :
      trigaStdEnergy f ε s q δ lam x (k + 1) - trigaStdEnergy f ε s q δ lam x k +
          trigaMu s δ lam ε (k + 1) * trigaStdEnergy f ε s q δ lam x (k + 1) =
        (trigaEnergyMix f ε (trigaTau s lam ε) x (k + 1) -
            trigaEnergyMix f ε (trigaTau s lam ε) x k +
            trigaMu s δ lam ε (k + 1) * trigaEnergyMix f ε (trigaTau s lam ε) x (k + 1)) +
          (trigaEnergyKin (trigaBeta s q δ ε) x (k + 1) -
            trigaEnergyKin (trigaBeta s q δ ε) x k +
            trigaMu s δ lam ε (k + 1) * trigaEnergyKin (trigaBeta s q δ ε) x (k + 1)) +
          (trigaEnergyPot f ε (trigaAlpha s q δ ε) x (k + 1) -
            trigaEnergyPot f ε (trigaAlpha s q δ ε) x k +
            trigaMu s δ lam ε (k + 1) * trigaEnergyPot f ε (trigaAlpha s q δ ε) x (k + 1)) := by
    simp only [trigaStdEnergy_def, trigaEnergy_def]
    ring
  have hrhs_le :=
    add_nonpos (add_nonpos (add_nonpos ht1 ht2) (add_nonpos ht3 ht4)) (le_of_eq hinner_zero)
  have hsum := add_le_add (add_le_add hmix (le_of_eq hkin)) hpot
  rw [← hstep_eq] at hsum
  refine hsum.trans (le_trans (le_of_eq ?_) (add_le_of_nonpos_left hrhs_le))
  have ha_ne : a ≠ 0 := hK0.a_pos.ne'
  have hb_ne : b ≠ 0 := hK0.b_pos.ne'
  have hden1_ne : 1 - δ * Real.sqrt (s * ε k) ≠ 0 := (sub_pos.mpr hδsε).ne'
  have hden2_ne : 1 - s * ε k ≠ 0 := (sub_pos.mpr hsε).ne'
  have hεprev_ne : ε (k - 1) ≠ 0 := (hε.pos (by omega)).ne'
  rw [trigaTheta_eq_tau_alpha]
  field_simp
  ring

private lemma triga_lyapunov_telescope {L s a b q δ lam : ℝ} {f : H → ℝ} {g : H → H}
    {ε : ℕ → ℝ} {x y : ℕ → H} {k₀ : ℕ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_lip : TauCeti.HasLipschitzGrad L f g)
    (hne : (minimizerSet f).Nonempty) (hε : IsTikhonovSchedule ε)
    (hs : 0 < s) (htriga : IsTrigaSeq g ε δ s x y) (hK0 : TrigaK0 δ s L ε k₀ a b q lam)
    (hk₀ : 2 ≤ k₀) (hpos : ∀ k ≥ k₀, s * ε k < 1 ∧ δ * Real.sqrt (s * ε k) < 1)
    {k : ℕ} (hk : k₀ ≤ k) :
    let P : ℕ → ℝ := fun n ↦ ∏ j ∈ Finset.Icc (k₀ + 1) n, (1 + trigaMu s δ lam ε j)
    P (k + 1) * trigaStdEnergy f ε s q δ lam x (k + 1) ≤
      trigaStdEnergy f ε s q δ lam x k₀ +
        1 / 2 * (∑ j ∈ Finset.Icc k₀ k, P j * trigaTheta s a b q δ lam ε j) *
          ‖minNormMinimizer f‖ ^ 2 := by
  intro P
  have hP_pos : ∀ n : ℕ, 0 < P n := fun n ↦ by
    refine Finset.prod_pos fun j hj ↦ ?_
    have hj_ge : k₀ + 1 ≤ j := (Finset.mem_Icc.mp hj).1
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    have hmk : k₀ ≤ m := by omega
    linarith [trigaMu_succ_pos hε (by omega : 1 ≤ m) hs hK0.delta_pos hK0.lam_lt_delta
      (hpos m hmk).2]
  have hP_succ : ∀ j ≥ k₀, P (j + 1) = P j * (1 + trigaMu s δ lam ε (j + 1)) := fun j hj ↦ by
    change (∏ i ∈ Finset.Icc (k₀ + 1) (j + 1), (1 + trigaMu s δ lam ε i)) =
      (∏ i ∈ Finset.Icc (k₀ + 1) j, (1 + trigaMu s δ lam ε i)) * (1 + trigaMu s δ lam ε (j + 1))
    rw [Finset.prod_Icc_succ_top (by omega)]
  have hstep : ∀ j ≥ k₀,
      P (j + 1) * trigaStdEnergy f ε s q δ lam x (j + 1) -
          P j * trigaStdEnergy f ε s q δ lam x j ≤
        P j * (trigaTheta s a b q δ lam ε j / 2 * ‖minNormMinimizer f‖ ^ 2) := fun j hj ↦ by
    have h1 := triga_lyapunov_step hf_conv hf_lip hne hε hs htriga hK0 hk₀ hj
      (hpos j hj).1 (hpos j hj).2
    have h2 := mul_le_mul_of_nonneg_left h1 (hP_pos j).le
    rw [hP_succ j hj]
    linarith
  have hind : ∀ n : ℕ, k₀ ≤ n →
      P (n + 1) * trigaStdEnergy f ε s q δ lam x (n + 1) -
          P k₀ * trigaStdEnergy f ε s q δ lam x k₀ ≤
        ∑ j ∈ Finset.Icc k₀ n,
          P j * (trigaTheta s a b q δ lam ε j / 2 * ‖minNormMinimizer f‖ ^ 2) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      simpa using hstep k₀ le_rfl
    | succ m hm ihm =>
      rw [Finset.sum_Icc_succ_top (by omega)]
      linarith [hstep (m + 1) (by omega)]
  have hP0 : P k₀ = 1 := by
    change (∏ i ∈ Finset.Icc (k₀ + 1) k₀, (1 + trigaMu s δ lam ε i)) = 1
    rw [Finset.Icc_eq_empty (by omega), Finset.prod_empty]
  have hsum_eq :
      ∑ j ∈ Finset.Icc k₀ k, P j * (trigaTheta s a b q δ lam ε j / 2 * ‖minNormMinimizer f‖ ^ 2) =
        1 / 2 * (∑ j ∈ Finset.Icc k₀ k, P j * trigaTheta s a b q δ lam ε j) *
          ‖minNormMinimizer f‖ ^ 2 := by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hk_res := hind k hk
  rw [hP0, one_mul, hsum_eq] at hk_res
  linarith

private lemma trigaGamma_eq_mul_tail (s δ lam : ℝ) (ε : ℕ → ℝ) {k₀ n : ℕ} (hn : k₀ ≤ n) :
    trigaGamma s δ lam ε k₀ n =
      (1 + trigaMu s δ lam ε k₀) *
        ∏ j ∈ Finset.Icc (k₀ + 1) n, (1 + trigaMu s δ lam ε j) := by
  rw [trigaGamma_def, ← Finset.insert_Icc_succ_left_eq_Icc hn, Finset.prod_insert]
  · simp only [Order.succ_eq_add_one]
  · intro h
    have h1 := (Finset.mem_Icc.mp h).1
    simp [Order.succ_eq_add_one] at h1

/-- **Integrated discrete Lyapunov energy bound**:
for `k₀ ≥ 2`, `∀ j ≥ k₀, s * ε j < 1 ∧ δ * √(s * ε j) < 1`, and `1 + trigaMu s δ lam ε k₀ ≠ 0`,
for every `k ≥ k₀`,
`E_{k+1} ≤ (γ_{k₀} / γ_{k+1}) E_{k₀} + (1 / (2 γ_{k+1})) (∑_{j=k₀}^k γ_j θ_j) ‖x*‖^2`. -/
theorem triga_lyapunov_bound {L s a b q δ lam : ℝ} {f : H → ℝ} {g : H → H}
    {ε : ℕ → ℝ} {x y : ℕ → H} {k₀ : ℕ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_lip : TauCeti.HasLipschitzGrad L f g)
    (hne : (minimizerSet f).Nonempty) (hε : IsTikhonovSchedule ε)
    (hs : 0 < s) (htriga : IsTrigaSeq g ε δ s x y) (hK0 : TrigaK0 δ s L ε k₀ a b q lam)
    (hk₀ : 2 ≤ k₀) (hpos : ∀ k ≥ k₀, s * ε k < 1 ∧ δ * Real.sqrt (s * ε k) < 1)
    (hγ₀ : 1 + trigaMu s δ lam ε k₀ ≠ 0) {k : ℕ} (hk : k₀ ≤ k) :
    trigaStdEnergy f ε s q δ lam x (k + 1) ≤
      trigaGamma s δ lam ε k₀ k₀ / trigaGamma s δ lam ε k₀ (k + 1) *
          trigaStdEnergy f ε s q δ lam x k₀ +
        1 / (2 * trigaGamma s δ lam ε k₀ (k + 1)) *
          (∑ j ∈ Finset.Icc k₀ k, trigaGamma s δ lam ε k₀ j * trigaTheta s a b q δ lam ε j) *
          ‖minNormMinimizer f‖ ^ 2 := by
  let P : ℕ → ℝ := fun n ↦ ∏ j ∈ Finset.Icc (k₀ + 1) n, (1 + trigaMu s δ lam ε j)
  have htel := triga_lyapunov_telescope hf_conv hf_lip hne hε hs htriga hK0 hk₀ hpos hk
  have hP_pos : ∀ n : ℕ, 0 < P n := fun n ↦ by
    refine Finset.prod_pos fun j hj ↦ ?_
    have hj_ge : k₀ + 1 ≤ j := (Finset.mem_Icc.mp hj).1
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    linarith [trigaMu_succ_pos hε (by omega : 1 ≤ m) hs hK0.delta_pos hK0.lam_lt_delta
      (hpos m (by omega)).2]
  have hPk1 : 0 < P (k + 1) := hP_pos (k + 1)
  have hdiv :
      trigaStdEnergy f ε s q δ lam x (k + 1) ≤
        1 / P (k + 1) * trigaStdEnergy f ε s q δ lam x k₀ +
          1 / (2 * P (k + 1)) *
            (∑ j ∈ Finset.Icc k₀ k, P j * trigaTheta s a b q δ lam ε j) *
            ‖minNormMinimizer f‖ ^ 2 := by
    have hmul := div_le_div_of_nonneg_right htel hPk1.le
    rw [mul_div_cancel_left₀ _ hPk1.ne'] at hmul
    refine hmul.trans_eq ?_
    ring
  have hγk₀ : trigaGamma s δ lam ε k₀ k₀ = 1 + trigaMu s δ lam ε k₀ := trigaGamma_self s δ lam ε k₀
  have hγk1 : trigaGamma s δ lam ε k₀ (k + 1) = (1 + trigaMu s δ lam ε k₀) * P (k + 1) :=
    trigaGamma_eq_mul_tail s δ lam ε (by omega)
  have hratio :
      trigaGamma s δ lam ε k₀ k₀ / trigaGamma s δ lam ε k₀ (k + 1) = 1 / P (k + 1) := by
    rw [hγk₀, hγk1]
    field_simp [hγ₀, hPk1.ne']
  have hsum_ratio :
      1 / (2 * trigaGamma s δ lam ε k₀ (k + 1)) *
          (∑ j ∈ Finset.Icc k₀ k, trigaGamma s δ lam ε k₀ j * trigaTheta s a b q δ lam ε j) =
        1 / (2 * P (k + 1)) * (∑ j ∈ Finset.Icc k₀ k, P j * trigaTheta s a b q δ lam ε j) := by
    have hfac :
        ∑ j ∈ Finset.Icc k₀ k, trigaGamma s δ lam ε k₀ j * trigaTheta s a b q δ lam ε j =
          (1 + trigaMu s δ lam ε k₀) *
            ∑ j ∈ Finset.Icc k₀ k, P j * trigaTheta s a b q δ lam ε j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [trigaGamma_eq_mul_tail s δ lam ε (Finset.mem_Icc.mp hj).1]
      ring
    rw [hfac, hγk1]
    field_simp [hγ₀, hPk1.ne']
  rwa [hratio, hsum_ratio]

/-- **Positive-weight integrated Lyapunov bound**: assuming `δ * √(s * ε j) < 1` from `k₀ - 1`
onward ensures `0 < trigaGamma s δ lam ε k₀ k` for all `k` and establishes the integrated bound
of `triga_lyapunov_bound`. -/
theorem triga_lyapunov_bound_of_pred_lt {L s a b q δ lam : ℝ} {f : H → ℝ} {g : H → H}
    {ε : ℕ → ℝ} {x y : ℕ → H} {k₀ : ℕ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_lip : TauCeti.HasLipschitzGrad L f g)
    (hne : (minimizerSet f).Nonempty) (hε : IsTikhonovSchedule ε)
    (hs : 0 < s) (htriga : IsTrigaSeq g ε δ s x y) (hK0 : TrigaK0 δ s L ε k₀ a b q lam)
    (hk₀ : 2 ≤ k₀) (hpos : ∀ k ≥ k₀, s * ε k < 1 ∧ δ * Real.sqrt (s * ε k) < 1)
    (hδ_pred : δ * Real.sqrt (s * ε (k₀ - 1)) < 1) :
    (∀ k : ℕ, 0 < trigaGamma s δ lam ε k₀ k) ∧
      ∀ k ≥ k₀,
        trigaStdEnergy f ε s q δ lam x (k + 1) ≤
          trigaGamma s δ lam ε k₀ k₀ / trigaGamma s δ lam ε k₀ (k + 1) *
              trigaStdEnergy f ε s q δ lam x k₀ +
            1 / (2 * trigaGamma s δ lam ε k₀ (k + 1)) *
              (∑ j ∈ Finset.Icc k₀ k, trigaGamma s δ lam ε k₀ j * trigaTheta s a b q δ lam ε j) *
              ‖minNormMinimizer f‖ ^ 2 := by
  have hγpos : ∀ k : ℕ, 0 < trigaGamma s δ lam ε k₀ k := by
    refine trigaGamma_pos hε hk₀ hs hK0.delta_pos hK0.lam_lt_delta fun j hj ↦ ?_
    rcases eq_or_lt_of_le hj with rfl | hgt
    · exact hδ_pred
    · exact (hpos j (by omega)).2
  have hγ₀_pos : 0 < 1 + trigaMu s δ lam ε k₀ := by
    simpa only [trigaGamma_self _ _ _ _] using hγpos k₀
  exact ⟨hγpos, fun _ hk ↦ triga_lyapunov_bound hf_conv hf_lip hne hε hs htriga hK0 hk₀ hpos
    hγ₀_pos.ne' hk⟩

/-- **Asymptotic discrete Lyapunov theorem**: under only the
standing hypotheses `IsTikhonovSchedule ε` and `TrigaK0 δ s L ε k₀ a b q lam`, there exists a
threshold `N ≥ max k₀ 2` beyond which `trigaAlpha > 0`, `trigaBeta > 0`, `trigaGamma > 0`, and
both the one-step inequality and integrated energy bound hold for all `k ≥ N`. -/
theorem exists_triga_lyapunov_bound {L s a b q δ lam : ℝ} {f : H → ℝ} {g : H → H}
    {ε : ℕ → ℝ} {x y : ℕ → H} {k₀ : ℕ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_lip : TauCeti.HasLipschitzGrad L f g)
    (hne : (minimizerSet f).Nonempty) (hε : IsTikhonovSchedule ε)
    (hs : 0 < s) (htriga : IsTrigaSeq g ε δ s x y) (hK0 : TrigaK0 δ s L ε k₀ a b q lam) :
    ∃ N : ℕ, max k₀ 2 ≤ N ∧
      (∀ k ≥ N - 1, s * ε k < 1 ∧ δ * Real.sqrt (s * ε k) < 1) ∧
      (∀ k ≥ N,
        0 < trigaGamma s δ lam ε N k ∧
        0 < trigaAlpha s q δ ε k ∧
        0 < trigaBeta s q δ ε k ∧
        trigaStdEnergy f ε s q δ lam x (k + 1) - trigaStdEnergy f ε s q δ lam x k +
          trigaMu s δ lam ε (k + 1) * trigaStdEnergy f ε s q δ lam x (k + 1) ≤
            trigaTheta s a b q δ lam ε k / 2 * ‖minNormMinimizer f‖ ^ 2 ∧
        trigaStdEnergy f ε s q δ lam x (k + 1) ≤
          trigaGamma s δ lam ε N N / trigaGamma s δ lam ε N (k + 1) *
              trigaStdEnergy f ε s q δ lam x N +
            1 / (2 * trigaGamma s δ lam ε N (k + 1)) *
              (∑ j ∈ Finset.Icc N k, trigaGamma s δ lam ε N j * trigaTheta s a b q δ lam ε j) *
              ‖minNormMinimizer f‖ ^ 2) := by
  have hlim_s : Tendsto (fun k ↦ s * ε k) atTop (𝓝 0) := by
    simpa using hε.tendsto_zero.const_mul s
  have hlim_d : Tendsto (fun k ↦ δ * Real.sqrt (s * ε k)) atTop (𝓝 0) := by
    have hsqrt : Tendsto (fun k ↦ Real.sqrt (s * ε k)) atTop (𝓝 0) := by
      have h0 := (Real.continuous_sqrt.tendsto 0).comp hlim_s
      rwa [Real.sqrt_zero] at h0
    simpa using hsqrt.const_mul δ
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hlim_s.eventually (gt_mem_nhds zero_lt_one))
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (hlim_d.eventually (gt_mem_nhds zero_lt_one))
  let N : ℕ := max (max k₀ 2) (max N₁ N₂ + 1)
  have hN_ge : max k₀ 2 ≤ N := le_max_left _ _
  have hN_pred : ∀ k ≥ N - 1, s * ε k < 1 ∧ δ * Real.sqrt (s * ε k) < 1 := fun k hk ↦ by
    have hm : max N₁ N₂ ≤ k := by omega
    exact ⟨hN₁ k ((le_max_left N₁ N₂).trans hm), hN₂ k ((le_max_right N₁ N₂).trans hm)⟩
  have hN_ge' : ∀ k ≥ N, s * ε k < 1 ∧ δ * Real.sqrt (s * ε k) < 1 := fun k hk ↦
    hN_pred k (by omega)
  have hK0N : TrigaK0 δ s L ε N a b q lam := hK0.mono_k0 ((le_max_left k₀ 2).trans hN_ge)
  have hN2 : 2 ≤ N := (le_max_right k₀ 2).trans hN_ge
  obtain ⟨hγ_pos, hbound⟩ := triga_lyapunov_bound_of_pred_lt hf_conv hf_lip hne hε hs htriga
    hK0N hN2 hN_ge' (hN_pred (N - 1) le_rfl).2
  refine ⟨N, hN_ge, hN_pred, fun k hk ↦ ?_⟩
  exact ⟨hγ_pos k, trigaAlpha_pos hs hK0.q_pos (hN_ge' k hk).1 (hN_ge' k hk).2,
    trigaBeta_pos hK0.q_pos (hN_ge' k hk).2,
    triga_lyapunov_step hf_conv hf_lip hne hε hs htriga hK0N hN2 hk
      (hN_ge' k hk).1 (hN_ge' k hk).2,
    hbound k hk⟩

end LyapunovTheorems

end

end Papers.arxiv_2601_23035
