module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feng Zhu, Robert W. Heath Jr., Aritra Mitra, "A
   Short and Unified Convergence Analysis of the SAG, SAGA, and IAG Algorithms",
   arXiv:2602.05304 (v2), https://arxiv.org/abs/2602.05304. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_05304.Defs

import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Burn-In Phase Bounds for SAG, SAGA, and IAG

Uniform iterate norm bounds (`‖x_k‖ ≤ B`), uniform gradient estimator norm bounds
(`‖g_k‖ ≤ 6 L B`), the initial Lyapunov bound (`V_τ ≤ 3 L B^2`), and the Bernoulli burn-in
inflation factor `(1 - 1 / (64 τ κ))^{-τ} ≤ 2` during the burn-in interval `0 ≤ k ≤ τ` with
stepsize `α = 1 / (16 L τ)`, from Feng Zhu, Robert W. Heath Jr., and Aritra Mitra, *A Short and
Unified Convergence Analysis of the SAG, SAGA, and IAG Algorithms* (`arXiv:2602.05304v2`).

## Main declarations

* `Papers.«arxiv-2602.05304».minNormRadius`, `minNormRadius_nonneg`,
  `norm_le_minNormRadius`, `norm_component_le_minNormRadius`:
  the minimizer norm radius `B = max {‖x^*‖, max_{i ∈ Fin N} ‖x_i^*‖}`.
* `Papers.«arxiv-2602.05304».norm_sagIterate_le_burnin`,
  `norm_sagaIterate_le_burnin`: uniform iterate bound `‖x_k‖ ≤ B` for `0 ≤ k ≤ τ`.
* `Papers.«arxiv-2602.05304».norm_sagGrad_le_burnin`,
  `norm_sagaGrad_le_burnin`: uniform gradient bound `‖g_k‖ ≤ 6 * L * B` for `0 ≤ k ≤ τ`.
* `Papers.«arxiv-2602.05304».lyapunovVal_sagIterate_tau_le`,
  `lyapunovVal_sagaIterate_tau_le`: burn-in Lyapunov bound `V_τ ≤ 3 * L * B ^ 2`.
* `Papers.«arxiv-2602.05304».three_mul_pow_sub_tau_le_six`:
  Bernoulli burn-in factor bound `3 * L * B ^ 2 * (1 - 1 / (64 * τ * κ)) ^ (K - τ) ≤
  6 * L * B ^ 2 * (1 - 1 / (64 * τ * κ)) ^ K`.

## Source correspondence

From `camera_ready.tex` (`arXiv:2602.05304v2`):

* Lemma 3.8 (Burn-In Effects) and Appendix B (Claim B.1, Claim B.2): `minNormRadius`,
  `norm_sagIterate_le_burnin`, `norm_sagaIterate_le_burnin`, `norm_sagGrad_le_burnin`,
  `norm_sagaGrad_le_burnin`, `lyapunovVal_sagIterate_tau_le`, `lyapunovVal_sagaIterate_tau_le`.
* Theorem 3.9 burn-in factor step: `three_mul_pow_sub_tau_le_six`.
-/

@[expose] public section

noncomputable section

open Finset InnerProductSpace Set
open scoped BigOperators RealInnerProductSpace

namespace Papers.arxiv_2602_05304

/-! ### 1. Minimizer norm radius `B` -/

section MinimizerRadius

/-- Minimizer norm radius `B = max {‖x^*‖, max_{i ∈ Fin N} ‖x_i^*‖}`. -/
def minNormRadius {N d : ℕ} (xStar : EuclideanSpace ℝ (Fin d))
    (xStar_i : Fin N → EuclideanSpace ℝ (Fin d)) : ℝ :=
  Finset.fold max ‖xStar‖ (fun i ↦ ‖xStar_i i‖) Finset.univ

/-- Defining equation for `minNormRadius`. -/
theorem minNormRadius_def {N d : ℕ} (xStar : EuclideanSpace ℝ (Fin d))
    (xStar_i : Fin N → EuclideanSpace ℝ (Fin d)) :
    minNormRadius xStar xStar_i =
      Finset.fold max ‖xStar‖ (fun i ↦ ‖xStar_i i‖) Finset.univ := rfl

/-- `‖xStar‖ ≤ minNormRadius xStar xStar_i`. -/
theorem norm_le_minNormRadius {N d : ℕ} (xStar : EuclideanSpace ℝ (Fin d))
    (xStar_i : Fin N → EuclideanSpace ℝ (Fin d)) :
    ‖xStar‖ ≤ minNormRadius xStar xStar_i := by
  unfold minNormRadius
  induction (Finset.univ : Finset (Fin N)) using Finset.induction_on with
  | empty => simp
  | @insert a s _ ih =>
    rw [Finset.fold_insert_idem]
    exact le_max_of_le_right ih

/-- `minNormRadius` is always nonnegative. -/
theorem minNormRadius_nonneg {N d : ℕ} (xStar : EuclideanSpace ℝ (Fin d))
    (xStar_i : Fin N → EuclideanSpace ℝ (Fin d)) :
    0 ≤ minNormRadius xStar xStar_i :=
  (norm_nonneg xStar).trans (norm_le_minNormRadius xStar xStar_i)

/-- For every `i : Fin N`, `‖xStar_i i‖ ≤ minNormRadius xStar xStar_i`. -/
theorem norm_component_le_minNormRadius {N d : ℕ} (xStar : EuclideanSpace ℝ (Fin d))
    (xStar_i : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    ‖xStar_i i‖ ≤ minNormRadius xStar xStar_i := by
  unfold minNormRadius
  have hi : i ∈ (Finset.univ : Finset (Fin N)) := Finset.mem_univ i
  revert hi
  induction (Finset.univ : Finset (Fin N)) using Finset.induction_on with
  | empty => intro hi; exact False.elim (Finset.notMem_empty i hi)
  | @insert a s _ ih =>
    intro hi
    rw [Finset.fold_insert_idem]
    rcases Finset.mem_insert.1 hi with rfl | his
    · exact le_max_left _ _
    · exact le_max_of_le_right (ih his)

end MinimizerRadius

/-! ### 2. Component gradient difference bound during burn-in -/

section BurnInHelpers

private lemma norm_storedGrad_sub_grad_le_of_prefix_bound {N d : ℕ} {L : ℝ}
    {f_i : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ i, TauCeti.HasLipschitzGrad L (f_i i) (gradient (f_i i)))
    {xStar : EuclideanSpace ℝ (Fin d)}
    {xStar_i : Fin N → EuclideanSpace ℝ (Fin d)}
    (hmin_i : ∀ i, IsMinOn (f_i i) Set.univ (xStar_i i))
    {seq : ℕ → Fin N} {x : ℕ → EuclideanSpace ℝ (Fin d)} {k : ℕ}
    (hx_bound : ∀ m ≤ k, ‖x m‖ ≤ minNormRadius xStar xStar_i) (i : Fin N) :
    ‖storedGrad f_i seq x i k - gradient (f_i i) (x k)‖ ≤
      L * (‖x k‖ + minNormRadius xStar xStar_i) := by
  set B := minNormRadius xStar xStar_i
  by_cases hvis : hasVisitedBefore seq i k
  · rw [storedGrad_of_hasVisitedBefore _ _ _ hvis]
    have hlv_le : lastVisit seq i k ≤ k := by
      rcases hvis with ⟨s, hsk, _⟩
      exact (lastVisit_lt seq i (Nat.zero_lt_of_lt hsk)).le
    calc ‖gradient (f_i i) (x (lastVisit seq i k)) - gradient (f_i i) (x k)‖
        ≤ L * ‖x (lastVisit seq i k) - x k‖ := (hf i).lipschitz _ _
      _ ≤ L * (‖x (lastVisit seq i k)‖ + ‖x k‖) :=
          mul_le_mul_of_nonneg_left (norm_sub_le _ _) (hf i).nonneg
      _ ≤ L * (B + ‖x k‖) := by
          have := hx_bound _ hlv_le
          have := (hf i).nonneg
          gcongr
      _ = L * (‖x k‖ + B) := by ring
  · rw [storedGrad_of_not_hasVisitedBefore _ _ _ hvis, zero_sub, norm_neg]
    have hzero_i : gradient (f_i i) (xStar_i i) = 0 :=
      (hf i).grad_eq_zero_of_isMin (hmin_i i)
    calc ‖gradient (f_i i) (x k)‖
        = ‖gradient (f_i i) (x k) - gradient (f_i i) (xStar_i i)‖ := by rw [hzero_i, sub_zero]
      _ ≤ L * ‖x k - xStar_i i‖ := (hf i).lipschitz _ _
      _ ≤ L * (‖x k‖ + ‖xStar_i i‖) :=
          mul_le_mul_of_nonneg_left (norm_sub_le _ _) (hf i).nonneg
      _ ≤ L * (‖x k‖ + B) := by
          have := norm_component_le_minNormRadius xStar xStar_i i
          have := (hf i).nonneg
          gcongr

private lemma norm_gradient_compositeObj_le_of_bound {N d : ℕ} [NeZero N] {L : ℝ}
    {f_i : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ i, TauCeti.HasLipschitzGrad L (f_i i) (gradient (f_i i)))
    {xStar : EuclideanSpace ℝ (Fin d)} (hmin : IsMinOn (compositeObj f_i) Set.univ xStar)
    (xStar_i : Fin N → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin d)) :
    ‖gradient (compositeObj f_i) y‖ ≤ L * (‖y‖ + minNormRadius xStar xStar_i) := by
  have hsmooth := hasLipschitzGrad_compositeObj hf
  have hzero : gradient (compositeObj f_i) xStar = 0 := hsmooth.grad_eq_zero_of_isMin hmin
  calc ‖gradient (compositeObj f_i) y‖
      = ‖gradient (compositeObj f_i) y - gradient (compositeObj f_i) xStar‖ := by
        rw [hzero, sub_zero]
    _ ≤ L * ‖y - xStar‖ := hsmooth.lipschitz _ _
    _ ≤ L * (‖y‖ + ‖xStar‖) := mul_le_mul_of_nonneg_left (norm_sub_le _ _) hsmooth.nonneg
    _ ≤ L * (‖y‖ + minNormRadius xStar xStar_i) := by
        have := norm_le_minNormRadius xStar xStar_i
        have := hsmooth.nonneg
        gcongr

/-- Linear recurrence unrolling: if `x 0 = 0` and `‖x (m + 1)‖ ≤ (1 + L α) ‖x m‖ + c L B α`
for all `m < k` (with `0 ≤ L, α, B, c` and `c * L * B * α * τ * exp (L * α * τ) ≤ B` and `k ≤ τ`),
then `‖x k‖ ≤ B`. -/
private lemma norm_iterate_le_of_linear_rec {E : Type*} [NormedAddCommGroup E]
    {x : ℕ → E} (hx0 : x 0 = 0) {L α B c : ℝ}
    (hL : 0 ≤ L) (hα : 0 ≤ α) (hB : 0 ≤ B) (hc : 0 ≤ c)
    {τ : ℕ} (hc_bound : c * L * B * α * (τ : ℝ) * Real.exp (L * α * (τ : ℝ)) ≤ B)
    (hstep : ∀ m < τ, ‖x (m + 1)‖ ≤ (1 + L * α) * ‖x m‖ + c * L * B * α) :
    ∀ k ≤ τ, ‖x k‖ ≤ B := by
  have h1La_ge1 : 1 ≤ 1 + L * α := by nlinarith
  have h1La_nn : 0 ≤ 1 + L * α := by linarith
  have hgeom : ∀ k ≤ τ, ‖x k‖ ≤ c * L * B * α * (k : ℝ) * (1 + L * α) ^ k := by
    intro k hk
    induction k with
    | zero => simp [hx0]
    | succ k ih =>
      have hk_lt : k < τ := Nat.lt_of_succ_le hk
      have hk_le : k ≤ τ := Nat.le_of_succ_le hk
      have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hpow_ge1 : 1 ≤ (1 + L * α) ^ k := one_le_pow₀ h1La_ge1
      have hpow_le : (1 + L * α) ^ k ≤ (1 + L * α) ^ (k + 1) :=
        pow_le_pow_right₀ h1La_ge1 (Nat.le_succ k)
      have hstep_k := hstep k hk_lt
      have hih_k := ih hk_le
      have hmul1 : (1 + L * α) * (c * L * B * α * (k : ℝ) * (1 + L * α) ^ k) =
          c * L * B * α * (k : ℝ) * (1 + L * α) ^ (k + 1) := by
        rw [pow_succ']; ring
      have hmul2 : c * L * B * α ≤ c * L * B * α * (1 + L * α) ^ (k + 1) :=
        le_mul_of_one_le_right (by positivity) (hpow_ge1.trans hpow_le)
      calc ‖x (k + 1)‖
          ≤ (1 + L * α) * ‖x k‖ + c * L * B * α := hstep_k
        _ ≤ (1 + L * α) * (c * L * B * α * (k : ℝ) * (1 + L * α) ^ k) + c * L * B * α := by
            linarith [mul_le_mul_of_nonneg_left hih_k h1La_nn]
        _ ≤ c * L * B * α * (k : ℝ) * (1 + L * α) ^ (k + 1) +
              c * L * B * α * (1 + L * α) ^ (k + 1) := by linarith
        _ = c * L * B * α * ((k + 1 : ℕ) : ℝ) * (1 + L * α) ^ (k + 1) := by
            push_cast; ring
  intro k hk
  have hk_real : (k : ℝ) ≤ (τ : ℝ) := by exact_mod_cast hk
  have hexp1 : 1 + L * α ≤ Real.exp (L * α) := by linarith [Real.add_one_le_exp (L * α)]
  have hexp_pow : (1 + L * α) ^ k ≤ Real.exp (L * α * (τ : ℝ)) := by
    calc (1 + L * α) ^ k
        ≤ (Real.exp (L * α)) ^ k := pow_le_pow_left₀ h1La_nn hexp1 k
      _ = Real.exp (L * α * (k : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ Real.exp (L * α * (τ : ℝ)) :=
          Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hk_real (mul_nonneg hL hα))
  have hprod : c * L * B * α * (k : ℝ) * (1 + L * α) ^ k ≤
      c * L * B * α * (τ : ℝ) * Real.exp (L * α * (τ : ℝ)) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hk_real (by positivity)) hexp_pow
      (pow_nonneg h1La_nn k) (by positivity)
  exact (hgeom k hk).trans (hprod.trans hc_bound)

private lemma three_mul_alpha_tau_exp_three_le_one {L : ℝ} (hL : 0 < L) {τ : ℕ} (hτ : 0 < τ) (B : ℝ)
    (hB : 0 ≤ B) :
    let α := 1 / (16 * L * (τ : ℝ))
    3 * L * B * α * (τ : ℝ) * Real.exp (3 * L * α * (τ : ℝ)) ≤ B := by
  intro α
  have hτ_pos : (0 : ℝ) < (τ : ℝ) := Nat.cast_pos.2 hτ
  have hLατ : 3 * L * α * (τ : ℝ) = 3 / 16 := by
    dsimp only [α]; field_simp [hL.ne', hτ_pos.ne']
  have hexp_le : Real.exp (3 / 16 : ℝ) ≤ 2 := by
    have h1 := Real.exp_bound (x := (3 / 16 : ℝ)) (by norm_num) (n := 2) (by norm_num)
    rw [abs_le] at h1
    norm_num [Finset.sum_range_succ, Nat.factorial] at h1
    linarith
  rw [hLατ]
  have h3 : 3 * L * B * α * (τ : ℝ) = (3 / 16 : ℝ) * B := by
    dsimp only [α]; field_simp [hL.ne', hτ_pos.ne']
  rw [h3]
  nlinarith

end BurnInHelpers

/-! ### 3. Claim B.1 (bounded iterates), Claim B.2 (bounded gradients), and Lemma 3.8 (burn-in
`V_τ`) -/

section BurnInBounds

/-- Claim B.1 (SAG): during the burn-in interval `0 ≤ k ≤ τ` with `α = 1 / (16 * L * τ)`,
`‖x_k^{SAG}‖ ≤ B`. -/
theorem norm_sagIterate_le_burnin {N d τ : ℕ} [NeZero N] {L : ℝ} (hL : 0 < L) (hτ : 0 < τ)
    {f_i : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ i, TauCeti.HasLipschitzGrad L (f_i i) (gradient (f_i i)))
    {xStar : EuclideanSpace ℝ (Fin d)} (hmin : IsMinOn (compositeObj f_i) Set.univ xStar)
    {xStar_i : Fin N → EuclideanSpace ℝ (Fin d)}
    (hmin_i : ∀ i, IsMinOn (f_i i) Set.univ (xStar_i i))
    (seq : ℕ → Fin N) {k : ℕ} (hk : k ≤ τ) :
    ‖sagIterate f_i seq (1 / (16 * L * (τ : ℝ))) k‖ ≤ minNormRadius xStar xStar_i := by
  set α := 1 / (16 * L * (τ : ℝ))
  set x := sagIterate f_i seq α
  set B := minNormRadius xStar xStar_i
  have hτ_pos : (0 : ℝ) < (τ : ℝ) := Nat.cast_pos.2 hτ
  have hα : 0 ≤ α := by dsimp only [α]; positivity
  have hB : 0 ≤ B := minNormRadius_nonneg xStar xStar_i
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (NeZero.pos N)
  have hc_le : 1 * (2 * L) * B * α * (τ : ℝ) * Real.exp ((2 * L) * α * (τ : ℝ)) ≤ B := by
    have h3 := three_mul_alpha_tau_exp_three_le_one hL hτ B hB
    have hexp : Real.exp (2 * L * α * (τ : ℝ)) ≤ Real.exp (3 * L * α * (τ : ℝ)) :=
      Real.exp_le_exp.2 (by nlinarith [mul_nonneg hL.le (mul_nonneg hα hτ_pos.le)])
    have hnn : 0 ≤ L * B * α * (τ : ℝ) * Real.exp (2 * L * α * (τ : ℝ)) := by positivity
    have hnn3 : 0 ≤ L * B * α * (τ : ℝ) * Real.exp (3 * L * α * (τ : ℝ)) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hexp (show 0 ≤ 2 * L * B * α * (τ : ℝ) by positivity)]
  have hrec : ∀ m < τ, (∀ j ≤ m, ‖x j‖ ≤ B) →
      ‖x (m + 1)‖ ≤ (1 + (2 * L) * α) * ‖x m‖ + 1 * (2 * L) * B * α := by
    intro m _ hpref
    have hgrad_split : gradient (compositeObj f_i) (x m) =
        (1 / (N : ℝ)) • (gradient (f_i (seq m)) (x m) +
          ∑ i ∈ Finset.univ.erase (seq m), gradient (f_i i) (x m)) := by
      rw [gradient_compositeObj hf (x m)]
      congr 1
      exact (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (seq m))).symm
    have hstep_eq : x (m + 1) =
        x m - α • gradient (compositeObj f_i) (x m) -
          (α / (N : ℝ)) • ∑ i ∈ Finset.univ.erase (seq m),
            (storedGrad f_i seq x i m - gradient (f_i i) (x m)) := by
      dsimp only [x]
      rw [sagIterate_succ, sagGrad_eq_average, hgrad_split]
      simp only [div_eq_mul_inv, one_mul, Finset.sum_sub_distrib, smul_add, smul_sub, mul_smul]
      abel
    have hsum_le : ‖∑ i ∈ Finset.univ.erase (seq m),
        (storedGrad f_i seq x i m - gradient (f_i i) (x m))‖ ≤
        (N : ℝ) * (L * (‖x m‖ + B)) := by
      have h1 : ‖∑ i ∈ Finset.univ.erase (seq m),
          (storedGrad f_i seq x i m - gradient (f_i i) (x m))‖ ≤
          ∑ _i ∈ Finset.univ.erase (seq m), (L * (‖x m‖ + B)) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦
          norm_storedGrad_sub_grad_le_of_prefix_bound hf hmin_i hpref i)
      simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
      have hcard_le : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N 1
      have hterm_nn : 0 ≤ L * (‖x m‖ + B) := by positivity
      exact h1.trans (mul_le_mul_of_nonneg_right hcard_le hterm_nn)
    have htri : ‖x (m + 1)‖ ≤
        ‖x m‖ + α * ‖gradient (compositeObj f_i) (x m)‖ +
          (α / (N : ℝ)) * ((N : ℝ) * (L * (‖x m‖ + B))) := by
      calc ‖x (m + 1)‖
          ≤ ‖x m - α • gradient (compositeObj f_i) (x m)‖ +
              ‖(α / (N : ℝ)) • ∑ i ∈ Finset.univ.erase (seq m),
                (storedGrad f_i seq x i m - gradient (f_i i) (x m))‖ := by
              rw [hstep_eq]; exact norm_sub_le _ _
        _ ≤ (‖x m‖ + ‖α • gradient (compositeObj f_i) (x m)‖) +
              (α / (N : ℝ)) * ‖∑ i ∈ Finset.univ.erase (seq m),
                (storedGrad f_i seq x i m - gradient (f_i i) (x m))‖ := by
              rw [norm_smul, Real.norm_of_nonneg (div_nonneg hα hN_pos.le)]
              exact add_le_add_left (norm_sub_le _ _) _
        _ ≤ ‖x m‖ + α * ‖gradient (compositeObj f_i) (x m)‖ +
              (α / (N : ℝ)) * ((N : ℝ) * (L * (‖x m‖ + B))) := by
              rw [norm_smul, Real.norm_of_nonneg hα]
              gcongr
    have hg_bound := norm_gradient_compositeObj_le_of_bound hf hmin xStar_i (x m)
    have hcancel : (α / (N : ℝ)) * ((N : ℝ) * (L * (‖x m‖ + B))) = α * L * (‖x m‖ + B) := by
      field_simp [hN_pos.ne']
    rw [hcancel] at htri
    have h1 : α * (L * (‖x m‖ + B)) = L * α * ‖x m‖ + L * B * α := by ring
    have h2 : α * L * (‖x m‖ + B) = L * α * ‖x m‖ + L * B * α := by ring
    have hstep_alg : ‖x m‖ + α * (L * (‖x m‖ + B)) + α * L * (‖x m‖ + B) ≤
        (1 + (2 * L) * α) * ‖x m‖ + 1 * (2 * L) * B * α := by
      rw [h1, h2]; ring_nf; exact le_rfl
    linarith [mul_le_mul_of_nonneg_left hg_bound hα]
  have hall : ∀ k ≤ τ, ‖x k‖ ≤ B := by
    intro k hk
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      have hc_k : 1 * (2 * L) * B * α * (k : ℝ) * Real.exp ((2 * L) * α * (k : ℝ)) ≤ B := by
        have hk_real : (k : ℝ) ≤ (τ : ℝ) := Nat.cast_le.2 hk
        have hexp_le : Real.exp ((2 * L) * α * (k : ℝ)) ≤ Real.exp ((2 * L) * α * (τ : ℝ)) :=
          Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hk_real (by positivity))
        have h1 : 1 * (2 * L) * B * α * (k : ℝ) * Real.exp ((2 * L) * α * (k : ℝ)) ≤
            1 * (2 * L) * B * α * (τ : ℝ) * Real.exp ((2 * L) * α * (τ : ℝ)) := by
          have hcoeff_nn : 0 ≤ 1 * (2 * L) * B * α := by positivity
          calc 1 * (2 * L) * B * α * (k : ℝ) * Real.exp ((2 * L) * α * (k : ℝ))
              ≤ 1 * (2 * L) * B * α * (τ : ℝ) * Real.exp ((2 * L) * α * (k : ℝ)) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk_real hcoeff_nn)
                  (Real.exp_pos _).le
            _ ≤ 1 * (2 * L) * B * α * (τ : ℝ) * Real.exp ((2 * L) * α * (τ : ℝ)) :=
                mul_le_mul_of_nonneg_left hexp_le (by positivity)
        exact h1.trans hc_le
      exact norm_iterate_le_of_linear_rec (by simp [x]) (by positivity) hα hB (by norm_num) hc_k
        (fun m hmk ↦ hrec m (lt_of_lt_of_le hmk hk) fun j hjm ↦
          ih j (lt_of_le_of_lt hjm hmk) (hjm.trans (hmk.le.trans hk))) k le_rfl
  exact hall k hk

/-- Claim B.1 (SAGA): during the burn-in interval `0 ≤ k ≤ τ` with `α = 1 / (16 * L * τ)`,
`‖x_k^{SAGA}‖ ≤ B`. -/
theorem norm_sagaIterate_le_burnin {N d τ : ℕ} [NeZero N] {L : ℝ} (hL : 0 < L) (hτ : 0 < τ)
    {f_i : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ i, TauCeti.HasLipschitzGrad L (f_i i) (gradient (f_i i)))
    {xStar : EuclideanSpace ℝ (Fin d)} (hmin : IsMinOn (compositeObj f_i) Set.univ xStar)
    {xStar_i : Fin N → EuclideanSpace ℝ (Fin d)}
    (hmin_i : ∀ i, IsMinOn (f_i i) Set.univ (xStar_i i))
    (seq : ℕ → Fin N) {k : ℕ} (hk : k ≤ τ) :
    ‖sagaIterate f_i seq (1 / (16 * L * (τ : ℝ))) k‖ ≤ minNormRadius xStar xStar_i := by
  set α := 1 / (16 * L * (τ : ℝ))
  set x := sagaIterate f_i seq α
  set B := minNormRadius xStar xStar_i
  have hτ_pos : (0 : ℝ) < (τ : ℝ) := Nat.cast_pos.2 hτ
  have hα : 0 ≤ α := by dsimp only [α]; positivity
  have hB : 0 ≤ B := minNormRadius_nonneg xStar xStar_i
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (NeZero.pos N)
  have hc_le : 1 * (3 * L) * B * α * (τ : ℝ) * Real.exp ((3 * L) * α * (τ : ℝ)) ≤ B := by
    have h3 := three_mul_alpha_tau_exp_three_le_one hL hτ B hB
    dsimp only [α] at h3 ⊢
    linarith [show 1 * (3 * L) * B * (1 / (16 * L * (τ : ℝ))) * (τ : ℝ) *
      Real.exp ((3 * L) * (1 / (16 * L * (τ : ℝ))) * (τ : ℝ)) =
      3 * L * B * (1 / (16 * L * (τ : ℝ))) * (τ : ℝ) *
      Real.exp (3 * L * (1 / (16 * L * (τ : ℝ))) * (τ : ℝ)) by ring]
  have hrec : ∀ m < τ, (∀ j ≤ m, ‖x j‖ ≤ B) →
      ‖x (m + 1)‖ ≤ (1 + (3 * L) * α) * ‖x m‖ + 1 * (3 * L) * B * α := by
    intro m _ hpref
    have hstep_eq : x (m + 1) =
        x m - α • gradient (compositeObj f_i) (x m) -
          (α / (N : ℝ)) • ∑ i : Fin N, (storedGrad f_i seq x i m - gradient (f_i i) (x m)) -
          α • (gradient (f_i (seq m)) (x m) - storedGrad f_i seq x (seq m) m) := by
      dsimp only [x]
      rw [sagaIterate_succ, sagaGrad_def, gradient_compositeObj hf (x m)]
      simp only [div_eq_mul_inv, one_mul, Finset.sum_sub_distrib, smul_add, smul_sub, mul_smul]
      abel
    have hsum_le : ‖∑ i : Fin N, (storedGrad f_i seq x i m - gradient (f_i i) (x m))‖ ≤
        (N : ℝ) * (L * (‖x m‖ + B)) := by
      have h1 : ‖∑ i : Fin N, (storedGrad f_i seq x i m - gradient (f_i i) (x m))‖ ≤
          ∑ _i : Fin N, (L * (‖x m‖ + B)) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦
          norm_storedGrad_sub_grad_le_of_prefix_bound hf hmin_i hpref i)
      simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using h1
    have hcur_le : ‖gradient (f_i (seq m)) (x m) - storedGrad f_i seq x (seq m) m‖ ≤
        L * (‖x m‖ + B) := by
      rw [norm_sub_rev]
      exact norm_storedGrad_sub_grad_le_of_prefix_bound hf hmin_i hpref (seq m)
    have htri : ‖x (m + 1)‖ ≤
        ‖x m‖ + α * ‖gradient (compositeObj f_i) (x m)‖ +
          (α / (N : ℝ)) * ((N : ℝ) * (L * (‖x m‖ + B))) +
          α * (L * (‖x m‖ + B)) := by
      calc ‖x (m + 1)‖
          ≤ ‖x m - α • gradient (compositeObj f_i) (x m) -
              (α / (N : ℝ)) • ∑ i : Fin N, (storedGrad f_i seq x i m - gradient (f_i i) (x m))‖ +
            ‖α • (gradient (f_i (seq m)) (x m) - storedGrad f_i seq x (seq m) m)‖ := by
              rw [hstep_eq]; exact norm_sub_le _ _
        _ ≤ (‖x m - α • gradient (compositeObj f_i) (x m)‖ +
              ‖(α / (N : ℝ)) • ∑ i : Fin N, (storedGrad f_i seq x i m - gradient (f_i i) (x m))‖) +
            α * ‖gradient (f_i (seq m)) (x m) - storedGrad f_i seq x (seq m) m‖ := by
              rw [norm_smul, Real.norm_of_nonneg hα]
              exact add_le_add_left (norm_sub_le _ _) _
        _ ≤ (‖x m‖ + ‖α • gradient (compositeObj f_i) (x m)‖) +
              (α / (N : ℝ)) * ‖∑ i : Fin N, (storedGrad f_i seq x i m - gradient (f_i i) (x m))‖ +
              α * (L * (‖x m‖ + B)) := by
              rw [norm_smul, Real.norm_of_nonneg (div_nonneg hα hN_pos.le)]
              gcongr
              exact norm_sub_le _ _
        _ ≤ ‖x m‖ + α * ‖gradient (compositeObj f_i) (x m)‖ +
              (α / (N : ℝ)) * ((N : ℝ) * (L * (‖x m‖ + B))) +
              α * (L * (‖x m‖ + B)) := by
              rw [norm_smul, Real.norm_of_nonneg hα]
              gcongr
    have hg_bound := norm_gradient_compositeObj_le_of_bound hf hmin xStar_i (x m)
    have hcancel : (α / (N : ℝ)) * ((N : ℝ) * (L * (‖x m‖ + B))) = α * L * (‖x m‖ + B) := by
      field_simp [hN_pos.ne']
    rw [hcancel] at htri
    have h1 : α * (L * (‖x m‖ + B)) = L * α * ‖x m‖ + L * B * α := by ring
    have h2 : α * L * (‖x m‖ + B) = L * α * ‖x m‖ + L * B * α := by ring
    have hstep_alg : ‖x m‖ + α * (L * (‖x m‖ + B)) + α * L * (‖x m‖ + B) +
        α * (L * (‖x m‖ + B)) ≤ (1 + (3 * L) * α) * ‖x m‖ + 1 * (3 * L) * B * α := by
      rw [h1, h2]; ring_nf; exact le_rfl
    linarith [mul_le_mul_of_nonneg_left hg_bound hα]
  have hall : ∀ k ≤ τ, ‖x k‖ ≤ B := by
    intro k hk
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      have hc_k : 1 * (3 * L) * B * α * (k : ℝ) * Real.exp ((3 * L) * α * (k : ℝ)) ≤ B := by
        have hk_real : (k : ℝ) ≤ (τ : ℝ) := Nat.cast_le.2 hk
        have hexp_le : Real.exp ((3 * L) * α * (k : ℝ)) ≤ Real.exp ((3 * L) * α * (τ : ℝ)) :=
          Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hk_real (by positivity))
        have h1 : 1 * (3 * L) * B * α * (k : ℝ) * Real.exp ((3 * L) * α * (k : ℝ)) ≤
            1 * (3 * L) * B * α * (τ : ℝ) * Real.exp ((3 * L) * α * (τ : ℝ)) := by
          have hcoeff_nn : 0 ≤ 1 * (3 * L) * B * α := by positivity
          calc 1 * (3 * L) * B * α * (k : ℝ) * Real.exp ((3 * L) * α * (k : ℝ))
              ≤ 1 * (3 * L) * B * α * (τ : ℝ) * Real.exp ((3 * L) * α * (k : ℝ)) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk_real hcoeff_nn)
                  (Real.exp_pos _).le
            _ ≤ 1 * (3 * L) * B * α * (τ : ℝ) * Real.exp ((3 * L) * α * (τ : ℝ)) :=
                mul_le_mul_of_nonneg_left hexp_le (by positivity)
        exact h1.trans hc_le
      exact norm_iterate_le_of_linear_rec (by simp [x]) (by positivity) hα hB (by norm_num) hc_k
        (fun m hmk ↦ hrec m (lt_of_lt_of_le hmk hk) fun j hjm ↦
          ih j (lt_of_le_of_lt hjm hmk) (hjm.trans (hmk.le.trans hk))) k le_rfl
  exact hall k hk

/-- Claim B.2 (SAG): during the burn-in interval `0 ≤ k ≤ τ` with `α = 1 / (16 * L * τ)`,
`‖g_k^{SAG}‖ ≤ 6 * L * B`. -/
theorem norm_sagGrad_le_burnin {N d τ : ℕ} [NeZero N] {L : ℝ} (hL : 0 < L) (hτ : 0 < τ)
    {f_i : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ i, TauCeti.HasLipschitzGrad L (f_i i) (gradient (f_i i)))
    {xStar : EuclideanSpace ℝ (Fin d)} (hmin : IsMinOn (compositeObj f_i) Set.univ xStar)
    {xStar_i : Fin N → EuclideanSpace ℝ (Fin d)}
    (hmin_i : ∀ i, IsMinOn (f_i i) Set.univ (xStar_i i))
    (seq : ℕ → Fin N) {k : ℕ} (hk : k ≤ τ) :
    ‖sagGrad f_i seq (sagIterate f_i seq (1 / (16 * L * (τ : ℝ)))) k‖ ≤
      6 * L * minNormRadius xStar xStar_i := by
  set α := 1 / (16 * L * (τ : ℝ))
  set x := sagIterate f_i seq α
  set B := minNormRadius xStar xStar_i
  have hB : 0 ≤ B := minNormRadius_nonneg xStar xStar_i
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (NeZero.pos N)
  have hpref : ∀ m ≤ k, ‖x m‖ ≤ B := fun m hmk ↦
    norm_sagIterate_le_burnin hL hτ hf hmin hmin_i seq (hmk.trans hk)
  have hgrad_split : gradient (compositeObj f_i) (x k) =
      (1 / (N : ℝ)) • (gradient (f_i (seq k)) (x k) +
        ∑ i ∈ Finset.univ.erase (seq k), gradient (f_i i) (x k)) := by
    rw [gradient_compositeObj hf (x k)]
    congr 1
    exact (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (seq k))).symm
  have hg_decomp : sagGrad f_i seq x k =
      gradient (compositeObj f_i) (x k) +
        (1 / (N : ℝ)) • ∑ i ∈ Finset.univ.erase (seq k),
          (storedGrad f_i seq x i k - gradient (f_i i) (x k)) := by
    rw [sagGrad_eq_average, hgrad_split, ← smul_add, add_assoc, ← Finset.sum_add_distrib]
    congr 2
    ext i
    abel_nf
  have hsum_le : ‖∑ i ∈ Finset.univ.erase (seq k),
      (storedGrad f_i seq x i k - gradient (f_i i) (x k))‖ ≤
      (N : ℝ) * (L * (‖x k‖ + B)) := by
    have h1 : ‖∑ i ∈ Finset.univ.erase (seq k),
        (storedGrad f_i seq x i k - gradient (f_i i) (x k))‖ ≤
        ∑ _i ∈ Finset.univ.erase (seq k), (L * (‖x k‖ + B)) :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦
        norm_storedGrad_sub_grad_le_of_prefix_bound hf hmin_i hpref i)
    simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    have hcard_le : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N 1
    exact h1.trans (mul_le_mul_of_nonneg_right hcard_le (by positivity))
  have hxk_le : ‖x k‖ ≤ B := hpref k le_rfl
  have hgf := norm_gradient_compositeObj_le_of_bound hf hmin xStar_i (x k)
  calc ‖sagGrad f_i seq x k‖
      ≤ ‖gradient (compositeObj f_i) (x k)‖ +
          ‖(1 / (N : ℝ)) • ∑ i ∈ Finset.univ.erase (seq k),
            (storedGrad f_i seq x i k - gradient (f_i i) (x k))‖ := by
          rw [hg_decomp]; exact norm_add_le _ _
    _ = ‖gradient (compositeObj f_i) (x k)‖ +
          (1 / (N : ℝ)) * ‖∑ i ∈ Finset.univ.erase (seq k),
            (storedGrad f_i seq x i k - gradient (f_i i) (x k))‖ := by
          rw [norm_smul, Real.norm_of_nonneg (one_div_nonneg.2 hN_pos.le)]
    _ ≤ L * (‖x k‖ + B) + (1 / (N : ℝ)) * ((N : ℝ) * (L * (‖x k‖ + B))) := by
          gcongr
    _ = 2 * L * (‖x k‖ + B) := by
          rw [one_div, inv_mul_cancel_left₀ hN_pos.ne']; ring
    _ ≤ 6 * L * B := by nlinarith

/-- Claim B.2 (SAGA): during the burn-in interval `0 ≤ k ≤ τ` with `α = 1 / (16 * L * τ)`,
`‖g_k^{SAGA}‖ ≤ 6 * L * B`. -/
theorem norm_sagaGrad_le_burnin {N d τ : ℕ} [NeZero N] {L : ℝ} (hL : 0 < L) (hτ : 0 < τ)
    {f_i : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ i, TauCeti.HasLipschitzGrad L (f_i i) (gradient (f_i i)))
    {xStar : EuclideanSpace ℝ (Fin d)} (hmin : IsMinOn (compositeObj f_i) Set.univ xStar)
    {xStar_i : Fin N → EuclideanSpace ℝ (Fin d)}
    (hmin_i : ∀ i, IsMinOn (f_i i) Set.univ (xStar_i i))
    (seq : ℕ → Fin N) {k : ℕ} (hk : k ≤ τ) :
    ‖sagaGrad f_i seq (sagaIterate f_i seq (1 / (16 * L * (τ : ℝ)))) k‖ ≤
      6 * L * minNormRadius xStar xStar_i := by
  set α := 1 / (16 * L * (τ : ℝ))
  set x := sagaIterate f_i seq α
  set B := minNormRadius xStar xStar_i
  have hB : 0 ≤ B := minNormRadius_nonneg xStar xStar_i
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (NeZero.pos N)
  have hpref : ∀ m ≤ k, ‖x m‖ ≤ B := fun m hmk ↦
    norm_sagaIterate_le_burnin hL hτ hf hmin hmin_i seq (hmk.trans hk)
  have hg_decomp : sagaGrad f_i seq x k =
      gradient (compositeObj f_i) (x k) +
        (1 / (N : ℝ)) • ∑ i : Fin N, (storedGrad f_i seq x i k - gradient (f_i i) (x k)) +
        (gradient (f_i (seq k)) (x k) - storedGrad f_i seq x (seq k) k) := by
    rw [sagaGrad_def, gradient_compositeObj hf (x k), ← smul_add, ← Finset.sum_add_distrib]
    congr 2
    ext i
    abel_nf
  have hsum_le : ‖∑ i : Fin N, (storedGrad f_i seq x i k - gradient (f_i i) (x k))‖ ≤
      (N : ℝ) * (L * (‖x k‖ + B)) := by
    have h1 : ‖∑ i : Fin N, (storedGrad f_i seq x i k - gradient (f_i i) (x k))‖ ≤
        ∑ _i : Fin N, (L * (‖x k‖ + B)) :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦
        norm_storedGrad_sub_grad_le_of_prefix_bound hf hmin_i hpref i)
    simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using h1
  have hcur_le : ‖gradient (f_i (seq k)) (x k) - storedGrad f_i seq x (seq k) k‖ ≤
      L * (‖x k‖ + B) := by
    rw [norm_sub_rev]
    exact norm_storedGrad_sub_grad_le_of_prefix_bound hf hmin_i hpref (seq k)
  have hxk_le : ‖x k‖ ≤ B := hpref k le_rfl
  have hgf := norm_gradient_compositeObj_le_of_bound hf hmin xStar_i (x k)
  calc ‖sagaGrad f_i seq x k‖
      ≤ ‖gradient (compositeObj f_i) (x k)‖ +
          ‖(1 / (N : ℝ)) • ∑ i : Fin N, (storedGrad f_i seq x i k - gradient (f_i i) (x k))‖ +
          ‖gradient (f_i (seq k)) (x k) - storedGrad f_i seq x (seq k) k‖ := by
          rw [hg_decomp]
          exact (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ = ‖gradient (compositeObj f_i) (x k)‖ +
          (1 / (N : ℝ)) * ‖∑ i : Fin N, (storedGrad f_i seq x i k - gradient (f_i i) (x k))‖ +
          ‖gradient (f_i (seq k)) (x k) - storedGrad f_i seq x (seq k) k‖ := by
          rw [norm_smul, Real.norm_of_nonneg (one_div_nonneg.2 hN_pos.le)]
    _ ≤ L * (‖x k‖ + B) + (1 / (N : ℝ)) * ((N : ℝ) * (L * (‖x k‖ + B))) +
          L * (‖x k‖ + B) := by
          gcongr
    _ = 3 * L * (‖x k‖ + B) := by
          rw [one_div, inv_mul_cancel_left₀ hN_pos.ne']; ring
    _ ≤ 6 * L * B := by nlinarith

private lemma lyapunovVal_tau_le_of_bounds {N d τ : ℕ} [NeZero N] {L : ℝ} (hL : 0 < L) (hτ : 0 < τ)
    {f_i : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ i, TauCeti.HasLipschitzGrad L (f_i i) (gradient (f_i i)))
    {xStar : EuclideanSpace ℝ (Fin d)} (hmin : IsMinOn (compositeObj f_i) Set.univ xStar)
    (xStar_i : Fin N → EuclideanSpace ℝ (Fin d))
    {x g_seq : ℕ → EuclideanSpace ℝ (Fin d)}
    (hxτ : ‖x τ‖ ≤ minNormRadius xStar xStar_i)
    (hg_bound : ∀ k ≤ τ, ‖g_seq k‖ ≤ 6 * L * minNormRadius xStar xStar_i) :
    let α := 1 / (16 * L * (τ : ℝ))
    lyapunovVal f_i xStar L α g_seq τ x τ ≤ 3 * L * minNormRadius xStar xStar_i ^ 2 := by
  intro α
  set B := minNormRadius xStar xStar_i
  have hB : 0 ≤ B := minNormRadius_nonneg xStar xStar_i
  have hτ_pos : (0 : ℝ) < (τ : ℝ) := Nat.cast_pos.2 hτ
  have hsmooth := hasLipschitzGrad_compositeObj hf
  have hgap : suboptGap f_i xStar (x τ) ≤ 2 * L * B ^ 2 := by
    have h1 := hsmooth.sub_le_half_mul_norm_sub_sq_of_isMin hmin (x τ)
    have h2 : ‖x τ - xStar‖ ≤ 2 * B := by
      calc ‖x τ - xStar‖ ≤ ‖x τ‖ + ‖xStar‖ := norm_sub_le _ _
        _ ≤ B + B := add_le_add hxτ (norm_le_minNormRadius _ _)
        _ = 2 * B := by ring
    have h3 : ‖x τ - xStar‖ ^ 2 ≤ (2 * B) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h2 2
    rw [suboptGap_apply]
    nlinarith
  have hW : weightedWindowEnergy g_seq τ τ ≤ (τ : ℝ) ^ 2 * (36 * L ^ 2 * B ^ 2) := by
    simp only [weightedWindowEnergy_def]
    have hterm : ∀ j ∈ Finset.Icc 1 τ,
        ((τ - j + 1 : ℕ) : ℝ) * ‖g_seq (τ - j)‖ ^ 2 ≤ (τ : ℝ) * (36 * L ^ 2 * B ^ 2) := by
      intro j hj
      rw [Finset.mem_Icc] at hj
      have hw : ((τ - j + 1 : ℕ) : ℝ) ≤ (τ : ℝ) := by
        exact_mod_cast show τ - j + 1 ≤ τ by omega
      have hgj : ‖g_seq (τ - j)‖ ^ 2 ≤ (6 * L * B) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hg_bound (τ - j) (Nat.sub_le τ j)) 2
      have hsq_eq : (6 * L * B) ^ 2 = 36 * L ^ 2 * B ^ 2 := by ring
      rw [hsq_eq] at hgj
      exact mul_le_mul hw hgj (sq_nonneg _) (Nat.cast_nonneg _)
    have hsum := Finset.sum_le_sum hterm
    simp only [Finset.sum_const, Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul] at hsum
    linarith [show (τ : ℝ) * ((τ : ℝ) * (36 * L ^ 2 * B ^ 2)) =
      (τ : ℝ) ^ 2 * (36 * L ^ 2 * B ^ 2) by ring]
  have hLα2_nn : 0 ≤ L * α ^ 2 := mul_nonneg hL.le (sq_nonneg α)
  have hcancel : L * α ^ 2 * ((τ : ℝ) ^ 2 * (36 * L ^ 2 * B ^ 2)) =
      (36 / 256 : ℝ) * L * B ^ 2 := by
    dsimp only [α]; field_simp [hL.ne', hτ_pos.ne']; ring
  rw [lyapunovVal_apply]
  nlinarith

/-- Lemma 3.8 (SAG): at the end of the burn-in interval `k = τ` with `α = 1 / (16 * L * τ)`,
`V_τ ≤ 3 * L * B ^ 2`. -/
theorem lyapunovVal_sagIterate_tau_le {N d τ : ℕ} [NeZero N] {L : ℝ} (hL : 0 < L) (hτ : 0 < τ)
    {f_i : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ i, TauCeti.HasLipschitzGrad L (f_i i) (gradient (f_i i)))
    {xStar : EuclideanSpace ℝ (Fin d)} (hmin : IsMinOn (compositeObj f_i) Set.univ xStar)
    {xStar_i : Fin N → EuclideanSpace ℝ (Fin d)}
    (hmin_i : ∀ i, IsMinOn (f_i i) Set.univ (xStar_i i))
    (seq : ℕ → Fin N) :
    let α := 1 / (16 * L * (τ : ℝ))
    let x := sagIterate f_i seq α
    let g_seq := fun m ↦ sagGrad f_i seq x m
    lyapunovVal f_i xStar L α g_seq τ x τ ≤ 3 * L * minNormRadius xStar xStar_i ^ 2 :=
  lyapunovVal_tau_le_of_bounds hL hτ hf hmin xStar_i
    (norm_sagIterate_le_burnin hL hτ hf hmin hmin_i seq le_rfl)
    (fun _ hk ↦ norm_sagGrad_le_burnin hL hτ hf hmin hmin_i seq hk)

/-- Lemma 3.8 (SAGA): at the end of the burn-in interval `k = τ` with `α = 1 / (16 * L * τ)`,
`V_τ ≤ 3 * L * B ^ 2`. -/
theorem lyapunovVal_sagaIterate_tau_le {N d τ : ℕ} [NeZero N] {L : ℝ} (hL : 0 < L) (hτ : 0 < τ)
    {f_i : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ i, TauCeti.HasLipschitzGrad L (f_i i) (gradient (f_i i)))
    {xStar : EuclideanSpace ℝ (Fin d)} (hmin : IsMinOn (compositeObj f_i) Set.univ xStar)
    {xStar_i : Fin N → EuclideanSpace ℝ (Fin d)}
    (hmin_i : ∀ i, IsMinOn (f_i i) Set.univ (xStar_i i))
    (seq : ℕ → Fin N) :
    let α := 1 / (16 * L * (τ : ℝ))
    let x := sagaIterate f_i seq α
    let g_seq := fun m ↦ sagaGrad f_i seq x m
    lyapunovVal f_i xStar L α g_seq τ x τ ≤ 3 * L * minNormRadius xStar xStar_i ^ 2 :=
  lyapunovVal_tau_le_of_bounds hL hτ hf hmin xStar_i
    (norm_sagaIterate_le_burnin hL hτ hf hmin hmin_i seq le_rfl)
    (fun _ hk ↦ norm_sagaGrad_le_burnin hL hτ hf hmin hmin_i seq hk)

/-- Bernoulli burn-in inflation bound: for `0 < L`, `0 ≤ B`, `1 ≤ κ`, `0 < τ`, and `τ ≤ K`,
`3 * L * B ^ 2 * (1 - 1 / (64 * τ * κ)) ^ (K - τ) ≤ 6 * L * B ^ 2 * (1 - 1 / (64 * τ * κ)) ^ K`. -/
theorem three_mul_pow_sub_tau_le_six {L B κ : ℝ} (hL : 0 < L) (_hB : 0 ≤ B) (hκ : 1 ≤ κ)
    {τ K : ℕ} (hτ : 0 < τ) (hτK : τ ≤ K) :
    3 * L * B ^ 2 * (1 - 1 / (64 * (τ : ℝ) * κ)) ^ (K - τ) ≤
      6 * L * B ^ 2 * (1 - 1 / (64 * (τ : ℝ) * κ)) ^ K := by
  have hτ_pos : (0 : ℝ) < (τ : ℝ) := Nat.cast_pos.2 hτ
  have hden_ge : 64 * (τ : ℝ) ≤ 64 * (τ : ℝ) * κ := by nlinarith
  have hfrac_le : 1 / (64 * (τ : ℝ) * κ) ≤ 1 / (64 * (τ : ℝ)) :=
    one_div_le_one_div_of_le (by positivity) hden_ge
  set q : ℝ := 1 - 1 / (64 * (τ : ℝ) * κ)
  have hq_ge : 1 - 1 / (64 * (τ : ℝ)) ≤ q := by dsimp only [q]; linarith
  have hτ_ge1 : (1 : ℝ) ≤ (τ : ℝ) := by exact_mod_cast hτ
  have hq_nn : 0 ≤ q := by
    have : 1 / (64 * (τ : ℝ)) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    linarith
  have hbern := one_add_mul_le_pow (a := -(1 / (64 * (τ : ℝ)))) (by
    have : 1 / (64 * (τ : ℝ)) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    linarith) τ
  have hhalf : (1 / 2 : ℝ) ≤ (1 - 1 / (64 * (τ : ℝ))) ^ τ := by
    have hprod : -(1 / (64 * (τ : ℝ))) * (τ : ℝ) = -(1 / 64 : ℝ) := by
      field_simp [hτ_pos.ne']
    rw [sub_eq_add_neg]
    linarith
  have hq_pow : (1 / 2 : ℝ) ≤ q ^ τ :=
    hhalf.trans (pow_le_pow_left₀ (by
      have : 1 / (64 * (τ : ℝ)) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
      linarith) hq_ge τ)
  have hK_split : q ^ K = q ^ (K - τ) * q ^ τ := by
    rw [← pow_add, Nat.sub_add_cancel hτK]
  have hcoeff_nn : 0 ≤ 3 * L * B ^ 2 * q ^ (K - τ) := by positivity
  calc 3 * L * B ^ 2 * q ^ (K - τ)
      = 6 * L * B ^ 2 * q ^ (K - τ) * (1 / 2 : ℝ) := by ring
    _ ≤ 6 * L * B ^ 2 * q ^ (K - τ) * q ^ τ :=
        mul_le_mul_of_nonneg_left hq_pow (by positivity)
    _ = 6 * L * B ^ 2 * q ^ K := by rw [hK_split]; ring

end BurnInBounds

end Papers.arxiv_2602_05304

end
