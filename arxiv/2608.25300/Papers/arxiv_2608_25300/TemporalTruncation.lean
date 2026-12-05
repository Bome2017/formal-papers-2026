module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bingcheng Hu, Zhaoxiang Li,
   "CARE-SAV: A Conditioning-Aware Random-Feature Framework for Energy-Stable Simulation of
   Gradient Flows", arXiv:2608.25300 (v1), https://arxiv.org/abs/2608.25300v1. Original paper
   Copyright © 2026 Bingcheng Hu, Zhaoxiang Li, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_25300.SAVFramework

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Crank--Nicolson Taylor Truncation Bounds and Two-Step Discrete Grönwall Inequality

Formalization of second-order Crank--Nicolson midpoint, centered difference, and two-step
Adams--Bashforth extrapolation truncation bounds, the first-order startup bound on real inner
product spaces, and the two-step discrete Grönwall inequality used in the global CARE-SAV error
analysis.

## Main declarations

- `norm_sub_le_of_hasDerivWithinAt_le`, `norm_discreteDiff_le_of_hasDerivWithinAt_le`,
  `norm_cnMidpoint_sub_eval_le`, `norm_discreteDiff_sub_deriv_le`,
  `norm_cnExtrapolate_sub_eval_le`, `norm_startup_sub_midpoint_le`.
- `twoStep_discrete_gronwall_le`.

## Source correspondence

- `CARE-SAV0824.tex` (`arXiv:2608.25300v1`):
  - Section 5.3, Theorem `\label{thm:fully-discrete-error-estimate}` (proof lines 856--867):
    Taylor truncation estimates for Crank--Nicolson, two-step extrapolation, startup step, and
    the two-step discrete Grönwall recurrence.

## Formalization Notes

None.
-/

public section

open scoped InnerProductSpace

namespace Papers.arxiv_2608_25300

/-! ### 2. Crank–Nicolson, Two-Step Extrapolation, and Startup Taylor Bounds -/

section TaylorBounds

private lemma abs_le_of_hasDerivWithinAt_abs_le_pow {D : Set ℝ} (hD : Convex ℝ D)
    {R R' : ℝ → ℝ} {t₀ C : ℝ} {k : ℕ} (ht₀ : t₀ ∈ D) (hR₀ : R t₀ = 0)
    (hR : ∀ s ∈ D, HasDerivWithinAt R (R' s) D s)
    (hbound : ∀ s ∈ D, |R' s| ≤ C * |s - t₀| ^ k)
    {x : ℝ} (hx : x ∈ D) :
    |R x| ≤ C / (k + 1 : ℝ) * |x - t₀| ^ (k + 1) := by
  have hk1_pos : (0 : ℝ) < (k + 1 : ℝ) := by positivity
  have upper_of_abs : ∀ {f f' : ℝ → ℝ}, f t₀ = 0 →
      (∀ s ∈ D, HasDerivWithinAt f (f' s) D s) →
      (∀ s ∈ D, |f' s| ≤ C * |s - t₀| ^ k) →
      f x ≤ C / (k + 1 : ℝ) * |x - t₀| ^ (k + 1) := by
    intro f f' hf₀ hf hf_abs
    rcases le_total t₀ x with hle | hge
    · set I := Set.Icc t₀ x
      have hsub : I ⊆ D := hD.ordConnected.out ht₀ hx
      set φ : ℝ → ℝ := fun s ↦ f s - C / (k + 1 : ℝ) * (s - t₀) ^ (k + 1)
      set φ' : ℝ → ℝ := fun s ↦ f' s - C * (s - t₀) ^ k
      have hφ_deriv : ∀ s ∈ I, HasDerivWithinAt φ (φ' s) I s := fun s hs ↦ by
        have hpow := (((hasDerivWithinAt_id s I).sub_const t₀).pow (k + 1)).const_mul
          (C / (k + 1 : ℝ))
        have hpow' : HasDerivWithinAt (fun y ↦ C / (k + 1 : ℝ) * (y - t₀) ^ (k + 1))
            (C * (s - t₀) ^ k) I s := by
          refine (hpow.congr (fun _ _ ↦ rfl) rfl).congr_deriv ?_
          dsimp only [id_eq]
          rw [Nat.add_sub_cancel]
          push_cast; field_simp [hk1_pos.ne']
        exact ((hf s (hsub hs)).mono hsub).fun_sub hpow'
      have hanti : AntitoneOn φ I := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc t₀ x)
        (fun s hs ↦ (hφ_deriv s hs).continuousWithinAt)
        (fun s hs ↦ (hφ_deriv s (interior_subset hs)).mono interior_subset)
        (fun s hs ↦ by
          have hsI : s ∈ I := interior_subset hs
          have habs : |s - t₀| = s - t₀ := abs_of_nonneg (sub_nonneg.mpr hsI.1)
          have hle_s := hf_abs s (hsub hsI)
          rw [habs] at hle_s
          dsimp only [φ']; linarith [le_abs_self (f' s)])
      have hcmp := hanti ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle
      dsimp only [φ] at hcmp
      rw [hf₀, sub_self, zero_pow (Nat.succ_ne_zero k), mul_zero, sub_zero] at hcmp
      rw [abs_of_nonneg (sub_nonneg.mpr hle)]
      linarith
    · set I := Set.Icc x t₀
      have hsub : I ⊆ D := hD.ordConnected.out hx ht₀
      set ψ : ℝ → ℝ := fun s ↦ f s - C / (k + 1 : ℝ) * (t₀ - s) ^ (k + 1)
      set ψ' : ℝ → ℝ := fun s ↦ f' s + C * (t₀ - s) ^ k
      have hψ_deriv : ∀ s ∈ I, HasDerivWithinAt ψ (ψ' s) I s := fun s hs ↦ by
        have hlin : HasDerivWithinAt (fun u ↦ t₀ - u) (-1) I s :=
          ((hasDerivWithinAt_const s I t₀).fun_sub (hasDerivWithinAt_id s I)).congr_deriv
            (by norm_num)
        have hpow := (hlin.pow (k + 1)).const_mul (C / (k + 1 : ℝ))
        refine (((hf s (hsub hs)).mono hsub).fun_sub hpow).congr_deriv ?_
        dsimp only [ψ']
        rw [Nat.add_sub_cancel]
        push_cast; field_simp [hk1_pos.ne']; ring
      have hmono : MonotoneOn ψ I := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc x t₀)
        (fun s hs ↦ (hψ_deriv s hs).continuousWithinAt)
        (fun s hs ↦ (hψ_deriv s (interior_subset hs)).mono interior_subset)
        (fun s hs ↦ by
          have hsI : s ∈ I := interior_subset hs
          have habs : |s - t₀| = t₀ - s := by
            rw [abs_sub_comm]; exact abs_of_nonneg (sub_nonneg.mpr hsI.2)
          have hle_s := hf_abs s (hsub hsI)
          rw [habs] at hle_s
          dsimp only [ψ']; linarith [neg_abs_le (f' s)])
      have hcmp := hmono ⟨le_rfl, hge⟩ ⟨hge, le_rfl⟩ hge
      dsimp only [ψ] at hcmp
      rw [hf₀, sub_self, zero_pow (Nat.succ_ne_zero k), mul_zero, sub_zero] at hcmp
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hge)]
      linarith
  have hpos := upper_of_abs hR₀ hR hbound
  have hneg := upper_of_abs (f := fun s ↦ -R s) (f' := fun s ↦ -R' s)
    (by simp [hR₀]) (fun s hs ↦ (hR s hs).neg) (fun s hs ↦ by rw [abs_neg]; exact hbound s hs)
  exact abs_le.mpr ⟨by linarith, hpos⟩

private lemma abs_taylor_quad_le {D : Set ℝ} (hD : Convex ℝ D)
    {g g' g'' : ℝ → ℝ} {t₀ M₂ : ℝ} (ht₀ : t₀ ∈ D)
    (hg : ∀ s ∈ D, HasDerivWithinAt g (g' s) D s)
    (hg' : ∀ s ∈ D, HasDerivWithinAt g' (g'' s) D s)
    (hM₂ : ∀ s ∈ D, |g'' s| ≤ M₂) {x : ℝ} (hx : x ∈ D) :
    |g x - g t₀ - g' t₀ * (x - t₀)| ≤ (M₂ / 2) * (x - t₀) ^ 2 := by
  have h1 : ∀ s ∈ D, |g' s - g' t₀| ≤ M₂ * |s - t₀| ^ 1 := fun s hs ↦ by
    have h0 := abs_le_of_hasDerivWithinAt_abs_le_pow (k := 0) hD ht₀ (sub_self (g' t₀))
      (fun u hu ↦ (hg' u hu).sub_const (g' t₀))
      (fun u hu ↦ by simpa only [pow_zero, mul_one] using hM₂ u hu) hs
    simpa only [Nat.cast_zero, zero_add, div_one, pow_one] using h0
  have h2 := abs_le_of_hasDerivWithinAt_abs_le_pow (k := 1) hD ht₀
    (R := fun s ↦ g s - g t₀ - g' t₀ * (s - t₀))
    (R' := fun s ↦ g' s - g' t₀) (by ring)
    (fun s hs ↦ by
      have hlin : HasDerivWithinAt (fun u ↦ g' t₀ * (u - t₀)) (g' t₀) D s := by
        simpa using ((hasDerivWithinAt_id s D).sub_const t₀).const_mul (g' t₀)
      exact ((hg s hs).sub_const (g t₀)).fun_sub hlin) h1 hx
  simpa only [Nat.cast_one, show (1 : ℝ) + 1 = 2 by norm_num,
    show (1 + 1 : ℕ) = 2 from rfl, sq_abs] using h2

private lemma abs_taylor_cubic_le {D : Set ℝ} (hD : Convex ℝ D)
    {g g' g'' g''' : ℝ → ℝ} {t₀ M₃ : ℝ} (ht₀ : t₀ ∈ D)
    (hg : ∀ s ∈ D, HasDerivWithinAt g (g' s) D s)
    (hg' : ∀ s ∈ D, HasDerivWithinAt g' (g'' s) D s)
    (hg'' : ∀ s ∈ D, HasDerivWithinAt g'' (g''' s) D s)
    (hM₃ : ∀ s ∈ D, |g''' s| ≤ M₃) {x : ℝ} (hx : x ∈ D) :
    |g x - g t₀ - g' t₀ * (x - t₀) - (g'' t₀ / 2) * (x - t₀) ^ 2| ≤
      (M₃ / 6) * |x - t₀| ^ 3 := by
  have h2 : ∀ s ∈ D, |g' s - g' t₀ - g'' t₀ * (s - t₀)| ≤ (M₃ / 2) * |s - t₀| ^ 2 :=
    fun s hs ↦ by simpa only [sq_abs] using abs_taylor_quad_le hD ht₀ hg' hg'' hM₃ hs
  have h3 := abs_le_of_hasDerivWithinAt_abs_le_pow (k := 2) hD ht₀
    (R := fun s ↦ g s - g t₀ - g' t₀ * (s - t₀) - (g'' t₀ / 2) * (s - t₀) ^ 2)
    (R' := fun s ↦ g' s - g' t₀ - g'' t₀ * (s - t₀)) (by ring)
    (fun s hs ↦ by
      have hlin : HasDerivWithinAt (fun u ↦ g' t₀ * (u - t₀)) (g' t₀) D s := by
        simpa using ((hasDerivWithinAt_id s D).sub_const t₀).const_mul (g' t₀)
      have hquad : HasDerivWithinAt (fun u ↦ (g'' t₀ / 2) * (u - t₀) ^ 2)
          (g'' t₀ * (s - t₀)) D s := by
        have hp := (((hasDerivWithinAt_id s D).sub_const t₀).pow 2).const_mul (g'' t₀ / 2)
        refine (hp.congr (fun _ _ ↦ rfl) rfl).congr_deriv ?_
        dsimp only [id_eq]; norm_num; ring
      exact (((hg s hs).sub_const (g t₀)).fun_sub hlin).fun_sub hquad) h2 hx
  simpa only [Nat.cast_ofNat, show (2 : ℝ) + 1 = 3 by norm_num,
    show (2 + 1 : ℕ) = 3 from rfl, div_div, show (2 : ℝ) * 3 = 6 by norm_num] using h3

private lemma hasDerivWithinAt_inner_const_left {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (w : E) {f : ℝ → E} {f' : E} {D : Set ℝ} {s : ℝ}
    (hf : HasDerivWithinAt f f' D s) :
    HasDerivWithinAt (fun τ ↦ ⟪w, f τ⟫_ℝ) ⟪w, f'⟫_ℝ D s := by
  simpa using (hasDerivWithinAt_const s D w).inner ℝ hf

private lemma norm_le_of_inner_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {v : E} {B : ℝ} (hB : 0 ≤ B) (h : ∀ w : E, ‖w‖ ≤ 1 → |⟪w, v⟫_ℝ| ≤ B) :
    ‖v‖ ≤ B := by
  by_cases hv : v = 0
  · rw [hv, norm_zero]; exact hB
  · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    set w : E := ‖v‖⁻¹ • v
    have hw_norm : ‖w‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_cancel₀ hv_pos.ne']
    have hinner : ⟪w, v⟫_ℝ = ‖v‖ := by
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq, inv_mul_cancel_left₀ hv_pos.ne']
    exact (le_abs_self ‖v‖).trans (hinner ▸ h w hw_norm)

private lemma abs_taylor_quad_inner_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {D : Set ℝ} (hD : Convex ℝ D) {f f' f'' : ℝ → E} {t₀ x M₂ : ℝ} (ht₀ : t₀ ∈ D) (hx : x ∈ D)
    (hf : ∀ s ∈ D, HasDerivWithinAt f (f' s) D s)
    (hf' : ∀ s ∈ D, HasDerivWithinAt f' (f'' s) D s)
    (hM₂ : ∀ s ∈ D, ‖f'' s‖ ≤ M₂) {w : E} (hw : ‖w‖ ≤ 1) :
    |⟪w, f x⟫_ℝ - ⟪w, f t₀⟫_ℝ - ⟪w, f' t₀⟫_ℝ * (x - t₀)| ≤ (M₂ / 2) * (x - t₀) ^ 2 :=
  abs_taylor_quad_le hD ht₀
    (fun s hs ↦ hasDerivWithinAt_inner_const_left w (hf s hs))
    (fun s hs ↦ hasDerivWithinAt_inner_const_left w (hf' s hs))
    (fun s hs ↦ (abs_real_inner_le_norm w _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) hw).trans (hM₂ s hs)))
    hx

private lemma abs_taylor_cubic_inner_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {D : Set ℝ} (hD : Convex ℝ D) {f f' f'' f''' : ℝ → E} {t₀ x M₃ : ℝ} (ht₀ : t₀ ∈ D)
    (hx : x ∈ D) (hf : ∀ s ∈ D, HasDerivWithinAt f (f' s) D s)
    (hf' : ∀ s ∈ D, HasDerivWithinAt f' (f'' s) D s)
    (hf'' : ∀ s ∈ D, HasDerivWithinAt f'' (f''' s) D s)
    (hM₃ : ∀ s ∈ D, ‖f''' s‖ ≤ M₃) {w : E} (hw : ‖w‖ ≤ 1) :
    |⟪w, f x⟫_ℝ - ⟪w, f t₀⟫_ℝ - ⟪w, f' t₀⟫_ℝ * (x - t₀) -
      (⟪w, f'' t₀⟫_ℝ / 2) * (x - t₀) ^ 2| ≤ (M₃ / 6) * |x - t₀| ^ 3 :=
  abs_taylor_cubic_le hD ht₀
    (fun s hs ↦ hasDerivWithinAt_inner_const_left w (hf s hs))
    (fun s hs ↦ hasDerivWithinAt_inner_const_left w (hf' s hs))
    (fun s hs ↦ hasDerivWithinAt_inner_const_left w (hf'' s hs))
    (fun s hs ↦ (abs_real_inner_le_norm w _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) hw).trans (hM₃ s hs)))
    hx

/-- Second-order Crank--Nicolson midpoint truncation bound on any real inner product space `E`:
`‖cnMidpoint (f (t + dt)) (f t) - f (t + dt / 2)‖ ≤ (M₂ / 8) * dt ^ 2`. -/
theorem norm_cnMidpoint_sub_eval_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f f' f'' : ℝ → E} {t dt M₂ : ℝ} (hdt : 0 ≤ dt)
    (hf : ∀ s ∈ Set.Icc t (t + dt), HasDerivWithinAt f (f' s) (Set.Icc t (t + dt)) s)
    (hf' : ∀ s ∈ Set.Icc t (t + dt), HasDerivWithinAt f' (f'' s) (Set.Icc t (t + dt)) s)
    (hM₂ : ∀ s ∈ Set.Icc t (t + dt), ‖f'' s‖ ≤ M₂) :
    ‖cnMidpoint (f (t + dt)) (f t) - f (t + dt / 2)‖ ≤ (M₂ / 8) * dt ^ 2 := by
  have ht_mem : t ∈ Set.Icc t (t + dt) := ⟨le_rfl, by linarith⟩
  have htdt_mem : t + dt ∈ Set.Icc t (t + dt) := ⟨by linarith, le_rfl⟩
  have hmid_mem : t + dt / 2 ∈ Set.Icc t (t + dt) := ⟨by linarith, by linarith⟩
  have hM₂_nn : 0 ≤ M₂ := (norm_nonneg _).trans (hM₂ t ht_mem)
  refine norm_le_of_inner_le (by positivity) fun w hw ↦ ?_
  have hR_plus := abs_taylor_quad_inner_le (convex_Icc t (t + dt)) hmid_mem htdt_mem hf hf' hM₂ hw
  have hR_minus := abs_taylor_quad_inner_le (convex_Icc t (t + dt)) hmid_mem ht_mem hf hf' hM₂ hw
  rw [cnMidpoint_def, inner_sub_right, real_inner_smul_right, inner_add_right]
  have hid : (1 / 2 : ℝ) * (⟪w, f (t + dt)⟫_ℝ + ⟪w, f t⟫_ℝ) - ⟪w, f (t + dt / 2)⟫_ℝ =
      (1 / 2 : ℝ) * ((⟪w, f (t + dt)⟫_ℝ - ⟪w, f (t + dt / 2)⟫_ℝ -
          ⟪w, f' (t + dt / 2)⟫_ℝ * (t + dt - (t + dt / 2))) +
        (⟪w, f t⟫_ℝ - ⟪w, f (t + dt / 2)⟫_ℝ -
          ⟪w, f' (t + dt / 2)⟫_ℝ * (t - (t + dt / 2)))) := by ring
  rw [hid, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hsq1 : (t + dt - (t + dt / 2)) ^ 2 = dt ^ 2 / 4 := by ring
  have hsq2 : (t - (t + dt / 2)) ^ 2 = dt ^ 2 / 4 := by ring
  rw [hsq1] at hR_plus; rw [hsq2] at hR_minus
  linarith [abs_add_le
    (⟪w, f (t + dt)⟫_ℝ - ⟪w, f (t + dt / 2)⟫_ℝ -
      ⟪w, f' (t + dt / 2)⟫_ℝ * (t + dt - (t + dt / 2)))
    (⟪w, f t⟫_ℝ - ⟪w, f (t + dt / 2)⟫_ℝ - ⟪w, f' (t + dt / 2)⟫_ℝ * (t - (t + dt / 2)))]

/-- Second-order centered finite-difference truncation bound on any real inner product space `E`:
`‖dt⁻¹ • (f (t + dt) - f t) - f' (t + dt / 2)‖ ≤ (M₃ / 24) * dt ^ 2`. -/
theorem norm_discreteDiff_sub_deriv_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f f' f'' f''' : ℝ → E} {t dt M₃ : ℝ} (hdt : 0 < dt)
    (hf : ∀ s ∈ Set.Icc t (t + dt), HasDerivWithinAt f (f' s) (Set.Icc t (t + dt)) s)
    (hf' : ∀ s ∈ Set.Icc t (t + dt), HasDerivWithinAt f' (f'' s) (Set.Icc t (t + dt)) s)
    (hf'' : ∀ s ∈ Set.Icc t (t + dt), HasDerivWithinAt f'' (f''' s) (Set.Icc t (t + dt)) s)
    (hM₃ : ∀ s ∈ Set.Icc t (t + dt), ‖f''' s‖ ≤ M₃) :
    ‖dt⁻¹ • (f (t + dt) - f t) - f' (t + dt / 2)‖ ≤ (M₃ / 24) * dt ^ 2 := by
  have ht_mem : t ∈ Set.Icc t (t + dt) := ⟨le_rfl, by linarith⟩
  have htdt_mem : t + dt ∈ Set.Icc t (t + dt) := ⟨by linarith, le_rfl⟩
  have hmid_mem : t + dt / 2 ∈ Set.Icc t (t + dt) := ⟨by linarith, by linarith⟩
  have hM₃_nn : 0 ≤ M₃ := (norm_nonneg _).trans (hM₃ t ht_mem)
  refine norm_le_of_inner_le (by positivity) fun w hw ↦ ?_
  have hR_plus := abs_taylor_cubic_inner_le (convex_Icc t (t + dt)) hmid_mem htdt_mem
    hf hf' hf'' hM₃ hw
  have hR_minus := abs_taylor_cubic_inner_le (convex_Icc t (t + dt)) hmid_mem ht_mem
    hf hf' hf'' hM₃ hw
  have habs1 : |t + dt - (t + dt / 2)| = dt / 2 := by
    rw [show t + dt - (t + dt / 2) = dt / 2 by ring, abs_of_pos (by linarith)]
  have habs2 : |t - (t + dt / 2)| = dt / 2 := by
    rw [show t - (t + dt / 2) = -(dt / 2) by ring, abs_neg, abs_of_pos (by linarith)]
  have hsq_eq : (t + dt - (t + dt / 2)) ^ 2 = (t - (t + dt / 2)) ^ 2 := by ring
  rw [habs1] at hR_plus; rw [habs2] at hR_minus
  rw [inner_sub_right, real_inner_smul_right, inner_sub_right]
  set A := ⟪w, f (t + dt)⟫_ℝ - ⟪w, f (t + dt / 2)⟫_ℝ -
    ⟪w, f' (t + dt / 2)⟫_ℝ * (t + dt - (t + dt / 2)) -
    (⟪w, f'' (t + dt / 2)⟫_ℝ / 2) * (t + dt - (t + dt / 2)) ^ 2
  set B := ⟪w, f t⟫_ℝ - ⟪w, f (t + dt / 2)⟫_ℝ -
    ⟪w, f' (t + dt / 2)⟫_ℝ * (t - (t + dt / 2)) -
    (⟪w, f'' (t + dt / 2)⟫_ℝ / 2) * (t - (t + dt / 2)) ^ 2
  have hdiff : A - B = ⟪w, f (t + dt)⟫_ℝ - ⟪w, f t⟫_ℝ - dt * ⟪w, f' (t + dt / 2)⟫_ℝ := by
    dsimp only [A, B]; rw [hsq_eq]; ring
  have hAB : |⟪w, f (t + dt)⟫_ℝ - ⟪w, f t⟫_ℝ - dt * ⟪w, f' (t + dt / 2)⟫_ℝ| ≤
      (M₃ / 24) * dt ^ 3 := by
    rw [← hdiff]
    calc |A - B| ≤ |A| + |B| := abs_sub _ _
      _ ≤ (M₃ / 6) * (dt / 2) ^ 3 + (M₃ / 6) * (dt / 2) ^ 3 := add_le_add hR_plus hR_minus
      _ = (M₃ / 24) * dt ^ 3 := by ring
  have hdiv : dt⁻¹ * (⟪w, f (t + dt)⟫_ℝ - ⟪w, f t⟫_ℝ) - ⟪w, f' (t + dt / 2)⟫_ℝ =
      dt⁻¹ * (⟪w, f (t + dt)⟫_ℝ - ⟪w, f t⟫_ℝ - dt * ⟪w, f' (t + dt / 2)⟫_ℝ) := by
    field_simp [hdt.ne']
  rw [hdiv, abs_mul, abs_of_pos (inv_pos.mpr hdt)]
  calc dt⁻¹ * |⟪w, f (t + dt)⟫_ℝ - ⟪w, f t⟫_ℝ - dt * ⟪w, f' (t + dt / 2)⟫_ℝ|
      ≤ dt⁻¹ * ((M₃ / 24) * dt ^ 3) := mul_le_mul_of_nonneg_left hAB (inv_nonneg.mpr hdt.le)
    _ = (M₃ / 24) * dt ^ 2 := by field_simp [hdt.ne']

/-- Second-order Adams--Bashforth midpoint extrapolation truncation bound on any real inner
product space `E`:
`‖cnExtrapolate (f (t - dt)) (f t) - f (t + dt / 2)‖ ≤ (3 / 8) * M₂ * dt ^ 2`. -/
theorem norm_cnExtrapolate_sub_eval_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f f' f'' : ℝ → E} {t dt M₂ : ℝ} (hdt : 0 ≤ dt)
    (hf : ∀ s ∈ Set.Icc (t - dt) (t + dt),
      HasDerivWithinAt f (f' s) (Set.Icc (t - dt) (t + dt)) s)
    (hf' : ∀ s ∈ Set.Icc (t - dt) (t + dt),
      HasDerivWithinAt f' (f'' s) (Set.Icc (t - dt) (t + dt)) s)
    (hM₂ : ∀ s ∈ Set.Icc (t - dt) (t + dt), ‖f'' s‖ ≤ M₂) :
    ‖cnExtrapolate (f (t - dt)) (f t) - f (t + dt / 2)‖ ≤ (3 / 8 : ℝ) * M₂ * dt ^ 2 := by
  have ht_mem : t ∈ Set.Icc (t - dt) (t + dt) := ⟨by linarith, by linarith⟩
  have hprev_mem : t - dt ∈ Set.Icc (t - dt) (t + dt) := ⟨le_rfl, by linarith⟩
  have hmid_mem : t + dt / 2 ∈ Set.Icc (t - dt) (t + dt) := ⟨by linarith, by linarith⟩
  have hM₂_nn : 0 ≤ M₂ := (norm_nonneg _).trans (hM₂ t ht_mem)
  refine norm_le_of_inner_le (by positivity) fun w hw ↦ ?_
  have hR_prev := abs_taylor_quad_inner_le (convex_Icc (t - dt) (t + dt)) ht_mem hprev_mem
    hf hf' hM₂ hw
  have hR_mid := abs_taylor_quad_inner_le (convex_Icc (t - dt) (t + dt)) ht_mem hmid_mem
    hf hf' hM₂ hw
  rw [cnExtrapolate_def, inner_sub_right, inner_sub_right, real_inner_smul_right,
    real_inner_smul_right]
  set A := ⟪w, f (t - dt)⟫_ℝ - ⟪w, f t⟫_ℝ - ⟪w, f' t⟫_ℝ * (t - dt - t)
  set B := ⟪w, f (t + dt / 2)⟫_ℝ - ⟪w, f t⟫_ℝ - ⟪w, f' t⟫_ℝ * (t + dt / 2 - t)
  have hid : (3 / 2 : ℝ) * ⟪w, f t⟫_ℝ - (1 / 2 : ℝ) * ⟪w, f (t - dt)⟫_ℝ -
      ⟪w, f (t + dt / 2)⟫_ℝ = -((1 / 2 : ℝ) * A + B) := by
    dsimp only [A, B]; ring
  rw [hid, abs_neg]
  have hsq1 : (t - dt - t) ^ 2 = dt ^ 2 := by ring
  have hsq2 : (t + dt / 2 - t) ^ 2 = dt ^ 2 / 4 := by ring
  rw [hsq1] at hR_prev; rw [hsq2] at hR_mid
  have hhalfA : |(1 / 2 : ℝ) * A| ≤ (M₂ / 4) * dt ^ 2 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith
  linarith [abs_add_le ((1 / 2 : ℝ) * A) B]

/-- Mean-value increment bound `‖f x - f y‖ ≤ M₁ * |x - y|` on a real inner product space `E`. -/
theorem norm_sub_le_of_hasDerivWithinAt_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f f' : ℝ → E} {a b M₁ : ℝ}
    (hf : ∀ s ∈ Set.Icc a b, HasDerivWithinAt f (f' s) (Set.Icc a b) s)
    (hM₁ : ∀ s ∈ Set.Icc a b, ‖f' s‖ ≤ M₁)
    {x y : ℝ} (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) :
    ‖f x - f y‖ ≤ M₁ * |x - y| := by
  have hM₁_nn : 0 ≤ M₁ := (norm_nonneg _).trans (hM₁ x hx)
  refine norm_le_of_inner_le (mul_nonneg hM₁_nn (abs_nonneg _)) fun w hw ↦ ?_
  set D := Set.Icc a b
  have hg : ∀ s ∈ D, HasDerivWithinAt (fun τ ↦ ⟪w, f τ⟫_ℝ - ⟪w, f y⟫_ℝ) ⟪w, f' s⟫_ℝ D s :=
    fun s hs ↦ (hasDerivWithinAt_inner_const_left w (hf s hs)).sub_const _
  have hg'_bdd : ∀ s ∈ D, |⟪w, f' s⟫_ℝ| ≤ M₁ * |s - y| ^ 0 := fun s hs ↦ by
    rw [pow_zero, mul_one]
    exact (abs_real_inner_le_norm w _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) hw).trans (hM₁ s hs))
  have h := abs_le_of_hasDerivWithinAt_abs_le_pow (convex_Icc a b) (k := 0)
    (R := fun τ ↦ ⟪w, f τ⟫_ℝ - ⟪w, f y⟫_ℝ) (R' := fun s ↦ ⟪w, f' s⟫_ℝ)
    hy (sub_self _) hg hg'_bdd hx
  rw [inner_sub_right]
  simpa only [Nat.cast_zero, zero_add, div_one, pow_one] using h

/-- Discrete difference quotient norm bound `‖dt⁻¹ • (f (t + dt) - f t)‖ ≤ M₁` from a uniform
first-derivative bound `‖f' s‖ ≤ M₁` on `[t, t + dt]`. -/
theorem norm_discreteDiff_le_of_hasDerivWithinAt_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f f' : ℝ → E} {t dt M₁ : ℝ} (hdt : 0 < dt)
    (hf : ∀ s ∈ Set.Icc t (t + dt), HasDerivWithinAt f (f' s) (Set.Icc t (t + dt)) s)
    (hM₁ : ∀ s ∈ Set.Icc t (t + dt), ‖f' s‖ ≤ M₁) :
    ‖dt⁻¹ • (f (t + dt) - f t)‖ ≤ M₁ := by
  have hsub := norm_sub_le_of_hasDerivWithinAt_le hf hM₁
    ⟨by linarith, le_rfl⟩ ⟨le_rfl, by linarith⟩
  rw [show t + dt - t = dt by ring, abs_of_pos hdt] at hsub
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hdt.le)]
  calc dt⁻¹ * ‖f (t + dt) - f t‖
      ≤ dt⁻¹ * (M₁ * dt) := mul_le_mul_of_nonneg_left hsub (inv_nonneg.mpr hdt.le)
    _ = M₁ := by field_simp [hdt.ne']

/-- First-order startup extrapolation bound `‖f t - f (t + dt / 2)‖ ≤ (M₁ / 2) * dt` on any real
inner product space `E`. -/
theorem norm_startup_sub_midpoint_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f f' : ℝ → E} {t dt M₁ : ℝ} (hdt : 0 ≤ dt)
    (hf : ∀ s ∈ Set.Icc t (t + dt), HasDerivWithinAt f (f' s) (Set.Icc t (t + dt)) s)
    (hM₁ : ∀ s ∈ Set.Icc t (t + dt), ‖f' s‖ ≤ M₁) :
    ‖f t - f (t + dt / 2)‖ ≤ (M₁ / 2) * dt := by
  have h := norm_sub_le_of_hasDerivWithinAt_le hf hM₁ (x := t) (y := t + dt / 2)
    ⟨le_rfl, by linarith⟩ ⟨by linarith, by linarith⟩
  have habs : |t - (t + dt / 2)| = dt / 2 := by
    rw [show t - (t + dt / 2) = -(dt / 2) by ring, abs_neg, abs_of_nonneg (by linarith)]
  rw [habs] at h
  linarith

end TaylorBounds

/-! ### 3. Two-Step Discrete Grönwall Inequality -/

section TwoStepGronwall

private def runningMax (E : ℕ → ℝ) : ℕ → ℝ
  | 0 => E 0
  | n + 1 => max (runningMax E n) (E (n + 1))

private lemma le_runningMax (E : ℕ → ℝ) (n : ℕ) : E n ≤ runningMax E n := by
  cases n with
  | zero => exact le_rfl
  | succ _ => exact le_max_right _ _

private lemma runningMax_mono (E : ℕ → ℝ) {k n : ℕ} (hkn : k ≤ n) :
    runningMax E k ≤ runningMax E n := by
  induction n with
  | zero =>
      obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hkn
      exact le_rfl
  | succ m ih =>
      rcases Nat.of_le_succ hkn with hkm | rfl
      · exact (ih hkm).trans (le_max_left _ _)
      · exact le_rfl

/-- Two-step discrete Grönwall inequality for non-negative error sequences with a startup step
`E 1 ≤ (1 + 2 C_K dt) E 0 + C_K dt K₀` and two-step recurrence
`E (n + 1) ≤ (1 + C_K dt) E n + C_K dt E (n - 1) + C_K dt K_max` for `1 ≤ n < N_t`. -/
theorem twoStep_discrete_gronwall_le {E : ℕ → ℝ} {dt C_K K₀ K_max T : ℝ} {N_t : ℕ}
    (hdt : 0 ≤ dt) (hCK : 0 ≤ C_K) (hNt_dt : (N_t : ℝ) * dt ≤ T)
    (hE_nn : ∀ k ≤ N_t, 0 ≤ E k) (hK₀ : 0 ≤ K₀) (hK_max : 0 ≤ K_max)
    (hstart : 1 ≤ N_t → E 1 ≤ (1 + 2 * C_K * dt) * E 0 + C_K * dt * K₀)
    (hstep : ∀ n, 1 ≤ n → n < N_t →
      E (n + 1) ≤ (1 + C_K * dt) * E n + C_K * dt * E (n - 1) + C_K * dt * K_max)
    {n : ℕ} (hn : n ≤ N_t) :
    E n ≤ Real.exp (2 * C_K * T) * (E 0 + C_K * dt * K₀ + T * C_K * K_max) := by
  have hE0_nn : 0 ≤ E 0 := hE_nn 0 (Nat.zero_le N_t)
  have hrm_nn : ∀ m, 0 ≤ runningMax E m := fun m ↦
    hE0_nn.trans (runningMax_mono E (Nat.zero_le m))
  have hexp_step : 1 + 2 * C_K * dt ≤ Real.exp (2 * C_K * dt) := by
    linarith [Real.add_one_le_exp (2 * C_K * dt)]
  have hind : ∀ m ≤ N_t, runningMax E m ≤
      Real.exp (2 * C_K * (m : ℝ) * dt) *
        (E 0 + C_K * dt * K₀ + (m : ℝ) * dt * C_K * K_max) := by
    intro m
    induction m with
    | zero =>
        intro _
        simp only [runningMax, Nat.cast_zero, mul_zero, zero_mul, Real.exp_zero, one_mul, add_zero]
        linarith [mul_nonneg (mul_nonneg hCK hdt) hK₀]
    | succ k ih =>
        intro hk_le
        rcases eq_or_ne k 0 with rfl | hk0
        · have h1 : E 1 ≤ (1 + 2 * C_K * dt) * E 0 + C_K * dt * K₀ := hstart hk_le
          have h0_le : E 0 ≤ (1 + 2 * C_K * dt) * E 0 + C_K * dt * K₀ := by
            nlinarith [mul_nonneg (mul_nonneg hCK hdt) hE0_nn,
              mul_nonneg (mul_nonneg hCK hdt) hK₀]
          have hrm1 : runningMax E 1 ≤ (1 + 2 * C_K * dt) * E 0 + C_K * dt * K₀ :=
            max_le h0_le h1
          have hexp1 : 1 ≤ Real.exp (2 * C_K * dt) := Real.one_le_exp (by positivity)
          have hexp_pos : 0 ≤ Real.exp (2 * C_K * dt) := (Real.exp_pos _).le
          simp only [zero_add, Nat.cast_one, mul_one, one_mul]
          calc runningMax E 1
              ≤ (1 + 2 * C_K * dt) * E 0 + 1 * (C_K * dt * K₀) := by linarith
            _ ≤ Real.exp (2 * C_K * dt) * E 0 +
                  Real.exp (2 * C_K * dt) * (C_K * dt * K₀) :=
                add_le_add (mul_le_mul_of_nonneg_right hexp_step hE0_nn)
                  (mul_le_mul_of_nonneg_right hexp1 (by positivity))
            _ ≤ Real.exp (2 * C_K * dt) *
                  (E 0 + C_K * dt * K₀ + dt * C_K * K_max) := by
                nlinarith [mul_nonneg hexp_pos (show 0 ≤ dt * C_K * K_max by positivity)]
        · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
          have hk_lt : k < N_t := hk_le
          have hEk1 := hstep k hk1 hk_lt
          have hEn_le : E k ≤ runningMax E k := le_runningMax E k
          have hEprev_le : E (k - 1) ≤ runningMax E k :=
            (le_runningMax E (k - 1)).trans (runningMax_mono E (Nat.sub_le k 1))
          have hrm_k_nn : 0 ≤ runningMax E k := hrm_nn k
          have hEk1' : E (k + 1) ≤
              (1 + 2 * C_K * dt) * runningMax E k + C_K * dt * K_max := by
            have h1 : (1 + C_K * dt) * E k ≤ (1 + C_K * dt) * runningMax E k :=
              mul_le_mul_of_nonneg_left hEn_le (by positivity)
            have h2 : C_K * dt * E (k - 1) ≤ C_K * dt * runningMax E k :=
              mul_le_mul_of_nonneg_left hEprev_le (by positivity)
            linarith
          have hrm_self : runningMax E k ≤
              (1 + 2 * C_K * dt) * runningMax E k + C_K * dt * K_max := by
            nlinarith [mul_nonneg (mul_nonneg hCK hdt) hrm_k_nn,
              mul_nonneg (mul_nonneg hCK hdt) hK_max]
          have hrm_succ : runningMax E (k + 1) ≤
              (1 + 2 * C_K * dt) * runningMax E k + C_K * dt * K_max :=
            max_le hrm_self hEk1'
          have hih := ih hk_lt.le
          have hexp_add : Real.exp (2 * C_K * dt) * Real.exp (2 * C_K * (k : ℝ) * dt) =
              Real.exp (2 * C_K * ((k + 1 : ℕ) : ℝ) * dt) := by
            rw [← Real.exp_add]; congr 1; push_cast; ring
          have hexp1 : 1 ≤ Real.exp (2 * C_K * ((k + 1 : ℕ) : ℝ) * dt) :=
            Real.one_le_exp (by positivity)
          calc runningMax E (k + 1)
              ≤ (1 + 2 * C_K * dt) * runningMax E k + C_K * dt * K_max := hrm_succ
            _ ≤ Real.exp (2 * C_K * dt) *
                  (Real.exp (2 * C_K * (k : ℝ) * dt) *
                    (E 0 + C_K * dt * K₀ + (k : ℝ) * dt * C_K * K_max)) +
                  1 * (C_K * dt * K_max) := by
                refine add_le_add ?_ (by ring_nf; exact le_rfl)
                exact mul_le_mul hexp_step hih hrm_k_nn (Real.exp_pos _).le
            _ ≤ Real.exp (2 * C_K * ((k + 1 : ℕ) : ℝ) * dt) *
                  (E 0 + C_K * dt * K₀ + (k : ℝ) * dt * C_K * K_max) +
                  Real.exp (2 * C_K * ((k + 1 : ℕ) : ℝ) * dt) * (C_K * dt * K_max) := by
                rw [← mul_assoc, hexp_add]
                exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hexp1 (by positivity))
            _ = Real.exp (2 * C_K * ((k + 1 : ℕ) : ℝ) * dt) *
                  (E 0 + C_K * dt * K₀ + ((k + 1 : ℕ) : ℝ) * dt * C_K * K_max) := by
                push_cast; ring
  have hndt_le : (n : ℝ) * dt ≤ T :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) hdt).trans hNt_dt
  have hexp_T : Real.exp (2 * C_K * (n : ℝ) * dt) ≤ Real.exp (2 * C_K * T) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hpar_nn : 0 ≤ E 0 + C_K * dt * K₀ + (n : ℝ) * dt * C_K * K_max := by positivity
  calc E n ≤ runningMax E n := le_runningMax E n
    _ ≤ Real.exp (2 * C_K * (n : ℝ) * dt) *
          (E 0 + C_K * dt * K₀ + (n : ℝ) * dt * C_K * K_max) := hind n hn
    _ ≤ Real.exp (2 * C_K * T) *
          (E 0 + C_K * dt * K₀ + T * C_K * K_max) :=
        mul_le_mul hexp_T (by nlinarith [mul_nonneg hCK hK_max]) hpar_nn (Real.exp_pos _).le

end TwoStepGronwall

end Papers.arxiv_2608_25300
