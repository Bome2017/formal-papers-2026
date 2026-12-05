module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lisen Ding, Xiangyi Peng, Dongling Wang,
   "Temporal Two-Grid Compact Difference Scheme for Benjamin-Bona-Mahony-Burgers Equation",
   arXiv:2601.00193, https://arxiv.org/abs/2601.00193. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_00193.Defs
public import Papers.arxiv_2601_00193.GridLemmas
public import Papers.arxiv_2601_00193.TruncationError

import Mathlib.Analysis.ODE.DiscreteGronwall

/-!
# Coarse-Grid Convergence Estimates for the NCD and Step I Schemes

Establishes the discrete Crank-Nicolson Gronwall inequality, $L^2$ bounds for the nonlinear
Burgers advection operator $\Psi$, coarse-grid error equations, the initial compact-auxiliary
error estimate, full-energy convergence of the Nonlinear Compact Difference (NCD) scheme with
general forcing, and unconditional Step I coarse-grid convergence in the discrete $H^1$, $L^2$,
and maximum norms (together with sharp zero-mean Poincaré-Sobolev factorizations), all under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2601_00193.gronwall_crank_nicolson`: discrete Crank-Nicolson Gronwall lemma.
- `Papers.arxiv_2601_00193.gridL2Norm_advectionPsi_le`,
  `gridL2Norm_advectionPsi_smooth_right_le`, `gridL2Norm_advectionPsi_smooth_left_le`:
  discrete $L^2$ bounds for $\Psi(v, z)$.
- `Papers.arxiv_2601_00193.ncdErrorU`, `ncdErrorW`, `coarseErrorU`, `coarseErrorW`,
  `fullErrorEnergy`, `coarseConvC1`: error grid functions, full error energy, and rate constant.
- `Papers.arxiv_2601_00193.ncdError_step_eq`, `ncdError_aux_eq`,
  `ncdErrorW_zero_l2_sq_le`, `exists_ncd_convergence_withSource`: NCD error system, initial
  Padé error estimate, and full-energy convergence with source.
- `Papers.arxiv_2601_00193.step1_full_convergence`, `step1_h1_convergence`,
  `step1_l2_max_convergence`, `step1_l2_max_of_sum_eq_zero`: Step I coarse-grid convergence in
  $H^1$, $L^2$, and $L^\infty$ norms.

## Source correspondence

- `V2.tex` (`arXiv:2601.00193`), Section 5.1.

## Formalization Notes

See `README.md#formalization-notes`: `step1_l2_max_convergence` proves unconditional $L^2$
and $L^\infty$ convergence via `fullErrorEnergy` without assuming zero spatial mean on the error,
while `step1_l2_max_of_sum_eq_zero` recovers the literal Poincaré-Sobolev factorizations under
the zero-mean condition; `exists_ncd_convergence_withSource` absorbs the discrete Gronwall
step-size restriction into $\tau^2 + h^4 \le 1 / C$ and uses `gridMaxNorm_le_inv_sqrt_gridL2Norm`
for $\rho$ and direct absorption into $\|\delta_t e\|^2$ instead of unpinned Poincaré.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2601_00193

/-! ### 1. Discrete Crank-Nicolson Gronwall lemma and advection bounds -/

/-- Discrete Crank-Nicolson Gronwall inequality: from the one-step difference inequality
`(1 / (2 * τ)) * (G (q + 1) - G q) ≤ C₁ * (G (q + 1) + G q) + B` with `2 * C₁ * τ < 1 / 3`
and `(n : ℝ) * τ ≤ T`, deduce `G n ≤ exp (6 * C₁ * T) * ((3 / 2) * G 0 + B / (2 * C₁))`. -/
theorem gronwall_crank_nicolson {G : ℕ → ℝ} {n : ℕ} {τ T C₁ B : ℝ}
    (hτ : 0 < τ) (hnT : (n : ℝ) * τ ≤ T) (hC₁ : 0 < C₁) (hB : 0 ≤ B)
    (hstep : 2 * C₁ * τ < 1 / 3) (hG_nonneg : ∀ q ≤ n, 0 ≤ G q)
    (hstep_le : ∀ q < n, (1 / (2 * τ)) * (G (q + 1) - G q) ≤ C₁ * (G (q + 1) + G q) + B) :
    G n ≤ Real.exp (6 * C₁ * T) * ((3 / 2 : ℝ) * G 0 + B / (2 * C₁)) := by
  let x : ℝ := 2 * C₁ * τ
  have h1mx_pos : 0 < 1 - x := by linarith
  let r : ℝ := 1 + 6 * C₁ * τ
  let u : ℕ → ℝ := Nat.rec (G 0) fun q uq ↦ if q < n then G (q + 1) else r * uq + 3 * τ * B
  have hu_eq : ∀ q ≤ n, u q = G q := fun q hq ↦ by
    cases q with | zero => rfl | succ q =>
      change (if q < n then G (q + 1) else _) = G (q + 1)
      split_ifs
      · rfl
      · omega
  have hu_step : ∀ q ≥ 0, u (q + 1) ≤ r * u q + 3 * τ * B := fun q _ ↦ by
    change (if q < n then G (q + 1) else r * u q + 3 * τ * B) ≤ r * u q + 3 * τ * B
    split_ifs with hqn
    · rw [hu_eq q hqn.le]
      have hmul := mul_le_mul_of_nonneg_left (hstep_le q hqn) (by positivity : 0 ≤ 2 * τ)
      have h2τ : 2 * τ ≠ 0 := (by positivity : 0 < 2 * τ).ne'
      have h1mx : (1 - x) * G (q + 1) ≤ (1 + x) * G q + 2 * τ * B := by
        rw [show 2 * τ * ((1 / (2 * τ)) * (G (q + 1) - G q)) = G (q + 1) - G q by field_simp]
          at hmul
        dsimp [x]; linarith
      have hdiv : G (q + 1) ≤ ((1 + x) / (1 - x)) * G q + (2 * τ / (1 - x)) * B :=
        ((le_div_iff₀' h1mx_pos).mpr h1mx).trans_eq (by ring)
      have hx_nn : 0 ≤ x := by dsimp [x]; positivity
      have hcoeff : (1 + x) / (1 - x) ≤ r := by
        rw [div_le_iff₀ h1mx_pos, show r = 1 + 3 * x by dsimp [r, x]; ring]
        nlinarith [mul_nonneg hx_nn (by linarith : 0 ≤ 1 - 3 * x)]
      have hconst : 2 * τ / (1 - x) ≤ 3 * τ := by rw [div_le_iff₀ h1mx_pos]; nlinarith [hτ, hstep]
      linarith [mul_le_mul_of_nonneg_right hcoeff (hG_nonneg q hqn.le),
        mul_le_mul_of_nonneg_right hconst hB]
    · exact le_rfl
  have hprod := discrete_gronwall_prod_general (n₀ := 0) (u := u) (c := fun _ ↦ r)
    (b := fun _ ↦ 3 * τ * B) hu_step (fun _ _ ↦ by dsimp [r]; positivity) (Nat.zero_le n)
  rw [hu_eq n le_rfl, hu_eq 0 (Nat.zero_le n)] at hprod
  simp only [Finset.prod_const, Nat.card_Ico, Nat.sub_zero] at hprod
  have hr_gt : 1 < r := by dsimp [r]; linarith [mul_pos hC₁ hτ]
  have hr_ne : r - 1 ≠ 0 := sub_ne_zero.mpr hr_gt.ne'
  have hr_sum : (∑ k ∈ Finset.Ico 0 n, (3 * τ * B) * r ^ (n - (k + 1))) * (r - 1) =
      (3 * τ * B) * (r ^ n - 1) := by
    rw [Finset.sum_mul]
    have hgeom : ∀ m : ℕ, ∑ k ∈ Finset.Ico 0 m,
        (3 * τ * B) * r ^ (m - (k + 1)) * (r - 1) = (3 * τ * B) * (r ^ m - 1) := by
      intro m; induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_Ico_succ_top (Nat.zero_le m), Nat.sub_self, pow_zero, mul_one]
        have hshift : ∑ k ∈ Finset.Ico 0 m,
            (3 * τ * B) * r ^ (m + 1 - (k + 1)) * (r - 1) =
            r * ∑ k ∈ Finset.Ico 0 m, (3 * τ * B) * r ^ (m - (k + 1)) * (r - 1) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hkm : k < m := (Finset.mem_Ico.mp hk).2
          rw [show m + 1 - (k + 1) = (m - (k + 1)) + 1 by omega, pow_succ]; ring
        rw [hshift, ih]; ring
    exact hgeom n
  have hsum_eq : ∑ k ∈ Finset.Ico 0 n, (3 * τ * B) * r ^ (n - (k + 1)) =
      (B / (2 * C₁)) * (r ^ n - 1) := by
    have h1 := congrArg (· / (r - 1)) hr_sum
    rw [mul_div_cancel_right₀ _ hr_ne] at h1
    rw [h1, show r - 1 = 6 * C₁ * τ by dsimp [r]; ring]
    have hτ_ne := hτ.ne'; have hC_ne := hC₁.ne'; field_simp; ring
  have hr_le_exp : r ^ n ≤ Real.exp (6 * C₁ * T) := by
    have hrn := pow_le_pow_left₀ (by dsimp [r]; positivity)
      (by dsimp [r]; linarith [Real.add_one_le_exp (6 * C₁ * τ)] : r ≤ Real.exp (6 * C₁ * τ)) n
    rw [← Real.exp_nat_mul] at hrn
    exact hrn.trans (Real.exp_le_exp.mpr (by linear_combination (6 * C₁) * hnT))
  have hG0_nn : 0 ≤ G 0 := hG_nonneg 0 (Nat.zero_le n)
  have hG0_le : G 0 * r ^ n ≤ Real.exp (6 * C₁ * T) * ((3 / 2 : ℝ) * G 0) :=
    (mul_le_mul (by linarith : G 0 ≤ (3 / 2 : ℝ) * G 0) hr_le_exp (by positivity)
      (by linarith)).trans_eq (by ring)
  have hB_le : (B / (2 * C₁)) * (r ^ n - 1) ≤ Real.exp (6 * C₁ * T) * (B / (2 * C₁)) := by
    have hBdiv : 0 ≤ B / (2 * C₁) := div_nonneg hB (by positivity)
    exact ((mul_le_mul_of_nonneg_left (by linarith) hBdiv).trans
      (mul_le_mul_of_nonneg_left hr_le_exp hBdiv)).trans_eq (by ring)
  rw [hsum_eq] at hprod; linarith

private lemma gridL2Norm_mul_le_gridMaxNorm_mul_gridL2Norm {h : ℝ} (hh : 0 ≤ h)
    {M : ℕ} [NeZero M] (a b : ZMod M → ℝ) :
    gridL2Norm h (fun p ↦ a p * b p) ≤ gridMaxNorm a * gridL2Norm h b := by
  have hsum : ∑ p : ZMod M, (a p * b p) * (a p * b p) ≤
      gridMaxNorm a ^ 2 * ∑ p : ZMod M, b p * b p := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ ↦ ?_
    have h1 : (a p) ^ 2 ≤ gridMaxNorm a ^ 2 := by
      rw [← sq_abs (a p), ← sq_abs (gridMaxNorm a)]
      exact pow_le_pow_left₀ (abs_nonneg _)
        ((abs_apply_le_gridMaxNorm a p).trans_eq (abs_of_nonneg (gridMaxNorm_nonneg a)).symm) 2
    nlinarith [mul_le_mul_of_nonneg_right h1 (mul_self_nonneg (b p))]
  have hsq : gridL2Norm h (fun p ↦ a p * b p) ^ 2 ≤ (gridMaxNorm a * gridL2Norm h b) ^ 2 := by
    rw [gridL2Norm_sq hh, mul_pow, gridL2Norm_sq hh, gridInner_apply, gridInner_apply]
    linarith [mul_le_mul_of_nonneg_left hsum hh]
  rw [← Real.sqrt_sq (gridL2Norm_nonneg h _),
    ← Real.sqrt_sq (mul_nonneg (gridMaxNorm_nonneg a) (gridL2Norm_nonneg h b))]
  exact Real.sqrt_le_sqrt hsq

private lemma gridMaxNorm_shiftPlus {M : ℕ} [NeZero M] (w : ZMod M → ℝ) :
    gridMaxNorm (shiftPlus w) = gridMaxNorm w := by
  refine le_antisymm ((gridMaxNorm_le_iff _).mpr fun p ↦ ?_)
    ((gridMaxNorm_le_iff _).mpr fun p ↦ ?_)
  · rw [shiftPlus_apply]; exact abs_apply_le_gridMaxNorm w (p + 1)
  · simpa [shiftPlus_apply] using abs_apply_le_gridMaxNorm (shiftPlus w) (p - 1)

private lemma gridMaxNorm_shiftMinus {M : ℕ} [NeZero M] (w : ZMod M → ℝ) :
    gridMaxNorm (shiftMinus w) = gridMaxNorm w := by
  refine le_antisymm ((gridMaxNorm_le_iff _).mpr fun p ↦ ?_)
    ((gridMaxNorm_le_iff _).mpr fun p ↦ ?_)
  · rw [shiftMinus_apply]; exact abs_apply_le_gridMaxNorm w (p - 1)
  · simpa [shiftMinus_apply] using abs_apply_le_gridMaxNorm (shiftMinus w) (p + 1)

private lemma gridL2Norm_backwardDiffX_eq {h : ℝ} {M : ℕ} [NeZero M] (w : ZMod M → ℝ) :
    gridL2Norm h (backwardDiffX h w) = gridH1Seminorm h w := by
  rw [gridH1Seminorm_apply, gridL2Norm_apply, gridH1Inner_apply, gridInner_apply]

private lemma gridL2Norm_advectionPsi_triangle {h : ℝ} (hh : 0 ≤ h) {M : ℕ} [NeZero M]
    (v z t₁ t₂ t₃ : ZMod M → ℝ)
    (ht : (3 : ℝ) • advectionPsi h v z =
      (2 : ℝ) • t₁ + (1 / 2 : ℝ) • t₂ + (1 / 2 : ℝ) • t₃) :
    gridL2Norm h (advectionPsi h v z) ≤
      (2 / 3 : ℝ) * gridL2Norm h t₁ + (1 / 6 : ℝ) * gridL2Norm h t₂ +
        (1 / 6 : ℝ) * gridL2Norm h t₃ := by
  have h1 := gridL2Norm_add_le hh ((2 : ℝ) • t₁ + (1 / 2 : ℝ) • t₂) ((1 / 2 : ℝ) • t₃)
  have h2 := gridL2Norm_add_le hh ((2 : ℝ) • t₁) ((1 / 2 : ℝ) • t₂)
  rw [← ht, gridL2Norm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 3)] at h1
  rw [gridL2Norm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    gridL2Norm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h2
  rw [gridL2Norm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h1
  linarith

/-- Discrete $L^2$ estimate for the bilinear Burgers advection operator:
`‖Ψ(v, z)‖ ≤ (2 / 3) * ‖v‖_∞ * |z|_1 + (1 / 3) * ‖z‖_∞ * |v|_1`. -/
theorem gridL2Norm_advectionPsi_le {h : ℝ} (hh : 0 ≤ h) {M : ℕ} [NeZero M]
    (v z : ZMod M → ℝ) :
    gridL2Norm h (advectionPsi h v z) ≤
      (2 / 3 : ℝ) * gridMaxNorm v * gridH1Seminorm h z +
        (1 / 3 : ℝ) * gridMaxNorm z * gridH1Seminorm h v := by
  have htri := gridL2Norm_advectionPsi_triangle hh v z
    (fun p ↦ v p * centerDiffX h z p)
    (fun p ↦ shiftPlus z p * forwardDiffX h v p)
    (fun p ↦ shiftMinus z p * backwardDiffX h v p)
    (funext fun p ↦ by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [three_mul_advectionPsi_apply]; ring)
  have h1 : gridL2Norm h (fun p ↦ v p * centerDiffX h z p) ≤
      gridMaxNorm v * gridH1Seminorm h z :=
    (gridL2Norm_mul_le_gridMaxNorm_mul_gridL2Norm hh v (centerDiffX h z)).trans
      (mul_le_mul_of_nonneg_left (gridL2Norm_centerDiffX_le_gridH1Seminorm hh z)
        (gridMaxNorm_nonneg v))
  have h2 := gridL2Norm_mul_le_gridMaxNorm_mul_gridL2Norm hh (shiftPlus z) (forwardDiffX h v)
  rw [gridMaxNorm_shiftPlus, gridL2Norm_forwardDiffX_eq_gridH1Seminorm] at h2
  have h3 := gridL2Norm_mul_le_gridMaxNorm_mul_gridL2Norm hh (shiftMinus z) (backwardDiffX h v)
  rw [gridMaxNorm_shiftMinus, gridL2Norm_backwardDiffX_eq] at h3
  linarith

/-- Discrete $L^2$ estimate for `Ψ(v, z)` when `z` and `Δ_x z` are bounded in $L^\infty$ by
`B₀`: `‖Ψ(v, z)‖ ≤ (1 / 3) * B₀ * |v|_1 + (2 / 3) * B₀ * ‖v‖`. -/
theorem gridL2Norm_advectionPsi_smooth_right_le {h : ℝ} (hh : 0 ≤ h) {M : ℕ} [NeZero M]
    {v z : ZMod M → ℝ} {B₀ : ℝ}
    (hz : gridMaxNorm z ≤ B₀) (hdz : gridMaxNorm (centerDiffX h z) ≤ B₀) :
    gridL2Norm h (advectionPsi h v z) ≤
      (1 / 3 : ℝ) * B₀ * gridH1Seminorm h v + (2 / 3 : ℝ) * B₀ * gridL2Norm h v := by
  have htri := gridL2Norm_advectionPsi_triangle hh v z
    (fun p ↦ centerDiffX h z p * v p)
    (fun p ↦ shiftPlus z p * forwardDiffX h v p)
    (fun p ↦ shiftMinus z p * backwardDiffX h v p)
    (funext fun p ↦ by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [three_mul_advectionPsi_apply]; ring)
  have h1 := (gridL2Norm_mul_le_gridMaxNorm_mul_gridL2Norm hh (centerDiffX h z) v).trans
    (mul_le_mul_of_nonneg_right hdz (gridL2Norm_nonneg h v))
  have h2 := gridL2Norm_mul_le_gridMaxNorm_mul_gridL2Norm hh (shiftPlus z) (forwardDiffX h v)
  rw [gridMaxNorm_shiftPlus, gridL2Norm_forwardDiffX_eq_gridH1Seminorm] at h2
  have h3 := gridL2Norm_mul_le_gridMaxNorm_mul_gridL2Norm hh (shiftMinus z) (backwardDiffX h v)
  rw [gridMaxNorm_shiftMinus, gridL2Norm_backwardDiffX_eq] at h3
  have h2' := h2.trans (mul_le_mul_of_nonneg_right hz (gridH1Seminorm_nonneg h v))
  have h3' := h3.trans (mul_le_mul_of_nonneg_right hz (gridH1Seminorm_nonneg h v))
  linarith

/-- Discrete $L^2$ estimate for `Ψ(z, v)` when `z`, `δ_x^+ z`, and `δ_x^- z` are bounded in
$L^\infty$ by `B₀`: `‖Ψ(z, v)‖ ≤ (2 / 3) * B₀ * |v|_1 + (1 / 3) * B₀ * ‖v‖`. -/
theorem gridL2Norm_advectionPsi_smooth_left_le {h : ℝ} (hh : 0 ≤ h) {M : ℕ} [NeZero M]
    {v z : ZMod M → ℝ} {B₀ : ℝ}
    (hz : gridMaxNorm z ≤ B₀) (hfwd : gridMaxNorm (forwardDiffX h z) ≤ B₀)
    (hbwd : gridMaxNorm (backwardDiffX h z) ≤ B₀) :
    gridL2Norm h (advectionPsi h z v) ≤
      (2 / 3 : ℝ) * B₀ * gridH1Seminorm h v + (1 / 3 : ℝ) * B₀ * gridL2Norm h v := by
  have htri := gridL2Norm_advectionPsi_triangle hh z v
    (fun p ↦ z p * centerDiffX h v p)
    (fun p ↦ forwardDiffX h z p * shiftPlus v p)
    (fun p ↦ backwardDiffX h z p * shiftMinus v p)
    (funext fun p ↦ by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [three_mul_advectionPsi_apply]; ring)
  have h1 := ((gridL2Norm_mul_le_gridMaxNorm_mul_gridL2Norm hh z (centerDiffX h v)).trans
    (mul_le_mul_of_nonneg_left (gridL2Norm_centerDiffX_le_gridH1Seminorm hh v)
      (gridMaxNorm_nonneg z))).trans (mul_le_mul_of_nonneg_right hz (gridH1Seminorm_nonneg h v))
  have h2 := gridL2Norm_mul_le_gridMaxNorm_mul_gridL2Norm hh (forwardDiffX h z) (shiftPlus v)
  rw [gridL2Norm_shiftPlus] at h2
  have h3 := gridL2Norm_mul_le_gridMaxNorm_mul_gridL2Norm hh (backwardDiffX h z) (shiftMinus v)
  rw [gridL2Norm_shiftMinus] at h3
  have h2' := h2.trans (mul_le_mul_of_nonneg_right hfwd (gridL2Norm_nonneg h v))
  have h3' := h3.trans (mul_le_mul_of_nonneg_right hbwd (gridL2Norm_nonneg h v))
  linarith

/-! ### 2. Error grid functions, full error energy, and Gronwall rate constant -/

/-- Exact-minus-numerical grid error $e_p^l = u(x_p, t_l) - u_{\mathrm{num}, p}^l$ for a general
time step $\tau$. -/
noncomputable def ncdErrorU (a L τ : ℝ) (M : ℕ) (u : ℝ × ℝ → ℝ)
    (u_num : ℕ → ZMod M → ℝ) (l : ℕ) : ZMod M → ℝ :=
  fun p ↦ sampleSpaceTime a L τ M u l p - u_num l p

theorem ncdErrorU_def (a L τ : ℝ) (M : ℕ) (u : ℝ × ℝ → ℝ) (u_num : ℕ → ZMod M → ℝ) (l : ℕ) :
    ncdErrorU a L τ M u u_num l = fun p ↦ sampleSpaceTime a L τ M u l p - u_num l p := by rfl

@[simp] theorem ncdErrorU_apply (a L τ : ℝ) (M : ℕ) (u : ℝ × ℝ → ℝ)
    (u_num : ℕ → ZMod M → ℝ) (l : ℕ) (p : ZMod M) :
    ncdErrorU a L τ M u u_num l p = sampleSpaceTime a L τ M u l p - u_num l p := by rfl

/-- Exact-minus-numerical second-derivative grid error
$\rho_p^l = w(x_p, t_l) - w_{\mathrm{num}, p}^l$ for a general time step $\tau$. -/
noncomputable def ncdErrorW (a L τ : ℝ) (M : ℕ) (w : ℝ × ℝ → ℝ)
    (w_num : ℕ → ZMod M → ℝ) (l : ℕ) : ZMod M → ℝ :=
  fun p ↦ sampleSpaceTime a L τ M w l p - w_num l p

theorem ncdErrorW_def (a L τ : ℝ) (M : ℕ) (w : ℝ × ℝ → ℝ) (w_num : ℕ → ZMod M → ℝ) (l : ℕ) :
    ncdErrorW a L τ M w w_num l = fun p ↦ sampleSpaceTime a L τ M w l p - w_num l p := by rfl

@[simp] theorem ncdErrorW_apply (a L τ : ℝ) (M : ℕ) (w : ℝ × ℝ → ℝ)
    (w_num : ℕ → ZMod M → ℝ) (l : ℕ) (p : ZMod M) :
    ncdErrorW a L τ M w w_num l p = sampleSpaceTime a L τ M w l p - w_num l p := by rfl

/-- Coarse-grid Step I error $(e_c)_p^q = U_p^q - (u_c)_p^q$ with $\tau_c = T / N_c$. -/
noncomputable def coarseErrorU (a L T : ℝ) (M N_c : ℕ) (u : ℝ × ℝ → ℝ)
    (u_c : ℕ → ZMod M → ℝ) (q : ℕ) : ZMod M → ℝ :=
  ncdErrorU a L (coarseTimeStep T N_c) M u u_c q

theorem coarseErrorU_def (a L T : ℝ) (M N_c : ℕ) (u : ℝ × ℝ → ℝ) (u_c : ℕ → ZMod M → ℝ)
    (q : ℕ) :
    coarseErrorU a L T M N_c u u_c q = ncdErrorU a L (coarseTimeStep T N_c) M u u_c q := by rfl

@[simp] theorem coarseErrorU_apply (a L T : ℝ) (M N_c : ℕ) (u : ℝ × ℝ → ℝ)
    (u_c : ℕ → ZMod M → ℝ) (q : ℕ) (p : ZMod M) :
    coarseErrorU a L T M N_c u u_c q p =
      sampleSpaceTime a L (coarseTimeStep T N_c) M u q p - u_c q p := by rfl

/-- Coarse-grid Step I auxiliary error $(\rho_c)_p^q = W_p^q - (w_c)_p^q$ with
$\tau_c = T / N_c$. -/
noncomputable def coarseErrorW (a L T : ℝ) (M N_c : ℕ) (w : ℝ × ℝ → ℝ)
    (w_c : ℕ → ZMod M → ℝ) (q : ℕ) : ZMod M → ℝ :=
  ncdErrorW a L (coarseTimeStep T N_c) M w w_c q

theorem coarseErrorW_def (a L T : ℝ) (M N_c : ℕ) (w : ℝ × ℝ → ℝ) (w_c : ℕ → ZMod M → ℝ)
    (q : ℕ) :
    coarseErrorW a L T M N_c w w_c q = ncdErrorW a L (coarseTimeStep T N_c) M w w_c q := by rfl

@[simp] theorem coarseErrorW_apply (a L T : ℝ) (M N_c : ℕ) (w : ℝ × ℝ → ℝ)
    (w_c : ℕ → ZMod M → ℝ) (q : ℕ) (p : ZMod M) :
    coarseErrorW a L T M N_c w w_c q p =
      sampleSpaceTime a L (coarseTimeStep T N_c) M w q p - w_c q p := by rfl

/-- Full unconditional error energy
$\widetilde{G}(e, \rho) = \|e\|^2 + |e|_1^2 + \frac{h^2}{12}\|\rho\|^2 - \frac{h^4}{144}|\rho|_1^2$.
-/
noncomputable def fullErrorEnergy (h : ℝ) {M : ℕ} [NeZero M] (e ρ : ZMod M → ℝ) : ℝ :=
  gridL2Norm h e ^ 2 + compactSliceEnergy h e ρ

theorem fullErrorEnergy_def (h : ℝ) (M : ℕ) [NeZero M] :
    fullErrorEnergy h (M := M) = fun e ρ ↦ gridL2Norm h e ^ 2 + compactSliceEnergy h e ρ := by
  rfl

@[simp] theorem fullErrorEnergy_apply (h : ℝ) {M : ℕ} [NeZero M] (e ρ : ZMod M → ℝ) :
    fullErrorEnergy h e ρ = gridL2Norm h e ^ 2 + compactSliceEnergy h e ρ := by rfl

/-- Coercivity lower bound $\|e\|^2 + |e|_1^2 + \frac{h^2}{18}\|\rho\|^2 \le \widetilde{G}(e, \rho)$
for $h > 0$. -/
theorem fullErrorEnergy_ge {h : ℝ} (hh : 0 < h) {M : ℕ} [NeZero M] (e ρ : ZMod M → ℝ) :
    gridL2Norm h e ^ 2 + gridH1Seminorm h e ^ 2 + (h ^ 2 / 18) * gridL2Norm h ρ ^ 2 ≤
      fullErrorEnergy h e ρ := by
  rw [fullErrorEnergy_apply]; linarith [compactSliceEnergy_ge hh e ρ]

/-- Nonnegativity of `fullErrorEnergy h e ρ` for $h > 0$. -/
theorem fullErrorEnergy_nonneg {h : ℝ} (hh : 0 < h) {M : ℕ} [NeZero M] (e ρ : ZMod M → ℝ) :
    0 ≤ fullErrorEnergy h e ρ := by
  rw [fullErrorEnergy_apply]
  linarith [sq_nonneg (gridL2Norm h e), compactSliceEnergy_nonneg hh e ρ]

/-- Coarse-grid Gronwall constant $C_1$ from the paper's convergence estimate. -/
noncomputable def coarseConvC1 (lam L C₀ : ℝ) : ℝ :=
  max (L / (2 * lam) + 20 * C₀ ^ 2 / (9 * lam) + 19 * C₀ ^ 2 * L ^ 2 / (108 * lam) + 1 / lam)
    (16 * C₀ ^ 2 / lam + 9 * L / lam + 3 / lam)

theorem coarseConvC1_def (lam L C₀ : ℝ) :
    coarseConvC1 lam L C₀ =
      max (L / (2 * lam) + 20 * C₀ ^ 2 / (9 * lam) + 19 * C₀ ^ 2 * L ^ 2 / (108 * lam) + 1 / lam)
        (16 * C₀ ^ 2 / lam + 9 * L / lam + 3 / lam) := by rfl

@[simp] theorem coarseConvC1_apply (lam L C₀ : ℝ) :
    coarseConvC1 lam L C₀ =
      max (L / (2 * lam) + 20 * C₀ ^ 2 / (9 * lam) + 19 * C₀ ^ 2 * L ^ 2 / (108 * lam) + 1 / lam)
        (16 * C₀ ^ 2 / lam + 9 * L / lam + 3 / lam) := by rfl

/-- Strict positivity of `coarseConvC1 lam L C₀` when `0 < lam` and `0 < L`. -/
theorem coarseConvC1_pos {lam L : ℝ} (hlam : 0 < lam) (hL : 0 < L) (C₀ : ℝ) :
    0 < coarseConvC1 lam L C₀ := by
  rw [coarseConvC1_apply]; refine lt_max_of_lt_right ?_; positivity

/-! ### 3. Coarse error system equations and initial bound -/

/-- Exact discrete PDE error equation satisfied by `(ncdErrorU, ncdErrorW)` at time step `l`. -/
theorem ncdError_step_eq {μ lam a L τ : ℝ} {M N : ℕ} {φ : ℝ → ℝ}
    {f u w : ℝ × ℝ → ℝ} {src u_num w_num : ℕ → ZMod M → ℝ}
    (hsrc : ∀ l ∈ Finset.Icc 1 N, ∀ p : ZMod M,
      src l p = f (spatialNode a L M p, timeMidNode τ l))
    (hnum : IsNCDSolutionWithSource μ lam a L τ M N φ src u_num w_num)
    {l : ℕ} (hl : l ∈ Finset.Icc 1 N) (p : ZMod M) :
    let h := spatialStep L M
    let e := ncdErrorU a L τ M u u_num
    let ρ := ncdErrorW a L τ M w w_num
    let U := sampleSpaceTime a L τ M u
    let W := sampleSpaceTime a L τ M w
    timeDiff τ e l p - μ * timeDiff τ ρ l p +
      (advectionPsi h (timeAvg U l) (timeAvg U l) p -
        advectionPsi h (timeAvg u_num l) (timeAvg u_num l) p) -
      (h ^ 2 / 2) * (advectionPsi h (timeAvg W l) (timeAvg U l) p -
        advectionPsi h (timeAvg w_num l) (timeAvg u_num l) p) +
      centerDiffX h (timeAvg e l) p - (h ^ 2 / 6) * centerDiffX h (timeAvg ρ l) p -
      lam * timeAvg ρ l p = truncErrorR μ lam a L τ M f u w l p := by
  dsimp only
  have h1 := ((isNCDSolutionWithSource_iff μ lam a L τ M N φ src u_num w_num).mp hnum).1 l hl p
  rw [hsrc l hl p] at h1
  have h2 := ncdStepResidual_exact_eq_truncErrorR μ lam a L τ M f u w l p
  simp only [ncdStepResidual_apply, timeDiff_apply, timeAvg_apply, centerDiffX_apply,
    ncdErrorU_apply, ncdErrorW_apply] at h1 h2 ⊢
  linear_combination h2 - h1

/-- Exact compact Padé auxiliary error equation satisfied by `(ncdErrorU, ncdErrorW)` at level
`l`. -/
theorem ncdError_aux_eq {μ lam a L τ : ℝ} {M N : ℕ} {φ : ℝ → ℝ}
    {u w : ℝ × ℝ → ℝ} {src u_num w_num : ℕ → ZMod M → ℝ}
    (hnum : IsNCDSolutionWithSource μ lam a L τ M N φ src u_num w_num)
    {l : ℕ} (hl : l ∈ Finset.Icc 0 N) (p : ZMod M) :
    let h := spatialStep L M
    let e := ncdErrorU a L τ M u u_num
    let ρ := ncdErrorW a L τ M w w_num
    ρ l p = secondDiffX h (e l) p - (h ^ 2 / 12) * secondDiffX h (ρ l) p +
      truncErrorQ a L τ M u w l p := by
  dsimp only
  have h1 := ((isNCDSolutionWithSource_iff μ lam a L τ M N φ src u_num w_num).mp hnum).2.1 l hl p
  have h2 := compactAux_exact_eq_truncErrorQ a L τ M u w l p
  simp only [secondDiffX_apply, forwardDiffX_apply, backwardDiffX_apply,
    ncdErrorU_apply, ncdErrorW_apply] at h1 h2 ⊢
  linear_combination h2 - h1

/-- Specialization of the error equations to the homogeneous Step I coarse-grid scheme. -/
theorem step1Error_eq {μ lam a L T : ℝ} {M N_c : ℕ} {φ : ℝ → ℝ}
    {u w : ℝ × ℝ → ℝ} {u_c w_c : ℕ → ZMod M → ℝ}
    (hstep1 : IsStep1Solution μ lam a L T M N_c φ u_c w_c) :
    let h := spatialStep L M
    let τ_c := coarseTimeStep T N_c
    let e_c := coarseErrorU a L T M N_c u u_c
    let ρ_c := coarseErrorW a L T M N_c w w_c
    (∀ q ∈ Finset.Icc 1 N_c, ∀ p : ZMod M,
      timeDiff τ_c e_c q p - μ * timeDiff τ_c ρ_c q p +
        (advectionPsi h (timeAvg (sampleSpaceTime a L τ_c M u) q)
            (timeAvg (sampleSpaceTime a L τ_c M u) q) p -
          advectionPsi h (timeAvg u_c q) (timeAvg u_c q) p) -
        (h ^ 2 / 2) *
          (advectionPsi h (timeAvg (sampleSpaceTime a L τ_c M w) q)
              (timeAvg (sampleSpaceTime a L τ_c M u) q) p -
            advectionPsi h (timeAvg w_c q) (timeAvg u_c q) p) +
        centerDiffX h (timeAvg e_c q) p - (h ^ 2 / 6) * centerDiffX h (timeAvg ρ_c q) p -
        lam * timeAvg ρ_c q p = truncErrorRHom μ lam a L τ_c M u w q p) ∧
      (∀ q ∈ Finset.Icc 0 N_c, ∀ p : ZMod M,
        ρ_c q p = secondDiffX h (e_c q) p - (h ^ 2 / 12) * secondDiffX h (ρ_c q) p +
          truncErrorQ a L τ_c M u w q p) := by
  rw [isStep1Solution_iff, isNCDSolution_iff] at hstep1
  have hsrc : IsNCDSolutionWithSource μ lam a L (coarseTimeStep T N_c) M N_c φ
      (fun _ _ ↦ 0) u_c w_c := by
    rw [isNCDSolutionWithSource_iff]; exact hstep1
  refine ⟨fun q hq p ↦ ?_, fun q hq p ↦ ?_⟩
  · have h := ncdError_step_eq (f := fun _ ↦ 0) (u := u) (w := w) (fun _ _ _ ↦ rfl) hsrc hq p
    have hec : coarseErrorU a L T M N_c u u_c = ncdErrorU a L (coarseTimeStep T N_c) M u u_c :=
      funext fun _ ↦ coarseErrorU_def a L T M N_c u u_c _
    have hrc : coarseErrorW a L T M N_c w w_c = ncdErrorW a L (coarseTimeStep T N_c) M w w_c :=
      funext fun _ ↦ coarseErrorW_def a L T M N_c w w_c _
    rw [hec, hrc, truncErrorRHom_def]
    exact h
  · exact ncdError_aux_eq hsrc hq p

/-- Initial auxiliary error $L^2$ estimate: when `e 0 = 0`,
`‖ρ 0‖^2 ≤ (9 / 4) * ‖Q 0‖^2`, and if `|Q 0 p| ≤ C_tr * h^4` for all `p`,
then `‖ρ 0‖^2 ≤ (9 / 4) * L * (C_tr * h^4)^2`. -/
theorem ncdErrorW_zero_l2_sq_le {μ lam a L τ C_tr : ℝ} (hL : 0 < L)
    {M N : ℕ} [NeZero M] {φ : ℝ → ℝ} {u w : ℝ × ℝ → ℝ}
    {src u_num w_num : ℕ → ZMod M → ℝ}
    (hinit : ∀ x : ℝ, u (x, 0) = φ x)
    (hnum : IsNCDSolutionWithSource μ lam a L τ M N φ src u_num w_num)
    (hQ0 : ∀ p : ZMod M, |truncErrorQ a L τ M u w 0 p| ≤ C_tr * spatialStep L M ^ 4) :
    let h := spatialStep L M
    let ρ₀ := ncdErrorW a L τ M w w_num 0
    gridL2Norm h ρ₀ ^ 2 ≤ (9 / 4 : ℝ) * gridL2Norm h (truncErrorQ a L τ M u w 0) ^ 2 ∧
      gridL2Norm h ρ₀ ^ 2 ≤ (9 / 4 : ℝ) * L * (C_tr * h ^ 4) ^ 2 := by
  dsimp only
  set h := spatialStep L M
  set ρ₀ := ncdErrorW a L τ M w w_num 0
  set Q₀ := truncErrorQ a L τ M u w 0
  have he0 : ncdErrorU a L τ M u u_num 0 = 0 := by
    ext p
    have hnum0 := ((isNCDSolutionWithSource_iff μ lam a L τ M N φ src u_num w_num).mp hnum).2.2 p
    simp [ncdErrorU_apply, sampleSpaceTime_apply, timeNode_apply, hinit, hnum0]
  have haux0 : ∀ p : ZMod M, ρ₀ p = secondDiffX h (ncdErrorU a L τ M u u_num 0) p -
      (h ^ 2 / 12) * secondDiffX h ρ₀ p + Q₀ p :=
    ncdError_aux_eq hnum (Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le N⟩)
  have hpade : padeLinearEquiv L hL M ρ₀ = Q₀ := by
    ext p
    rw [padeLinearEquiv_apply, padeOperator_apply]
    have h0 := haux0 p
    rw [he0] at h0
    have hs0 : secondDiffX h 0 p = 0 := by simp [secondDiffX_apply]
    linarith
  have hρ_eq : ρ₀ = (padeLinearEquiv L hL M).symm Q₀ :=
    (LinearEquiv.eq_symm_apply _).mpr hpade
  have hnorm_le : gridL2Norm h ρ₀ ≤ (3 / 2 : ℝ) * gridL2Norm h Q₀ := by
    rw [hρ_eq]; exact gridL2Norm_padeLinearEquiv_symm_le hL Q₀
  have hsq1 : gridL2Norm h ρ₀ ^ 2 ≤ (9 / 4 : ℝ) * gridL2Norm h Q₀ ^ 2 := by
    have hpow := pow_le_pow_left₀ (gridL2Norm_nonneg h ρ₀) hnorm_le 2
    linarith
  have hQ_max : gridMaxNorm Q₀ ≤ C_tr * h ^ 4 := (gridMaxNorm_le_iff Q₀).mpr hQ0
  have hQ_l2 : gridL2Norm h Q₀ ≤ Real.sqrt L * (C_tr * h ^ 4) :=
    (gridL2Norm_le_sqrt_mul_gridMaxNorm hL Q₀).trans
      (mul_le_mul_of_nonneg_left hQ_max (Real.sqrt_nonneg L))
  have hQ_sq : gridL2Norm h Q₀ ^ 2 ≤ L * (C_tr * h ^ 4) ^ 2 := by
    have hpow := pow_le_pow_left₀ (gridL2Norm_nonneg h Q₀) hQ_l2 2
    rw [mul_pow, Real.sq_sqrt hL.le] at hpow
    exact hpow
  refine ⟨hsq1, ?_⟩
  nlinarith

/-! ### 4. Full-energy convergence with general source and Theorem 5.1 -/

private lemma young_mul_le {w a b : ℝ} (hw : 0 < w) :
    a * b ≤ w * a ^ 2 + (1 / (4 * w)) * b ^ 2 := by
  have hw_ne : w ≠ 0 := hw.ne'
  have hdiff : w * a ^ 2 + (1 / (4 * w)) * b ^ 2 - a * b =
      (1 / (4 * w)) * (2 * w * a - b) ^ 2 := by field_simp; ring
  have hnn : 0 ≤ (1 / (4 * w)) * (2 * w * a - b) ^ 2 :=
    mul_nonneg (by positivity) (sq_nonneg _)
  linarith

private lemma young_abs_gridInner_le {h : ℝ} (hh : 0 ≤ h) {M : ℕ} [NeZero M]
    (w : ℝ) (hw : 0 < w) (v z : ZMod M → ℝ) :
    |gridInner h v z| ≤ w * gridL2Norm h v ^ 2 + (1 / (4 * w)) * gridL2Norm h z ^ 2 :=
  (abs_gridInner_le hh v z).trans (young_mul_le hw)

private lemma timeAvg_compactAux_step {h : ℝ} {M N q : ℕ} {v w S : ℕ → ZMod M → ℝ}
    (hw : ∀ n ∈ Finset.Icc 0 N, ∀ p : ZMod M,
      w n p = secondDiffX h (v n) p - (h ^ 2 / 12) * secondDiffX h (w n) p + S n p)
    (hq : q ∈ Finset.Icc 1 N) (p : ZMod M) :
    timeAvg w q p = secondDiffX h (timeAvg v q) p -
      (h ^ 2 / 12) * secondDiffX h (timeAvg w q) p + timeAvg S q p := by
  rw [Finset.mem_Icc] at hq
  have h1 := hw q (Finset.mem_Icc.mpr ⟨by omega, hq.2⟩) p
  have h0 := hw (q - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) p
  simp only [timeAvg_apply, secondDiffX_eq_threePoint] at h1 h0 ⊢
  linear_combination (1 / 2 : ℝ) * h1 + (1 / 2 : ℝ) * h0

private lemma timeDiff_compactAux_step {h τ : ℝ} {M N q : ℕ} {v w S : ℕ → ZMod M → ℝ}
    (hw : ∀ n ∈ Finset.Icc 0 N, ∀ p : ZMod M,
      w n p = secondDiffX h (v n) p - (h ^ 2 / 12) * secondDiffX h (w n) p + S n p)
    (hq : q ∈ Finset.Icc 1 N) (p : ZMod M) :
    timeDiff τ w q p = secondDiffX h (timeDiff τ v q) p -
      (h ^ 2 / 12) * secondDiffX h (timeDiff τ w q) p + timeDiff τ S q p := by
  rw [Finset.mem_Icc] at hq
  have h1 := hw q (Finset.mem_Icc.mpr ⟨by omega, hq.2⟩) p
  have h0 := hw (q - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) p
  simp only [timeDiff_apply, secondDiffX_eq_threePoint] at h1 h0 ⊢
  linear_combination (1 / τ) * h1 - (1 / τ) * h0

private lemma gridL2Norm_avg_add_sub_sq {h : ℝ} (hh : 0 ≤ h) {M : ℕ} [NeZero M]
    (a b : ZMod M → ℝ) :
    gridL2Norm h ((1 / 2 : ℝ) • (a + b)) ^ 2 + (1 / 4 : ℝ) * gridL2Norm h (a - b) ^ 2 =
      (1 / 2 : ℝ) * (gridL2Norm h a ^ 2 + gridL2Norm h b ^ 2) := by
  rw [gridL2Norm_sq hh, gridL2Norm_sq hh, gridL2Norm_sq hh, gridL2Norm_sq hh,
    gridInner_smul_left, gridInner_smul_right,
    gridInner_add_left, gridInner_add_right, gridInner_add_right,
    gridInner_sub_left, gridInner_sub_right, gridInner_sub_right,
    gridInner_comm h b a]
  ring

private lemma gridH1Seminorm_avg_add_sub_sq {h : ℝ} (hh : 0 ≤ h) {M : ℕ} [NeZero M]
    (a b : ZMod M → ℝ) :
    gridH1Seminorm h ((1 / 2 : ℝ) • (a + b)) ^ 2 + (1 / 4 : ℝ) * gridH1Seminorm h (a - b) ^ 2 =
      (1 / 2 : ℝ) * (gridH1Seminorm h a ^ 2 + gridH1Seminorm h b ^ 2) := by
  have ha : backwardDiffX h ((1 / 2 : ℝ) • (a + b)) =
      (1 / 2 : ℝ) • (backwardDiffX h a + backwardDiffX h b) := funext fun p ↦ by
    simp only [backwardDiffX_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring
  have hs : backwardDiffX h (a - b) = backwardDiffX h a - backwardDiffX h b := funext fun p ↦ by
    simp only [backwardDiffX_apply, Pi.sub_apply]; ring
  have hst : ∀ z : ZMod M → ℝ, gridH1Seminorm h z = gridL2Norm h (backwardDiffX h z) := fun z ↦ by
    rw [gridH1Seminorm_apply, gridL2Norm_apply, gridH1Inner_apply, gridInner_apply]
  rw [hst, hst, hst a, hst b, ha, hs]
  exact gridL2Norm_avg_add_sub_sq hh (backwardDiffX h a) (backwardDiffX h b)

private lemma fullErrorEnergy_timeAvg_le {h : ℝ} (hh : 0 < h) {M : ℕ} [NeZero M]
    (e ρ : ℕ → ZMod M → ℝ) (q : ℕ) :
    fullErrorEnergy h (timeAvg e q) (timeAvg ρ q) ≤
      (1 / 2 : ℝ) * (fullErrorEnergy h (e q) (ρ q) +
        fullErrorEnergy h (e (q - 1)) (ρ (q - 1))) := by
  have he_avg : timeAvg e q = (1 / 2 : ℝ) • (e q + e (q - 1)) := funext fun p ↦ by
    simp [timeAvg_apply]
  have hρ_avg : timeAvg ρ q = (1 / 2 : ℝ) • (ρ q + ρ (q - 1)) := funext fun p ↦ by
    simp [timeAvg_apply]
  have hl2_e := gridL2Norm_avg_add_sub_sq hh.le (e q) (e (q - 1))
  have hh1_e := gridH1Seminorm_avg_add_sub_sq hh.le (e q) (e (q - 1))
  have hl2_r := gridL2Norm_avg_add_sub_sq hh.le (ρ q) (ρ (q - 1))
  have hh1_r := gridH1Seminorm_avg_add_sub_sq hh.le (ρ q) (ρ (q - 1))
  have hdiff_nn : 0 ≤ (h ^ 2 / 12) * gridL2Norm h (ρ q - ρ (q - 1)) ^ 2 -
      (h ^ 4 / 144) * gridH1Seminorm h (ρ q - ρ (q - 1)) ^ 2 := by
    have hge := compactSliceEnergy_ge hh (0 : ZMod M → ℝ) (ρ q - ρ (q - 1))
    rw [compactSliceEnergy_apply, gridH1Seminorm_apply, gridH1Inner_apply] at hge
    simp only [backwardDiffX_apply, Pi.zero_apply, sub_zero, mul_zero, Finset.sum_const_zero,
      Real.sqrt_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add] at hge
    linarith [show 0 ≤ (h ^ 2 / 18) * gridL2Norm h (ρ q - ρ (q - 1)) ^ 2 by positivity]
  have he_l2_le : gridL2Norm h (timeAvg e q) ^ 2 ≤
      (1 / 2 : ℝ) * (gridL2Norm h (e q) ^ 2 + gridL2Norm h (e (q - 1)) ^ 2) := by
    rw [he_avg]; linarith [sq_nonneg (gridL2Norm h (e q - e (q - 1)))]
  have he_h1_le : gridH1Seminorm h (timeAvg e q) ^ 2 ≤
      (1 / 2 : ℝ) * (gridH1Seminorm h (e q) ^ 2 + gridH1Seminorm h (e (q - 1)) ^ 2) := by
    rw [he_avg]; linarith [sq_nonneg (gridH1Seminorm h (e q - e (q - 1)))]
  have hr1 : (h ^ 2 / 12) * gridL2Norm h ((1 / 2 : ℝ) • (ρ q + ρ (q - 1))) ^ 2 +
      (1 / 4 : ℝ) * ((h ^ 2 / 12) * gridL2Norm h (ρ q - ρ (q - 1)) ^ 2) =
      (1 / 2 : ℝ) * ((h ^ 2 / 12) * gridL2Norm h (ρ q) ^ 2 +
        (h ^ 2 / 12) * gridL2Norm h (ρ (q - 1)) ^ 2) := by
    linear_combination (h ^ 2 / 12) * hl2_r
  have hr2 : (h ^ 4 / 144) * gridH1Seminorm h ((1 / 2 : ℝ) • (ρ q + ρ (q - 1))) ^ 2 +
      (1 / 4 : ℝ) * ((h ^ 4 / 144) * gridH1Seminorm h (ρ q - ρ (q - 1)) ^ 2) =
      (1 / 2 : ℝ) * ((h ^ 4 / 144) * gridH1Seminorm h (ρ q) ^ 2 +
        (h ^ 4 / 144) * gridH1Seminorm h (ρ (q - 1)) ^ 2) := by
    linear_combination (h ^ 4 / 144) * hh1_r
  have hr_cs_le : (h ^ 2 / 12) * gridL2Norm h (timeAvg ρ q) ^ 2 -
      (h ^ 4 / 144) * gridH1Seminorm h (timeAvg ρ q) ^ 2 ≤
      (1 / 2 : ℝ) * (((h ^ 2 / 12) * gridL2Norm h (ρ q) ^ 2 -
          (h ^ 4 / 144) * gridH1Seminorm h (ρ q) ^ 2) +
        ((h ^ 2 / 12) * gridL2Norm h (ρ (q - 1)) ^ 2 -
          (h ^ 4 / 144) * gridH1Seminorm h (ρ (q - 1)) ^ 2)) := by
    rw [hρ_avg]; linarith
  simp only [fullErrorEnergy_apply, compactSliceEnergy_apply]
  linarith

private lemma advection_cancel_avg_self {h τ : ℝ} (hh : 0 < h) (hτ : τ ≠ 0) {M : ℕ} [NeZero M]
    (a e_cur e_prev : ZMod M → ℝ) :
    let eAvg : ZMod M → ℝ := (1 / 2 : ℝ) • (e_cur + e_prev)
    let dt_e : ZMod M → ℝ := (1 / τ) • (e_cur - e_prev)
    gridInner h (advectionPsi h a eAvg) dt_e = gridInner h (advectionPsi h a e_prev) dt_e := by
  intro eAvg dt_e
  have he_decomp : eAvg = e_prev + (τ / 2) • dt_e := funext fun p ↦ by
    simp only [eAvg, dt_e, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp; ring
  have hexp : advectionPsi h a eAvg =
      advectionPsi h a e_prev + (τ / 2) • advectionPsi h a dt_e := by
    ext p; rw [he_decomp]
    simp only [advectionPsi_apply, centerDiffX_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hexp, gridInner_add_left, gridInner_smul_left,
    gridInner_advectionPsi_self hh.ne' a dt_e, mul_zero, add_zero]

private lemma advectionPsi_bilin_diff {h : ℝ} {M : ℕ} (a₁ a₂ b₁ b₂ : ZMod M → ℝ) :
    advectionPsi h a₁ b₁ - advectionPsi h (a₁ - a₂) (b₁ - b₂) =
      advectionPsi h a₁ b₂ + advectionPsi h a₂ b₁ - advectionPsi h a₂ b₂ := by
  ext p
  simp only [advectionPsi_apply, centerDiffX_apply, Pi.add_apply, Pi.sub_apply]
  ring

private lemma fullErrorEnergy_norms_le {h : ℝ} (hh : 0 < h) {M : ℕ} [NeZero M]
    (e ρ : ZMod M → ℝ) :
    gridL2Norm h e ≤ Real.sqrt (fullErrorEnergy h e ρ) ∧
      gridH1Seminorm h e ≤ Real.sqrt (fullErrorEnergy h e ρ) ∧
      h * gridL2Norm h ρ ≤ Real.sqrt (18 * fullErrorEnergy h e ρ) := by
  have hge := fullErrorEnergy_ge hh e ρ
  have hl2 : gridL2Norm h e ^ 2 ≤ fullErrorEnergy h e ρ := by
    linarith [show 0 ≤ gridH1Seminorm h e ^ 2 + (h ^ 2 / 18) * gridL2Norm h ρ ^ 2 by positivity]
  have hh1 : gridH1Seminorm h e ^ 2 ≤ fullErrorEnergy h e ρ := by
    linarith [show 0 ≤ gridL2Norm h e ^ 2 + (h ^ 2 / 18) * gridL2Norm h ρ ^ 2 by positivity]
  have hhr : (h * gridL2Norm h ρ) ^ 2 ≤ 18 * fullErrorEnergy h e ρ := by
    rw [mul_pow]
    linarith [show 0 ≤ gridL2Norm h e ^ 2 + gridH1Seminorm h e ^ 2 by positivity]
  refine ⟨?_, ?_, ?_⟩
  · rw [← Real.sqrt_sq (gridL2Norm_nonneg h e)]; exact Real.sqrt_le_sqrt hl2
  · rw [← Real.sqrt_sq (gridH1Seminorm_nonneg h e)]; exact Real.sqrt_le_sqrt hh1
  · rw [← Real.sqrt_sq (mul_nonneg hh.le (gridL2Norm_nonneg h ρ))]; exact Real.sqrt_le_sqrt hhr

private lemma ncd_advection_e_part
    {L τ C₀ : ℝ} (hL : 0 < L) (hτ : τ ≠ 0) (hC₀ : 0 ≤ C₀) {M : ℕ} [NeZero M]
    {UAvg e_cur e_prev ρ_prev : ZMod M → ℝ}
    (hprev : fullErrorEnergy (spatialStep L M) e_prev ρ_prev ≤ 1)
    (hU_max : gridMaxNorm UAvg ≤ C₀)
    (hdU_max : gridMaxNorm (centerDiffX (spatialStep L M) UAvg) ≤ C₀)
    (hUf_max : gridMaxNorm (forwardDiffX (spatialStep L M) UAvg) ≤ C₀)
    (hUb_max : gridMaxNorm (backwardDiffX (spatialStep L M) UAvg) ≤ C₀) :
    let h := spatialStep L M
    let eAvg : ZMod M → ℝ := (1 / 2 : ℝ) • (e_cur + e_prev)
    let dt_e : ZMod M → ℝ := (1 / τ) • (e_cur - e_prev)
    |gridInner h (advectionPsi h UAvg UAvg -
        advectionPsi h (UAvg - eAvg) (UAvg - eAvg)) dt_e| ≤
      (1 / 16 : ℝ) * gridL2Norm h dt_e ^ 2 +
        (4 * (2 * C₀ + 1 / Real.sqrt L + Real.sqrt L / 2) ^ 2) *
          fullErrorEnergy h eAvg (0 : ZMod M → ℝ) := by
  intro h eAvg dt_e
  set S₁ : ℝ := 2 * C₀ + 1 / Real.sqrt L + Real.sqrt L / 2
  have hh : 0 < h := spatialStep_pos hL M
  set E := fullErrorEnergy h eAvg (0 : ZMod M → ℝ)
  have hE_nn : 0 ≤ E := fullErrorEnergy_nonneg hh eAvg 0
  obtain ⟨hl2_e, hh1_e, _⟩ := fullErrorEnergy_norms_le hh eAvg (0 : ZMod M → ℝ)
  obtain ⟨hl2_ep, hh1_ep, _⟩ := fullErrorEnergy_norms_le hh e_prev ρ_prev
  change fullErrorEnergy h e_prev ρ_prev ≤ 1 at hprev
  have hl2_ep1 : gridL2Norm h e_prev ≤ 1 :=
    (hl2_ep.trans (Real.sqrt_le_sqrt hprev)).trans_eq Real.sqrt_one
  have hh1_ep1 : gridH1Seminorm h e_prev ≤ 1 :=
    (hh1_ep.trans (Real.sqrt_le_sqrt hprev)).trans_eq Real.sqrt_one
  have hep_max : gridMaxNorm e_prev ≤ 1 / Real.sqrt L + Real.sqrt L / 2 := by
    have hsob := gridMaxNorm_le_l2_add_h1 hL e_prev
    nlinarith [mul_le_mul_of_nonneg_left hl2_ep1 (by positivity : 0 ≤ 1 / Real.sqrt L),
      mul_le_mul_of_nonneg_left hh1_ep1 (by positivity : 0 ≤ Real.sqrt L / 2)]
  have hmax_e : gridMaxNorm eAvg ≤ (1 / Real.sqrt L + Real.sqrt L / 2) * Real.sqrt E := by
    have hsob := gridMaxNorm_le_l2_add_h1 hL eAvg
    nlinarith [mul_le_mul_of_nonneg_left hl2_e (by positivity : 0 ≤ 1 / Real.sqrt L),
      mul_le_mul_of_nonneg_left hh1_e (by positivity : 0 ≤ Real.sqrt L / 2)]
  have hn_Ue : gridL2Norm h (advectionPsi h UAvg eAvg) ≤ C₀ * Real.sqrt E := by
    have hb := gridL2Norm_advectionPsi_smooth_left_le hh.le (v := eAvg) hU_max hUf_max hUb_max
    nlinarith [mul_le_mul_of_nonneg_left hh1_e (by positivity : 0 ≤ (2 / 3 : ℝ) * C₀),
      mul_le_mul_of_nonneg_left hl2_e (by positivity : 0 ≤ (1 / 3 : ℝ) * C₀)]
  have hn_eU : gridL2Norm h (advectionPsi h eAvg UAvg) ≤ C₀ * Real.sqrt E := by
    have hb := gridL2Norm_advectionPsi_smooth_right_le hh.le (v := eAvg) hU_max hdU_max
    nlinarith [mul_le_mul_of_nonneg_left hh1_e (by positivity : 0 ≤ (1 / 3 : ℝ) * C₀),
      mul_le_mul_of_nonneg_left hl2_e (by positivity : 0 ≤ (2 / 3 : ℝ) * C₀)]
  have hn_eep : gridL2Norm h (advectionPsi h eAvg e_prev) ≤
      (1 / Real.sqrt L + Real.sqrt L / 2) * Real.sqrt E := by
    have hb := gridL2Norm_advectionPsi_le hh.le eAvg e_prev
    have hm1 := mul_le_mul (mul_le_mul_of_nonneg_left hmax_e (by norm_num : (0 : ℝ) ≤ 2 / 3))
      hh1_ep1 (gridH1Seminorm_nonneg h e_prev) (by positivity)
    have hm2 := mul_le_mul (mul_le_mul_of_nonneg_left hep_max (by norm_num : (0 : ℝ) ≤ 1 / 3))
      hh1_e (gridH1Seminorm_nonneg h eAvg) (by positivity)
    linarith
  have hinner : gridInner h (advectionPsi h UAvg UAvg -
        advectionPsi h (UAvg - eAvg) (UAvg - eAvg)) dt_e =
      gridInner h (advectionPsi h UAvg eAvg) dt_e +
        gridInner h (advectionPsi h eAvg UAvg) dt_e -
        gridInner h (advectionPsi h eAvg e_prev) dt_e := by
    rw [advectionPsi_bilin_diff, gridInner_sub_left, gridInner_add_left,
      advection_cancel_avg_self hh hτ eAvg e_cur e_prev]
  have hcs1 := (abs_gridInner_le hh.le (advectionPsi h UAvg eAvg) dt_e).trans
    (mul_le_mul_of_nonneg_right hn_Ue (gridL2Norm_nonneg h dt_e))
  have hcs2 := (abs_gridInner_le hh.le (advectionPsi h eAvg UAvg) dt_e).trans
    (mul_le_mul_of_nonneg_right hn_eU (gridL2Norm_nonneg h dt_e))
  have hcs3 := (abs_gridInner_le hh.le (advectionPsi h eAvg e_prev) dt_e).trans
    (mul_le_mul_of_nonneg_right hn_eep (gridL2Norm_nonneg h dt_e))
  have habs : |gridInner h (advectionPsi h UAvg UAvg -
        advectionPsi h (UAvg - eAvg) (UAvg - eAvg)) dt_e| ≤
      (S₁ * Real.sqrt E) * gridL2Norm h dt_e := by
    rw [hinner, sub_eq_add_neg]
    have htri1 := abs_add_le
      (gridInner h (advectionPsi h UAvg eAvg) dt_e + gridInner h (advectionPsi h eAvg UAvg) dt_e)
      (-(gridInner h (advectionPsi h eAvg e_prev) dt_e))
    have htri2 := abs_add_le
      (gridInner h (advectionPsi h UAvg eAvg) dt_e) (gridInner h (advectionPsi h eAvg UAvg) dt_e)
    rw [abs_neg] at htri1
    dsimp [S₁]; linarith
  have hy := young_mul_le (w := (1 / 16 : ℝ)) (by norm_num)
    (a := gridL2Norm h dt_e) (b := S₁ * Real.sqrt E)
  have heq : 1 / (4 * (1 / 16 : ℝ)) * (S₁ * Real.sqrt E) ^ 2 = 4 * S₁ ^ 2 * E := by
    rw [mul_pow, Real.sq_sqrt hE_nn]; ring
  dsimp only [S₁, E] at habs hy heq ⊢; linarith only [habs, hy, heq]

private lemma ncd_advection_w_part
    {L τ C₀ : ℝ} (hL : 0 < L) (hτ : τ ≠ 0) (hC₀ : 0 ≤ C₀) {M : ℕ} [NeZero M]
    {UAvg WAvg e_cur e_prev ρ_cur ρ_prev : ZMod M → ℝ}
    (hh_le : spatialStep L M ≤ 1)
    (hprev : fullErrorEnergy (spatialStep L M) e_prev ρ_prev ≤ 1)
    (hU_max : gridMaxNorm UAvg ≤ C₀)
    (hdU_max : gridMaxNorm (centerDiffX (spatialStep L M) UAvg) ≤ C₀)
    (hW_max : gridMaxNorm WAvg ≤ C₀)
    (hWf_max : gridMaxNorm (forwardDiffX (spatialStep L M) WAvg) ≤ C₀)
    (hWb_max : gridMaxNorm (backwardDiffX (spatialStep L M) WAvg) ≤ C₀) :
    let h := spatialStep L M
    let eAvg : ZMod M → ℝ := (1 / 2 : ℝ) • (e_cur + e_prev)
    let ρAvg : ZMod M → ℝ := (1 / 2 : ℝ) • (ρ_cur + ρ_prev)
    let dt_e : ZMod M → ℝ := (1 / τ) • (e_cur - e_prev)
    (h ^ 2 / 2) * |gridInner h (advectionPsi h WAvg UAvg -
        advectionPsi h (WAvg - ρAvg) (UAvg - eAvg)) dt_e| ≤
      (1 / 16 : ℝ) * gridL2Norm h dt_e ^ 2 +
        (4 * (3 * C₀ / 2 + 1 / 3 + (1 / Real.sqrt L + Real.sqrt L / 2) / 3) ^ 2 * 18) *
          fullErrorEnergy h eAvg ρAvg := by
  intro h eAvg ρAvg dt_e
  set S₂ : ℝ := 3 * C₀ / 2 + 1 / 3 + (1 / Real.sqrt L + Real.sqrt L / 2) / 3
  set E := fullErrorEnergy h eAvg ρAvg
  have hh : 0 < h := spatialStep_pos hL M
  have hE_nn : 0 ≤ E := fullErrorEnergy_nonneg hh eAvg ρAvg
  obtain ⟨hl2_e, hh1_e, hhr_r⟩ := fullErrorEnergy_norms_le hh eAvg ρAvg
  obtain ⟨_, hh1_ep, _⟩ := fullErrorEnergy_norms_le hh e_prev ρ_prev
  change fullErrorEnergy h e_prev ρ_prev ≤ 1 at hprev
  have hh1_ep1 : gridH1Seminorm h e_prev ≤ 1 :=
    (hh1_ep.trans (Real.sqrt_le_sqrt hprev)).trans_eq Real.sqrt_one
  have hl2_ep1 : gridL2Norm h e_prev ≤ 1 :=
    ((fullErrorEnergy_norms_le hh e_prev ρ_prev).1.trans (Real.sqrt_le_sqrt hprev)).trans_eq
      Real.sqrt_one
  have hep_max : gridMaxNorm e_prev ≤ 1 / Real.sqrt L + Real.sqrt L / 2 := by
    have hsob := gridMaxNorm_le_l2_add_h1 hL e_prev
    nlinarith [mul_le_mul_of_nonneg_left hl2_ep1 (by positivity : 0 ≤ 1 / Real.sqrt L),
      mul_le_mul_of_nonneg_left hh1_ep1 (by positivity : 0 ≤ Real.sqrt L / 2)]
  have hn_We : (h ^ 2 / 2) * gridL2Norm h (advectionPsi h WAvg eAvg) ≤
      (C₀ / 2) * Real.sqrt (18 * E) := by
    have hb := gridL2Norm_advectionPsi_smooth_left_le hh.le (v := eAvg) hW_max hWf_max hWb_max
    have h1 : gridL2Norm h (advectionPsi h WAvg eAvg) ≤ C₀ * Real.sqrt E := by
      nlinarith [mul_le_mul_of_nonneg_left hh1_e (by positivity : 0 ≤ (2 / 3 : ℝ) * C₀),
        mul_le_mul_of_nonneg_left hl2_e (by positivity : 0 ≤ (1 / 3 : ℝ) * C₀)]
    have hm := mul_le_mul (by nlinarith [hh.le, hh_le] : h ^ 2 / 2 ≤ 1 / 2) h1
      (gridL2Norm_nonneg h _) (by norm_num)
    exact hm.trans ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (show E ≤ 18 * E by linarith))
      (by positivity : 0 ≤ C₀ / 2)).trans_eq' (by ring))
  have hinv_r : h ^ 2 * gridH1Seminorm h ρAvg ≤ 2 * (h * gridL2Norm h ρAvg) := by
    have hh_ne := hh.ne'
    exact (mul_le_mul_of_nonneg_left (gridH1Seminorm_le_two_div_step_gridL2Norm hh ρAvg)
      (sq_nonneg h)).trans_eq (by field_simp)
  have hn_rU : (h ^ 2 / 2) * gridL2Norm h (advectionPsi h ρAvg UAvg) ≤
      C₀ * Real.sqrt (18 * E) := by
    have hb := gridL2Norm_advectionPsi_smooth_right_le hh.le (v := ρAvg) hU_max hdU_max
    have hm := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ h ^ 2 / 2)
    have hhl : (h ^ 2 / 2) * gridL2Norm h ρAvg ≤ (1 / 2 : ℝ) * (h * gridL2Norm h ρAvg) := by
      have h1 := mul_le_mul_of_nonneg_right (by linarith only [hh_le] : h / 2 ≤ 1 / 2)
        (mul_nonneg hh.le (gridL2Norm_nonneg h ρAvg))
      linarith only [h1, show (h ^ 2 / 2) * gridL2Norm h ρAvg =
        (h / 2) * (h * gridL2Norm h ρAvg) by ring]
    have h_l2_nn : 0 ≤ h * gridL2Norm h ρAvg := mul_nonneg hh.le (gridL2Norm_nonneg h ρAvg)
    have ht1 := mul_le_mul_of_nonneg_left (by linarith only [hinv_r] :
      (h ^ 2 / 2) * gridH1Seminorm h ρAvg ≤ h * gridL2Norm h ρAvg) (by positivity : 0 ≤ C₀ / 3)
    have ht2 := mul_le_mul_of_nonneg_left hhl (by positivity : 0 ≤ 2 * C₀ / 3)
    have hsum : (h ^ 2 / 2) * gridL2Norm h (advectionPsi h ρAvg UAvg) ≤
        (2 / 3 : ℝ) * (C₀ * (h * gridL2Norm h ρAvg)) := by
      calc (h ^ 2 / 2) * gridL2Norm h (advectionPsi h ρAvg UAvg)
          ≤ (C₀ / 3) * ((h ^ 2 / 2) * gridH1Seminorm h ρAvg) +
              (2 * C₀ / 3) * ((h ^ 2 / 2) * gridL2Norm h ρAvg) := by linarith only [hm]
        _ ≤ (C₀ / 3) * (h * gridL2Norm h ρAvg) +
              (2 * C₀ / 3) * ((1 / 2 : ℝ) * (h * gridL2Norm h ρAvg)) := add_le_add ht1 ht2
        _ = (2 / 3 : ℝ) * (C₀ * (h * gridL2Norm h ρAvg)) := by ring
    have hle1 : (2 / 3 : ℝ) * (C₀ * (h * gridL2Norm h ρAvg)) ≤ C₀ * (h * gridL2Norm h ρAvg) := by
      have hnn : 0 ≤ C₀ * (h * gridL2Norm h ρAvg) := mul_nonneg hC₀ h_l2_nn
      linarith only [hnn]
    exact (hsum.trans hle1).trans (mul_le_mul_of_nonneg_left hhr_r hC₀)
  have hn_rep : (h ^ 2 / 2) * gridL2Norm h (advectionPsi h ρAvg e_prev) ≤
      (1 / 3 + (1 / Real.sqrt L + Real.sqrt L / 2) / 3) * Real.sqrt (18 * E) := by
    have hb := gridL2Norm_advectionPsi_le hh.le ρAvg e_prev
    have hmax_r : h ^ 2 * gridMaxNorm ρAvg ≤ h * gridL2Norm h ρAvg := by
      have hsq_le : Real.sqrt h ≤ 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hh_le
      have hsqrt_ne : Real.sqrt h ≠ 0 := (Real.sqrt_pos.mpr hh).ne'
      have heq : h ^ 2 * (1 / Real.sqrt h) = h * Real.sqrt h := by
        calc h ^ 2 * (1 / Real.sqrt h) = (h * (Real.sqrt h * Real.sqrt h)) * (1 / Real.sqrt h) :=
              by rw [Real.mul_self_sqrt hh.le]; ring
          _ = h * Real.sqrt h := by field_simp
      have hm1 := mul_le_mul_of_nonneg_left
        (gridMaxNorm_le_inv_sqrt_gridL2Norm hh ρAvg) (sq_nonneg h)
      rw [← mul_assoc, heq] at hm1
      have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq_le hh.le)
        (gridL2Norm_nonneg h ρAvg)
      linarith only [hm1, h2]
    have hm := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ h ^ 2 / 2)
    have h1r_nn : 0 ≤ (1 / 3 : ℝ) * (h * gridL2Norm h ρAvg) :=
      mul_nonneg (by norm_num) (mul_nonneg hh.le (gridL2Norm_nonneg h ρAvg))
    have ht1 : (1 / 3 : ℝ) * (h ^ 2 * gridMaxNorm ρAvg) * gridH1Seminorm h e_prev ≤
        (1 / 3 : ℝ) * (h * gridL2Norm h ρAvg) := by
      simpa only [mul_one] using mul_le_mul
        (mul_le_mul_of_nonneg_left hmax_r (by norm_num : (0 : ℝ) ≤ 1 / 3)) hh1_ep1
        (gridH1Seminorm_nonneg h e_prev) h1r_nn
    have ht2 : (1 / 6 : ℝ) * gridMaxNorm e_prev * (h ^ 2 * gridH1Seminorm h ρAvg) ≤
        ((1 / Real.sqrt L + Real.sqrt L / 2) / 3) * (h * gridL2Norm h ρAvg) :=
      (mul_le_mul (mul_le_mul_of_nonneg_left hep_max (by norm_num : (0 : ℝ) ≤ 1 / 6)) hinv_r
        (mul_nonneg (sq_nonneg h) (gridH1Seminorm_nonneg h ρAvg))
        (by positivity)).trans_eq (by ring)
    have hcomb : (h ^ 2 / 2) * gridL2Norm h (advectionPsi h ρAvg e_prev) ≤
        (1 / 3 + (1 / Real.sqrt L + Real.sqrt L / 2) / 3) * (h * gridL2Norm h ρAvg) := by
      linarith only [hm, ht1, ht2]
    exact hcomb.trans (mul_le_mul_of_nonneg_left hhr_r (by positivity))
  have hinner : gridInner h (advectionPsi h WAvg UAvg -
        advectionPsi h (WAvg - ρAvg) (UAvg - eAvg)) dt_e =
      gridInner h (advectionPsi h WAvg eAvg) dt_e +
        gridInner h (advectionPsi h ρAvg UAvg) dt_e -
        gridInner h (advectionPsi h ρAvg e_prev) dt_e := by
    rw [advectionPsi_bilin_diff, gridInner_sub_left, gridInner_add_left,
      advection_cancel_avg_self hh hτ ρAvg e_cur e_prev]
  have habs : (h ^ 2 / 2) * |gridInner h (advectionPsi h WAvg UAvg -
        advectionPsi h (WAvg - ρAvg) (UAvg - eAvg)) dt_e| ≤
      (S₂ * Real.sqrt (18 * E)) * gridL2Norm h dt_e := by
    rw [hinner, sub_eq_add_neg]
    have htri1 := abs_add_le
      (gridInner h (advectionPsi h WAvg eAvg) dt_e + gridInner h (advectionPsi h ρAvg UAvg) dt_e)
      (-(gridInner h (advectionPsi h ρAvg e_prev) dt_e))
    have htri2 := abs_add_le
      (gridInner h (advectionPsi h WAvg eAvg) dt_e) (gridInner h (advectionPsi h ρAvg UAvg) dt_e)
    rw [abs_neg] at htri1
    have hsum_abs : |gridInner h (advectionPsi h WAvg eAvg) dt_e +
          gridInner h (advectionPsi h ρAvg UAvg) dt_e +
          -(gridInner h (advectionPsi h ρAvg e_prev) dt_e)| ≤
        (gridL2Norm h (advectionPsi h WAvg eAvg) + gridL2Norm h (advectionPsi h ρAvg UAvg) +
          gridL2Norm h (advectionPsi h ρAvg e_prev)) * gridL2Norm h dt_e := by
      linarith only [htri1, htri2, abs_gridInner_le hh.le (advectionPsi h WAvg eAvg) dt_e,
        abs_gridInner_le hh.le (advectionPsi h ρAvg UAvg) dt_e,
        abs_gridInner_le hh.le (advectionPsi h ρAvg e_prev) dt_e]
    have hs_sum : (h ^ 2 / 2) * (gridL2Norm h (advectionPsi h WAvg eAvg) +
        gridL2Norm h (advectionPsi h ρAvg UAvg) +
        gridL2Norm h (advectionPsi h ρAvg e_prev)) ≤ S₂ * Real.sqrt (18 * E) := by
      dsimp [S₂]; linarith only [hn_We, hn_rU, hn_rep]
    exact (mul_le_mul_of_nonneg_left hsum_abs (by positivity : 0 ≤ h ^ 2 / 2)).trans
      ((mul_le_mul_of_nonneg_right hs_sum (gridL2Norm_nonneg h dt_e)).trans_eq' (by ring))
  have hy := young_mul_le (w := (1 / 16 : ℝ)) (by norm_num)
    (a := gridL2Norm h dt_e) (b := S₂ * Real.sqrt (18 * E))
  have heq : 1 / (4 * (1 / 16 : ℝ)) * (S₂ * Real.sqrt (18 * E)) ^ 2 = 4 * S₂ ^ 2 * 18 * E := by
    rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 18 * E)]; ring
  dsimp only [S₂, E] at habs hy heq ⊢; linarith only [habs, hy, heq]

private lemma ncd_step_mu_bound {μ h : ℝ} (hμ : 0 < μ) (hh : 0 < h) (hh_le : h ≤ 1)
    {M : ℕ} [NeZero M] {dt_ρ dt_e dt_Q : ZMod M → ℝ}
    (hdt_aux : ∀ p : ZMod M, dt_ρ p = secondDiffX h dt_e p -
      (h ^ 2 / 12) * secondDiffX h dt_ρ p + dt_Q p) :
    μ * gridInner h dt_ρ dt_e ≤
      (1 / 16 : ℝ) * gridL2Norm h dt_e ^ 2 + (μ / 32 + 4 * μ ^ 2) * gridL2Norm h dt_Q ^ 2 := by
  have hdt_in := gridInner_le_of_compactAux hh hdt_aux
  have hy1 := young_abs_gridInner_le hh.le (2 / 3 : ℝ) (by norm_num) dt_ρ dt_Q
  have hy2 := young_abs_gridInner_le hh.le (1 / 16 : ℝ) (by norm_num) dt_e (μ • dt_Q)
  rw [gridL2Norm_smul, abs_of_pos hμ, mul_pow, gridInner_smul_right, abs_mul,
    abs_of_pos hμ, gridInner_comm h dt_e dt_Q] at hy2
  have h_abs1 := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hy1)
    (by positivity : 0 ≤ μ * h ^ 2 / 12)
  have h_abs2 := (mul_le_mul_of_nonneg_left (le_abs_self (gridInner h dt_Q dt_e)) hμ.le).trans hy2
  have hh2 : h ^ 2 ≤ 1 := by nlinarith [hh.le, hh_le]
  have h_h2 : (μ * h ^ 2 / 32) * gridL2Norm h dt_Q ^ 2 ≤ (μ / 32) * gridL2Norm h dt_Q ^ 2 :=
    mul_le_mul_of_nonneg_right (by nlinarith [hμ.le, hh2]) (sq_nonneg _)
  have h_drop : (-μ) * gridH1Seminorm h dt_e ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hμ.le) (sq_nonneg _)
  have h_in_mul := mul_le_mul_of_nonneg_left hdt_in hμ.le
  linarith only [h_in_mul, h_abs1, h_abs2, h_h2, h_drop]

private lemma ncd_step_linear_bound {lam h : ℝ} (hlam : 0 < lam) (hh : 0 < h) (hh_le : h ≤ 1)
    {M : ℕ} [NeZero M] (eAvg ρAvg dt_e QAvg dt_Q Rq : ZMod M → ℝ) :
    let E := fullErrorEnergy h eAvg ρAvg
    lam * gridInner h eAvg dt_e + lam * (h ^ 2 / 12) * gridInner h ρAvg dt_Q +
        lam * gridInner h QAvg dt_e + gridInner h Rq dt_e -
        gridInner h (centerDiffX h eAvg) dt_e +
        (h ^ 2 / 6) * gridInner h (centerDiffX h ρAvg) dt_e ≤
      (5 / 16 : ℝ) * gridL2Norm h dt_e ^ 2 + (13 + 4 * lam ^ 2) * E +
        (lam ^ 2 / 32) * gridL2Norm h dt_Q ^ 2 +
        4 * lam ^ 2 * gridL2Norm h QAvg ^ 2 + 4 * gridL2Norm h Rq ^ 2 := by
  intro E
  obtain ⟨hl2_e, hh1_e, hhr_r⟩ := fullErrorEnergy_norms_le hh eAvg ρAvg
  have hE_nn : 0 ≤ E := fullErrorEnergy_nonneg hh eAvg ρAvg
  have hl2_sq : gridL2Norm h eAvg ^ 2 ≤ E := by
    have hp := pow_le_pow_left₀ (gridL2Norm_nonneg h eAvg) hl2_e 2
    rwa [Real.sq_sqrt hE_nn] at hp
  have hh1_sq : gridH1Seminorm h eAvg ^ 2 ≤ E := by
    have hp := pow_le_pow_left₀ (gridH1Seminorm_nonneg h eAvg) hh1_e 2
    rwa [Real.sq_sqrt hE_nn] at hp
  have hhr_sq : (h * gridL2Norm h ρAvg) ^ 2 ≤ 18 * E := by
    have hp := pow_le_pow_left₀ (mul_nonneg hh.le (gridL2Norm_nonneg h ρAvg)) hhr_r 2
    rwa [Real.sq_sqrt (by positivity : 0 ≤ 18 * E)] at hp
  have he_y : lam * gridInner h eAvg dt_e ≤
      (1 / 16 : ℝ) * gridL2Norm h dt_e ^ 2 + 4 * lam ^ 2 * E := by
    have hy := young_abs_gridInner_le hh.le (1 / 16 : ℝ) (by norm_num) dt_e (lam • eAvg)
    rw [gridL2Norm_smul, abs_of_pos hlam, mul_pow, gridInner_smul_right, abs_mul,
      abs_of_pos hlam, gridInner_comm h dt_e eAvg] at hy
    have h1 := (mul_le_mul_of_nonneg_left (le_abs_self (gridInner h eAvg dt_e)) hlam.le).trans hy
    have h2 := mul_le_mul_of_nonneg_left hl2_sq (by positivity : 0 ≤ 4 * lam ^ 2)
    linarith only [h1, h2]
  have hρQ_y : lam * (h ^ 2 / 12) * gridInner h ρAvg dt_Q ≤
      E + (lam ^ 2 / 32) * gridL2Norm h dt_Q ^ 2 := by
    have hy := young_abs_gridInner_le hh.le (1 / 18 : ℝ) (by norm_num)
      (h • ρAvg) ((lam * h / 12) • dt_Q)
    rw [gridL2Norm_smul, abs_of_pos hh, gridL2Norm_smul,
      abs_of_nonneg (by positivity : 0 ≤ lam * h / 12), mul_pow, mul_pow,
      gridInner_smul_left, gridInner_smul_right, abs_mul, abs_of_pos hh,
      abs_mul, abs_of_nonneg (by positivity : 0 ≤ lam * h / 12)] at hy
    have h1 : (1 / 18 : ℝ) * (h ^ 2 * gridL2Norm h ρAvg ^ 2) ≤ E := by
      rw [← mul_pow]; linarith only [hhr_sq]
    have hh2_le : h ^ 2 ≤ 1 := by nlinarith [hh.le, hh_le]
    have hc : 1 / (4 * (1 / 18 : ℝ)) * (lam * h / 12) ^ 2 ≤ lam ^ 2 / 32 :=
      (by ring : 1 / (4 * (1 / 18 : ℝ)) * (lam * h / 12) ^ 2 = (lam ^ 2 / 32) * h ^ 2).trans_le
        ((mul_le_mul_of_nonneg_left hh2_le (by positivity)).trans_eq (mul_one _))
    have h2 := mul_le_mul_of_nonneg_right hc (sq_nonneg (gridL2Norm h dt_Q))
    have h_abs : lam * (h ^ 2 / 12) * gridInner h ρAvg dt_Q ≤
        h * (lam * h / 12 * |gridInner h ρAvg dt_Q|) :=
      (by ring : lam * (h ^ 2 / 12) * gridInner h ρAvg dt_Q =
        h * (lam * h / 12 * gridInner h ρAvg dt_Q)).le.trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity))
          hh.le)
    linarith only [hy, h1, h2, h_abs]
  have hQ_y : lam * gridInner h QAvg dt_e ≤
      (1 / 16 : ℝ) * gridL2Norm h dt_e ^ 2 + 4 * lam ^ 2 * gridL2Norm h QAvg ^ 2 := by
    have hy := young_abs_gridInner_le hh.le (1 / 16 : ℝ) (by norm_num) dt_e (lam • QAvg)
    rw [gridL2Norm_smul, abs_of_pos hlam, mul_pow, gridInner_smul_right, abs_mul,
      abs_of_pos hlam, gridInner_comm h dt_e QAvg] at hy
    linarith only [(mul_le_mul_of_nonneg_left (le_abs_self _) hlam.le).trans hy]
  have hR_y : gridInner h Rq dt_e ≤
      (1 / 16 : ℝ) * gridL2Norm h dt_e ^ 2 + 4 * gridL2Norm h Rq ^ 2 := by
    have hy := young_abs_gridInner_le hh.le (1 / 16 : ℝ) (by norm_num) dt_e Rq
    rw [gridInner_comm h dt_e Rq] at hy
    linarith only [(le_abs_self (gridInner h Rq dt_e)).trans hy]
  have hc_e_y : -gridInner h (centerDiffX h eAvg) dt_e ≤
      (1 / 16 : ℝ) * gridL2Norm h dt_e ^ 2 + 4 * E := by
    have hy := young_abs_gridInner_le hh.le (1 / 16 : ℝ) (by norm_num) dt_e (centerDiffX h eAvg)
    rw [gridInner_comm h dt_e (centerDiffX h eAvg)] at hy
    have hcd := pow_le_pow_left₀ (gridL2Norm_nonneg h (centerDiffX h eAvg))
      (gridL2Norm_centerDiffX_le_gridH1Seminorm hh.le eAvg) 2
    linarith only [(neg_le_abs (gridInner h (centerDiffX h eAvg) dt_e)).trans hy, hcd, hh1_sq]
  have hc_ρ_y : (h ^ 2 / 6) * gridInner h (centerDiffX h ρAvg) dt_e ≤
      (1 / 16 : ℝ) * gridL2Norm h dt_e ^ 2 + 8 * E := by
    have hy := young_abs_gridInner_le hh.le (1 / 16 : ℝ) (by norm_num)
      dt_e ((h ^ 2 / 6) • centerDiffX h ρAvg)
    rw [gridL2Norm_smul, abs_of_pos (by positivity : 0 < h ^ 2 / 6), mul_pow,
      gridInner_smul_right, gridInner_comm h dt_e (centerDiffX h ρAvg)] at hy
    have hcd_le : (h ^ 2 / 6) * gridL2Norm h (centerDiffX h ρAvg) ≤
        (1 / 3 : ℝ) * (h * gridL2Norm h ρAvg) := by
      have h1 := (gridL2Norm_centerDiffX_le_gridH1Seminorm hh.le ρAvg).trans
        (gridH1Seminorm_le_two_div_step_gridL2Norm hh ρAvg)
      have hh_ne := hh.ne'
      exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (by field_simp; ring)
    have hcd_sq := pow_le_pow_left₀
      (mul_nonneg (by positivity) (gridL2Norm_nonneg h _)) hcd_le 2
    have h1 := (le_abs_self ((h ^ 2 / 6) * gridInner h (centerDiffX h ρAvg) dt_e)).trans hy
    linarith only [h1, hcd_sq, hhr_sq]
  linarith only [he_y, hρQ_y, hQ_y, hR_y, hc_e_y, hc_ρ_y]

private lemma ncd_fullErrorEnergy_step {μ lam L τ C₀ : ℝ}
    (hμ : 0 < μ) (hlam : 0 < lam) (hL : 0 < L) (hτ : 0 < τ) (hC₀ : 0 ≤ C₀)
    {M N q : ℕ} [NeZero M] (hq : q ∈ Finset.Icc 1 N)
    {e ρ U W u_num w_num Q R : ℕ → ZMod M → ℝ}
    (hh_le : spatialStep L M ≤ 1)
    (hprev : fullErrorEnergy (spatialStep L M) (e (q - 1)) (ρ (q - 1)) ≤ 1)
    (he_sub : ∀ l : ℕ, u_num l = U l - e l)
    (hw_sub : ∀ l : ℕ, w_num l = W l - ρ l)
    (hstep_eq : ∀ p : ZMod M,
      timeDiff τ e q p - μ * timeDiff τ ρ q p +
        (advectionPsi (spatialStep L M) (timeAvg U q) (timeAvg U q) p -
          advectionPsi (spatialStep L M) (timeAvg u_num q) (timeAvg u_num q) p) -
        (spatialStep L M ^ 2 / 2) *
          (advectionPsi (spatialStep L M) (timeAvg W q) (timeAvg U q) p -
            advectionPsi (spatialStep L M) (timeAvg w_num q) (timeAvg u_num q) p) +
        centerDiffX (spatialStep L M) (timeAvg e q) p -
        (spatialStep L M ^ 2 / 6) * centerDiffX (spatialStep L M) (timeAvg ρ q) p -
        lam * timeAvg ρ q p = R q p)
    (haux_eq : ∀ n ∈ Finset.Icc 0 N, ∀ p : ZMod M,
      ρ n p = secondDiffX (spatialStep L M) (e n) p -
        (spatialStep L M ^ 2 / 12) * secondDiffX (spatialStep L M) (ρ n) p + Q n p)
    (hU_max : gridMaxNorm (timeAvg U q) ≤ C₀)
    (hdU_max : gridMaxNorm (centerDiffX (spatialStep L M) (timeAvg U q)) ≤ C₀)
    (hUf_max : gridMaxNorm (forwardDiffX (spatialStep L M) (timeAvg U q)) ≤ C₀)
    (hUb_max : gridMaxNorm (backwardDiffX (spatialStep L M) (timeAvg U q)) ≤ C₀)
    (hW_max : gridMaxNorm (timeAvg W q) ≤ C₀)
    (hWf_max : gridMaxNorm (forwardDiffX (spatialStep L M) (timeAvg W q)) ≤ C₀)
    (hWb_max : gridMaxNorm (backwardDiffX (spatialStep L M) (timeAvg W q)) ≤ C₀) :
    let h := spatialStep L M
    let S₁ : ℝ := 2 * C₀ + 1 / Real.sqrt L + Real.sqrt L / 2
    let S₂ : ℝ := 3 * C₀ / 2 + 1 / 3 + (1 / Real.sqrt L + Real.sqrt L / 2) / 3
    let R_rate : ℝ := (13 + 4 * lam ^ 2 + 4 * S₁ ^ 2 + 72 * S₂ ^ 2) / (2 * lam)
    let C_err : ℝ := lam / 32 + μ / (32 * lam) + 4 * μ ^ 2 / lam + 4 * lam + 4 / lam
    (1 / (2 * τ)) *
        (fullErrorEnergy h (e q) (ρ q) - fullErrorEnergy h (e (q - 1)) (ρ (q - 1))) ≤
      R_rate * (fullErrorEnergy h (e q) (ρ q) + fullErrorEnergy h (e (q - 1)) (ρ (q - 1))) +
        C_err * (gridL2Norm h (timeDiff τ Q q) ^ 2 + gridL2Norm h (timeAvg Q q) ^ 2 +
          gridL2Norm h (R q) ^ 2) := by
  intro h S₁ S₂ R_rate C_err
  have hh : 0 < h := spatialStep_pos hL M
  set eAvg := timeAvg e q; set ρAvg := timeAvg ρ q
  set dt_e := timeDiff τ e q; set dt_ρ := timeDiff τ ρ q
  set QAvg := timeAvg Q q; set dt_Q := timeDiff τ Q q
  set E := fullErrorEnergy h eAvg ρAvg
  have heAvg_eq : eAvg = (1 / 2 : ℝ) • (e q + e (q - 1)) := funext fun p ↦ by
    simp [eAvg, timeAvg_apply]
  have hρAvg_eq : ρAvg = (1 / 2 : ℝ) • (ρ q + ρ (q - 1)) := funext fun p ↦ by
    simp [ρAvg, timeAvg_apply]
  have hdt_e_eq : dt_e = (1 / τ) • (e q - e (q - 1)) := funext fun p ↦ by
    simp [dt_e, timeDiff_apply]
  have hu_avg : timeAvg u_num q = timeAvg U q - eAvg := funext fun p ↦ by
    simp only [timeAvg_apply, he_sub, Pi.sub_apply, eAvg]; ring
  have hw_avg : timeAvg w_num q = timeAvg W q - ρAvg := funext fun p ↦ by
    simp only [timeAvg_apply, hw_sub, Pi.sub_apply, ρAvg]; ring
  have hres_vec :
      dt_e - μ • dt_ρ + (advectionPsi h (timeAvg U q) (timeAvg U q) -
          advectionPsi h (timeAvg U q - eAvg) (timeAvg U q - eAvg)) -
        (h ^ 2 / 2) • (advectionPsi h (timeAvg W q) (timeAvg U q) -
          advectionPsi h (timeAvg W q - ρAvg) (timeAvg U q - eAvg)) +
        centerDiffX h eAvg - (h ^ 2 / 6) • centerDiffX h ρAvg - lam • ρAvg = R q := by
    ext p; rw [← hu_avg, ← hw_avg]
    simpa only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] using hstep_eq p
  have hin_eq :
      gridL2Norm h dt_e ^ 2 - μ * gridInner h dt_ρ dt_e +
        gridInner h (advectionPsi h (timeAvg U q) (timeAvg U q) -
          advectionPsi h (timeAvg U q - eAvg) (timeAvg U q - eAvg)) dt_e -
        (h ^ 2 / 2) * gridInner h (advectionPsi h (timeAvg W q) (timeAvg U q) -
          advectionPsi h (timeAvg W q - ρAvg) (timeAvg U q - eAvg)) dt_e +
        gridInner h (centerDiffX h eAvg) dt_e -
        (h ^ 2 / 6) * gridInner h (centerDiffX h ρAvg) dt_e -
        lam * gridInner h ρAvg dt_e = gridInner h (R q) dt_e := by
    have h0 := congrArg (fun v ↦ gridInner h v dt_e) hres_vec
    rwa [gridInner_sub_left, gridInner_sub_left, gridInner_add_left, gridInner_sub_left,
      gridInner_add_left, gridInner_sub_left, gridInner_smul_left, gridInner_smul_left,
      gridInner_smul_left, gridInner_smul_left, ← gridL2Norm_sq hh.le dt_e] at h0
  have hmu_bd := ncd_step_mu_bound hμ hh hh_le (timeDiff_compactAux_step (τ := τ) haux_eq hq)
  have hρ_dt := gridInner_timeAvg_timeDiff_of_compactAux hh hτ.ne' haux_eq hq
  have he_dt : gridInner h (timeAvg e q) (timeDiff τ e q) =
      (1 / (2 * τ)) * (gridL2Norm h (e q) ^ 2 - gridL2Norm h (e (q - 1)) ^ 2) := by
    rw [gridInner_comm, gridInner_timeDiff_timeAvg hh.le hτ.ne' e q]
  have hE_diff : (lam / (2 * τ)) *
      (fullErrorEnergy h (e q) (ρ q) - fullErrorEnergy h (e (q - 1)) (ρ (q - 1))) =
      lam * gridInner h eAvg dt_e - lam * gridInner h ρAvg dt_e +
        lam * (h ^ 2 / 12) * gridInner h ρAvg dt_Q + lam * gridInner h QAvg dt_e := by
    change _ = lam * gridInner h (timeAvg e q) (timeDiff τ e q) -
      lam * gridInner h (timeAvg ρ q) (timeDiff τ e q) +
      lam * (h ^ 2 / 12) * gridInner h (timeAvg ρ q) (timeDiff τ Q q) +
      lam * gridInner h (timeAvg Q q) (timeDiff τ e q)
    simp only [fullErrorEnergy_apply, compactSliceEnergy_apply]
    rw [he_dt, hρ_dt]; ring
  have hlin_bd := ncd_step_linear_bound hlam hh hh_le eAvg ρAvg dt_e QAvg dt_Q (R q)
  have hadv_e := ncd_advection_e_part hL hτ.ne' hC₀ (e_cur := e q) (e_prev := e (q - 1))
    (ρ_prev := ρ (q - 1)) hprev hU_max hdU_max hUf_max hUb_max
  rw [← heAvg_eq, ← hdt_e_eq] at hadv_e
  have hE0_le : fullErrorEnergy h eAvg 0 ≤ E := by
    have h0_l2 : gridL2Norm h (0 : ZMod M → ℝ) = 0 := by
      rw [gridL2Norm_apply, gridInner_apply]; simp
    have h0_h1 : gridH1Seminorm h (0 : ZMod M → ℝ) = 0 := by
      rw [gridH1Seminorm_apply, gridH1Inner_apply]; simp [backwardDiffX_apply]
    have h1 := fullErrorEnergy_ge hh eAvg ρAvg
    have h2 : fullErrorEnergy h eAvg 0 = gridL2Norm h eAvg ^ 2 + gridH1Seminorm h eAvg ^ 2 := by
      rw [fullErrorEnergy_apply, compactSliceEnergy_apply, h0_l2, h0_h1]; ring
    linarith only [h1, h2, show 0 ≤ (h ^ 2 / 18) * gridL2Norm h ρAvg ^ 2 by positivity]
  have hadv_e_le : -gridInner h (advectionPsi h (timeAvg U q) (timeAvg U q) -
        advectionPsi h (timeAvg U q - eAvg) (timeAvg U q - eAvg)) dt_e ≤
      (1 / 16 : ℝ) * gridL2Norm h dt_e ^ 2 + (4 * S₁ ^ 2) * E := by
    have h1 := neg_le_abs (gridInner h (advectionPsi h (timeAvg U q) (timeAvg U q) -
      advectionPsi h (timeAvg U q - eAvg) (timeAvg U q - eAvg)) dt_e)
    have h2 := mul_le_mul_of_nonneg_left hE0_le (by positivity : 0 ≤ 4 * S₁ ^ 2)
    dsimp only [S₁] at h2 ⊢; linarith only [h1, hadv_e, h2]
  have hadv_w := ncd_advection_w_part hL hτ.ne' hC₀ (e_cur := e q) (e_prev := e (q - 1))
    (ρ_cur := ρ q) (ρ_prev := ρ (q - 1)) hh_le hprev hU_max hdU_max hW_max hWf_max hWb_max
  rw [← heAvg_eq, ← hρAvg_eq, ← hdt_e_eq] at hadv_w
  have hadv_w_le : (h ^ 2 / 2) * gridInner h (advectionPsi h (timeAvg W q) (timeAvg U q) -
        advectionPsi h (timeAvg W q - ρAvg) (timeAvg U q - eAvg)) dt_e ≤
      (1 / 16 : ℝ) * gridL2Norm h dt_e ^ 2 + (4 * S₂ ^ 2 * 18) * E := by
    have h1 := mul_le_mul_of_nonneg_left (le_abs_self (gridInner h
      (advectionPsi h (timeAvg W q) (timeAvg U q) -
        advectionPsi h (timeAvg W q - ρAvg) (timeAvg U q - eAvg)) dt_e))
      (by positivity : 0 ≤ h ^ 2 / 2)
    dsimp only [S₂] at hadv_w ⊢; linarith only [h1, hadv_w]
  have hlam_E : (lam / (2 * τ)) *
      (fullErrorEnergy h (e q) (ρ q) - fullErrorEnergy h (e (q - 1)) (ρ (q - 1))) ≤
      (13 + 4 * lam ^ 2 + 4 * S₁ ^ 2 + 72 * S₂ ^ 2) * E +
        (lam ^ 2 / 32 + μ / 32 + 4 * μ ^ 2) * gridL2Norm h dt_Q ^ 2 +
        4 * lam ^ 2 * gridL2Norm h QAvg ^ 2 + 4 * gridL2Norm h (R q) ^ 2 := by
    linarith only [hin_eq, hE_diff, hmu_bd, hlin_bd, hadv_e_le, hadv_w_le,
      sq_nonneg (gridL2Norm h dt_e)]
  have hE_mul := mul_le_mul_of_nonneg_left
    (by simpa only [E, eAvg, ρAvg] using fullErrorEnergy_timeAvg_le hh e ρ q)
    (by positivity : 0 ≤ 13 + 4 * lam ^ 2 + 4 * S₁ ^ 2 + 72 * S₂ ^ 2)
  have hlam_ne := hlam.ne'
  have hdiv : (1 / (2 * τ)) *
      (fullErrorEnergy h (e q) (ρ q) - fullErrorEnergy h (e (q - 1)) (ρ (q - 1))) =
      ((lam / (2 * τ)) *
        (fullErrorEnergy h (e q) (ρ q) - fullErrorEnergy h (e (q - 1)) (ρ (q - 1)))) / lam := by
    field_simp
  have hdiv_le : (1 / (2 * τ)) *
      (fullErrorEnergy h (e q) (ρ q) - fullErrorEnergy h (e (q - 1)) (ρ (q - 1))) ≤
      R_rate * (fullErrorEnergy h (e q) (ρ q) + fullErrorEnergy h (e (q - 1)) (ρ (q - 1))) +
        ((lam ^ 2 / 32 + μ / 32 + 4 * μ ^ 2) / lam * gridL2Norm h dt_Q ^ 2 +
          4 * lam * gridL2Norm h QAvg ^ 2 + (4 / lam) * gridL2Norm h (R q) ^ 2) := by
    rw [hdiv]
    calc ((lam / (2 * τ)) * (fullErrorEnergy h (e q) (ρ q) -
            fullErrorEnergy h (e (q - 1)) (ρ (q - 1)))) / lam
        ≤ ((13 + 4 * lam ^ 2 + 4 * S₁ ^ 2 + 72 * S₂ ^ 2) * ((1 / 2 : ℝ) *
            (fullErrorEnergy h (e q) (ρ q) + fullErrorEnergy h (e (q - 1)) (ρ (q - 1)))) +
          (lam ^ 2 / 32 + μ / 32 + 4 * μ ^ 2) * gridL2Norm h dt_Q ^ 2 +
          4 * lam ^ 2 * gridL2Norm h QAvg ^ 2 + 4 * gridL2Norm h (R q) ^ 2) / lam :=
          div_le_div_of_nonneg_right (by linarith only [hlam_E, hE_mul]) hlam.le
      _ = R_rate * (fullErrorEnergy h (e q) (ρ q) + fullErrorEnergy h (e (q - 1)) (ρ (q - 1))) +
          ((lam ^ 2 / 32 + μ / 32 + 4 * μ ^ 2) / lam * gridL2Norm h dt_Q ^ 2 +
            4 * lam * gridL2Norm h QAvg ^ 2 + (4 / lam) * gridL2Norm h (R q) ^ 2) := by
          dsimp [R_rate]; field_simp; ring
  have hc1 : (lam ^ 2 / 32 + μ / 32 + 4 * μ ^ 2) / lam ≤ C_err := by
    rw [show (lam ^ 2 / 32 + μ / 32 + 4 * μ ^ 2) / lam =
      lam / 32 + μ / (32 * lam) + 4 * μ ^ 2 / lam by field_simp]
    dsimp [C_err]; linarith only [show 0 ≤ 4 * lam + 4 / lam by positivity]
  have hc2 : 4 * lam ≤ C_err := by
    dsimp [C_err]; linarith only [show 0 ≤ lam / 32 + μ / (32 * lam) + 4 * μ ^ 2 / lam + 4 / lam by
      positivity]
  have hc3 : 4 / lam ≤ C_err := by
    dsimp [C_err]; linarith only [show 0 ≤ lam / 32 + μ / (32 * lam) + 4 * μ ^ 2 / lam + 4 * lam by
      positivity]
  have herr_le : (lam ^ 2 / 32 + μ / 32 + 4 * μ ^ 2) / lam * gridL2Norm h dt_Q ^ 2 +
      4 * lam * gridL2Norm h QAvg ^ 2 + (4 / lam) * gridL2Norm h (R q) ^ 2 ≤
      C_err * (gridL2Norm h dt_Q ^ 2 + gridL2Norm h QAvg ^ 2 + gridL2Norm h (R q) ^ 2) := by
    linarith only [mul_le_mul_of_nonneg_right hc1 (sq_nonneg (gridL2Norm h dt_Q)),
      mul_le_mul_of_nonneg_right hc2 (sq_nonneg (gridL2Norm h QAvg)),
      mul_le_mul_of_nonneg_right hc3 (sq_nonneg (gridL2Norm h (R q)))]
  linarith only [hdiv_le, herr_le]

private lemma gridL2Norm_sq_le_of_gridMaxNorm {L B : ℝ} (hL : 0 < L)
    {M : ℕ} [NeZero M] {v : ZMod M → ℝ} (hv : ∀ p : ZMod M, |v p| ≤ B) :
    gridL2Norm (spatialStep L M) v ^ 2 ≤ L * B ^ 2 := by
  have hl := (gridL2Norm_le_sqrt_mul_gridMaxNorm hL v).trans
    (mul_le_mul_of_nonneg_left ((gridMaxNorm_le_iff v).mpr hv) (Real.sqrt_nonneg L))
  have hp := pow_le_pow_left₀ (gridL2Norm_nonneg _ v) hl 2
  rwa [mul_pow, Real.sq_sqrt hL.le] at hp

private lemma op_timeAvg_gridMaxNorm_le {M : ℕ} [NeZero M] {C₀ : ℝ}
    (op : (ZMod M → ℝ) → (ZMod M → ℝ))
    (hadd : ∀ a b, op (a + b) = op a + op b) (hsmul : ∀ c : ℝ, ∀ a, op (c • a) = c • op a)
    (v : ℕ → ZMod M → ℝ) (q : ℕ)
    (h1 : gridMaxNorm (op (v (q + 1))) ≤ C₀) (h0 : gridMaxNorm (op (v q)) ≤ C₀) :
    gridMaxNorm (op (timeAvg v (q + 1))) ≤ C₀ := by
  have heq : timeAvg v (q + 1) = (1 / 2 : ℝ) • (v (q + 1) + v q) := funext fun p ↦ by
    simp [timeAvg_apply]
  rw [heq, hsmul, hadd, gridMaxNorm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  linarith only [gridMaxNorm_add_le (op (v (q + 1))) (op (v q)), h1, h0]

private lemma diff_timeAvg_gridMaxNorm_le {h C₀ : ℝ} {M : ℕ} [NeZero M]
    (v : ℕ → ZMod M → ℝ) (q : ℕ)
    (h1 : gridMaxNorm (centerDiffX h (v (q + 1))) ≤ C₀ ∧
      gridMaxNorm (backwardDiffX h (v (q + 1))) ≤ C₀ ∧
      gridMaxNorm (forwardDiffX h (v (q + 1))) ≤ C₀)
    (h0 : gridMaxNorm (centerDiffX h (v q)) ≤ C₀ ∧
      gridMaxNorm (backwardDiffX h (v q)) ≤ C₀ ∧
      gridMaxNorm (forwardDiffX h (v q)) ≤ C₀) :
    gridMaxNorm (centerDiffX h (timeAvg v (q + 1))) ≤ C₀ ∧
      gridMaxNorm (backwardDiffX h (timeAvg v (q + 1))) ≤ C₀ ∧
      gridMaxNorm (forwardDiffX h (timeAvg v (q + 1))) ≤ C₀ :=
  ⟨op_timeAvg_gridMaxNorm_le (centerDiffX h)
      (fun a b ↦ funext fun p ↦ by simp [centerDiffX_apply]; ring)
      (fun c a ↦ funext fun p ↦ by simp [centerDiffX_apply]; ring) v q h1.1 h0.1,
    op_timeAvg_gridMaxNorm_le (backwardDiffX h)
      (fun a b ↦ funext fun p ↦ by simp [backwardDiffX_apply]; ring)
      (fun c a ↦ funext fun p ↦ by simp [backwardDiffX_apply]; ring) v q h1.2.1 h0.2.1,
    op_timeAvg_gridMaxNorm_le (forwardDiffX h)
      (fun a b ↦ funext fun p ↦ by simp [forwardDiffX_apply]; ring)
      (fun c a ↦ funext fun p ↦ by simp [forwardDiffX_apply]; ring) v q h1.2.2 h0.2.2⟩

/-- Full-energy convergence of the general forced Nonlinear Compact Difference (NCD) scheme:
there exists `C > 0` independent of `a`, `M`, `N`, `src`, `u_num`, `w_num` such that whenever
`τ ^ 2 + h ^ 4 ≤ 1 / C`, `fullErrorEnergy h (e l) (ρ l) ≤ C ^ 2 * (τ ^ 2 + h ^ 4) ^ 2` for all
`0 ≤ l ≤ N`. -/
theorem exists_ncd_convergence_withSource {μ lam L T : ℝ}
    (hμ : 0 < μ) (hlam : 0 < lam) (hL : 0 < L) (hT : 0 < T)
    {φ : ℝ → ℝ} {f u w : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 7 u)
    (hsys : IsBBMBSystemWithSource μ lam L T φ f u w) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (a : ℝ) (M : ℕ) [NeZero M] (N : ℕ), 0 < N →
        let τ := T / (N : ℝ)
        let h := spatialStep L M
        ∀ {src u_num w_num : ℕ → ZMod M → ℝ},
          (∀ l ∈ Finset.Icc 1 N, ∀ p : ZMod M,
            src l p = f (spatialNode a L M p, timeMidNode τ l)) →
          IsNCDSolutionWithSource μ lam a L τ M N φ src u_num w_num →
          τ ^ 2 + h ^ 4 ≤ 1 / C →
          ∀ l ∈ Finset.Icc 0 N,
            fullErrorEnergy h (ncdErrorU a L τ M u u_num l)
              (ncdErrorW a L τ M w w_num l) ≤ C ^ 2 * (τ ^ 2 + h ^ 4) ^ 2 := by
  obtain ⟨C₀, hC₀_nn, _, hC₀⟩ := exists_uniform_c0_bound hL hT hu hsys
  obtain ⟨C_tr, hCtr_pos, hCtr⟩ := exists_truncation_bounds hL hT hu hsys
  obtain ⟨_, _, _, hinit⟩ := (isBBMBSystemWithSource_iff μ lam L T φ f u w).mp hsys
  let S₁ : ℝ := 2 * C₀ + 1 / Real.sqrt L + Real.sqrt L / 2
  let S₂ : ℝ := 3 * C₀ / 2 + 1 / 3 + (1 / Real.sqrt L + Real.sqrt L / 2) / 3
  let R_rate : ℝ := (13 + 4 * lam ^ 2 + 4 * S₁ ^ 2 + 72 * S₂ ^ 2) / (2 * lam)
  let C_err : ℝ := lam / 32 + μ / (32 * lam) + 4 * μ ^ 2 / lam + 4 * lam + 4 / lam
  have hR_pos : 0 < R_rate := by dsimp [R_rate]; positivity
  have hCerr_pos : 0 < C_err := by dsimp [C_err]; positivity
  let B_c : ℝ := C_err * (3 * L * C_tr ^ 2)
  let G0_c : ℝ := (3 / 16 : ℝ) * L * C_tr ^ 2
  let C_raw : ℝ := Real.exp (6 * R_rate * T) * ((3 / 2 : ℝ) * G0_c + B_c / (2 * R_rate))
  have hCraw_pos : 0 < C_raw := by dsimp [C_raw, B_c, G0_c]; positivity
  let C : ℝ := max (max 1 ((6 * R_rate) ^ 2 + 1)) (Real.sqrt C_raw + 1)
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) (le_max_left _ _))
  refine ⟨C, hC_pos, fun a M _ N hN src u_num w_num hsrc hnum hsmall ↦ ?_⟩
  set τ := T / (N : ℝ); set h := spatialStep L M
  have hh : 0 < h := spatialStep_pos hL M
  have hτ : 0 < τ := div_pos hT (Nat.cast_pos.mpr hN)
  have hC_ge_1 : 1 ≤ C := le_trans (le_max_left _ _) (le_max_left _ _)
  have hh_le_1 : h ≤ 1 := by
    have hpow4 : h ^ 4 ≤ 1 ^ 4 := by
      have : τ ^ 2 + h ^ 4 ≤ 1 := hsmall.trans (div_le_one_of_le₀ hC_ge_1 hC_pos.le)
      linarith only [this, sq_nonneg τ]
    exact le_of_pow_le_pow_left₀ (by decide) zero_le_one hpow4
  have hτ_step : 2 * R_rate * τ < 1 / 3 := by
    have hlt : (6 * R_rate) ^ 2 < C := by
      have hcr : (6 * R_rate) ^ 2 + 1 ≤ C := le_trans (le_max_right _ _) (le_max_left _ _)
      linarith only [hcr]
    have hτ_sq : τ ^ 2 < (1 / (6 * R_rate)) ^ 2 := by
      have hle : τ ^ 2 ≤ 1 / C := by linarith only [hsmall, show 0 ≤ h ^ 4 by positivity]
      rw [one_div, inv_pow, ← one_div]
      exact hle.trans_lt (div_lt_div_of_pos_left zero_lt_one (by positivity) hlt)
    have hτ_lt : τ < 1 / (6 * R_rate) := lt_of_pow_lt_pow_left₀ 2 (by positivity) hτ_sq
    have hR_ne := hR_pos.ne'
    exact (mul_lt_mul_of_pos_left hτ_lt (by positivity)).trans_eq (by field_simp; ring)
  have hCraw_le_Csq : C_raw ≤ C ^ 2 := by
    have hrm : Real.sqrt C_raw + 1 ≤ C := le_max_right _ _
    have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg C_raw)
      (show Real.sqrt C_raw ≤ C by linarith only [hrm]) 2
    rwa [Real.sq_sqrt hCraw_pos.le] at h2
  have hCsq_small_le_1 : C_raw * (τ ^ 2 + h ^ 4) ^ 2 ≤ 1 := by
    have hsq : (τ ^ 2 + h ^ 4) ^ 2 ≤ (1 / C) ^ 2 := pow_le_pow_left₀ (by positivity) hsmall 2
    have h2 : C_raw / C ^ 2 ≤ 1 := div_le_one_of_le₀ hCraw_le_Csq (by positivity)
    exact (mul_le_mul_of_nonneg_left hsq hCraw_pos.le).trans ((by ring :
      C_raw * (1 / C) ^ 2 = C_raw / C ^ 2).symm ▸ h2)
  set e := ncdErrorU a L τ M u u_num; set ρ := ncdErrorW a L τ M w w_num
  set G : ℕ → ℝ := fun q ↦ fullErrorEnergy h (e q) (ρ q)
  obtain ⟨hR_bd, hQ_bd, hdtQ_bd⟩ := hCtr a M N hN
  have hG0_le : G 0 ≤ G0_c * (τ ^ 2 + h ^ 4) ^ 2 := by
    have h0_l2 := (ncdErrorW_zero_l2_sq_le hL hinit hnum
      (hQ_bd 0 (Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le N⟩))).2
    have he0 : e 0 = 0 := funext fun p ↦ by
      have hnum0 := ((isNCDSolutionWithSource_iff μ lam a L τ M N φ src u_num w_num).mp hnum).2.2 p
      simp [e, ncdErrorU_apply, sampleSpaceTime_apply, timeNode_apply, hinit, hnum0]
    have he0_l2 : gridL2Norm h (e 0) = 0 := by rw [he0, gridL2Norm_apply, gridInner_apply]; simp
    have he0_h1 : gridH1Seminorm h (e 0) = 0 := by
      rw [he0, gridH1Seminorm_apply, gridH1Inner_apply]; simp [backwardDiffX_apply]
    have hG0_upper : G 0 ≤ (h ^ 2 / 12) * gridL2Norm h (ρ 0) ^ 2 := by
      simp only [G, fullErrorEnergy_apply, compactSliceEnergy_apply, he0_l2, he0_h1]
      linarith only [show 0 ≤ (h ^ 4 / 144) * gridH1Seminorm h (ρ 0) ^ 2 by positivity]
    have hh2_le : h ^ 2 ≤ 1 := by nlinarith [hh.le, hh_le_1]
    have hh8_le : h ^ 8 ≤ (τ ^ 2 + h ^ 4) ^ 2 :=
      (by ring : h ^ 8 = (h ^ 4) ^ 2).symm ▸ pow_le_pow_left₀ (by positivity)
        (by linarith only [sq_nonneg τ] : h ^ 4 ≤ τ ^ 2 + h ^ 4) 2
    have hG0_nn : 0 ≤ G0_c := by dsimp [G0_c]; positivity
    have hmul := mul_le_mul_of_nonneg_left h0_l2 (by positivity : 0 ≤ h ^ 2 / 12)
    calc G 0 ≤ (h ^ 2 / 12) * ((9 / 4 : ℝ) * L * (C_tr * h ^ 4) ^ 2) := hG0_upper.trans hmul
      _ = h ^ 2 * (G0_c * h ^ 8) := by dsimp [G0_c]; ring
      _ ≤ 1 * (G0_c * h ^ 8) := mul_le_mul_of_nonneg_right hh2_le (by positivity)
      _ = G0_c * h ^ 8 := one_mul _
      _ ≤ G0_c * (τ ^ 2 + h ^ 4) ^ 2 := mul_le_mul_of_nonneg_left hh8_le hG0_nn
  have hNT : (N : ℝ) * τ = T := by
    have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    dsimp [τ]; field_simp
  have hG_bound : ∀ n ≤ N, G n ≤ C_raw * (τ ^ 2 + h ^ 4) ^ 2 := by
    intro n hn
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn_pos
      · have h1 : G0_c ≤ C_raw := by
          have hexp : 1 ≤ Real.exp (6 * R_rate * T) := Real.one_le_exp (by positivity)
          have hbc : 0 ≤ B_c / (2 * R_rate) := by dsimp [B_c]; positivity
          dsimp [C_raw]; nlinarith [show 0 ≤ G0_c by dsimp [G0_c]; positivity]
        exact hG0_le.trans (mul_le_mul_of_nonneg_right h1 (sq_nonneg _))
      · have hstep_le : ∀ q < n, (1 / (2 * τ)) * (G (q + 1) - G q) ≤
            R_rate * (G (q + 1) + G q) + B_c * (τ ^ 2 + h ^ 4) ^ 2 := by
          intro q hqn
          have hq1 : q + 1 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          have hq0_m : q ∈ Finset.Icc 0 N := Finset.mem_Icc.mpr ⟨Nat.zero_le q, by omega⟩
          have hq1_m : q + 1 ∈ Finset.Icc 0 N := Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩
          have hprev : G q ≤ 1 := (ih q hqn (by omega)).trans hCsq_small_le_1
          have ht_mem : ∀ k ≤ N, timeNode τ k ∈ Set.Icc 0 T := fun k hk ↦ by
            rw [timeNode_apply]
            exact ⟨by positivity, (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hτ.le).trans_eq
              hNT⟩
          have hU0 := hC₀ a τ M q (ht_mem q (by omega))
          have hU1 := hC₀ a τ M (q + 1) (ht_mem (q + 1) (by omega))
          set U := sampleSpaceTime a L τ M u; set W := sampleSpaceTime a L τ M w
          have hUd := diff_timeAvg_gridMaxNorm_le U q
            ⟨hU1.2.2.1, hU1.2.2.2.1, hU1.2.2.2.2.1⟩ ⟨hU0.2.2.1, hU0.2.2.2.1, hU0.2.2.2.2.1⟩
          have hWd := diff_timeAvg_gridMaxNorm_le W q
            ⟨hU1.2.2.2.2.2.1, hU1.2.2.2.2.2.2.1, hU1.2.2.2.2.2.2.2⟩
            ⟨hU0.2.2.2.2.2.1, hU0.2.2.2.2.2.2.1, hU0.2.2.2.2.2.2.2⟩
          have hstep1 := ncd_fullErrorEnergy_step hμ hlam hL hτ hC₀_nn hq1 (e := e) (ρ := ρ)
            (U := U) (W := W) (u_num := u_num) (w_num := w_num)
            (Q := truncErrorQ a L τ M u w) (R := truncErrorR μ lam a L τ M f u w)
            hh_le_1 (by rw [Nat.add_sub_cancel]; exact hprev) (fun l ↦ by ext p; simp [e, U])
            (fun l ↦ funext fun p ↦ by simp [ρ, W]) (ncdError_step_eq hsrc hnum hq1)
            (fun m hm p ↦ ncdError_aux_eq hnum hm p)
            (op_timeAvg_gridMaxNorm_le id (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) U q hU1.1 hU0.1)
            hUd.1 hUd.2.2 hUd.2.1
            (op_timeAvg_gridMaxNorm_le id (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) W q hU1.2.1 hU0.2.1)
            hWd.2.2 hWd.2.1
          simp only [Nat.add_sub_cancel] at hstep1
          have hh4_le : h ^ 4 ≤ τ ^ 2 + h ^ 4 := by linarith only [sq_nonneg τ]
          have hB_le : C_tr * h ^ 4 ≤ C_tr * (τ ^ 2 + h ^ 4) :=
            mul_le_mul_of_nonneg_left hh4_le hCtr_pos.le
          have hdtQ_l2 : gridL2Norm h (timeDiff τ (truncErrorQ a L τ M u w) (q + 1)) ^ 2 ≤
              L * C_tr ^ 2 * (τ ^ 2 + h ^ 4) ^ 2 :=
            (gridL2Norm_sq_le_of_gridMaxNorm (B := C_tr * (τ ^ 2 + h ^ 4)) hL fun p ↦
              (hdtQ_bd (q + 1) hq1 p).trans hB_le).trans_eq (by ring)
          have hQavg_l2 : gridL2Norm h (timeAvg (truncErrorQ a L τ M u w) (q + 1)) ^ 2 ≤
              L * C_tr ^ 2 * (τ ^ 2 + h ^ 4) ^ 2 :=
            (gridL2Norm_sq_le_of_gridMaxNorm (B := C_tr * (τ ^ 2 + h ^ 4)) hL fun p ↦ by
              rw [timeAvg_apply, Nat.add_sub_cancel]
              have ha := (hQ_bd (q + 1) hq1_m p).trans hB_le
              have hb := (hQ_bd q hq0_m p).trans hB_le
              linarith only [abs_add_le (truncErrorQ a L τ M u w (q + 1) p)
                (truncErrorQ a L τ M u w q p),
                abs_mul (1 / 2 : ℝ)
                  (truncErrorQ a L τ M u w (q + 1) p + truncErrorQ a L τ M u w q p),
                ha, hb]).trans_eq (by ring)
          have hR_l2 : gridL2Norm h (truncErrorR μ lam a L τ M f u w (q + 1)) ^ 2 ≤
              L * C_tr ^ 2 * (τ ^ 2 + h ^ 4) ^ 2 :=
            (gridL2Norm_sq_le_of_gridMaxNorm (B := C_tr * (τ ^ 2 + h ^ 4)) hL
              (hR_bd (q + 1) hq1)).trans_eq (by ring)
          have herr_mul := mul_le_mul_of_nonneg_left (show
            gridL2Norm h (timeDiff τ (truncErrorQ a L τ M u w) (q + 1)) ^ 2 +
              gridL2Norm h (timeAvg (truncErrorQ a L τ M u w) (q + 1)) ^ 2 +
              gridL2Norm h (truncErrorR μ lam a L τ M f u w (q + 1)) ^ 2 ≤
            3 * L * C_tr ^ 2 * (τ ^ 2 + h ^ 4) ^ 2 by linarith only [hdtQ_l2, hQavg_l2, hR_l2])
            hCerr_pos.le
          have hB_eq : C_err * (3 * L * C_tr ^ 2 * (τ ^ 2 + h ^ 4) ^ 2) =
              B_c * (τ ^ 2 + h ^ 4) ^ 2 := by dsimp [B_c]; ring
          dsimp [G, B_c, R_rate, C_err] at hstep1 herr_mul hB_eq ⊢
          linarith only [hstep1, herr_mul, hB_eq]
        have hnT : (n : ℝ) * τ ≤ T :=
          (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) hτ.le).trans_eq hNT
        have hgr := gronwall_crank_nicolson (G := G) hτ hnT hR_pos
          (by dsimp [B_c]; positivity) hτ_step
          (fun q _ ↦ fullErrorEnergy_nonneg hh (e q) (ρ q)) hstep_le
        have h1 : (3 / 2 : ℝ) * G 0 ≤ (3 / 2 : ℝ) * (G0_c * (τ ^ 2 + h ^ 4) ^ 2) :=
          mul_le_mul_of_nonneg_left hG0_le (by norm_num)
        have h3 := mul_le_mul_of_nonneg_left
          (add_le_add h1 (le_refl (B_c * (τ ^ 2 + h ^ 4) ^ 2 / (2 * R_rate))))
          (Real.exp_pos (6 * R_rate * T)).le
        exact hgr.trans (h3.trans_eq (by dsimp [C_raw]; ring))
  intro l hl
  exact (hG_bound l (Finset.mem_Icc.mp hl).2).trans
    (mul_le_mul_of_nonneg_right hCraw_le_Csq (sq_nonneg _))

/-- Unconditional full-energy convergence of the Step I coarse-grid NCD scheme for the
homogeneous BBMB problem. -/
theorem step1_full_convergence {μ lam L T : ℝ} (hμ : 0 < μ) (hlam : 0 < lam)
    (hL : 0 < L) (hT : 0 < T) {φ : ℝ → ℝ} {u w : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 7 u)
    (hsys : IsBBMBSystemSolution μ lam L T φ u w) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : ℝ) (M : ℕ) [NeZero M] (N_c : ℕ), 0 < N_c →
      ∀ {u_c w_c : ℕ → ZMod M → ℝ}, IsStep1Solution μ lam a L T M N_c φ u_c w_c →
        coarseTimeStep T N_c ^ 2 + spatialStep L M ^ 4 ≤ 1 / C → ∀ q ∈ Finset.Icc 0 N_c,
          fullErrorEnergy (spatialStep L M) (coarseErrorU a L T M N_c u u_c q)
            (coarseErrorW a L T M N_c w w_c q) ≤
            C ^ 2 * (coarseTimeStep T N_c ^ 2 + spatialStep L M ^ 4) ^ 2 := by
  rw [isBBMBSystemSolution_def] at hsys
  obtain ⟨C, hC_pos, hbd⟩ := exists_ncd_convergence_withSource hμ hlam hL hT hu hsys
  refine ⟨C, hC_pos, fun a M _ N_c hNc u_c w_c hstep1 hsmall q hq ↦ ?_⟩
  rw [isStep1Solution_iff, isNCDSolution_iff] at hstep1
  have hncd : IsNCDSolutionWithSource μ lam a L (T / (N_c : ℝ)) M N_c φ
      (fun _ _ ↦ 0) u_c w_c := by
    rw [isNCDSolutionWithSource_iff]; simpa only [coarseTimeStep_apply] using hstep1
  have hres := hbd a M N_c hNc (fun _ _ _ ↦ rfl) hncd
    (by simpa [coarseTimeStep_apply] using hsmall) q hq
  simpa only [coarseErrorU_def, coarseErrorW_def, coarseTimeStep_apply] using hres

/-- Theorem 5.1: fourth-order-in-space, second-order-in-time
discrete $H^1$ convergence of the Step I coarse-grid scheme when $\tau_c^2 + h^4 \le 1 / C$. -/
theorem step1_h1_convergence {μ lam L T : ℝ}
    (hμ : 0 < μ) (hlam : 0 < lam) (hL : 0 < L) (hT : 0 < T)
    {φ : ℝ → ℝ} {u w : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 7 u)
    (hsys : IsBBMBSystemSolution μ lam L T φ u w) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (a : ℝ) (M : ℕ) [NeZero M] (N_c : ℕ), 0 < N_c →
        let τ_c := coarseTimeStep T N_c; let h := spatialStep L M
        ∀ {u_c w_c : ℕ → ZMod M → ℝ},
          IsStep1Solution μ lam a L T M N_c φ u_c w_c → τ_c ^ 2 + h ^ 4 ≤ 1 / C →
          ∀ q ∈ Finset.Icc 0 N_c,
            gridH1Seminorm h (coarseErrorU a L T M N_c u u_c q) ≤ C * (τ_c ^ 2 + h ^ 4) := by
  obtain ⟨C, hC_pos, hbd⟩ := step1_full_convergence hμ hlam hL hT hu hsys
  refine ⟨C, hC_pos, fun a M _ N_c hNc u_c w_c hstep1 hsmall q hq ↦ ?_⟩
  have hh1 := (fullErrorEnergy_norms_le (spatialStep_pos hL M)
    (coarseErrorU a L T M N_c u u_c q) (coarseErrorW a L T M N_c w w_c q)).2.1
  have hsq := Real.sqrt_le_sqrt (hbd a M N_c hNc hstep1 hsmall q hq)
  rw [← mul_pow, Real.sqrt_sq (by positivity)] at hsq
  exact hh1.trans hsq

/-- Unconditional discrete $L^2$ and $L^\infty$ convergence of the Step I coarse-grid scheme
derived from `fullErrorEnergy` without assuming zero spatial mean. -/
theorem step1_l2_max_convergence {μ lam L T : ℝ} (hμ : 0 < μ) (hlam : 0 < lam)
    (hL : 0 < L) (hT : 0 < T) {φ : ℝ → ℝ} {u w : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 7 u)
    (hsys : IsBBMBSystemSolution μ lam L T φ u w) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : ℝ) (M : ℕ) [NeZero M] (N_c : ℕ) (_ : 0 < N_c)
        {u_c w_c : ℕ → ZMod M → ℝ}, IsStep1Solution μ lam a L T M N_c φ u_c w_c →
        coarseTimeStep T N_c ^ 2 + spatialStep L M ^ 4 ≤ 1 / C → ∀ q ∈ Finset.Icc 0 N_c,
          gridL2Norm (spatialStep L M) (coarseErrorU a L T M N_c u u_c q) ≤
              C * (coarseTimeStep T N_c ^ 2 + spatialStep L M ^ 4) ∧
            gridMaxNorm (coarseErrorU a L T M N_c u u_c q) ≤
              C * (coarseTimeStep T N_c ^ 2 + spatialStep L M ^ 4) := by
  obtain ⟨C₀, hC₀_pos, hbd⟩ := step1_full_convergence hμ hlam hL hT hu hsys
  let S_sob : ℝ := 1 / Real.sqrt L + Real.sqrt L / 2
  let C : ℝ := max C₀ (S_sob * C₀)
  refine ⟨C, lt_of_lt_of_le hC₀_pos (le_max_left _ _), fun a M _ N_c hNc u_c w_c hs1 hsm q hq ↦ ?_⟩
  have hsmall0 : coarseTimeStep T N_c ^ 2 + spatialStep L M ^ 4 ≤ 1 / C₀ :=
    hsm.trans (div_le_div_of_nonneg_left zero_le_one hC₀_pos (le_max_left _ _))
  obtain ⟨hl2, hh1, _⟩ := fullErrorEnergy_norms_le (spatialStep_pos hL M)
    (coarseErrorU a L T M N_c u u_c q) (coarseErrorW a L T M N_c w w_c q)
  have hrt : Real.sqrt (fullErrorEnergy (spatialStep L M) (coarseErrorU a L T M N_c u u_c q)
      (coarseErrorW a L T M N_c w w_c q)) ≤
      C₀ * (coarseTimeStep T N_c ^ 2 + spatialStep L M ^ 4) := by
    have hs := Real.sqrt_le_sqrt (hbd a M N_c hNc hs1 hsmall0 q hq)
    rwa [← mul_pow, Real.sqrt_sq (by positivity)] at hs
  have hl2_le := (hl2.trans hrt).trans
    (mul_le_mul_of_nonneg_right (le_max_left C₀ (S_sob * C₀)) (by positivity))
  have hmax_le : gridMaxNorm (coarseErrorU a L T M N_c u u_c q) ≤
      C * (coarseTimeStep T N_c ^ 2 + spatialStep L M ^ 4) := by
    have hsob := gridMaxNorm_le_l2_add_h1 hL (coarseErrorU a L T M N_c u u_c q)
    have h1 := mul_le_mul_of_nonneg_left (hl2.trans hrt) (by positivity : 0 ≤ 1 / Real.sqrt L)
    have h2 := mul_le_mul_of_nonneg_left (hh1.trans hrt) (by positivity : 0 ≤ Real.sqrt L / 2)
    have h3 : S_sob * C₀ * (coarseTimeStep T N_c ^ 2 + spatialStep L M ^ 4) ≤
        C * (coarseTimeStep T N_c ^ 2 + spatialStep L M ^ 4) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    dsimp [S_sob] at h3; linarith only [hsob, h1, h2, h3]
  exact ⟨hl2_le, hmax_le⟩

/-- Corollary 5.1: sharp periodic Poincaré-Sobolev
$L^2$ and $L^\infty$ bounds for zero-mean coarse errors. -/
theorem step1_l2_max_of_sum_eq_zero {L C τ_c : ℝ} (hL : 0 < L) {M : ℕ} [NeZero M]
    {e : ZMod M → ℝ} (hsum : ∑ p : ZMod M, e p = 0)
    (hh1 : gridH1Seminorm (spatialStep L M) e ≤ C * τ_c) :
    gridL2Norm (spatialStep L M) e ≤ (L * C / Real.sqrt 6) * τ_c ∧
      gridMaxNorm e ≤ (C * Real.sqrt L / 2) * τ_c :=
  ⟨((gridL2Norm_le_of_sum_eq_zero hL hsum).trans
    (mul_le_mul_of_nonneg_left hh1 (by positivity))).trans_eq (by ring),
    ((gridMaxNorm_le_of_sum_eq_zero hL hsum).trans
      (mul_le_mul_of_nonneg_left hh1 (by positivity))).trans_eq (by ring)⟩

end Papers.arxiv_2601_00193
