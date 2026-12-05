module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: TaeHo Yoon, Jaewook J. Suh, Edward Duc Hien
   Nguyen, Bicheng Ying, Shiqian Ma, "Toward a Systematic Understanding and Interactive Search
   of Lyapunov-Style Proofs in Optimization", arXiv:2606.26077,
   https://arxiv.org/abs/2606.26077. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.FormalizedPaper.FirmlyNonexpansive
public import PaperLib.Optimization.FirstOrder.ConvexGradient
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Papers.arxiv_2606_26077.Theory

/-!
# Smooth Convex and Minimax Lyapunov Analyses

Formalization under standard Lean axioms of the Lyapunov convergence analyses from
`arXiv:2606.26077` (Yoon, Suh, Nguyen, Ying, and Ma) for `OGM2`/`OGM1`, `OGM-G`, gradient descent
(`GD`), Fast Extragradient (`FEG`), `Dual-FEG`, and convex-concave minimax saddle points on
`WithLp 2 (H₁ × H₂)`.

## Main declarations
- `OGM2` & `OGM1`: `ogmThetaAux`, `ogmTheta`, `ogm2State`, `ogm2X`, `ogm2Y`, `ogm2Z`, `ogm1State`,
  `ogm1X`, `ogm1Y`, `ogm2_z_elimination`, `ogm1_eq_ogm2`, `ogmBasisEta`, `ogmBasisVec`,
  `ogm2Lyapunov`, `ogm2Lyapunov_interior_eq`, `ogm2Lyapunov_last_eq`,
  `ogm2Lyapunov_zero_sub_init_eq`, `ogm2Lyapunov_antitone`, `ogm2_convergence`, `ogm1_convergence`.
- `OGM-G`: `ogmGPsi`, `ogmGState`, `ogmGX`, `ogmGY`, `ogmGZ`, `ogmGOrigState`, `ogmGOrigX`,
  `ogmGOrigY`, `ogmGOrig_eq_ogmG`, `ogmGLyapunov`, `ogmGLyapunov_interior_eq`,
  `ogmGLyapunov_last_eq`, `ogmGLyapunov_zero_eq`, `ogmGLyapunov_zero_le`, `ogmGLyapunov_antitone`,
  `ogmG_terminal_identity`, `ogmG_convergence`, `ogmGOrig_convergence`.
- `GD`: `gdIter`, `gdLambdaStep`, `gdLambdaStar`, `gdAlpha`, `gdSosVec`, `gdLyapunovInit`,
  `gdLyapunov`, `gdLyapunov_step_eq`, `gdLyapunov_zero_sub_init_eq`, `gdLyapunov_zero_le_init`,
  `gdLyapunov_antitone`, `gd_convergence`.
- `FEG`, `Dual-FEG` & Minimax: `monoGap`, `lipGap`, `fegHalf`, `fegIter`, `fegLyapunov`,
  `fegLyapunov_step_eq`, `fegLyapunov_antitone`, `feg_terminal_identity`,
  `feg_full_pep_certificate`, `feg_convergence`, `dualFegState`, `dualFegIter`, `dualFegZ`,
  `dualFegHalf`, `dualFegLyapunov`, `dualFegLyapunov_step_eq`, `dualFegLyapunov_terminal_eq`,
  `dualFeg_full_pep_certificate`, `dualFegLyapunov_antitone`, `dualFeg_convergence`,
  `feg_minimax_convergence`, `dualFeg_minimax_convergence`.

## Source correspondence
- `sections/4_existing_lyapunov_analyses.tex`: `ogm2_convergence`, `ogm1_eq_ogm2`, `ogmBasisVec`,
  `ogm1_convergence`, `ogmGOrig_eq_ogmG`, `ogmG_convergence`, `ogmGOrig_convergence`,
  `feg_full_pep_certificate`, `feg_convergence`, `dualFeg_full_pep_certificate`,
  `dualFeg_convergence`.
- `sections/5_new_lyapunov_analyses.tex`:
  `gdLyapunov_step_eq`, `gd_convergence`.
- `sections/appendix_background.tex`: `feg_minimax_convergence`, `dualFeg_minimax_convergence`.

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2606_26077

open Set
open scoped InnerProductSpace

/-! ### Common Helpers -/
section Helpers

private lemma antitone_nat_le {V : ℕ → ℝ} {N : ℕ} (hstep : ∀ k < N, V (k + 1) ≤ V k)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ N) : V j ≤ V i := by
  induction hij with
  | refl => exact le_rfl
  | @step m _ ih => exact (hstep m (by omega)).trans (ih (by omega))
private lemma antitone_nat {V : ℕ → ℝ} (hstep : ∀ k : ℕ, V (k + 1) ≤ V k)
    {i j : ℕ} (hij : i ≤ j) : V j ≤ V i := by
  induction hij with | refl => exact le_rfl | @step m _ ih => exact (hstep m).trans ih
private lemma norm_sub_smul_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (u b : H) {c : ℝ} (hc : 0 ≤ c) :
    ‖u - c • b‖ ^ 2 = ‖u‖ ^ 2 - 2 * c * ⟪u, b⟫_ℝ + c ^ 2 * ‖b‖ ^ 2 := by
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hc, mul_pow]; ring
private lemma norm_smul_sub_smul_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (a b : H) {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) :
    ‖c • a - d • b‖ ^ 2 = c ^ 2 * ‖a‖ ^ 2 - 2 * (c * d) * ⟪a, b⟫_ℝ + d ^ 2 * ‖b‖ ^ 2 := by
  rw [norm_sub_sq_real, inner_smul_left, inner_smul_right, norm_smul, norm_smul,
    Real.norm_of_nonneg hc, Real.norm_of_nonneg hd]; simp only [conj_trivial]; ring
private lemma cocoercive_descent_min_left_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {L : ℝ} (hL_pos : 0 < L) {f : H → ℝ} {g : H → H}
    (hf : ConvexOn ℝ univ f) (hg : ∀ x, HasGradientAt f (g x) x)
    (hL : ∀ x y : H, ‖g x - g y‖ ≤ L * ‖x - y‖) {x_star : H} (hx_star : IsMinOn f univ x_star)
    (y : H) : f y - f x_star + ⟪g y, x_star - y⟫_ℝ + (1 / (2 * L)) * ‖g y‖ ^ 2 ≤ 0 := by
  have hg0 :=
    (PaperLib.Optimization.FirstOrder.isMinOn_iff_gradient_eq_zero_of_convexOn
      hf hg x_star).mp hx_star
  simpa [hg0, zero_sub, norm_neg] using
    nesterov_cocoercivity_of_convexOn_of_lipschitz hL_pos hg hf hL x_star y
private lemma cocoercive_descent_min_right_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {L : ℝ} (hL_pos : 0 < L) {f : H → ℝ} {g : H → H}
    (hf : ConvexOn ℝ univ f) (hg : ∀ x, HasGradientAt f (g x) x)
    (hL : ∀ x y : H, ‖g x - g y‖ ≤ L * ‖x - y‖) {x_star : H} (hx_star : IsMinOn f univ x_star)
    (x : H) : f x_star - f x + (1 / (2 * L)) * ‖g x‖ ^ 2 ≤ 0 := by
  have hg0 :=
    (PaperLib.Optimization.FirstOrder.isMinOn_iff_gradient_eq_zero_of_convexOn
      hf hg x_star).mp hx_star
  simpa [hg0] using nesterov_cocoercivity_of_convexOn_of_lipschitz hL_pos hg hf hL x x_star
end Helpers

/-! ### Optimized Gradient Method (`OGM2` and `OGM1`) -/
section OGM
/-- Base recursive sequence for the Kim–Fessler optimized gradient method. -/
noncomputable def ogmThetaAux : ℕ → ℝ
  | 0 => 1 | k + 1 => (1 + Real.sqrt (4 * (ogmThetaAux k) ^ 2 + 1)) / 2
/-- Every value of `ogmThetaAux` is at least `1`. -/
theorem one_le_ogmThetaAux (k : ℕ) : 1 ≤ ogmThetaAux k := by
  induction k with
  | zero => simp [ogmThetaAux]
  | succ k _ => dsimp [ogmThetaAux]; have h := Real.sqrt_le_sqrt
                  (by nlinarith [sq_nonneg (ogmThetaAux k)] : 1 ≤ 4 * (ogmThetaAux k) ^ 2 + 1)
                rw [Real.sqrt_one] at h; linarith
/-- Quadratic recurrence `(ogmThetaAux (k + 1))^2 - ogmThetaAux (k + 1) = (ogmThetaAux k)^2`. -/
theorem ogmThetaAux_sq_sub (k : ℕ) :
    (ogmThetaAux (k + 1)) ^ 2 - ogmThetaAux (k + 1) = (ogmThetaAux k) ^ 2 := by
  dsimp [ogmThetaAux]; set s := Real.sqrt (4 * (ogmThetaAux k) ^ 2 + 1)
  have hsq : s ^ 2 = 4 * (ogmThetaAux k) ^ 2 + 1 := Real.sq_sqrt (by positivity)
  linarith [show ((1 + s) / 2) ^ 2 - (1 + s) / 2 = (s ^ 2 - 1) / 4 by ring]
/-- Horizon-aware Kim–Fessler sequence `θ_k` for `N` iterations. -/
noncomputable def ogmTheta (N k : ℕ) : ℝ :=
  if k < N then ogmThetaAux k
  else if k = N then (1 + Real.sqrt (8 * (ogmThetaAux (N - 1)) ^ 2 + 1)) / 2 else 0
/-- Definitional formula for `ogmTheta`. -/
theorem ogmTheta_def (N k : ℕ) : ogmTheta N k = if k < N then ogmThetaAux k
    else if k = N then (1 + Real.sqrt (8 * (ogmThetaAux (N - 1)) ^ 2 + 1)) / 2 else 0 := rfl
/-- For `1 ≤ N`, `ogmTheta N 0 = 1`. -/
@[simp] theorem ogmTheta_zero {N : ℕ} (hN : 1 ≤ N) :
    ogmTheta N 0 = 1 := by simp [ogmTheta, show 0 < N from hN, ogmThetaAux]
/-- For `1 ≤ N` and `k ≤ N`, `1 ≤ ogmTheta N k`. -/
theorem one_le_ogmTheta {N k : ℕ} (hN : 1 ≤ N) (hk : k ≤ N) : 1 ≤ ogmTheta N k := by
  by_cases hlt : k < N
  · simp [ogmTheta, hlt, one_le_ogmThetaAux k]
  · have heq : k = N := le_antisymm hk (not_lt.mp hlt)
    subst heq; simp only [ogmTheta, lt_self_iff_false, ↓reduceIte]
    have h := Real.sqrt_le_sqrt
      (by nlinarith [sq_nonneg (ogmThetaAux (k - 1))] : 1 ≤ 8 * (ogmThetaAux (k - 1)) ^ 2 + 1)
    rw [Real.sqrt_one] at h; linarith
/-- For `1 ≤ N` and `k ≤ N`, `0 < ogmTheta N k`. -/
theorem ogmTheta_pos {N k : ℕ} (hN : 1 ≤ N) (hk : k ≤ N) : 0 < ogmTheta N k :=
  lt_of_lt_of_le zero_lt_one (one_le_ogmTheta hN hk)
/-- Interior quadratic recurrence for `ogmTheta` (`k + 1 < N`). -/
theorem ogmTheta_sq_sub_succ {N k : ℕ} (hk : k + 1 < N) :
    (ogmTheta N (k + 1)) ^ 2 - ogmTheta N (k + 1) = (ogmTheta N k) ^ 2 := by
  simp only [ogmTheta, hk, Nat.lt_of_succ_lt hk, ↓reduceIte]; exact ogmThetaAux_sq_sub k
/-- Terminal quadratic recurrence for `ogmTheta` (`1 ≤ N`). -/
theorem ogmTheta_sq_sub_last {N : ℕ} (hN : 1 ≤ N) :
    (ogmTheta N N) ^ 2 - ogmTheta N N = 2 * (ogmTheta N (N - 1)) ^ 2 := by
  simp only [ogmTheta, lt_self_iff_false, ↓reduceIte, Nat.sub_lt hN zero_lt_one]
  set s := Real.sqrt (8 * (ogmThetaAux (N - 1)) ^ 2 + 1)
  have hsq : s ^ 2 = 8 * (ogmThetaAux (N - 1)) ^ 2 + 1 := Real.sq_sqrt (by positivity)
  linarith [show ((1 + s) / 2) ^ 2 - (1 + s) / 2 = (s ^ 2 - 1) / 4 by ring]

section OGMIterates
variable {H : Type*} [AddCommGroup H] [Module ℝ H]
/-- State trajectory `(x_k, y_k, z_k)` generated by three-sequence `OGM2`. -/
noncomputable def ogm2State (g : H → H) (L : ℝ) (N : ℕ) (x₀ : H) : ℕ → H × H × H
  | 0 => (x₀, x₀, x₀)
  | k + 1 => let s := ogm2State g L N x₀ k; let yNext := s.1 - (1 / L) • g s.1
      let zNext := s.2.2 - ((2 * ogmTheta N k) / L) • g s.1; let θNext := ogmTheta N (k + 1)
      ((1 - 1 / θNext) • yNext + (1 / θNext) • zNext, yNext, zNext)
/-- Primary iterate `x_k` of `OGM2`. -/
noncomputable def ogm2X (g : H → H) (L : ℝ) (N : ℕ) (x₀ : H) (k : ℕ) : H := (ogm2State g L N x₀ k).1
/-- Gradient-step iterate `y_k` of `OGM2`. -/
noncomputable def ogm2Y (g : H → H) (L : ℝ) (N : ℕ) (x₀ : H) (k : ℕ) : H :=
  (ogm2State g L N x₀ k).2.1
/-- Momentum iterate `z_k` of `OGM2`. -/
noncomputable def ogm2Z (g : H → H) (L : ℝ) (N : ℕ) (x₀ : H) (k : ℕ) : H :=
  (ogm2State g L N x₀ k).2.2
/-- Update equation for `ogm2Y` at step `k + 1`. -/
@[simp, grind =] theorem ogm2Y_succ (g : H → H) (L : ℝ) (N : ℕ) (x₀ : H) (k : ℕ) :
    ogm2Y g L N x₀ (k + 1) = ogm2X g L N x₀ k - (1 / L) • g (ogm2X g L N x₀ k) := rfl
/-- Update equation for `ogm2Z` at step `k + 1`. -/
@[simp, grind =] theorem ogm2Z_succ (g : H → H) (L : ℝ) (N : ℕ) (x₀ : H) (k : ℕ) :
    ogm2Z g L N x₀ (k + 1) =
      ogm2Z g L N x₀ k - ((2 * ogmTheta N k) / L) • g (ogm2X g L N x₀ k) := rfl
/-- Update equation for `ogm2X` at step `k + 1`. -/
@[simp, grind =] theorem ogm2X_succ (g : H → H) (L : ℝ) (N : ℕ) (x₀ : H) (k : ℕ) :
    ogm2X g L N x₀ (k + 1) = (1 - 1 / ogmTheta N (k + 1)) • ogm2Y g L N x₀ (k + 1) +
      (1 / ogmTheta N (k + 1)) • ogm2Z g L N x₀ (k + 1) := rfl
/-- Elimination identity expressing `z_{k+1}` in terms of `x_{k+1}`, `x_k`, and `g (x_k)`. -/
theorem ogm2_z_elimination (g : H → H) (L : ℝ) {N k : ℕ} (hN : 1 ≤ N) (hk : k < N) (x₀ : H) :
    ogm2Z g L N x₀ (k + 1) = ogmTheta N (k + 1) • ogm2X g L N x₀ (k + 1) -
      (ogmTheta N (k + 1) - 1) • ogm2X g L N x₀ k +
      ((ogmTheta N (k + 1) - 1) / L) • g (ogm2X g L N x₀ k) := by
  set θ := ogmTheta N (k + 1); have hθ : θ ≠ 0 := (ogmTheta_pos hN hk).ne'
  have hθx : θ • ogm2X g L N x₀ (k + 1) =
      (θ - 1) • ogm2Y g L N x₀ (k + 1) + ogm2Z g L N x₀ (k + 1) := by
    rw [ogm2X_succ, smul_add, smul_smul, smul_smul, show θ * (1 - 1 / θ) = θ - 1 by field_simp,
      mul_one_div_cancel hθ, one_smul]
  rw [ogm2Y_succ g L N x₀ k] at hθx
  rw [show ogm2Z g L N x₀ (k + 1) = θ • ogm2X g L N x₀ (k + 1) -
      (θ - 1) • (ogm2X g L N x₀ k - (1 / L) • g (ogm2X g L N x₀ k)) by rw [hθx]; abel,
    show (θ - 1) / L = (θ - 1) * (1 / L) by ring]; module
/-- State trajectory `(x_k, y_k)` generated by two-sequence `OGM1` from `(x₀, y₀)`. -/
noncomputable def ogm1State (g : H → H) (L : ℝ) (N : ℕ) (x₀ y₀ : H) : ℕ → H × H
  | 0 => (x₀, y₀)
  | k + 1 => let s := ogm1State g L N x₀ y₀ k; let yNext := s.1 - (1 / L) • g s.1
      let θ := ogmTheta N k; let θNext := ogmTheta N (k + 1)
      (yNext + ((θ - 1) / θNext) • (yNext - s.2) + (θ / θNext) • (yNext - s.1), yNext)
/-- Primary iterate `x_k` of `OGM1`. -/
noncomputable def ogm1X (g : H → H) (L : ℝ) (N : ℕ) (x₀ y₀ : H) (k : ℕ) : H :=
  (ogm1State g L N x₀ y₀ k).1
/-- Gradient-step iterate `y_k` of `OGM1`. -/
noncomputable def ogm1Y (g : H → H) (L : ℝ) (N : ℕ) (x₀ y₀ : H) (k : ℕ) : H :=
  (ogm1State g L N x₀ y₀ k).2
/-- Update equation for `ogm1Y` at step `k + 1`. -/
@[simp, grind =] theorem ogm1Y_succ (g : H → H) (L : ℝ) (N : ℕ) (x₀ y₀ : H) (k : ℕ) :
    ogm1Y g L N x₀ y₀ (k + 1) = ogm1X g L N x₀ y₀ k - (1 / L) • g (ogm1X g L N x₀ y₀ k) := rfl
/-- Update equation for `ogm1X` at step `k + 1`. -/
@[simp, grind =] theorem ogm1X_succ (g : H → H) (L : ℝ) (N : ℕ) (x₀ y₀ : H) (k : ℕ) :
    ogm1X g L N x₀ y₀ (k + 1) = ogm1Y g L N x₀ y₀ (k + 1) +
      ((ogmTheta N k - 1) / ogmTheta N (k + 1)) • (ogm1Y g L N x₀ y₀ (k + 1) - ogm1Y g L N x₀ y₀ k)
      + (ogmTheta N k / ogmTheta N (k + 1)) • (ogm1Y g L N x₀ y₀ (k + 1) - ogm1X g L N x₀ y₀ k) :=
  rfl
/-- Equivalence of `OGM1` and `OGM2` iterates for all `k ≤ N` (`1 ≤ N`), independent of `y₀`. -/
theorem ogm1_eq_ogm2 (g : H → H) (L : ℝ) {N : ℕ} (hN : 1 ≤ N) (x₀ y₀ : H) :
    ∀ k ≤ N, ogm1X g L N x₀ y₀ k = ogm2X g L N x₀ k ∧
      (1 ≤ k → ogm1Y g L N x₀ y₀ k = ogm2Y g L N x₀ k) := by
  intro k hk; induction k with
  | zero => exact ⟨rfl, fun h ↦ absurd h (by omega)⟩
  | succ k ih =>
      obtain ⟨ihx, ihy⟩ := ih (Nat.le_of_succ_le hk)
      have hy_eq : ogm1Y g L N x₀ y₀ (k + 1) = ogm2Y g L N x₀ (k + 1) := by
        simp [ogm1Y_succ, ogm2Y_succ, ihx]
      refine ⟨?_, fun _ ↦ hy_eq⟩
      rcases k with _ | k
      · rw [ogm1X_succ, hy_eq, ihx, ogmTheta_zero hN, sub_self, zero_div, zero_smul, add_zero,
          ogm2X_succ, ogm2Z_succ, ogmTheta_zero hN]
        change (x₀ - (1 / L) • g x₀) + (1 / ogmTheta N 1) • ((x₀ - (1 / L) • g x₀) - x₀) =
          (1 - 1 / ogmTheta N 1) • (x₀ - (1 / L) • g x₀) +
            (1 / ogmTheta N 1) • (x₀ - ((2 * 1) / L) • g x₀)
        rw [show (2 * 1 : ℝ) / L = 1 / L + 1 / L by ring]; module
      · rw [ogm1X_succ, hy_eq, ihy (Nat.succ_pos k), ihx, ogm2X_succ, ogm2Z_succ]
        set θ := ogmTheta N (k + 1); set θ1 := ogmTheta N (k + 2); set x1 := ogm2X g L N x₀ (k + 1)
        set y1 := ogm2Y g L N x₀ (k + 1); set y2 := ogm2Y g L N x₀ (k + 2)
        set z1 := ogm2Z g L N x₀ (k + 1)
        have hθ : θ ≠ 0 := (ogmTheta_pos hN (by omega : k + 1 ≤ N)).ne'
        have hz1 : z1 = θ • x1 - (θ - 1) • y1 := by
          have h := congrArg (θ • ·) (ogm2X_succ g L N x₀ k)
          change θ • x1 = θ • ((1 - 1 / θ) • y1 + (1 / θ) • z1) at h
          rw [smul_add, smul_smul, smul_smul, show θ * (1 - 1 / θ) = θ - 1 by field_simp,
            mul_one_div_cancel hθ, one_smul] at h; rw [h]; abel
        have hy2 : (1 / L) • g x1 = x1 - y2 := by
          have h : y2 = x1 - (1 / L) • g x1 := ogm2Y_succ g L N x₀ (k + 1); rw [h]; abel
        change y2 + ((θ - 1) / θ1) • (y2 - y1) + (θ / θ1) • (y2 - x1) =
          (1 - 1 / θ1) • y2 + (1 / θ1) • (z1 - (2 * θ / L) • g x1)
        rw [show (2 * θ / L) • g x1 = (2 * θ) • ((1 / L) • g x1) by rw [smul_smul]; ring_nf,
          hy2, hz1, show (θ - 1) / θ1 = (1 / θ1) * (θ - 1) by ring,
          show θ / θ1 = (1 / θ1) * θ by ring]; module
end OGMIterates

section OGMLyapunov
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
/-- Step-size parameter `η_k = √(2 / L) * (θ_{k+1} / θ_N)` of `OGM1` basis completion. -/
noncomputable def ogmBasisEta (L : ℝ) (N k : ℕ) : ℝ :=
  Real.sqrt (2 / L) * (ogmTheta N (k + 1) / ogmTheta N N)
/-- Basis-completion vector `v_k` recovered from `OGM1` iterates (`k = 0, ..., N - 1`). -/
noncomputable def ogmBasisVec (g : H → H) (L : ℝ) (N : ℕ) (x₀ x_star : H) (k : ℕ) : H :=
  let xk := ogm1X g L N x₀ x₀ k; let xk1 := ogm1X g L N x₀ x₀ (k + 1); let θ1 := ogmTheta N (k + 1)
  Real.sqrt (L / (2 * (ogmTheta N N) ^ 2)) •
    (θ1 • xk1 - (θ1 - 1) • xk + ((θ1 - 1) / L) • g xk - x_star)
/-- The basis-completed vector `ogmBasisVec` equals `√(L / (2 * θ_N^2)) • (z_{k+1} - x_star)`. -/
theorem ogmBasisVec_eq_z_sub (g : H → H) (L : ℝ) {N k : ℕ} (hN : 1 ≤ N) (hk : k < N)
    (x₀ x_star : H) : ogmBasisVec g L N x₀ x_star k =
      Real.sqrt (L / (2 * (ogmTheta N N) ^ 2)) • (ogm2Z g L N x₀ (k + 1) - x_star) := by
  dsimp only [ogmBasisVec]
  rw [(ogm1_eq_ogm2 g L hN x₀ x₀ k hk.le).1, (ogm1_eq_ogm2 g L hN x₀ x₀ (k + 1) hk).1,
    ← ogm2_z_elimination g L hN hk x₀]
/-- Basis-completion update identity `v_{k+1} = v_k - η_k • g (x_{k+1})` for `k + 1 < N`. -/
theorem ogmBasisVec_succ (g : H → H) {L : ℝ} (hL_pos : 0 < L) {N k : ℕ} (hN : 1 ≤ N)
    (hk : k + 1 < N) (x₀ x_star : H) : ogmBasisVec g L N x₀ x_star (k + 1) =
      ogmBasisVec g L N x₀ x_star k - ogmBasisEta L N k • g (ogm1X g L N x₀ x₀ (k + 1)) := by
  rw [ogmBasisVec_eq_z_sub g L hN hk x₀ x_star,
    ogmBasisVec_eq_z_sub g L hN (Nat.lt_of_succ_lt hk) x₀ x_star,
    (ogm1_eq_ogm2 g L hN x₀ x₀ (k + 1) hk.le).1, ogm2Z_succ]
  have hθN_pos : 0 < ogmTheta N N := ogmTheta_pos hN le_rfl; have hL0 : L ≠ 0 := hL_pos.ne'
  have hsc : Real.sqrt (L / (2 * (ogmTheta N N) ^ 2)) * (2 * ogmTheta N (k + 1) / L) =
      ogmBasisEta L N k := by
    dsimp [ogmBasisEta]; rw [show L / (2 * (ogmTheta N N) ^ 2) =
        (2 / L) * (L / (2 * ogmTheta N N)) ^ 2 by field_simp,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]; field_simp
  rw [← hsc, ← smul_smul]; module
/-- Translated Lyapunov function `Ṽ_k` for `OGM2` (and `OGM1`). -/
noncomputable def ogm2Lyapunov (f : H → ℝ) (g : H → H) (L : ℝ) (N : ℕ) (x₀ x_star : H)
    (k : ℕ) : ℝ :=
  if k < N then
    let xk := ogm2X g L N x₀ k; let zk1 := ogm2Z g L N x₀ (k + 1)
    (2 * (ogmTheta N k) ^ 2 / (ogmTheta N N) ^ 2) * (f xk - f x_star) -
      ((ogmTheta N k) ^ 2 / (L * (ogmTheta N N) ^ 2)) * ‖g xk‖ ^ 2 +
      (L / (2 * (ogmTheta N N) ^ 2)) * ‖zk1 - x_star‖ ^ 2
  else let xN := ogm2X g L N x₀ N; let zN := ogm2Z g L N x₀ N
    f xN - f x_star + (L / (2 * (ogmTheta N N) ^ 2)) * ‖zN - x_star - (ogmTheta N N / L) • g xN‖ ^ 2
/-- Value of `ogm2Lyapunov` for interior indices `k < N`. -/
theorem ogm2Lyapunov_lt (f : H → ℝ) (g : H → H) (L : ℝ) {N k : ℕ} (hk : k < N) (x₀ x_star : H) :
    ogm2Lyapunov f g L N x₀ x_star k =
      (2 * (ogmTheta N k) ^ 2 / (ogmTheta N N) ^ 2) * (f (ogm2X g L N x₀ k) - f x_star) -
        ((ogmTheta N k) ^ 2 / (L * (ogmTheta N N) ^ 2)) * ‖g (ogm2X g L N x₀ k)‖ ^ 2 +
        (L / (2 * (ogmTheta N N) ^ 2)) * ‖ogm2Z g L N x₀ (k + 1) - x_star‖ ^ 2 := by
  simp [ogm2Lyapunov, hk]
/-- Terminal value of `ogm2Lyapunov` at `k = N`. -/
theorem ogm2Lyapunov_last (f : H → ℝ) (g : H → H) (L : ℝ) (N : ℕ) (x₀ x_star : H) :
    ogm2Lyapunov f g L N x₀ x_star N = f (ogm2X g L N x₀ N) - f x_star +
      (L / (2 * (ogmTheta N N) ^ 2)) *
        ‖ogm2Z g L N x₀ N - x_star - (ogmTheta N N / L) • g (ogm2X g L N x₀ N)‖ ^ 2 := by
  simp [ogm2Lyapunov]
/-- The `OGM1` basis-completion Lyapunov function recovers `ogm2Lyapunov` identically (`k < N`). -/
theorem ogm2Lyapunov_eq_ogmBasisVec (f : H → ℝ) (g : H → H) {L : ℝ} (hL_pos : 0 < L)
    {N k : ℕ} (hN : 1 ≤ N) (hk : k < N) (x₀ x_star : H) :
    ogm2Lyapunov f g L N x₀ x_star k =
      (2 * (ogmTheta N k) ^ 2 / (ogmTheta N N) ^ 2) * (f (ogm1X g L N x₀ x₀ k) - f x_star) -
        ((ogmTheta N k) ^ 2 / (L * (ogmTheta N N) ^ 2)) * ‖g (ogm1X g L N x₀ x₀ k)‖ ^ 2 +
        ‖ogmBasisVec g L N x₀ x_star k‖ ^ 2 := by
  rw [ogm2Lyapunov_lt f g L hk x₀ x_star, (ogm1_eq_ogm2 g L hN x₀ x₀ k hk.le).1,
    ogmBasisVec_eq_z_sub g L hN hk x₀ x_star, norm_smul, Real.norm_of_nonneg (by positivity),
    mul_pow, Real.sq_sqrt (by positivity)]
private lemma ogm2_inner_relation {L θ c : ℝ} (hθ : θ ≠ 0) (hc : θ * (θ - 1) = c)
    {x0 x1 z1 x_star a b : H} (hx1 : x1 = (1 - 1 / θ) • (x0 - (1 / L) • a) + (1 / θ) • z1) :
    ⟪b, x_star - x1⟫_ℝ =
      (c / (L * θ)) * ⟪a, b⟫_ℝ - ⟪z1 - x_star, b⟫_ℝ - (c / θ) * ⟪b, x0 - x1⟫_ℝ := by
  have hθx1 : θ • x1 = (θ - 1) • (x0 - (1 / L) • a) + z1 := by
    rw [hx1, smul_add, smul_smul, smul_smul, show θ * (1 - 1 / θ) = θ - 1 by field_simp,
      mul_one_div_cancel hθ, one_smul]
  have hmul := congrArg (θ • ·) hθx1
  rw [smul_add, smul_smul, smul_smul, hc, show z1 = (z1 - x_star) + x_star by abel,
    show θ * θ = c + θ by linarith] at hmul
  have hlin : c • (x0 - x1) + θ • (x_star - x1) = (c / L) • a - θ • (z1 - x_star) := by
    rw [show c • (x0 - x1) + θ • (x_star - x1) = c • x0 + θ • x_star - (c + θ) • x1 by module,
      hmul, show c / L = c * (1 / L) by ring]; module
  have hin := congrArg (⟪b, ·⟫_ℝ) hlin; rw [inner_sub_right b ((c / L) • a)] at hin
  simp only [inner_add_right, real_inner_smul_right] at hin
  rw [real_inner_comm a b, real_inner_comm (z1 - x_star) b, div_mul_eq_mul_div] at hin
  field_simp; linarith
/-- Interior step identity for `OGM2` (`k + 1 < N`). -/
theorem ogm2Lyapunov_interior_eq (f : H → ℝ) (g : H → H) {L : ℝ} (hL_pos : 0 < L)
    {N k : ℕ} (hN : 1 ≤ N) (hk : k + 1 < N) (x₀ x_star : H) :
    ogm2Lyapunov f g L N x₀ x_star k = ogm2Lyapunov f g L N x₀ x_star (k + 1) -
      (2 * (ogmTheta N k) ^ 2 / (ogmTheta N N) ^ 2) * (f (ogm2X g L N x₀ (k + 1)) -
        f (ogm2X g L N x₀ k) + ⟪g (ogm2X g L N x₀ (k + 1)), ogm2X g L N x₀ k -
          ogm2X g L N x₀ (k + 1)⟫_ℝ + (1 / (2 * L)) * ‖g (ogm2X g L N x₀ k) -
          g (ogm2X g L N x₀ (k + 1))‖ ^ 2) - (2 * ogmTheta N (k + 1) / (ogmTheta N N) ^ 2) *
        (f (ogm2X g L N x₀ (k + 1)) - f x_star + ⟪g (ogm2X g L N x₀ (k + 1)), x_star -
          ogm2X g L N x₀ (k + 1)⟫_ℝ + (1 / (2 * L)) * ‖g (ogm2X g L N x₀ (k + 1))‖ ^ 2) := by
  have hk0 : k < N := Nat.lt_of_succ_lt hk
  rw [ogm2Lyapunov_lt f g L hk0 x₀ x_star, ogm2Lyapunov_lt f g L hk x₀ x_star]
  set θk := ogmTheta N k; set θ1 := ogmTheta N (k + 1); set Θ := ogmTheta N N
  have hθ1_pos : 0 < θ1 := ogmTheta_pos hN hk0; have hΘ_pos : 0 < Θ := ogmTheta_pos hN le_rfl
  have hθ_rec : θk ^ 2 = θ1 ^ 2 - θ1 := (ogmTheta_sq_sub_succ hk).symm
  have hz2 : ogm2Z g L N x₀ (k + 2) - x_star =
      (ogm2Z g L N x₀ (k + 1) - x_star) - ((2 * θ1) / L) • g (ogm2X g L N x₀ (k + 1)) := by
    rw [ogm2Z_succ]; abel
  have hx1 : ogm2X g L N x₀ (k + 1) = (1 - 1 / θ1) • (ogm2X g L N x₀ k -
      (1 / L) • g (ogm2X g L N x₀ k)) + (1 / θ1) • ogm2Z g L N x₀ (k + 1) := by
    have h := ogm2X_succ g L N x₀ k; rwa [ogm2Y_succ] at h
  have hx_star := ogm2_inner_relation hθ1_pos.ne' (show θ1 * (θ1 - 1) = θk ^ 2 by linarith)
    (x_star := x_star) (b := g (ogm2X g L N x₀ (k + 1))) hx1
  rw [hz2, norm_sub_smul_sq _ _ (by positivity),
    norm_sub_sq_real (g (ogm2X g L N x₀ k)) (g (ogm2X g L N x₀ (k + 1))), hx_star, hθ_rec]
  field_simp [hL_pos.ne', hθ1_pos.ne', hΘ_pos.ne']; ring
/-- Terminal step identity for `OGM2` (`1 ≤ N`). -/
theorem ogm2Lyapunov_last_eq (f : H → ℝ) (g : H → H) {L : ℝ} (hL_pos : 0 < L)
    {N : ℕ} (hN : 1 ≤ N) (x₀ x_star : H) :
    ogm2Lyapunov f g L N x₀ x_star N = ogm2Lyapunov f g L N x₀ x_star (N - 1) +
      (2 * (ogmTheta N (N - 1)) ^ 2 / (ogmTheta N N) ^ 2) * (f (ogm2X g L N x₀ N) -
        f (ogm2X g L N x₀ (N - 1)) + ⟪g (ogm2X g L N x₀ N), ogm2X g L N x₀ (N - 1) -
          ogm2X g L N x₀ N⟫_ℝ + (1 / (2 * L)) * ‖g (ogm2X g L N x₀ (N - 1)) -
          g (ogm2X g L N x₀ N)‖ ^ 2) + (1 / ogmTheta N N) * (f (ogm2X g L N x₀ N) - f x_star +
        ⟪g (ogm2X g L N x₀ N), x_star - ogm2X g L N x₀ N⟫_ℝ +
        (1 / (2 * L)) * ‖g (ogm2X g L N x₀ N)‖ ^ 2) := by
  have hpred : N - 1 < N := Nat.sub_lt hN zero_lt_one; have hsucc := Nat.sub_add_cancel hN
  rw [ogm2Lyapunov_last, ogm2Lyapunov_lt f g L hpred x₀ x_star, hsucc]
  set θ := ogmTheta N (N - 1); set Θ := ogmTheta N N
  have hΘ_pos : 0 < Θ := ogmTheta_pos hN le_rfl
  have hθ_rec : θ ^ 2 = (Θ ^ 2 - Θ) / 2 := by linarith [ogmTheta_sq_sub_last hN]
  have hxN : ogm2X g L N x₀ N = (1 - 1 / Θ) • (ogm2X g L N x₀ (N - 1) -
      (1 / L) • g (ogm2X g L N x₀ (N - 1))) + (1 / Θ) • ogm2Z g L N x₀ N := by
    have h := ogm2X_succ g L N x₀ (N - 1); rwa [ogm2Y_succ, hsucc] at h
  have hx_star := ogm2_inner_relation hΘ_pos.ne' (show Θ * (Θ - 1) = 2 * θ ^ 2 by linarith)
    (x_star := x_star) (b := g (ogm2X g L N x₀ N)) hxN
  rw [norm_sub_smul_sq _ _ (by positivity),
    norm_sub_sq_real (g (ogm2X g L N x₀ (N - 1))) (g (ogm2X g L N x₀ N)), hx_star, hθ_rec]
  field_simp [hL_pos.ne', hΘ_pos.ne']; ring
/-- Initial Lyapunov comparison identity for `OGM2` (`1 ≤ N`). -/
theorem ogm2Lyapunov_zero_sub_init_eq (f : H → ℝ) (g : H → H) {L : ℝ} (hL_pos : 0 < L)
    {N : ℕ} (hN : 1 ≤ N) (x₀ x_star : H) :
    ogm2Lyapunov f g L N x₀ x_star 0 - (L / (2 * (ogmTheta N N) ^ 2)) * ‖x₀ - x_star‖ ^ 2 =
      (2 / (ogmTheta N N) ^ 2) *
        (f x₀ - f x_star + ⟪g x₀, x_star - x₀⟫_ℝ + (1 / (2 * L)) * ‖g x₀‖ ^ 2) := by
  rw [ogm2Lyapunov_lt f g L hN x₀ x_star, ogm2Z_succ, ogmTheta_zero hN]
  rw [show ogm2X g L N x₀ 0 = x₀ from rfl, show ogm2Z g L N x₀ 0 = x₀ from rfl,
    show x₀ - (2 * 1 / L) • g x₀ - x_star = (x₀ - x_star) - (2 / L) • g x₀ by rw [mul_one]; abel,
    norm_sub_smul_sq (x₀ - x_star) (g x₀) (by positivity),
    show ⟪x₀ - x_star, g x₀⟫_ℝ = -⟪g x₀, x_star - x₀⟫_ℝ by
      rw [real_inner_comm, show x₀ - x_star = -(x_star - x₀) by abel, inner_neg_right]]
  field_simp [hL_pos.ne', (ogmTheta_pos hN le_rfl).ne']; ring
section Complete
variable [CompleteSpace H]
/-- Antitonicity of `ogm2Lyapunov` along `0 ≤ i ≤ j ≤ N`. -/
theorem ogm2Lyapunov_antitone {L : ℝ} (hL_pos : 0 < L) {f : H → ℝ} {g : H → H}
    (hf : ConvexOn ℝ univ f) (hg : ∀ x, HasGradientAt f (g x) x)
    (hL : ∀ x y : H, ‖g x - g y‖ ≤ L * ‖x - y‖) {N : ℕ} (hN : 1 ≤ N) (x₀ x_star : H)
    (hx_star : IsMinOn f univ x_star) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ N) :
    ogm2Lyapunov f g L N x₀ x_star j ≤ ogm2Lyapunov f g L N x₀ x_star i := by
  refine antitone_nat_le (fun k hk ↦ ?_) hij hj
  rcases lt_or_eq_of_le (Nat.succ_le_of_lt hk) with hk1 | hk1
  · rw [ogm2Lyapunov_interior_eq f g hL_pos hN hk1 x₀ x_star]
    have h1 := nesterov_cocoercivity_of_convexOn_of_lipschitz hL_pos hg hf hL
      (ogm2X g L N x₀ k) (ogm2X g L N x₀ (k + 1))
    have h2 := cocoercive_descent_min_left_le hL_pos hf hg hL hx_star (ogm2X g L N x₀ (k + 1))
    linarith [mul_nonpos_of_nonneg_of_nonpos
        (by positivity : 0 ≤ 2 * (ogmTheta N k) ^ 2 / (ogmTheta N N) ^ 2) h1,
      mul_nonpos_of_nonneg_of_nonpos
        (div_nonneg (mul_nonneg zero_le_two (ogmTheta_pos hN hk).le)
          (sq_nonneg (ogmTheta N N))) h2]
  · have hk_pred : k = N - 1 := by omega
    subst hk_pred; rw [Nat.sub_add_cancel hN, ogm2Lyapunov_last_eq f g hL_pos hN x₀ x_star]
    have h1 := nesterov_cocoercivity_of_convexOn_of_lipschitz hL_pos hg hf hL
      (ogm2X g L N x₀ (N - 1)) (ogm2X g L N x₀ N)
    have h2 := cocoercive_descent_min_left_le hL_pos hf hg hL hx_star (ogm2X g L N x₀ N)
    linarith [mul_nonpos_of_nonneg_of_nonpos
        (by positivity : 0 ≤ 2 * (ogmTheta N (N - 1)) ^ 2 / (ogmTheta N N) ^ 2) h1,
      mul_nonpos_of_nonneg_of_nonpos (one_div_nonneg.mpr (ogmTheta_pos hN le_rfl).le) h2]
/-- Convergence rate of `OGM2` for smooth convex minimization (`1 ≤ N`). -/
theorem ogm2_convergence {L : ℝ} (hL_pos : 0 < L) {f : H → ℝ} {g : H → H}
    (hf : ConvexOn ℝ univ f) (hg : ∀ x, HasGradientAt f (g x) x)
    (hL : ∀ x y : H, ‖g x - g y‖ ≤ L * ‖x - y‖) {N : ℕ} (hN : 1 ≤ N)
    (x₀ x_star : H) (hx_star : IsMinOn f univ x_star) :
    f (ogm2X g L N x₀ N) - f x_star ≤ (L / (2 * (ogmTheta N N) ^ 2)) * ‖x₀ - x_star‖ ^ 2 := by
  have hlast : f (ogm2X g L N x₀ N) - f x_star ≤ ogm2Lyapunov f g L N x₀ x_star N := by
    rw [ogm2Lyapunov_last]; have : 0 ≤ (L / (2 * (ogmTheta N N) ^ 2)) *
      ‖ogm2Z g L N x₀ N - x_star - (ogmTheta N N / L) • g (ogm2X g L N x₀ N)‖ ^ 2 := by positivity
    linarith
  have hmono := ogm2Lyapunov_antitone hL_pos hf hg hL hN x₀ x_star hx_star (Nat.zero_le N) le_rfl
  have hid := ogm2Lyapunov_zero_sub_init_eq f g hL_pos hN x₀ x_star
  linarith [mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 2 / (ogmTheta N N) ^ 2)
    (cocoercive_descent_min_left_le hL_pos hf hg hL hx_star x₀)]
/-- Convergence rate of `OGM1` for smooth convex minimization (`1 ≤ N`). -/
theorem ogm1_convergence {L : ℝ} (hL_pos : 0 < L) {f : H → ℝ} {g : H → H}
    (hf : ConvexOn ℝ univ f) (hg : ∀ x, HasGradientAt f (g x) x)
    (hL : ∀ x y : H, ‖g x - g y‖ ≤ L * ‖x - y‖) {N : ℕ} (hN : 1 ≤ N)
    (x₀ y₀ x_star : H) (hx_star : IsMinOn f univ x_star) :
    f (ogm1X g L N x₀ y₀ N) - f x_star ≤ (L / (2 * (ogmTheta N N) ^ 2)) * ‖x₀ - x_star‖ ^ 2 := by
  rw [(ogm1_eq_ogm2 g L hN x₀ y₀ N le_rfl).1]
  exact ogm2_convergence hL_pos hf hg hL hN x₀ x_star hx_star
end Complete
end OGMLyapunov
end OGM

/-! ### Optimized Gradient Method for Gradient Norm (`OGM-G`) -/

section OGMG
/-- Reversed Kim–Fessler sequence `ψ_i = θ_{N - i}` for `i = 0, ..., N` and `ψ_{N+1} = 0`. -/
noncomputable def ogmGPsi (N i : ℕ) : ℝ := if i ≤ N then ogmTheta N (N - i) else 0
/-- Definitional formula for `ogmGPsi`. -/
theorem ogmGPsi_def (N i : ℕ) : ogmGPsi N i = if i ≤ N then ogmTheta N (N - i) else 0 := rfl
/-- At `i = N` (`1 ≤ N`), `ogmGPsi N N = 1`. -/
@[simp] theorem ogmGPsi_last {N : ℕ} (hN : 1 ≤ N) : ogmGPsi N N = 1 := by simp [ogmGPsi, hN]
/-- At `i = N + 1`, `ogmGPsi N (N + 1) = 0`. -/
@[simp] theorem ogmGPsi_last_succ (N : ℕ) : ogmGPsi N (N + 1) = 0 := by simp [ogmGPsi]
/-- For `1 ≤ N` and `i ≤ N`, `1 ≤ ogmGPsi N i`. -/
theorem one_le_ogmGPsi {N i : ℕ} (hN : 1 ≤ N) (hi : i ≤ N) : 1 ≤ ogmGPsi N i := by
  simpa [ogmGPsi, hi] using one_le_ogmTheta hN (Nat.sub_le N i)
/-- For `1 ≤ N` and `i ≤ N`, `0 < ogmGPsi N i`. -/
theorem ogmGPsi_pos {N i : ℕ} (hN : 1 ≤ N) (hi : i ≤ N) : 0 < ogmGPsi N i :=
  lt_of_lt_of_le zero_lt_one (one_le_ogmGPsi hN hi)
/-- For `1 ≤ N` and `i ≤ N`, `0 < 2 * ogmGPsi N i - 1`. -/
theorem two_mul_ogmGPsi_sub_one_pos {N i : ℕ} (hN : 1 ≤ N) (hi : i ≤ N) :
    0 < 2 * ogmGPsi N i - 1 := by linarith [one_le_ogmGPsi hN hi]
/-- Initial quadratic recurrence `(ogmGPsi N 0)^2 - ogmGPsi N 0 = 2 * (ogmGPsi N 1)^2`. -/
theorem ogmGPsi_sq_sub_zero {N : ℕ} (hN : 1 ≤ N) :
    (ogmGPsi N 0) ^ 2 - ogmGPsi N 0 = 2 * (ogmGPsi N 1) ^ 2 := by
  simpa [ogmGPsi, Nat.zero_le, hN] using ogmTheta_sq_sub_last hN
/-- Stepwise quadratic recurrence `(ogmGPsi N i)^2 - ogmGPsi N i = (ogmGPsi N (i + 1))^2`. -/
theorem ogmGPsi_sq_sub_succ {N i : ℕ} (hN : 1 ≤ N) (hi1 : 1 ≤ i) (hiN : i ≤ N) :
    (ogmGPsi N i) ^ 2 - ogmGPsi N i = (ogmGPsi N (i + 1)) ^ 2 := by
  rcases eq_or_lt_of_le hiN with rfl | hlt
  · simp [ogmGPsi_last hN, ogmGPsi_last_succ]
  · simpa [ogmGPsi, hiN, hlt, (by omega : N - i = N - (i + 1) + 1)] using
      ogmTheta_sq_sub_succ (by omega : N - (i + 1) + 1 < N)
/-- Rational identity `1 - (ψ_{i+1} / ψ_i)^4 = (2 ψ_i - 1) / ψ_i^2` for `1 ≤ i ≤ N`. -/
theorem ogmGPsi_one_sub_ratio_pow_four {N i : ℕ} (hN : 1 ≤ N) (hi1 : 1 ≤ i) (hiN : i ≤ N) :
    1 - (ogmGPsi N (i + 1) / ogmGPsi N i) ^ 4 = (2 * ogmGPsi N i - 1) / (ogmGPsi N i) ^ 2 := by
  rw [div_pow, show (ogmGPsi N (i + 1)) ^ 4 = ((ogmGPsi N (i + 1)) ^ 2) ^ 2 by ring,
    (ogmGPsi_sq_sub_succ hN hi1 hiN).symm]
  field_simp [(ogmGPsi_pos hN hiN).ne']; ring
section OGMGIterates
variable {H : Type*} [AddCommGroup H] [Module ℝ H]
/-- State trajectory `(x_k, y_k, z_{k+1})` generated by three-sequence `OGM-G`. -/
noncomputable def ogmGState (g : H → H) (L : ℝ) (N : ℕ) (x₀ : H) : ℕ → H × H × H
  | 0 => (x₀, x₀, x₀ - ((ogmGPsi N 0 + 1) / (2 * L)) • g x₀)
  | k + 1 => let s := ogmGState g L N x₀ k; let y1 := s.1 - (1 / L) • g s.1
      let r := (ogmGPsi N (k + 2) / ogmGPsi N (k + 1)) ^ 4; let x1 := r • y1 + (1 - r) • s.2.2
      (x1, y1, s.2.2 - (ogmGPsi N (k + 1) / L) • g x1)
/-- Primary iterate `x_k` of `OGM-G`. -/
noncomputable def ogmGX (g : H → H) (L : ℝ) (N : ℕ) (x₀ : H) (k : ℕ) : H := (ogmGState g L N x₀ k).1
/-- Gradient-step iterate `y_k` of `OGM-G`. -/
noncomputable def ogmGY (g : H → H) (L : ℝ) (N : ℕ) (x₀ : H) (k : ℕ) : H :=
  (ogmGState g L N x₀ k).2.1
/-- Momentum iterate `z_k` of `OGM-G`. -/
noncomputable def ogmGZ (g : H → H) (L : ℝ) (N : ℕ) (x₀ : H) : ℕ → H
  | 0 => x₀ | k + 1 => (ogmGState g L N x₀ k).2.2
/-- Initial `z`-iterate of `OGM-G` at `1`. -/
@[simp, grind =] theorem ogmGZ_one (g : H → H) (L : ℝ) (N : ℕ) (x₀ : H) :
    ogmGZ g L N x₀ 1 = x₀ - ((ogmGPsi N 0 + 1) / (2 * L)) • g x₀ := rfl
/-- Update equation for `ogmGY` at `k + 1`. -/
@[simp, grind =] theorem ogmGY_succ (g : H → H) (L : ℝ) (N : ℕ) (x₀ : H) (k : ℕ) :
    ogmGY g L N x₀ (k + 1) = ogmGX g L N x₀ k - (1 / L) • g (ogmGX g L N x₀ k) := rfl
/-- Update equation for `ogmGX` at `k + 1`. -/
@[simp, grind =] theorem ogmGX_succ (g : H → H) (L : ℝ) (N : ℕ) (x₀ : H) (k : ℕ) :
    ogmGX g L N x₀ (k + 1) =
      (ogmGPsi N (k + 2) / ogmGPsi N (k + 1)) ^ 4 • ogmGY g L N x₀ (k + 1) +
        (1 - (ogmGPsi N (k + 2) / ogmGPsi N (k + 1)) ^ 4) • ogmGZ g L N x₀ (k + 1) := rfl
/-- Update equation for `ogmGZ` at `k + 2`. -/
@[simp, grind =] theorem ogmGZ_succ_succ (g : H → H) (L : ℝ) (N : ℕ) (x₀ : H) (k : ℕ) :
    ogmGZ g L N x₀ (k + 2) =
      ogmGZ g L N x₀ (k + 1) - (ogmGPsi N (k + 1) / L) • g (ogmGX g L N x₀ (k + 1)) := rfl
/-- At `k = N` (`1 ≤ N`), `x_N = z_N`. -/
theorem ogmGX_last_eq_z (g : H → H) (L : ℝ) {N : ℕ} (hN : 1 ≤ N) (x₀ : H) :
    ogmGX g L N x₀ N = ogmGZ g L N x₀ N := by
  have hsucc : N - 1 + 1 = N := Nat.sub_add_cancel hN; nth_rw 2 [← hsucc]
  rw [ogmGX_succ, show N - 1 + 2 = N + 1 by omega, ogmGPsi_last_succ, zero_div,
    zero_pow (by decide : 4 ≠ 0), zero_smul, sub_zero, one_smul, zero_add, hsucc]
/-- At `k = N + 1` (`1 ≤ N`), `z_{N+1} = x_N - (1 / L) • g (x_N)`. -/
theorem ogmGZ_last_succ (g : H → H) (L : ℝ) {N : ℕ} (hN : 1 ≤ N) (x₀ : H) :
    ogmGZ g L N x₀ (N + 1) = ogmGX g L N x₀ N - (1 / L) • g (ogmGX g L N x₀ N) := by
  rw [show N + 1 = N - 1 + 2 by omega, ogmGZ_succ_succ, Nat.sub_add_cancel hN, ogmGPsi_last hN,
    ogmGX_last_eq_z g L hN x₀]
/-- State trajectory `(x_k, y_k)` of the original two-sequence `OGM-G` formulation (`y₀ = x₀`). -/
noncomputable def ogmGOrigState (g : H → H) (L : ℝ) (N : ℕ) (x₀ : H) : ℕ → H × H
  | 0 => (x₀, x₀)
  | k + 1 => let s := ogmGOrigState g L N x₀ k; let y1 := s.1 - (1 / L) • g s.1
      let ψ := ogmGPsi N k; let ψ1 := ogmGPsi N (k + 1)
      (y1 + ((ψ - 1) * (2 * ψ1 - 1) / (ψ * (2 * ψ - 1))) • (y1 - s.2) +
        ((2 * ψ1 - 1) / (2 * ψ - 1)) • (y1 - s.1), y1)
/-- Primary iterate `x_k` of the two-sequence `OGM-G` formulation. -/
noncomputable def ogmGOrigX (g : H → H) (L : ℝ) (N : ℕ) (x₀ : H) (k : ℕ) : H :=
  (ogmGOrigState g L N x₀ k).1
/-- Gradient-step iterate `y_k` of the two-sequence `OGM-G` formulation. -/
noncomputable def ogmGOrigY (g : H → H) (L : ℝ) (N : ℕ) (x₀ : H) (k : ℕ) : H :=
  (ogmGOrigState g L N x₀ k).2
/-- Equivalence between two-sequence and three-sequence `OGM-G` for `k ≤ N` (`1 ≤ N`). -/
theorem ogmGOrig_eq_ogmG (g : H → H) (L : ℝ) {N : ℕ} (hN : 1 ≤ N) (x₀ : H) :
    ∀ k ≤ N, ogmGOrigX g L N x₀ k = ogmGX g L N x₀ k ∧
      ogmGOrigY g L N x₀ k = ogmGY g L N x₀ k := by
  intro k hk; induction k with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
      obtain ⟨ihx, ihy⟩ := ih (Nat.le_of_succ_le hk)
      have hy_eq : ogmGOrigY g L N x₀ (k + 1) = ogmGY g L N x₀ (k + 1) := by
        change (ogmGOrigState g L N x₀ k).1 - (1 / L) • g (ogmGOrigState g L N x₀ k).1 = _
        have hx : (ogmGOrigState g L N x₀ k).1 = ogmGX g L N x₀ k := ihx; rw [hx, ogmGY_succ]
      refine ⟨?_, hy_eq⟩
      unfold ogmGOrigX at ihx ⊢; unfold ogmGOrigY at ihy
      unfold ogmGOrigState; dsimp only; rw [ihx, ihy]
      rcases k with _ | k
      · rw [ogmGX_succ, ogmGY_succ, ogmGZ_one]
        change (x₀ - (1 / L) • g x₀) + _ • ((x₀ - (1 / L) • g x₀) - x₀) +
          _ • ((x₀ - (1 / L) • g x₀) - x₀) = _
        set y1 := x₀ - (1 / L) • g x₀; set ψ0 := ogmGPsi N 0; set ψ1 := ogmGPsi N 1
        have hψ0 : 0 < ψ0 := ogmGPsi_pos hN (Nat.zero_le N); have hψ1 : 0 < ψ1 := ogmGPsi_pos hN hN
        have h2ψ0 : 0 < 2 * ψ0 - 1 := two_mul_ogmGPsi_sub_one_pos hN (Nat.zero_le N)
        have hrec0 : ψ0 ^ 2 - ψ0 = 2 * ψ1 ^ 2 := ogmGPsi_sq_sub_zero hN
        have hgx0 : ((ψ0 + 1) / (2 * L)) • g x₀ = ((ψ0 + 1) / 2) • (x₀ - y1) := by
          rw [show x₀ - y1 = (1 / L) • g x₀ by dsimp [y1]; abel, smul_smul]; ring_nf
        have hc_lhs : (ψ0 - 1) * (2 * ψ1 - 1) / (ψ0 * (2 * ψ0 - 1)) +
            (2 * ψ1 - 1) / (2 * ψ0 - 1) = (2 * ψ1 - 1) / ψ0 := by
          rw [div_add_div _ _ (mul_ne_zero hψ0.ne' h2ψ0.ne') h2ψ0.ne',
            div_eq_div_iff (mul_ne_zero (mul_ne_zero hψ0.ne' h2ψ0.ne') h2ψ0.ne') hψ0.ne']; ring
        have hc_rhs : ((2 * ψ1 - 1) / ψ1 ^ 2) * ((ψ0 - 1) / 2) = (2 * ψ1 - 1) / ψ0 := by
          field_simp [hψ1.ne', hψ0.ne']; rw [← hrec0]; ring
        rw [show ogmGX g L N x₀ 0 = x₀ from rfl, hgx0,
          show (ogmGPsi N (0 + 2) / ogmGPsi N (0 + 1)) ^ 4 = 1 - (2 * ψ1 - 1) / ψ1 ^ 2 by
            linarith [ogmGPsi_one_sub_ratio_pow_four hN le_rfl hN], sub_sub_cancel,
          show y1 + ((ψ0 - 1) * (2 * ψ1 - 1) / (ψ0 * (2 * ψ0 - 1))) • (y1 - x₀) +
            ((2 * ψ1 - 1) / (2 * ψ0 - 1)) • (y1 - x₀) = y1 + ((ψ0 - 1) * (2 * ψ1 - 1) /
              (ψ0 * (2 * ψ0 - 1)) + (2 * ψ1 - 1) / (2 * ψ0 - 1)) • (y1 - x₀) by module,
          hc_lhs, ← hc_rhs]; module
      · have hk1 : k + 1 ≤ N := Nat.le_of_succ_le hk; have hk2 : k + 2 ≤ N := hk
        set ψ := ogmGPsi N (k + 1); set ψ1 := ogmGPsi N (k + 2); set ψ2 := ogmGPsi N (k + 3)
        set x := ogmGX g L N x₀ (k + 1); set y := ogmGY g L N x₀ (k + 1)
        set z := ogmGZ g L N x₀ (k + 1); set y1 := x - (1 / L) • g x
        have hψ : 0 < ψ := ogmGPsi_pos hN hk1; have hψ1 : 0 < ψ1 := ogmGPsi_pos hN hk2
        have h2ψ : 0 < 2 * ψ - 1 := two_mul_ogmGPsi_sub_one_pos hN hk1
        have hrec : ψ ^ 2 - ψ = ψ1 ^ 2 := ogmGPsi_sq_sub_succ hN (Nat.succ_pos k) hk1
        have hr := ogmGPsi_one_sub_ratio_pow_four hN (Nat.succ_pos k) hk1
        have hr1 := ogmGPsi_one_sub_ratio_pow_four hN (Nat.succ_pos (k + 1)) hk2
        have hz_eq : z = y + (ψ ^ 2 / (2 * ψ - 1)) • (x - y) := by
          have hx_eq : x = (ψ1 / ψ) ^ 4 • y + (1 - (ψ1 / ψ) ^ 4) • z := ogmGX_succ g L N x₀ k
          have hmul := congrArg ((ψ ^ 2 / (2 * ψ - 1)) • ·)
            (show x - y = ((2 * ψ - 1) / ψ ^ 2) • (z - y) by rw [← hr, hx_eq]; module)
          rw [smul_smul, div_mul_div_cancel₀ h2ψ.ne', div_self (pow_ne_zero 2 hψ.ne'),
            one_smul] at hmul; rw [hmul]; abel
        have hz2 : ogmGZ g L N x₀ (k + 2) = z - ψ • (x - y1) := by
          have h : (ψ / L) • g x = ψ • (x - y1) := by
            rw [show x - y1 = (1 / L) • g x by dsimp [y1]; abel, smul_smul]; ring_nf
          rw [ogmGZ_succ_succ]; exact congrArg (z - ·) h
        have ha : ((2 * ψ1 - 1) / ψ1 ^ 2) * (ψ ^ 2 / (2 * ψ - 1) - 1) =
            (ψ - 1) * (2 * ψ1 - 1) / (ψ * (2 * ψ - 1)) := by
          field_simp [hψ.ne', hψ1.ne', h2ψ.ne']; rw [← hrec]; ring
        have hb : ((2 * ψ1 - 1) / ψ1 ^ 2) * (ψ - ψ ^ 2 / (2 * ψ - 1)) =
            (2 * ψ1 - 1) / (2 * ψ - 1) := by
          field_simp [hψ1.ne', h2ψ.ne']; rw [← hrec]; ring
        rw [ogmGX_succ, show ogmGY g L N x₀ (k + 2) = y1 from rfl,
          show ogmGPsi N (k + 1 + 2) / ogmGPsi N (k + 1 + 1) = ψ2 / ψ1 from rfl,
          show (ψ2 / ψ1) ^ 4 = 1 - (2 * ψ1 - 1) / ψ1 ^ 2 by linarith [hr1],
          sub_sub_cancel, hz2, hz_eq, ← ha, ← hb]; module
end OGMGIterates

section OGMGLyapunov
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
/-- Translated Lyapunov function `Ṽ_k` for `OGM-G` (`k < N` and `k = N`). -/
noncomputable def ogmGLyapunov (f : H → ℝ) (g : H → H) (L : ℝ) (N : ℕ) (x₀ : H) (k : ℕ) : ℝ :=
  let ψ0 := ogmGPsi N 0; let xN := ogmGX g L N x₀ N
  if k < N then
    let ψ1 := ogmGPsi N (k + 1); let xk := ogmGX g L N x₀ k
    let xk1 := ogmGX g L N x₀ (k + 1); let yk1 := ogmGY g L N x₀ (k + 1)
    let zk1 := ogmGZ g L N x₀ (k + 1); let zN1 := ogmGZ g L N x₀ (N + 1)
    (1 / ψ1 ^ 2) * (f xk - f xN) - (1 / (2 * L * ψ1 ^ 2)) * ‖g xk‖ ^ 2 +
      ((ψ0 ^ 2 - 2 * ψ1 ^ 2) / (2 * L * ψ0 ^ 2 * ψ1 ^ 2)) * ‖g xN‖ ^ 2 +
      (L / (ψ1 ^ 2 * (2 * ψ1 - 1))) * ⟪xk1 - yk1, zk1 - zN1⟫_ℝ
  else ((ψ0 ^ 2 - 1) / (L * ψ0 ^ 2)) * ‖g xN‖ ^ 2
/-- Value of `ogmGLyapunov` for interior indices `k < N`. -/
theorem ogmGLyapunov_lt (f : H → ℝ) (g : H → H) (L : ℝ) {N k : ℕ} (hk : k < N) (x₀ : H) :
    ogmGLyapunov f g L N x₀ k =
      (1 / (ogmGPsi N (k + 1)) ^ 2) * (f (ogmGX g L N x₀ k) - f (ogmGX g L N x₀ N)) -
        (1 / (2 * L * (ogmGPsi N (k + 1)) ^ 2)) * ‖g (ogmGX g L N x₀ k)‖ ^ 2 +
        (((ogmGPsi N 0) ^ 2 - 2 * (ogmGPsi N (k + 1)) ^ 2) /
          (2 * L * (ogmGPsi N 0) ^ 2 * (ogmGPsi N (k + 1)) ^ 2)) * ‖g (ogmGX g L N x₀ N)‖ ^ 2 +
        (L / ((ogmGPsi N (k + 1)) ^ 2 * (2 * ogmGPsi N (k + 1) - 1))) *
          ⟪ogmGX g L N x₀ (k + 1) - ogmGY g L N x₀ (k + 1),
            ogmGZ g L N x₀ (k + 1) - ogmGZ g L N x₀ (N + 1)⟫_ℝ := by simp [ogmGLyapunov, hk]
/-- Terminal value of `ogmGLyapunov` at `k = N`. -/
theorem ogmGLyapunov_last (f : H → ℝ) (g : H → H) (L : ℝ) (N : ℕ) (x₀ : H) :
    ogmGLyapunov f g L N x₀ N =
      (((ogmGPsi N 0) ^ 2 - 1) / (L * (ogmGPsi N 0) ^ 2)) * ‖g (ogmGX g L N x₀ N)‖ ^ 2 := by
  simp [ogmGLyapunov]
/-- Interior step identity for `OGM-G` (`k + 1 < N`). -/
theorem ogmGLyapunov_interior_eq (f : H → ℝ) (g : H → H) {L : ℝ} (hL_pos : 0 < L)
    {N k : ℕ} (hN : 1 ≤ N) (hk : k + 1 < N) (x₀ : H) :
    ogmGLyapunov f g L N x₀ (k + 1) - ogmGLyapunov f g L N x₀ k =
      (1 / (ogmGPsi N (k + 1)) ^ 2) * (f (ogmGX g L N x₀ (k + 1)) - f (ogmGX g L N x₀ k) +
        ⟪g (ogmGX g L N x₀ (k + 1)), ogmGX g L N x₀ k - ogmGX g L N x₀ (k + 1)⟫_ℝ +
        (1 / (2 * L)) * ‖g (ogmGX g L N x₀ k) - g (ogmGX g L N x₀ (k + 1))‖ ^ 2) +
      (1 / (ogmGPsi N (k + 2)) ^ 2 - 1 / (ogmGPsi N (k + 1)) ^ 2) *
        (f (ogmGX g L N x₀ (k + 1)) - f (ogmGX g L N x₀ N) +
          ⟪g (ogmGX g L N x₀ (k + 1)), ogmGX g L N x₀ N - ogmGX g L N x₀ (k + 1)⟫_ℝ +
          (1 / (2 * L)) * ‖g (ogmGX g L N x₀ (k + 1)) - g (ogmGX g L N x₀ N)‖ ^ 2) := by
  have hk0 : k < N := Nat.lt_of_succ_lt hk
  rw [ogmGLyapunov_lt f g L hk x₀, ogmGLyapunov_lt f g L hk0 x₀]
  set a := ogmGPsi N (k + 1); set b := ogmGPsi N (k + 2); set c := ogmGPsi N (k + 3)
  set ψ0 := ogmGPsi N 0; set xk := ogmGX g L N x₀ k; set xk1 := ogmGX g L N x₀ (k + 1)
  set xk2 := ogmGX g L N x₀ (k + 2); set xN := ogmGX g L N x₀ N; set yk1 := ogmGY g L N x₀ (k + 1)
  set yk2 := ogmGY g L N x₀ (k + 2); set zk1 := ogmGZ g L N x₀ (k + 1)
  set zk2 := ogmGZ g L N x₀ (k + 2); set zN1 := ogmGZ g L N x₀ (N + 1)
  set gk := g xk; set gk1 := g xk1; set gN := g xN; set u := zk1 - yk1; set w := zk1 - zN1
  have ha : 0 < a := ogmGPsi_pos hN hk.le; have hb : 0 < b := ogmGPsi_pos hN hk
  have hψ0 : 0 < ψ0 := ogmGPsi_pos hN (Nat.zero_le N)
  have h2a : 0 < 2 * a - 1 := two_mul_ogmGPsi_sub_one_pos hN hk.le
  have h2b : 0 < 2 * b - 1 := two_mul_ogmGPsi_sub_one_pos hN hk
  have hb2 : b ^ 2 = a ^ 2 - a := (ogmGPsi_sq_sub_succ hN (Nat.succ_pos k) hk.le).symm
  have hra := ogmGPsi_one_sub_ratio_pow_four hN (Nat.succ_pos k) hk.le
  have hrb := ogmGPsi_one_sub_ratio_pow_four hN (Nat.succ_pos (k + 1)) hk
  have hx1 : xk1 = (b / a) ^ 4 • yk1 + (1 - (b / a) ^ 4) • zk1 := ogmGX_succ g L N x₀ k
  have hxy1 : xk1 - yk1 = ((2 * a - 1) / a ^ 2) • u := by rw [← hra, hx1]; dsimp [u]; module
  have hzx1 : zk1 - xk1 = (b / a) ^ 4 • u := by rw [hx1]; dsimp [u]; module
  have hxy2 : xk2 - yk2 = ((2 * b - 1) / b ^ 2) • ((b / a) ^ 4 • u - ((a - 1) / L) • gk1) := by
    have hx : xk2 = (c / b) ^ 4 • yk2 + (1 - (c / b) ^ 4) • zk2 := ogmGX_succ g L N x₀ (k + 1)
    have hy2 : yk2 = xk1 - (1 / L) • gk1 := ogmGY_succ g L N x₀ (k + 1)
    have hz2 : zk2 = zk1 - (a / L) • gk1 := ogmGZ_succ_succ g L N x₀ k
    rw [← hrb, hx, show (c / b) ^ 4 • yk2 + (1 - (c / b) ^ 4) • zk2 - yk2 =
        (1 - (c / b) ^ 4) • (zk2 - yk2) by module, hy2, hz2, show zk1 - (a / L) • gk1 -
        (xk1 - (1 / L) • gk1) = (zk1 - xk1) - (a / L - 1 / L) • gk1 by module, hzx1,
      show (a - 1) / L = a / L - 1 / L by ring]
  have hw2 : zk2 - zN1 = w - (a / L) • gk1 := by
    have hz2 : zk2 = zk1 - (a / L) • gk1 := ogmGZ_succ_succ g L N x₀ k; rw [hz2]; dsimp [w]; abel
  have hin_cur : (L / (a ^ 2 * (2 * a - 1))) * ⟪xk1 - yk1, zk1 - zN1⟫_ℝ =
      (L / a ^ 4) * ⟪u, w⟫_ℝ := by
    rw [hxy1, real_inner_smul_left, ← mul_assoc]; congr 1
    rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 ha.ne') h2a.ne')
      (pow_ne_zero 2 ha.ne')) (pow_ne_zero 4 ha.ne')]; ring
  have hin_next : (L / (b ^ 2 * (2 * b - 1))) * ⟪xk2 - yk2, zk2 - zN1⟫_ℝ =
      (L / a ^ 4) * ⟪u, w⟫_ℝ - (a / a ^ 4) * ⟪u, gk1⟫_ℝ -
        ((a - 1) / b ^ 4) * ⟪gk1, w⟫_ℝ + (a * (a - 1) / (L * b ^ 4)) * ‖gk1‖ ^ 2 := by
    rw [hxy2, hw2]; simp only [inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_self_eq_norm_sq]
    have hkill : (L / (b ^ 2 * (2 * b - 1))) * ((2 * b - 1) / b ^ 2) = L / b ^ 4 := by
      rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hb.ne')
        h2b.ne') (pow_ne_zero 2 hb.ne')) (pow_ne_zero 4 hb.ne')]; ring
    have hLHS : ∀ x y z : ℝ, (L / (b ^ 2 * (2 * b - 1))) *
        ((2 * b - 1) / b ^ 2 * x - z * ((2 * b - 1) / b ^ 2 * y)) = (L / b ^ 4) * (x - z * y) :=
      fun x y z ↦ by rw [show (2 * b - 1) / b ^ 2 * x - z * ((2 * b - 1) / b ^ 2 * y) =
        ((2 * b - 1) / b ^ 2) * (x - z * y) by ring, ← mul_assoc, hkill]
    rw [hLHS]; field_simp [ha.ne', hb.ne', hL_pos.ne']; ring
  have hkx_in : ⟪gk1, xk - xk1⟫_ℝ = (1 / L) * ⟪gk, gk1⟫_ℝ - ((2 * a - 1) / a ^ 2) * ⟪u, gk1⟫_ℝ := by
    have hy1 : yk1 = xk - (1 / L) • gk := ogmGY_succ g L N x₀ k
    rw [show xk - xk1 = (1 / L) • gk - (xk1 - yk1) by rw [hy1]; abel, inner_sub_right,
      real_inner_smul_right, real_inner_comm gk gk1, hxy1, real_inner_smul_right,
      real_inner_comm u gk1]
  have hNx_in : ⟪gk1, xN - xk1⟫_ℝ =
      (1 / L) * ⟪gk1, gN⟫_ℝ - ⟪gk1, w⟫_ℝ + (b / a) ^ 4 * ⟪u, gk1⟫_ℝ := by
    have hzN : zN1 = xN - (1 / L) • gN := ogmGZ_last_succ g L hN x₀
    rw [show xN - xk1 = (1 / L) • gN - w + (zk1 - xk1) by dsimp [w]; rw [hzN]; abel,
      inner_add_right, inner_sub_right, real_inner_smul_right, hzx1, real_inner_smul_right,
      real_inner_comm u gk1]
  rw [hin_cur, hin_next, hkx_in, hNx_in, norm_sub_sq_real gk gk1, norm_sub_sq_real gk1 gN]
  field_simp [ha.ne', hb.ne', hψ0.ne', hL_pos.ne']; ring_nf
  simp only [show b ^ 8 = (b ^ 2) ^ 4 by ring, show b ^ 6 = (b ^ 2) ^ 3 by ring,
    show b ^ 4 = (b ^ 2) ^ 2 by ring, hb2]; ring
/-- Last-step identity for `OGM-G` (`1 ≤ N`). -/
theorem ogmGLyapunov_last_eq (f : H → ℝ) (g : H → H) {L : ℝ} (hL_pos : 0 < L)
    {N : ℕ} (hN : 1 ≤ N) (x₀ : H) :
    ogmGLyapunov f g L N x₀ N = ogmGLyapunov f g L N x₀ (N - 1) + (1 / (ogmGPsi N N) ^ 2) *
      (f (ogmGX g L N x₀ N) - f (ogmGX g L N x₀ (N - 1)) +
        ⟪g (ogmGX g L N x₀ N), ogmGX g L N x₀ (N - 1) - ogmGX g L N x₀ N⟫_ℝ +
        (1 / (2 * L)) * ‖g (ogmGX g L N x₀ (N - 1)) - g (ogmGX g L N x₀ N)‖ ^ 2) := by
  have hpred : N - 1 < N := Nat.sub_lt hN zero_lt_one
  have hsucc : N - 1 + 1 = N := Nat.sub_add_cancel hN
  have hyN : ogmGY g L N x₀ N = ogmGX g L N x₀ (N - 1) - (1 / L) • g (ogmGX g L N x₀ (N - 1)) := by
    nth_rw 2 [← hsucc]; rw [ogmGY_succ]
  rw [ogmGLyapunov_last, ogmGLyapunov_lt f g L hpred x₀, hsucc, ogmGPsi_last hN,
    ogmGZ_last_succ g L hN x₀, ogmGX_last_eq_z g L hN x₀, hyN, ← ogmGX_last_eq_z g L hN x₀,
    show ogmGX g L N x₀ N - (ogmGX g L N x₀ N - (1 / L) • g (ogmGX g L N x₀ N)) =
      (1 / L) • g (ogmGX g L N x₀ N) by abel,
    show ogmGX g L N x₀ N - (ogmGX g L N x₀ (N - 1) - (1 / L) • g (ogmGX g L N x₀ (N - 1))) =
      -(ogmGX g L N x₀ (N - 1) - ogmGX g L N x₀ N) + (1 / L) • g (ogmGX g L N x₀ (N - 1)) by abel,
    inner_add_left, inner_neg_left, real_inner_smul_left, real_inner_smul_right,
    real_inner_smul_right, real_inner_comm (g (ogmGX g L N x₀ N))
      (ogmGX g L N x₀ (N - 1) - ogmGX g L N x₀ N), norm_sub_sq_real]
  field_simp [hL_pos.ne', (ogmGPsi_pos hN (Nat.zero_le N)).ne']; ring
/-- Initial comparison identity for `OGM-G` (`1 ≤ N`). -/
theorem ogmGLyapunov_zero_eq (f : H → ℝ) (g : H → H) {L : ℝ} (hL_pos : 0 < L)
    {N : ℕ} (hN : 1 ≤ N) (x₀ : H) :
    ogmGLyapunov f g L N x₀ 0 = (2 / (ogmGPsi N 0) ^ 2) * (f x₀ - f (ogmGX g L N x₀ N)) +
      (1 / (ogmGPsi N 1) ^ 2 - 2 / (ogmGPsi N 0) ^ 2) *
        (f x₀ - f (ogmGX g L N x₀ N) + ⟪g x₀, ogmGX g L N x₀ N - x₀⟫_ℝ +
          (1 / (2 * L)) * ‖g x₀ - g (ogmGX g L N x₀ N)‖ ^ 2) := by
  rw [ogmGLyapunov_lt f g L hN x₀, ogmGZ_one, ogmGZ_last_succ g L hN x₀]
  change (1 / (ogmGPsi N 1) ^ 2) * (f x₀ - f (ogmGX g L N x₀ N)) -
      (1 / (2 * L * (ogmGPsi N 1) ^ 2)) * ‖g x₀‖ ^ 2 + (((ogmGPsi N 0) ^ 2 -
        2 * (ogmGPsi N 1) ^ 2) / (2 * L * (ogmGPsi N 0) ^ 2 * (ogmGPsi N 1) ^ 2)) *
        ‖g (ogmGX g L N x₀ N)‖ ^ 2 + (L / ((ogmGPsi N 1) ^ 2 * (2 * ogmGPsi N 1 - 1))) *
        ⟪ogmGX g L N x₀ 1 - ogmGY g L N x₀ 1, x₀ - ((ogmGPsi N 0 + 1) / (2 * L)) • g x₀ -
          (ogmGX g L N x₀ N - (1 / L) • g (ogmGX g L N x₀ N))⟫_ℝ = _
  set ψ0 := ogmGPsi N 0; set ψ1 := ogmGPsi N 1; set xN := ogmGX g L N x₀ N
  have hψ0 : 0 < ψ0 := ogmGPsi_pos hN (Nat.zero_le N); have hψ1 : 0 < ψ1 := ogmGPsi_pos hN hN
  have h2ψ1 : 0 < 2 * ψ1 - 1 := two_mul_ogmGPsi_sub_one_pos hN hN
  have hrec0 : ψ1 ^ 2 = (ψ0 ^ 2 - ψ0) / 2 := by linarith [ogmGPsi_sq_sub_zero hN]
  have hx1_y1 : ogmGX g L N x₀ 1 - ogmGY g L N x₀ 1 = -((2 * ψ1 - 1) / (L * ψ0)) • g x₀ := by
    rw [ogmGX_succ, ogmGY_succ, ogmGZ_one]
    change (ogmGPsi N 2 / ψ1) ^ 4 • (x₀ - (1 / L) • g x₀) + (1 - (ogmGPsi N 2 / ψ1) ^ 4) •
        (x₀ - ((ψ0 + 1) / (2 * L)) • g x₀) - (x₀ - (1 / L) • g x₀) = _
    set y1 := x₀ - (1 / L) • g x₀
    have hc : ((2 * ψ1 - 1) / ψ1 ^ 2) * (-((ψ0 - 1) / (2 * L))) = -((2 * ψ1 - 1) / (L * ψ0)) := by
      field_simp [hψ1.ne', hψ0.ne', hL_pos.ne']; rw [hrec0]; ring
    rw [show (ogmGPsi N 2 / ψ1) ^ 4 • y1 + (1 - (ogmGPsi N 2 / ψ1) ^ 4) •
        (x₀ - ((ψ0 + 1) / (2 * L)) • g x₀) - y1 =
        (1 - (ogmGPsi N 2 / ψ1) ^ 4) • (x₀ - ((ψ0 + 1) / (2 * L)) • g x₀ - y1) by module,
      ogmGPsi_one_sub_ratio_pow_four hN le_rfl hN,
      show x₀ - ((ψ0 + 1) / (2 * L)) • g x₀ - y1 = -((ψ0 - 1) / (2 * L)) • g x₀ by
        dsimp [y1]; rw [show -((ψ0 - 1) / (2 * L)) = 1 / L - (ψ0 + 1) / (2 * L) by ring]; module,
      smul_smul, hc]
  have hkill : (L / (ψ1 ^ 2 * (2 * ψ1 - 1))) * ((2 * ψ1 - 1) / (L * ψ0)) = 1 / (ψ1 ^ 2 * ψ0) := by
    rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hψ1.ne')
      h2ψ1.ne') (mul_ne_zero hL_pos.ne' hψ0.ne')) (mul_ne_zero (pow_ne_zero 2 hψ1.ne') hψ0.ne')]
    ring
  rw [hx1_y1, neg_smul, inner_neg_left, real_inner_smul_left, mul_neg, ← mul_assoc, hkill,
    show x₀ - ((ψ0 + 1) / (2 * L)) • g x₀ - (xN - (1 / L) • g xN) =
      -(xN - x₀) - ((ψ0 + 1) / (2 * L)) • g x₀ + (1 / L) • g xN by abel]
  simp only [inner_add_right, inner_sub_right, inner_neg_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq]
  rw [norm_sub_sq_real (g x₀) (g xN)]; field_simp [hψ0.ne', hψ1.ne', hL_pos.ne']
  rw [hrec0]; field_simp; ring
/-- Terminal decomposition identity for `OGM-G` (`1 ≤ N`). -/
theorem ogmG_terminal_identity (f : H → ℝ) (g : H → H) {L : ℝ} (hL_pos : 0 < L)
    {N : ℕ} (hN : 1 ≤ N) (x₀ x_star : H) :
    (1 / L) * ‖g (ogmGX g L N x₀ N)‖ ^ 2 - (2 / (ogmGPsi N 0) ^ 2) * (f x₀ - f x_star) =
      (ogmGLyapunov f g L N x₀ N - (2 / (ogmGPsi N 0) ^ 2) * (f x₀ - f (ogmGX g L N x₀ N))) +
        (2 / (ogmGPsi N 0) ^ 2) *
          (f x_star - f (ogmGX g L N x₀ N) + (1 / (2 * L)) * ‖g (ogmGX g L N x₀ N)‖ ^ 2) := by
  rw [ogmGLyapunov_last]; field_simp [hL_pos.ne', (ogmGPsi_pos hN (Nat.zero_le N)).ne']; ring
section Complete
variable [CompleteSpace H]
/-- Initial Lyapunov upper bound for `OGM-G` (`1 ≤ N`). -/
theorem ogmGLyapunov_zero_le {L : ℝ} (hL_pos : 0 < L) {f : H → ℝ} {g : H → H}
    (hf : ConvexOn ℝ univ f) (hg : ∀ x, HasGradientAt f (g x) x)
    (hL : ∀ x y : H, ‖g x - g y‖ ≤ L * ‖x - y‖) {N : ℕ} (hN : 1 ≤ N) (x₀ : H) :
    ogmGLyapunov f g L N x₀ 0 ≤ (2 / (ogmGPsi N 0) ^ 2) * (f x₀ - f (ogmGX g L N x₀ N)) := by
  rw [ogmGLyapunov_zero_eq f g hL_pos hN x₀]
  have hdesc := nesterov_cocoercivity_of_convexOn_of_lipschitz hL_pos hg hf hL
    (ogmGX g L N x₀ N) x₀
  rw [norm_sub_rev] at hdesc; have hrec0 := ogmGPsi_sq_sub_zero hN
  have hψ0 := ogmGPsi_pos hN (Nat.zero_le N); have hψ1 := ogmGPsi_pos hN hN
  have hc : 0 ≤ 1 / (ogmGPsi N 1) ^ 2 - 2 / (ogmGPsi N 0) ^ 2 := by
    rw [show 1 / (ogmGPsi N 1) ^ 2 - 2 / (ogmGPsi N 0) ^ 2 =
        1 / (ogmGPsi N 0 * (ogmGPsi N 1) ^ 2) by field_simp; linarith]; positivity
  linarith [mul_nonpos_of_nonneg_of_nonpos hc hdesc]
/-- Antitonicity of `ogmGLyapunov` along `0 ≤ i ≤ j ≤ N` (`1 ≤ N`). -/
theorem ogmGLyapunov_antitone {L : ℝ} (hL_pos : 0 < L) {f : H → ℝ} {g : H → H}
    (hf : ConvexOn ℝ univ f) (hg : ∀ x, HasGradientAt f (g x) x)
    (hL : ∀ x y : H, ‖g x - g y‖ ≤ L * ‖x - y‖) {N : ℕ} (hN : 1 ≤ N) (x₀ : H)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ N) :
    ogmGLyapunov f g L N x₀ j ≤ ogmGLyapunov f g L N x₀ i := by
  refine antitone_nat_le (fun k hk ↦ ?_) hij hj
  rcases lt_or_eq_of_le (Nat.succ_le_of_lt hk) with hk1 | hk1
  · have hid := ogmGLyapunov_interior_eq f g hL_pos hN hk1 x₀
    have h1 := nesterov_cocoercivity_of_convexOn_of_lipschitz hL_pos hg hf hL
      (ogmGX g L N x₀ k) (ogmGX g L N x₀ (k + 1))
    have h2 := nesterov_cocoercivity_of_convexOn_of_lipschitz hL_pos hg hf hL
      (ogmGX g L N x₀ N) (ogmGX g L N x₀ (k + 1))
    rw [norm_sub_rev] at h2; have ha := ogmGPsi_pos hN hk1.le; have hb := ogmGPsi_pos hN hk1
    have hrec := ogmGPsi_sq_sub_succ hN (Nat.succ_pos k) hk1.le
    have hc2 : 0 ≤ 1 / (ogmGPsi N (k + 2)) ^ 2 - 1 / (ogmGPsi N (k + 1)) ^ 2 := by
      rw [show 1 / (ogmGPsi N (k + 2)) ^ 2 - 1 / (ogmGPsi N (k + 1)) ^ 2 =
          1 / (ogmGPsi N (k + 1) * (ogmGPsi N (k + 2)) ^ 2) by field_simp; linarith]; positivity
    linarith [mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 1 / (ogmGPsi N (k + 1)) ^ 2) h1,
      mul_nonpos_of_nonneg_of_nonpos hc2 h2]
  · have hk_pred : k = N - 1 := by omega
    subst hk_pred; rw [Nat.sub_add_cancel hN, ogmGLyapunov_last_eq f g hL_pos hN x₀]
    linarith [mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 1 / (ogmGPsi N N) ^ 2)
      (nesterov_cocoercivity_of_convexOn_of_lipschitz hL_pos hg hf hL
        (ogmGX g L N x₀ (N - 1)) (ogmGX g L N x₀ N))]
/-- Gradient-norm convergence rate of `OGM-G` (`1 ≤ N`). -/
theorem ogmG_convergence {L : ℝ} (hL_pos : 0 < L) {f : H → ℝ} {g : H → H}
    (hf : ConvexOn ℝ univ f) (hg : ∀ x, HasGradientAt f (g x) x)
    (hL : ∀ x y : H, ‖g x - g y‖ ≤ L * ‖x - y‖) {N : ℕ} (hN : 1 ≤ N)
    (x₀ x_star : H) (hx_star : IsMinOn f univ x_star) :
    ‖g (ogmGX g L N x₀ N)‖ ^ 2 ≤ (2 * L / (ogmGPsi N 0) ^ 2) * (f x₀ - f x_star) := by
  have hid := ogmG_terminal_identity f g hL_pos hN x₀ x_star
  have hmono := ogmGLyapunov_antitone hL_pos hf hg hL hN x₀ (Nat.zero_le N) le_rfl
  have hinit := ogmGLyapunov_zero_le hL_pos hf hg hL hN x₀
  have hdesc := cocoercive_descent_min_right_le hL_pos hf hg hL hx_star (ogmGX g L N x₀ N)
  have hnonpos : (1 / L) * ‖g (ogmGX g L N x₀ N)‖ ^ 2 - (2 / (ogmGPsi N 0) ^ 2) *
      (f x₀ - f x_star) ≤ 0 :=
    by linarith [mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 2 / (ogmGPsi N 0) ^ 2) hdesc]
  have hmul := mul_le_mul_of_nonneg_left (sub_nonpos.mp hnonpos) hL_pos.le
  rw [← mul_assoc, mul_one_div_cancel hL_pos.ne', one_mul] at hmul; exact hmul.trans_eq (by ring)
/-- Gradient-norm convergence rate for the two-sequence `OGM-G` formulation (`1 ≤ N`). -/
theorem ogmGOrig_convergence {L : ℝ} (hL_pos : 0 < L) {f : H → ℝ} {g : H → H}
    (hf : ConvexOn ℝ univ f) (hg : ∀ x, HasGradientAt f (g x) x)
    (hL : ∀ x y : H, ‖g x - g y‖ ≤ L * ‖x - y‖) {N : ℕ} (hN : 1 ≤ N)
    (x₀ x_star : H) (hx_star : IsMinOn f univ x_star) :
    ‖g (ogmGOrigX g L N x₀ N)‖ ^ 2 ≤ (2 * L / (ogmGPsi N 0) ^ 2) * (f x₀ - f x_star) := by
  rw [(ogmGOrig_eq_ogmG g L hN x₀ N le_rfl).1]
  exact ogmG_convergence hL_pos hf hg hL hN x₀ x_star hx_star
end Complete
end OGMGLyapunov
end OGMG

/-! ### Constant-Stepsize Gradient Descent (`GD`) -/
section GD
section GDIterates
variable {H : Type*} [AddCommGroup H] [Module ℝ H]
/-- Constant-stepsize gradient descent iterates `x_{k+1} = x_k - (1 / L) • g (x_k)`. -/
noncomputable def gdIter (g : H → H) (L : ℝ) (x₀ : H) : ℕ → H
  | 0 => x₀ | k + 1 => gdIter g L x₀ k - (1 / L) • g (gdIter g L x₀ k)
/-- Definitional equation for `gdIter`. -/
theorem gdIter_def (g : H → H) (L : ℝ) (x₀ : H) : ∀ k : ℕ, gdIter g L x₀ k = match k with
    | 0 => x₀ | m + 1 => gdIter g L x₀ m - (1 / L) • g (gdIter g L x₀ m)
  | 0 => rfl | _ + 1 => rfl
/-- Recursive step of gradient descent. -/
@[simp, grind =] theorem gdIter_succ (g : H → H) (L : ℝ) (x₀ : H) (k : ℕ) :
    gdIter g L x₀ (k + 1) = gdIter g L x₀ k - (1 / L) • g (gdIter g L x₀ k) := rfl
end GDIterates

/-- Pairwise PEP certificate weight `λ_{k, k+1} = (k + 1) / (2N - k)` for `k < N`, else `0`. -/
noncomputable def gdLambdaStep (N k : ℕ) : ℝ :=
  if k < N then ((k : ℝ) + 1) / (2 * (N : ℝ) - (k : ℝ)) else 0
/-- Optimum-point PEP certificate weight `λ_{⋆, i}` for gradient descent (`0 ≤ i ≤ N`). -/
noncomputable def gdLambdaStar (N i : ℕ) : ℝ :=
  if i = N then 1 - (if i = 0 then 0 else gdLambdaStep N (i - 1))
  else if i = 0 then gdLambdaStep N 0 else gdLambdaStep N i - gdLambdaStep N (i - 1)
/-- Nonnegativity of `gdLambdaStep`. -/
theorem gdLambdaStep_nonneg (N k : ℕ) : 0 ≤ gdLambdaStep N k := by
  dsimp [gdLambdaStep]; split_ifs with hk
  · exact div_nonneg (by positivity) (by have : (k : ℝ) < (N : ℝ) := Nat.cast_lt.mpr hk; linarith)
  · exact le_rfl
/-- Nonnegativity of `gdLambdaStar` for `i ≤ N`. -/
theorem gdLambdaStar_nonneg {N i : ℕ} (hi : i ≤ N) : 0 ≤ gdLambdaStar N i := by
  rcases eq_or_ne i N with rfl | hne <;> rcases Nat.eq_zero_or_pos i with h0 | hpos
  · simp [gdLambdaStar, h0]
  · have hlt : i - 1 < i := Nat.sub_lt hpos zero_lt_one
    simp only [gdLambdaStar, ↓reduceIte, hpos.ne', gdLambdaStep, hlt, Nat.cast_sub hpos,
      Nat.cast_one]
    have hi_r : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hpos
    have : ((i : ℝ) - 1 + 1) / (2 * (i : ℝ) - ((i : ℝ) - 1)) ≤ 1 := by
      rw [div_le_one (by linarith)]; linarith
    linarith
  · subst h0; simp only [gdLambdaStar, hne, ↓reduceIte]; exact gdLambdaStep_nonneg N 0
  · have hlt : i < N := lt_of_le_of_ne hi hne; have hpred : i - 1 < N := by omega
    simp only [gdLambdaStar, hne, hpos.ne', ↓reduceIte, gdLambdaStep, hlt, hpred,
      Nat.cast_sub hpos, Nat.cast_one]
    have hi_r : (i : ℝ) < (N : ℝ) := Nat.cast_lt.mpr hlt
    rw [show ((i : ℝ) + 1) / (2 * (N : ℝ) - (i : ℝ)) -
        ((i : ℝ) - 1 + 1) / (2 * (N : ℝ) - ((i : ℝ) - 1)) =
        (2 * (N : ℝ) + 1) / ((2 * (N : ℝ) - (i : ℝ)) * (2 * (N : ℝ) - ((i : ℝ) - 1))) by
      field_simp [show 2 * (N : ℝ) - (i : ℝ) ≠ 0 by linarith,
        show 2 * (N : ℝ) - ((i : ℝ) - 1) ≠ 0 by linarith]; ring]
    exact div_nonneg (by positivity) (mul_nonneg (by linarith) (by linarith))
/-- Reverse-basis LDL coefficient `α_k` for gradient descent (`0 ≤ k ≤ N`). -/
noncomputable def gdAlpha (L : ℝ) (N k : ℕ) : ℝ :=
  if k < N then (L / 2) * ((2 * (N : ℝ) - (k : ℝ) + 1) / (2 * (N : ℝ) - (k : ℝ))) *
      (gdLambdaStep N k + if k = 0 then 0 else gdLambdaStep N (k - 1))
  else if k = N then L / 2 else 0
/-- Nonnegativity of `gdAlpha` when `0 ≤ L`. -/
theorem gdAlpha_nonneg {L : ℝ} (hL : 0 ≤ L) (N k : ℕ) : 0 ≤ gdAlpha L N k := by
  dsimp [gdAlpha]; split_ifs with hk _ _
  · have : (k : ℝ) < (N : ℝ) := Nat.cast_lt.mpr hk
    exact mul_nonneg (mul_nonneg (by positivity) (div_nonneg (by linarith) (by linarith)))
      (add_nonneg (gdLambdaStep_nonneg N k) le_rfl)
  · have : (k : ℝ) < (N : ℝ) := Nat.cast_lt.mpr hk
    exact mul_nonneg (mul_nonneg (by positivity) (div_nonneg (by linarith) (by linarith)))
      (add_nonneg (gdLambdaStep_nonneg N k) (gdLambdaStep_nonneg N (k - 1)))
  · positivity
  · exact le_rfl

section GDLyapunov
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
/-- Sum-of-squares vector `s_i = (1 / L) • g(x_i) - (1 / (2N + 1 - i)) • (x_i - x_star)`. -/
noncomputable def gdSosVec (g : H → H) (L : ℝ) (N : ℕ) (x₀ x_star : H) (i : ℕ) : H :=
  let xi := gdIter g L x₀ i; (1 / L) • g xi - (1 / (2 * (N : ℝ) + 1 - (i : ℝ))) • (xi - x_star)
/-- Initial translated Lyapunov value `Ṽ_{-1} = (L / (4N + 2)) * ‖x₀ - x_star‖^2`. -/
noncomputable def gdLyapunovInit (L : ℝ) (N : ℕ) (x₀ x_star : H) : ℝ :=
  (L / (4 * (N : ℝ) + 2)) * ‖x₀ - x_star‖ ^ 2
/-- Translated Lyapunov function `Ṽ_k` for constant-stepsize gradient descent (`0 ≤ k ≤ N`). -/
noncomputable def gdLyapunov (f : H → ℝ) (g : H → H) (L : ℝ) (N : ℕ) (x₀ x_star : H)
    (k : ℕ) : ℝ :=
  if k < N then
    let xk := gdIter g L x₀ k; let xk1 := gdIter g L x₀ (k + 1); let m := 2 * (N : ℝ) - (k : ℝ)
    (((k : ℝ) + 1) / m) * (f xk - f x_star - (1 / (2 * L)) * ‖g xk‖ ^ 2) +
      (L / 2) * ((2 * (N : ℝ) - 2 * (k : ℝ) - 1) / m ^ 2) * ‖xk1 - x_star‖ ^ 2
  else f (gdIter g L x₀ N) - f x_star
/-- Value of `gdLyapunov` for interior indices `k < N`. -/
theorem gdLyapunov_lt (f : H → ℝ) (g : H → H) (L : ℝ) {N k : ℕ} (hk : k < N) (x₀ x_star : H) :
    gdLyapunov f g L N x₀ x_star k =
      (((k : ℝ) + 1) / (2 * (N : ℝ) - (k : ℝ))) *
        (f (gdIter g L x₀ k) - f x_star - (1 / (2 * L)) * ‖g (gdIter g L x₀ k)‖ ^ 2) +
        (L / 2) * ((2 * (N : ℝ) - 2 * (k : ℝ) - 1) / (2 * (N : ℝ) - (k : ℝ)) ^ 2) *
          ‖gdIter g L x₀ (k + 1) - x_star‖ ^ 2 := by simp [gdLyapunov, hk]
/-- Terminal value of `gdLyapunov` at `k = N`. -/
theorem gdLyapunov_last (f : H → ℝ) (g : H → H) (L : ℝ) (N : ℕ) (x₀ x_star : H) :
    gdLyapunov f g L N x₀ x_star N = f (gdIter g L x₀ N) - f x_star := by simp [gdLyapunov]
/-- Step identity for `gdLyapunov` (`0 ≤ k < N`). -/
theorem gdLyapunov_step_eq (f : H → ℝ) (g : H → H) {L : ℝ} (hL_pos : 0 < L)
    {N k : ℕ} (hk : k < N) (x₀ x_star : H) :
    gdLyapunov f g L N x₀ x_star k - gdLyapunov f g L N x₀ x_star (k + 1) =
      -(gdLambdaStep N k) * (f (gdIter g L x₀ (k + 1)) - f (gdIter g L x₀ k) +
        ⟪g (gdIter g L x₀ (k + 1)), gdIter g L x₀ k - gdIter g L x₀ (k + 1)⟫_ℝ +
        (1 / (2 * L)) * ‖g (gdIter g L x₀ k) - g (gdIter g L x₀ (k + 1))‖ ^ 2) -
      gdLambdaStar N (k + 1) * (f (gdIter g L x₀ (k + 1)) - f x_star +
        ⟪g (gdIter g L x₀ (k + 1)), x_star - gdIter g L x₀ (k + 1)⟫_ℝ +
        (1 / (2 * L)) * ‖g (gdIter g L x₀ (k + 1))‖ ^ 2) +
      gdAlpha L N (k + 1) * ‖gdSosVec g L N x₀ x_star (k + 1)‖ ^ 2 := by
  have hL0 : L ≠ 0 := hL_pos.ne'
  rcases lt_or_eq_of_le (Nat.succ_le_of_lt hk) with hk1 | hk1
  · set xk := gdIter g L x₀ k; set xk1 := gdIter g L x₀ (k + 1)
    set a := g xk; set b := g xk1; set u := xk1 - x_star
    have hk_r : (k : ℝ) < (N : ℝ) := Nat.cast_lt.mpr hk
    have hk1_r : ((k + 1 : ℕ) : ℝ) < (N : ℝ) := Nat.cast_lt.mpr hk1; push_cast at hk1_r
    have hnorm_sos : ‖gdSosVec g L N x₀ x_star (k + 1)‖ ^ 2 =
        (1 / L) ^ 2 * ‖b‖ ^ 2 - 2 * ((1 / L) * (1 / (2 * (N : ℝ) - (k : ℝ)))) * ⟪b, u⟫_ℝ +
          (1 / (2 * (N : ℝ) - (k : ℝ))) ^ 2 * ‖u‖ ^ 2 := by
      dsimp [gdSosVec]
      rw [show 2 * (N : ℝ) + 1 - ((k + 1 : ℕ) : ℝ) = 2 * (N : ℝ) - (k : ℝ) by push_cast; ring]
      exact norm_smul_sub_smul_sq b u (by positivity) (one_div_nonneg.mpr (by linarith))
    have hin_xk : ⟪b, xk - xk1⟫_ℝ = (1 / L) * ⟪a, b⟫_ℝ := by
      rw [show xk - xk1 = (1 / L) • a by dsimp [xk1]; abel, real_inner_smul_right, real_inner_comm]
    have hin_star : ⟪b, x_star - xk1⟫_ℝ = -⟪b, u⟫_ℝ := by rw [← neg_sub xk1 x_star, inner_neg_right]
    have hnorm_x2 : ‖gdIter g L x₀ (k + 2) - x_star‖ ^ 2 =
        ‖u‖ ^ 2 - 2 * (1 / L) * ⟪u, b⟫_ℝ + (1 / L) ^ 2 * ‖b‖ ^ 2 := by
      rw [gdIter_succ, show xk1 - (1 / L) • b - x_star = u - (1 / L) • b by dsimp [u, xk1, b]; abel]
      exact norm_sub_smul_sq u b (by positivity)
    rw [gdLyapunov_lt f g L hk x₀ x_star, gdLyapunov_lt f g L hk1 x₀ x_star, hnorm_x2,
      norm_sub_sq_real a b, hnorm_sos, hin_xk, hin_star, real_inner_comm u b,
      show gdLambdaStar N (k + 1) = gdLambdaStep N (k + 1) - gdLambdaStep N k by
        simp [gdLambdaStar, hk1.ne], show gdAlpha L N (k + 1) = (L / 2) * ((2 * (N : ℝ) -
          ((k + 1 : ℕ) : ℝ) + 1) / (2 * (N : ℝ) - ((k + 1 : ℕ) : ℝ))) *
          (gdLambdaStep N (k + 1) + gdLambdaStep N k) by simp [gdAlpha, hk1]]
    simp only [gdLambdaStep, hk, hk1, ↓reduceIte]; push_cast
    field_simp [hL0, show 2 * (N : ℝ) - (k : ℝ) ≠ 0 by linarith,
      show 2 * (N : ℝ) - ((k : ℝ) + 1) ≠ 0 by linarith]; ring
  · have hN_pos : 1 ≤ N := Nat.pos_of_ne_zero (by omega)
    have hk_pred : k = N - 1 := by omega
    subst hk_pred; have hsucc := Nat.sub_add_cancel hN_pos
    have hN0 : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
    set x_prev := gdIter g L x₀ (N - 1); set xN := gdIter g L x₀ N
    set a := g x_prev; set b := g xN; set u := xN - x_star
    have hnorm_sos : ‖gdSosVec g L N x₀ x_star N‖ ^ 2 =
        (1 / L) ^ 2 * ‖b‖ ^ 2 - 2 * ((1 / L) * (1 / ((N : ℝ) + 1))) * ⟪b, u⟫_ℝ +
          (1 / ((N : ℝ) + 1)) ^ 2 * ‖u‖ ^ 2 := by
      dsimp [gdSosVec, xN, b, u]; rw [show 2 * (N : ℝ) + 1 - (N : ℝ) = (N : ℝ) + 1 by ring]
      exact norm_smul_sub_smul_sq b u (by positivity) (by positivity)
    have hin_xk : ⟪b, x_prev - xN⟫_ℝ = (1 / L) * ⟪a, b⟫_ℝ := by
      rw [show x_prev - xN = (1 / L) • a by
          dsimp [xN]; nth_rw 1 [← hsucc]; rw [gdIter_succ]; abel,
        real_inner_smul_right, real_inner_comm]
    have hin_star : ⟪b, x_star - xN⟫_ℝ = -⟪b, u⟫_ℝ := by rw [← neg_sub xN x_star, inner_neg_right]
    have hls : gdLambdaStep N (N - 1) = (N : ℝ) / ((N : ℝ) + 1) := by
      simp only [gdLambdaStep, hk, ↓reduceIte, Nat.cast_sub hN_pos, Nat.cast_one]; ring_nf
    rw [gdLyapunov_lt f g L hk x₀ x_star, show gdIter g L x₀ (N - 1 + 1) = xN by rw [hsucc],
      show gdSosVec g L N x₀ x_star (N - 1 + 1) = gdSosVec g L N x₀ x_star N by rw [hsucc],
      hsucc, gdLyapunov_last, norm_sub_sq_real a b, hnorm_sos, hin_xk, hin_star,
      show gdLambdaStar N N = 1 - gdLambdaStep N (N - 1) by
        simp [gdLambdaStar, Nat.ne_of_gt hN_pos],
      show gdAlpha L N N = L / 2 by simp [gdAlpha], hls,
      show ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 by rw [Nat.cast_sub hN_pos, Nat.cast_one],
      show 2 * (N : ℝ) - ((N : ℝ) - 1) = (N : ℝ) + 1 by ring]
    field_simp [hL0, hN0.ne', show (N : ℝ) + 1 ≠ 0 by positivity]; ring
/-- Initial Lyapunov comparison identity `Ṽ_0 - Ṽ_{-1}` for gradient descent (`N : ℕ`). -/
theorem gdLyapunov_zero_sub_init_eq (f : H → ℝ) (g : H → H) {L : ℝ} (hL_pos : 0 < L)
    (N : ℕ) (x₀ x_star : H) :
    gdLyapunov f g L N x₀ x_star 0 - gdLyapunovInit L N x₀ x_star =
      gdLambdaStar N 0 * (f x₀ - f x_star + ⟪g x₀, x_star - x₀⟫_ℝ + (1 / (2 * L)) * ‖g x₀‖ ^ 2) -
        gdAlpha L N 0 * ‖gdSosVec g L N x₀ x_star 0‖ ^ 2 := by
  have hL0 : L ≠ 0 := hL_pos.ne'; set a := g x₀; set u := x₀ - x_star
  have hin_star : ⟪a, x_star - x₀⟫_ℝ = -⟪a, u⟫_ℝ := by rw [← neg_sub x₀ x_star, inner_neg_right]
  have hnorm_sos : ‖gdSosVec g L N x₀ x_star 0‖ ^ 2 =
      (1 / L) ^ 2 * ‖a‖ ^ 2 - 2 * ((1 / L) * (1 / (2 * (N : ℝ) + 1))) * ⟪a, u⟫_ℝ +
        (1 / (2 * (N : ℝ) + 1)) ^ 2 * ‖u‖ ^ 2 := by
    dsimp [gdSosVec]; change ‖(1 / L) • a - (1 / (2 * (N : ℝ) + 1 - ((0 : ℕ) : ℝ))) • u‖ ^ 2 = _
    rw [Nat.cast_zero, sub_zero]; exact norm_smul_sub_smul_sq a u (by positivity) (by positivity)
  rcases Nat.eq_zero_or_pos N with rfl | hN_pos
  · rw [gdLyapunov_last, show gdIter g L x₀ 0 = x₀ from rfl, gdLyapunovInit,
      show gdLambdaStar 0 0 = 1 by simp [gdLambdaStar],
      show gdAlpha L 0 0 = L / 2 by simp [gdAlpha], hnorm_sos, hin_star]
    simp only [Nat.cast_zero]; field_simp; ring
  · rw [gdLyapunov_lt f g L hN_pos x₀ x_star, gdIter_succ, gdLyapunovInit]
    change (((0 : ℕ) + 1 : ℝ) / (2 * (N : ℝ) - ((0 : ℕ) : ℝ))) *
        (f x₀ - f x_star - (1 / (2 * L)) * ‖a‖ ^ 2) +
        (L / 2) * ((2 * (N : ℝ) - 2 * ((0 : ℕ) : ℝ) - 1) / (2 * (N : ℝ) - ((0 : ℕ) : ℝ)) ^ 2) *
          ‖x₀ - (1 / L) • a - x_star‖ ^ 2 - (L / (4 * (N : ℝ) + 2)) * ‖u‖ ^ 2 = _
    have hnorm_x1 : ‖x₀ - (1 / L) • a - x_star‖ ^ 2 =
        ‖u‖ ^ 2 - 2 * (1 / L) * ⟪u, a⟫_ℝ + (1 / L) ^ 2 * ‖a‖ ^ 2 := by
      rw [show x₀ - (1 / L) • a - x_star = u - (1 / L) • a by dsimp [u]; abel]
      exact norm_sub_smul_sq u a (by positivity)
    rw [hnorm_x1, hnorm_sos, hin_star, real_inner_comm u a,
      show gdLambdaStar N 0 = 1 / (2 * (N : ℝ)) by
        simp [gdLambdaStar, gdLambdaStep, hN_pos, hN_pos.ne],
      show gdAlpha L N 0 = (L / 2) * ((2 * (N : ℝ) + 1) / (2 * (N : ℝ))) * (1 / (2 * (N : ℝ))) by
        simp [gdAlpha, gdLambdaStep, hN_pos]]
    simp only [Nat.cast_zero, sub_zero, zero_add]
    have hN_r : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'; field_simp; ring
section Complete
variable [CompleteSpace H]
/-- Initial Lyapunov inequality `gdLyapunov ... 0 ≤ gdLyapunovInit ...` for all `N : ℕ`. -/
theorem gdLyapunov_zero_le_init {L : ℝ} (hL_pos : 0 < L) {f : H → ℝ} {g : H → H}
    (hf : ConvexOn ℝ univ f) (hg : ∀ x, HasGradientAt f (g x) x)
    (hL : ∀ x y : H, ‖g x - g y‖ ≤ L * ‖x - y‖) (N : ℕ) (x₀ x_star : H)
    (hx_star : IsMinOn f univ x_star) :
    gdLyapunov f g L N x₀ x_star 0 ≤ gdLyapunovInit L N x₀ x_star := by
  have hid := gdLyapunov_zero_sub_init_eq f g hL_pos N x₀ x_star
  linarith [mul_nonpos_of_nonneg_of_nonpos (gdLambdaStar_nonneg (Nat.zero_le N))
      (cocoercive_descent_min_left_le hL_pos hf hg hL hx_star x₀),
    mul_nonneg (gdAlpha_nonneg hL_pos.le N 0) (sq_nonneg ‖gdSosVec g L N x₀ x_star 0‖)]
/-- Antitonicity of `gdLyapunov` along `0 ≤ i ≤ j ≤ N`. -/
theorem gdLyapunov_antitone {L : ℝ} (hL_pos : 0 < L) {f : H → ℝ} {g : H → H}
    (hf : ConvexOn ℝ univ f) (hg : ∀ x, HasGradientAt f (g x) x)
    (hL : ∀ x y : H, ‖g x - g y‖ ≤ L * ‖x - y‖) (N : ℕ) (x₀ x_star : H)
    (hx_star : IsMinOn f univ x_star) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ N) :
    gdLyapunov f g L N x₀ x_star j ≤ gdLyapunov f g L N x₀ x_star i := by
  refine antitone_nat_le (fun k hk ↦ ?_) hij hj
  have hid := gdLyapunov_step_eq f g hL_pos hk x₀ x_star
  linarith [mul_nonpos_of_nonneg_of_nonpos (gdLambdaStep_nonneg N k)
      (nesterov_cocoercivity_of_convexOn_of_lipschitz hL_pos hg hf hL
        (gdIter g L x₀ k) (gdIter g L x₀ (k + 1))),
    mul_nonpos_of_nonneg_of_nonpos (gdLambdaStar_nonneg hk)
      (cocoercive_descent_min_left_le hL_pos hf hg hL hx_star (gdIter g L x₀ (k + 1))),
    mul_nonneg (gdAlpha_nonneg hL_pos.le N (k + 1)) (sq_nonneg ‖gdSosVec g L N x₀ x_star (k + 1)‖)]
/-- Tight Drori–Teboulle convergence rate of constant-stepsize gradient descent for all `N : ℕ`. -/
theorem gd_convergence {L : ℝ} (hL_pos : 0 < L) {f : H → ℝ} {g : H → H}
    (hf : ConvexOn ℝ univ f) (hg : ∀ x, HasGradientAt f (g x) x)
    (hL : ∀ x y : H, ‖g x - g y‖ ≤ L * ‖x - y‖) (N : ℕ) (x₀ x_star : H)
    (hx_star : IsMinOn f univ x_star) :
    f (gdIter g L x₀ N) - f x_star ≤ (L / (4 * (N : ℝ) + 2)) * ‖x₀ - x_star‖ ^ 2 := by
  rw [← gdLyapunov_last f g L N x₀ x_star]
  exact (gdLyapunov_antitone hL_pos hf hg hL N x₀ x_star hx_star
    (Nat.zero_le N) le_rfl).trans (gdLyapunov_zero_le_init hL_pos hf hg hL N x₀ x_star hx_star)
end Complete
end GDLyapunov
end GD

/-! ### Fast Extragradient (`FEG`) -/
section MinimaxGaps
/-- Lipschitz gap `L(x, y) = L^2 * ‖x - y‖^2 - ‖A x - A y‖^2` for an operator `A : H → H`. -/
def lipGap {H : Type*} [NormedAddCommGroup H] (A : H → H) (L : ℝ) (x y : H) : ℝ :=
  L ^ 2 * ‖x - y‖ ^ 2 - ‖A x - A y‖ ^ 2
/-- Definitional formula for `lipGap`. -/
theorem lipGap_def {H : Type*} [NormedAddCommGroup H] (A : H → H) (L : ℝ) (x y : H) :
    lipGap A L x y = L ^ 2 * ‖x - y‖ ^ 2 - ‖A x - A y‖ ^ 2 := rfl
/-- Nonnegativity of `lipGap` for `L`-Lipschitz operators with `0 ≤ L`. -/
theorem lipGap_nonneg {H : Type*} [NormedAddCommGroup H] {A : H → H} {L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ x y : H, ‖A x - A y‖ ≤ L * ‖x - y‖) (x y : H) : 0 ≤ lipGap A L x y := by
  rw [lipGap_def, sub_nonneg, ← mul_pow]
  exact sq_le_sq' (by linarith [norm_nonneg (A x - A y), mul_nonneg hL (norm_nonneg (x - y))])
    (hLip x y)
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
/-- Monotonicity gap `M(x, y) = ⟪x - y, A x - A y⟫_ℝ` for an operator `A : H → H`. -/
def monoGap (A : H → H) (x y : H) : ℝ := ⟪x - y, A x - A y⟫_ℝ
/-- Definitional formula for `monoGap`. -/
theorem monoGap_def (A : H → H) (x y : H) : monoGap A x y = ⟪x - y, A x - A y⟫_ℝ := rfl
/-- Nonnegativity of `monoGap` for monotone operators. -/
theorem monoGap_nonneg {A : H → H} (hA : IsMonotoneOperator A) (x y : H) :
    0 ≤ monoGap A x y := by rw [monoGap_def, real_inner_comm]; exact hA x y
end MinimaxGaps

section FEG
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
/-- Fast extragradient (`FEG`) full-step sequence `x_k`. -/
noncomputable def fegIter (A : H → H) (L : ℝ) (x₀ : H) : ℕ → H
  | 0 => x₀
  | k + 1 => let xk := fegIter A L x₀ k; let xhalf := xk + (1 / ((k : ℝ) + 1)) • (x₀ - xk) -
      (((k : ℝ) / ((k : ℝ) + 1)) * (1 / L)) • A xk
      xk + (1 / ((k : ℝ) + 1)) • (x₀ - xk) - (1 / L) • A xhalf
/-- Fast extragradient half-step iterate `x_{k + 1/2}`. -/
noncomputable def fegHalf (A : H → H) (L : ℝ) (x₀ : H) (k : ℕ) : H :=
  let xk := fegIter A L x₀ k
  xk + (1 / ((k : ℝ) + 1)) • (x₀ - xk) - (((k : ℝ) / ((k : ℝ) + 1)) * (1 / L)) • A xk
/-- Initial `FEG` half-step satisfies `x_{1/2} = x_0`. -/
@[simp, grind =] theorem fegHalf_zero (A : H → H) (L : ℝ) (x₀ : H) :
    fegHalf A L x₀ 0 = x₀ := by simp [fegHalf, fegIter]
/-- Recursive step of `FEG`. -/
@[simp, grind =] theorem fegIter_succ (A : H → H) (L : ℝ) (x₀ : H) (k : ℕ) :
    fegIter A L x₀ (k + 1) = fegIter A L x₀ k + (1 / ((k : ℝ) + 1)) • (x₀ - fegIter A L x₀ k) -
      (1 / L) • A (fegHalf A L x₀ k) := rfl
/-- Lyapunov function `V_k` for `FEG`. -/
noncomputable def fegLyapunov (A : H → H) (L : ℝ) (x₀ : H) (N k : ℕ) : ℝ :=
  (2 * (k : ℝ) ^ 2 / (N : ℝ) ^ 2) * ‖A (fegIter A L x₀ k)‖ ^ 2 -
    (4 * L * (k : ℝ) / (N : ℝ) ^ 2) * ⟪A (fegIter A L x₀ k), x₀ - fegIter A L x₀ k⟫_ℝ
/-- At `k = 0`, `fegLyapunov` vanishes. -/
@[simp, grind =] theorem fegLyapunov_zero (A : H → H) (L : ℝ) (x₀ : H) (N : ℕ) :
    fegLyapunov A L x₀ N 0 = 0 := by simp [fegLyapunov]
/-- Step identity for `FEG` (`1 ≤ N`). -/
theorem fegLyapunov_step_eq (A : H → H) {L : ℝ} (hL_pos : 0 < L) {N : ℕ} (hN : 1 ≤ N)
    (x₀ : H) (k : ℕ) :
    fegLyapunov A L x₀ N k - fegLyapunov A L x₀ N (k + 1) =
      (4 * L * (k : ℝ) * ((k : ℝ) + 1) / (N : ℝ) ^ 2) *
          monoGap A (fegIter A L x₀ k) (fegIter A L x₀ (k + 1)) +
        (2 * ((k : ℝ) + 1) ^ 2 / (N : ℝ) ^ 2) *
          lipGap A L (fegHalf A L x₀ k) (fegIter A L x₀ (k + 1)) := by
  unfold fegLyapunov monoGap lipGap
  set xk := fegIter A L x₀ k; set xk1 := fegIter A L x₀ (k + 1); set xh := fegHalf A L x₀ k
  set u := x₀ - xk; set a := A xk; set b := A xh; set c := A xk1; set m : ℝ := (k : ℝ)
  have hm1 : m + 1 ≠ 0 := by positivity
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); have hL0 : L ≠ 0 := hL_pos.ne'
  have hs : xk1 = xk + (1 / (m + 1)) • u - (1 / L) • b := fegIter_succ A L x₀ k
  rw [show x₀ - xk1 = (m / (m + 1)) • u + (1 / L) • b by
      rw [hs, show m / (m + 1) = 1 - 1 / (m + 1) by field_simp; ring]; dsimp [u]; module,
    show xk - xk1 = -(1 / (m + 1)) • u + (1 / L) • b by rw [hs]; module,
    show xh - xk1 = (1 / L) • b - ((m / (m + 1)) * (1 / L)) • a by
      change xk + (1 / (m + 1)) • u - ((m / (m + 1)) * (1 / L)) • a - xk1 = _; rw [hs]; module,
    norm_smul_sub_smul_sq b a (by positivity) (by positivity), norm_sub_sq_real b c]
  simp only [inner_add_right, inner_add_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right]
  rw [real_inner_comm c b, real_inner_comm a u, real_inner_comm c u]; push_cast; field_simp; ring
/-- Antitonicity of `fegLyapunov` along `0 ≤ i ≤ j` (`1 ≤ N`). -/
theorem fegLyapunov_antitone {A : H → H} (hA_mono : IsMonotoneOperator A)
    {L : ℝ} (hL_pos : 0 < L) (hA_lip : ∀ x y : H, ‖A x - A y‖ ≤ L * ‖x - y‖)
    {N : ℕ} (hN : 1 ≤ N) (x₀ : H) {i j : ℕ} (hij : i ≤ j) :
    fegLyapunov A L x₀ N j ≤ fegLyapunov A L x₀ N i := by
  refine antitone_nat (fun k ↦ ?_) hij; have hid := fegLyapunov_step_eq A hL_pos hN x₀ k
  linarith [mul_nonneg (by positivity : 0 ≤ 4 * L * (k : ℝ) * ((k : ℝ) + 1) / (N : ℝ) ^ 2)
      (monoGap_nonneg hA_mono (fegIter A L x₀ k) (fegIter A L x₀ (k + 1))),
    mul_nonneg (by positivity : 0 ≤ 2 * ((k : ℝ) + 1) ^ 2 / (N : ℝ) ^ 2)
      (lipGap_nonneg hL_pos.le hA_lip (fegHalf A L x₀ k) (fegIter A L x₀ (k + 1)))]
/-- Terminal decomposition identity for `FEG` (`1 ≤ N`). -/
theorem feg_terminal_identity (A : H → H) {L : ℝ} (hL_pos : 0 < L) {N : ℕ} (hN : 1 ≤ N)
    (x₀ x_star : H) (hx_star : A x_star = 0) :
    ‖A (fegIter A L x₀ N)‖ ^ 2 - (4 * L ^ 2 / (N : ℝ) ^ 2) * ‖x₀ - x_star‖ ^ 2 =
      fegLyapunov A L x₀ N N - (4 * L / (N : ℝ)) * monoGap A (fegIter A L x₀ N) x_star -
        ‖A (fegIter A L x₀ N) - (2 * L / (N : ℝ)) • (x₀ - x_star)‖ ^ 2 := by
  unfold fegLyapunov monoGap; rw [hx_star, sub_zero]
  set xN := fegIter A L x₀ N; have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [show ⟪xN - x_star, A xN⟫_ℝ = ⟪A xN, x₀ - x_star⟫_ℝ - ⟪A xN, x₀ - xN⟫_ℝ by
      rw [real_inner_comm (A xN) (xN - x_star), show xN - x_star = (x₀ - x_star) -
        (x₀ - xN) by abel, inner_sub_right], norm_sub_smul_sq (A xN) (x₀ - x_star)
      (div_nonneg (mul_nonneg zero_le_two hL_pos.le) (Nat.cast_nonneg N))]
  field_simp; ring
/-- Full PEP certificate identity for `FEG` (`1 ≤ N`). -/
theorem feg_full_pep_certificate (A : H → H) {L : ℝ} (hL_pos : 0 < L) {N : ℕ} (hN : 1 ≤ N)
    (x₀ x_star : H) (hx_star : A x_star = 0) :
    ‖A (fegIter A L x₀ N)‖ ^ 2 - (4 * L ^ 2 / (N : ℝ) ^ 2) * ‖x₀ - x_star‖ ^ 2 =
      -(∑ j ∈ Finset.Ico 1 N, (4 * L * (j : ℝ) * ((j : ℝ) + 1) / (N : ℝ) ^ 2) *
          monoGap A (fegIter A L x₀ j) (fegIter A L x₀ (j + 1))) -
        (4 * L / (N : ℝ)) * monoGap A (fegIter A L x₀ N) x_star -
        (∑ j ∈ Finset.range N, (2 * ((j : ℝ) + 1) ^ 2 / (N : ℝ) ^ 2) *
          lipGap A L (fegHalf A L x₀ j) (fegIter A L x₀ (j + 1))) -
        ‖(2 * L / (N : ℝ)) • (x₀ - x_star) - A (fegIter A L x₀ N)‖ ^ 2 := by
  have htel := Finset.sum_range_sub' (fegLyapunov A L x₀ N) N
  simp_rw [fegLyapunov_step_eq A hL_pos hN x₀] at htel
  rw [fegLyapunov_zero, Finset.sum_add_distrib] at htel
  have hmono0 : ∑ j ∈ Finset.range N, (4 * L * (j : ℝ) * ((j : ℝ) + 1) / (N : ℝ) ^ 2) *
      monoGap A (fegIter A L x₀ j) (fegIter A L x₀ (j + 1)) =
    ∑ j ∈ Finset.Ico 1 N, (4 * L * (j : ℝ) * ((j : ℝ) + 1) / (N : ℝ) ^ 2) *
      monoGap A (fegIter A L x₀ j) (fegIter A L x₀ (j + 1)) := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hN]; simp
  rw [hmono0] at htel
  rw [feg_terminal_identity A hL_pos hN x₀ x_star hx_star, norm_sub_rev (A (fegIter A L x₀ N))]
  linarith
/-- Convergence rate of `FEG` for `L`-Lipschitz monotone operators (`1 ≤ N`). -/
theorem feg_convergence {A : H → H} (hA_mono : IsMonotoneOperator A)
    {L : ℝ} (hL_pos : 0 < L) (hA_lip : ∀ x y : H, ‖A x - A y‖ ≤ L * ‖x - y‖)
    {N : ℕ} (hN : 1 ≤ N) (x₀ x_star : H) (hx_star : A x_star = 0) :
    ‖A (fegIter A L x₀ N)‖ ^ 2 ≤ (4 * L ^ 2 / (N : ℝ) ^ 2) * ‖x₀ - x_star‖ ^ 2 := by
  have hid := feg_terminal_identity A hL_pos hN x₀ x_star hx_star
  have hmono := fegLyapunov_antitone hA_mono hL_pos hA_lip hN x₀ (Nat.zero_le N)
  rw [fegLyapunov_zero] at hmono
  have hsq : 0 ≤ ‖A (fegIter A L x₀ N) - (2 * L / (N : ℝ)) • (x₀ - x_star)‖ ^ 2 := sq_nonneg _
  linarith [mul_nonneg (by positivity : 0 ≤ 4 * L / (N : ℝ))
    (monoGap_nonneg hA_mono (fegIter A L x₀ N) x_star)]
end FEG

/-! ### Dual Fast Extragradient (`Dual-FEG`) and Minimax Saddle-Point Specialization -/
section DualFEG
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
/-- State trajectory `(x_k, z_k)` generated by `Dual-FEG` with `z_0 = 0`. -/
noncomputable def dualFegState (A : H → H) (L : ℝ) (N : ℕ) (x₀ : H) : ℕ → H × H
  | 0 => (x₀, 0)
  | k + 1 => let s := dualFegState A L N x₀ k; let xh := s.1 - (1 / L) • s.2 - (1 / L) • A s.1
      let m : ℝ := (N : ℝ) - (k : ℝ)
      (xh - (((m - 1) / m) * (1 / L)) • (A xh - A s.1), ((m - 1) / m) • s.2 - (1 / m) • A xh)
/-- Primary iterate `x_k` of `Dual-FEG`. -/
noncomputable def dualFegIter (A : H → H) (L : ℝ) (N : ℕ) (x₀ : H) (k : ℕ) : H :=
  (dualFegState A L N x₀ k).1
/-- Dual iterate `z_k` of `Dual-FEG`. -/
noncomputable def dualFegZ (A : H → H) (L : ℝ) (N : ℕ) (x₀ : H) (k : ℕ) : H :=
  (dualFegState A L N x₀ k).2
/-- Half-step iterate `x_{k + 1/2}` of `Dual-FEG`. -/
noncomputable def dualFegHalf (A : H → H) (L : ℝ) (N : ℕ) (x₀ : H) (k : ℕ) : H :=
  dualFegIter A L N x₀ k - (1 / L) • dualFegZ A L N x₀ k - (1 / L) • A (dualFegIter A L N x₀ k)
/-- Update equation for `dualFegIter` at step `k + 1`. -/
@[simp, grind =] theorem dualFegIter_succ (A : H → H) (L : ℝ) (N : ℕ) (x₀ : H) (k : ℕ) :
    dualFegIter A L N x₀ (k + 1) = dualFegHalf A L N x₀ k -
      ((((N : ℝ) - (k : ℝ) - 1) / ((N : ℝ) - (k : ℝ))) * (1 / L)) •
        (A (dualFegHalf A L N x₀ k) - A (dualFegIter A L N x₀ k)) := rfl
/-- Update equation for `dualFegZ` at step `k + 1`. -/
@[simp, grind =] theorem dualFegZ_succ (A : H → H) (L : ℝ) (N : ℕ) (x₀ : H) (k : ℕ) :
    dualFegZ A L N x₀ (k + 1) = (((N : ℝ) - (k : ℝ) - 1) / ((N : ℝ) - (k : ℝ))) •
      dualFegZ A L N x₀ k - (1 / ((N : ℝ) - (k : ℝ))) • A (dualFegHalf A L N x₀ k) := rfl
/-- Lyapunov function `V_k` for `Dual-FEG` (`k < N` and terminal `k = N`). -/
noncomputable def dualFegLyapunov (A : H → H) (L : ℝ) (N : ℕ) (x₀ x_star : H) (k : ℕ) : ℝ :=
  let xN := dualFegIter A L N x₀ N
  if k < N then
    let xk := dualFegIter A L N x₀ k; let zk := dualFegZ A L N x₀ k
    (-(4 * L / (N : ℝ))) * ⟪x₀ - xN, A xN⟫_ℝ +
      (4 * L / ((N : ℝ) - (k : ℝ))) * ⟪xk - xN, zk⟫_ℝ +
      (4 * L / ((N : ℝ) - (k : ℝ))) * ⟪xk - xN, A xN⟫_ℝ - 2 * ‖zk‖ ^ 2 - 4 * ⟪zk, A xN⟫_ℝ
  else 2 * ‖A xN‖ ^ 2 - (4 * L / (N : ℝ)) * ⟪A xN, x₀ - x_star⟫_ℝ
/-- Value of `dualFegLyapunov` for interior indices `k < N`. -/
theorem dualFegLyapunov_lt (A : H → H) (L : ℝ) {N k : ℕ} (hk : k < N) (x₀ x_star : H) :
    dualFegLyapunov A L N x₀ x_star k =
      -(4 * L / (N : ℝ)) * ⟪x₀ - dualFegIter A L N x₀ N, A (dualFegIter A L N x₀ N)⟫_ℝ +
        (4 * L / ((N : ℝ) - (k : ℝ))) *
          ⟪dualFegIter A L N x₀ k - dualFegIter A L N x₀ N, dualFegZ A L N x₀ k⟫_ℝ +
        (4 * L / ((N : ℝ) - (k : ℝ))) *
          ⟪dualFegIter A L N x₀ k - dualFegIter A L N x₀ N, A (dualFegIter A L N x₀ N)⟫_ℝ -
        2 * ‖dualFegZ A L N x₀ k‖ ^ 2 -
        4 * ⟪dualFegZ A L N x₀ k, A (dualFegIter A L N x₀ N)⟫_ℝ := by simp [dualFegLyapunov, hk]
/-- Terminal value of `dualFegLyapunov` at `k = N`. -/
theorem dualFegLyapunov_last (A : H → H) (L : ℝ) (N : ℕ) (x₀ x_star : H) :
    dualFegLyapunov A L N x₀ x_star N = 2 * ‖A (dualFegIter A L N x₀ N)‖ ^ 2 -
      (4 * L / (N : ℝ)) * ⟪A (dualFegIter A L N x₀ N), x₀ - x_star⟫_ℝ := by simp [dualFegLyapunov]
/-- Initial value `V_0 = 0` for `Dual-FEG` (`1 ≤ N`). -/
@[simp] theorem dualFegLyapunov_zero (A : H → H) (L : ℝ) {N : ℕ} (hN : 1 ≤ N) (x₀ x_star : H) :
    dualFegLyapunov A L N x₀ x_star 0 = 0 := by
  have h0 : 0 < N := hN; simp [dualFegLyapunov, h0, dualFegIter, dualFegZ, dualFegState]
/-- Interior step identity for `Dual-FEG` (`k + 1 < N`). -/
theorem dualFegLyapunov_step_eq (A : H → H) {L : ℝ} (hL_pos : 0 < L) {N k : ℕ}
    (hk : k + 1 < N) (x₀ x_star : H) :
    dualFegLyapunov A L N x₀ x_star k - dualFegLyapunov A L N x₀ x_star (k + 1) =
      (4 * L / (((N : ℝ) - (k : ℝ) - 1) * ((N : ℝ) - (k : ℝ)))) *
          monoGap A (dualFegHalf A L N x₀ k) (dualFegIter A L N x₀ N) +
        (2 / ((N : ℝ) - (k : ℝ)) ^ 2) *
          lipGap A L (dualFegIter A L N x₀ k) (dualFegHalf A L N x₀ k) := by
  have hk0 : k < N := Nat.lt_of_succ_lt hk
  rw [dualFegLyapunov_lt A L hk0 x₀ x_star, dualFegLyapunov_lt A L hk x₀ x_star]
  set x := dualFegIter A L N x₀ k; set z := dualFegZ A L N x₀ k
  set h := dualFegHalf A L N x₀ k; set xN := dualFegIter A L N x₀ N
  set gx := A x; set gh := A h; set gN := A xN; set m : ℝ := (N : ℝ) - (k : ℝ)
  have hm_pos : 0 < m := by have : (k : ℝ) < (N : ℝ) := Nat.cast_lt.mpr hk0; dsimp [m]; linarith
  have hm1_pos : 0 < m - 1 := by
    have : ((k + 1 : ℕ) : ℝ) < (N : ℝ) := Nat.cast_lt.mpr hk; dsimp [m]; push_cast at this; linarith
  have hL0 : L ≠ 0 := hL_pos.ne'; have hh : h = x - (1 / L) • z - (1 / L) • gx := rfl
  have hx1_x : dualFegIter A L N x₀ (k + 1) - x =
      -(1 / L) • z - (1 / (m * L)) • gx - (((m - 1) / m) * (1 / L)) • gh := by
    have hs := dualFegIter_succ A L N x₀ k
    change dualFegIter A L N x₀ (k + 1) = h - (((m - 1) / m) * (1 / L)) • (gh - gx) at hs
    rw [hs, hh, show 1 / (m * L) = 1 / L - ((m - 1) / m) * (1 / L) by field_simp; ring]; module
  have hz1 : dualFegZ A L N x₀ (k + 1) = ((m - 1) / m) • z - (1 / m) • gh := dualFegZ_succ ..
  have hnorm_z1 : ‖((m - 1) / m) • z - (1 / m) • gh‖ ^ 2 = ((m - 1) / m) ^ 2 * ‖z‖ ^ 2 -
      2 * (((m - 1) / m) * (1 / m)) * ⟪z, gh⟫_ℝ + (1 / m) ^ 2 * ‖gh‖ ^ 2 :=
    norm_smul_sub_smul_sq z gh (div_nonneg (by linarith) hm_pos.le) (by positivity)
  have hgap_m : monoGap A h xN = ⟪x, gh⟫_ℝ - ⟪xN, gh⟫_ℝ - (⟪x, gN⟫_ℝ - ⟪xN, gN⟫_ℝ) -
      (1 / L) * ⟪z, gh⟫_ℝ + (1 / L) * ⟪z, gN⟫_ℝ - (1 / L) * ⟪gx, gh⟫_ℝ + (1 / L) * ⟪gx, gN⟫_ℝ := by
    dsimp [monoGap]; change ⟪h - xN, gh - gN⟫_ℝ = _
    rw [hh, show x - (1 / L) • z - (1 / L) • gx - xN =
        (x - xN) - (1 / L) • z - (1 / L) • gx by abel]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left]; ring
  have hgap_l : lipGap A L x h = L ^ 2 * ((1 / L) ^ 2 * ‖z‖ ^ 2 +
      2 * ((1 / L) * (1 / L)) * ⟪z, gx⟫_ℝ + (1 / L) ^ 2 * ‖gx‖ ^ 2) -
      (‖gx‖ ^ 2 - 2 * ⟪gx, gh⟫_ℝ + ‖gh‖ ^ 2) := by
    dsimp [lipGap]; rw [show x - h = (1 / L) • z + (1 / L) • gx by rw [hh]; abel, norm_add_sq_real,
      norm_smul, norm_smul, Real.norm_of_nonneg (by positivity), real_inner_smul_left,
      real_inner_smul_right, norm_sub_sq_real gx gh]; ring
  rw [show (N : ℝ) - ((k + 1 : ℕ) : ℝ) = m - 1 by push_cast; dsimp [m]; ring,
    show dualFegIter A L N x₀ (k + 1) - xN = (x - xN) + (dualFegIter A L N x₀ (k + 1) - x) by abel,
    inner_add_left, inner_add_left, hx1_x, hz1, hnorm_z1, hgap_m, hgap_l]
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq]
  rw [real_inner_comm gh x, real_inner_comm gh xN, real_inner_comm gh gx, real_inner_comm gh z,
    real_inner_comm gx z]; field_simp; ring
/-- Terminal step identity `V_{N-1} - V_N` for `Dual-FEG` (`1 ≤ N`). -/
theorem dualFegLyapunov_terminal_eq (A : H → H) {L : ℝ} (hL_pos : 0 < L)
    {N : ℕ} (hN : 1 ≤ N) (x₀ x_star : H) (hx_star : A x_star = 0) :
    dualFegLyapunov A L N x₀ x_star (N - 1) - dualFegLyapunov A L N x₀ x_star N =
      (4 * L / (N : ℝ)) * monoGap A (dualFegIter A L N x₀ N) x_star +
        2 * lipGap A L (dualFegIter A L N x₀ (N - 1)) (dualFegIter A L N x₀ N) := by
  have hpred : N - 1 < N := Nat.sub_lt hN zero_lt_one
  have hsucc : N - 1 + 1 = N := Nat.sub_add_cancel hN
  rw [dualFegLyapunov_lt A L hpred x₀ x_star, dualFegLyapunov_last]
  set x_prev := dualFegIter A L N x₀ (N - 1); set xN := dualFegIter A L N x₀ N
  set z_prev := dualFegZ A L N x₀ (N - 1); set a := A x_prev; set b := A xN
  have hden1 : (N : ℝ) - ((N - 1 : ℕ) : ℝ) = 1 := by rw [Nat.cast_sub hN, Nat.cast_one]; ring
  have hxN_eq : xN = x_prev - (1 / L) • z_prev - (1 / L) • a := by
    have hs := dualFegIter_succ A L N x₀ (N - 1)
    rw [hsucc, hden1, sub_self, zero_div, zero_mul, zero_smul, sub_zero] at hs; exact hs
  have hz_prev : z_prev = L • (x_prev - xN) - a := by
    have h2 := congrArg (L • ·)
      (show (1 / L) • z_prev = x_prev - xN - (1 / L) • a by rw [hxN_eq]; abel)
    rwa [smul_smul, mul_one_div_cancel hL_pos.ne', one_smul, smul_sub, smul_smul,
      mul_one_div_cancel hL_pos.ne', one_smul] at h2
  have hnorm_z : ‖L • (x_prev - xN) - a‖ ^ 2 =
      L ^ 2 * ‖x_prev - xN‖ ^ 2 - 2 * L * ⟪x_prev - xN, a⟫_ℝ + ‖a‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_left, norm_smul,
      Real.norm_of_nonneg hL_pos.le, mul_pow]; ring
  rw [hden1, div_one, hz_prev, hnorm_z, show monoGap A xN x_star = ⟪xN - x_star, b⟫_ℝ by
      dsimp [monoGap]; rw [hx_star, sub_zero], show ⟪x₀ - xN, b⟫_ℝ = ⟪b, x₀ - x_star⟫_ℝ -
      ⟪xN - x_star, b⟫_ℝ by rw [real_inner_comm (x₀ - x_star) b, show x₀ - xN =
        (x₀ - x_star) - (xN - x_star) by abel, inner_sub_left],
    inner_sub_right (x_prev - xN) (L • (x_prev - xN)) a, real_inner_smul_right,
    inner_sub_left (L • (x_prev - xN)) a b, real_inner_smul_left, real_inner_self_eq_norm_sq]
  dsimp [lipGap]; rw [norm_sub_sq_real a b]
  field_simp [hL_pos.ne', show (N : ℝ) ≠ 0 by positivity]; ring
/-- Full PEP certificate identity for `Dual-FEG` (`1 ≤ N`). -/
theorem dualFeg_full_pep_certificate (A : H → H) {L : ℝ} (hL_pos : 0 < L) {N : ℕ} (hN : 1 ≤ N)
    (x₀ x_star : H) (hx_star : A x_star = 0) :
    ‖A (dualFegIter A L N x₀ N)‖ ^ 2 - (4 * L ^ 2 / (N : ℝ) ^ 2) * ‖x₀ - x_star‖ ^ 2 =
      -(∑ j ∈ Finset.range (N - 1),
          (4 * L / (((N : ℝ) - (j : ℝ) - 1) * ((N : ℝ) - (j : ℝ)))) *
            monoGap A (dualFegHalf A L N x₀ j) (dualFegIter A L N x₀ N)) -
        (4 * L / (N : ℝ)) * monoGap A (dualFegIter A L N x₀ N) x_star -
        (∑ j ∈ Finset.range (N - 1), (2 / ((N : ℝ) - (j : ℝ)) ^ 2) *
          lipGap A L (dualFegIter A L N x₀ j) (dualFegHalf A L N x₀ j)) -
        2 * lipGap A L (dualFegIter A L N x₀ (N - 1)) (dualFegIter A L N x₀ N) -
        ‖A (dualFegIter A L N x₀ N) - (2 * L / (N : ℝ)) • (x₀ - x_star)‖ ^ 2 := by
  have htel : dualFegLyapunov A L N x₀ x_star 0 - dualFegLyapunov A L N x₀ x_star (N - 1) =
      (∑ j ∈ Finset.range (N - 1),
          (4 * L / (((N : ℝ) - (j : ℝ) - 1) * ((N : ℝ) - (j : ℝ)))) *
            monoGap A (dualFegHalf A L N x₀ j) (dualFegIter A L N x₀ N)) +
        ∑ j ∈ Finset.range (N - 1), (2 / ((N : ℝ) - (j : ℝ)) ^ 2) *
          lipGap A L (dualFegIter A L N x₀ j) (dualFegHalf A L N x₀ j) := by
    rw [← Finset.sum_range_sub' (dualFegLyapunov A L N x₀ x_star) (N - 1), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    exact dualFegLyapunov_step_eq A hL_pos (by have := Finset.mem_range.mp hj; omega) x₀ x_star
  rw [dualFegLyapunov_zero A L hN x₀ x_star] at htel
  have hterm := dualFegLyapunov_terminal_eq A hL_pos hN x₀ x_star hx_star
  rw [dualFegLyapunov_last] at hterm
  have hsq := norm_sub_smul_sq (A (dualFegIter A L N x₀ N)) (x₀ - x_star)
    (div_nonneg (mul_nonneg zero_le_two hL_pos.le) (Nat.cast_nonneg N))
  rw [show 2 * (2 * L / (N : ℝ)) = 4 * L / (N : ℝ) by ring,
    show (2 * L / (N : ℝ)) ^ 2 = 4 * L ^ 2 / (N : ℝ) ^ 2 by ring] at hsq
  linarith
/-- Antitonicity of `dualFegLyapunov` along `0 ≤ i ≤ j ≤ N` (`1 ≤ N`). -/
theorem dualFegLyapunov_antitone {A : H → H} (hA_mono : IsMonotoneOperator A)
    {L : ℝ} (hL_pos : 0 < L) (hA_lip : ∀ x y : H, ‖A x - A y‖ ≤ L * ‖x - y‖)
    {N : ℕ} (hN : 1 ≤ N) (x₀ x_star : H) (hx_star : A x_star = 0)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ N) :
    dualFegLyapunov A L N x₀ x_star j ≤ dualFegLyapunov A L N x₀ x_star i := by
  refine antitone_nat_le (fun k hk ↦ ?_) hij hj
  rcases lt_or_eq_of_le (Nat.succ_le_of_lt hk) with hk1 | hk1
  · have hid := dualFegLyapunov_step_eq A hL_pos hk1 x₀ x_star
    have hk_r : (k : ℝ) < (N : ℝ) := Nat.cast_lt.mpr hk
    have hk1_r : ((k + 1 : ℕ) : ℝ) < (N : ℝ) := Nat.cast_lt.mpr hk1; push_cast at hk1_r
    have hc1 : 0 ≤ 4 * L / (((N : ℝ) - (k : ℝ) - 1) * ((N : ℝ) - (k : ℝ))) :=
      div_nonneg (by positivity) (mul_nonneg (by linarith) (by linarith))
    linarith [mul_nonneg hc1 (monoGap_nonneg hA_mono (dualFegHalf A L N x₀ k)
        (dualFegIter A L N x₀ N)), mul_nonneg (by positivity : 0 ≤ 2 / ((N : ℝ) - (k : ℝ)) ^ 2)
        (lipGap_nonneg hL_pos.le hA_lip (dualFegIter A L N x₀ k) (dualFegHalf A L N x₀ k))]
  · have hk_pred : k = N - 1 := by omega
    subst hk_pred; rw [Nat.sub_add_cancel hN]
    have hid := dualFegLyapunov_terminal_eq A hL_pos hN x₀ x_star hx_star
    linarith [mul_nonneg (by positivity : 0 ≤ 4 * L / (N : ℝ))
        (monoGap_nonneg hA_mono (dualFegIter A L N x₀ N) x_star), mul_nonneg zero_le_two
        (lipGap_nonneg hL_pos.le hA_lip (dualFegIter A L N x₀ (N - 1)) (dualFegIter A L N x₀ N))]
/-- Convergence rate of `Dual-FEG` for `L`-Lipschitz monotone operators (`1 ≤ N`). -/
theorem dualFeg_convergence {A : H → H} (hA_mono : IsMonotoneOperator A)
    {L : ℝ} (hL_pos : 0 < L) (hA_lip : ∀ x y : H, ‖A x - A y‖ ≤ L * ‖x - y‖)
    {N : ℕ} (hN : 1 ≤ N) (x₀ x_star : H) (hx_star : A x_star = 0) :
    ‖A (dualFegIter A L N x₀ N)‖ ^ 2 ≤ (4 * L ^ 2 / (N : ℝ) ^ 2) * ‖x₀ - x_star‖ ^ 2 := by
  have hmono := dualFegLyapunov_antitone hA_mono hL_pos hA_lip hN x₀ x_star hx_star
    (Nat.zero_le N) le_rfl
  rw [dualFegLyapunov_zero A L hN x₀ x_star, dualFegLyapunov_last] at hmono
  have hsq : 0 ≤ ‖A (dualFegIter A L N x₀ N) - (2 * L / (N : ℝ)) • (x₀ - x_star)‖ ^ 2 := sq_nonneg _
  rw [norm_sub_smul_sq _ _ (div_nonneg (mul_nonneg zero_le_two hL_pos.le) (Nat.cast_nonneg N)),
    show 2 * (2 * L / (N : ℝ)) = 4 * L / (N : ℝ) by ring,
    show (2 * L / (N : ℝ)) ^ 2 = 4 * L ^ 2 / (N : ℝ) ^ 2 by ring] at hsq; linarith
end DualFEG

section MinimaxSaddle
variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
/-- Convergence rate of `FEG` for smooth convex-concave minimax saddle-point problems (`1 ≤ N`). -/
theorem feg_minimax_convergence {ϕ : WithLp 2 (H₁ × H₂) → ℝ}
    {gu : WithLp 2 (H₁ × H₂) → H₁} {gv : WithLp 2 (H₁ × H₂) → H₂}
    (hϕ : ∀ x : WithLp 2 (H₁ × H₂), HasGradientAt ϕ (WithLp.toLp 2 (gu x, gv x)) x)
    (hconv : ∀ v : H₂, ConvexOn ℝ univ (fun u : H₁ ↦ ϕ (WithLp.toLp 2 (u, v))))
    (hconc : ∀ u : H₁, ConcaveOn ℝ univ (fun v : H₂ ↦ ϕ (WithLp.toLp 2 (u, v))))
    {L : ℝ} (hL_pos : 0 < L)
    (hLip : ∀ x y : WithLp 2 (H₁ × H₂),
      ‖WithLp.toLp 2 (gu x, gv x) - WithLp.toLp 2 (gu y, gv y)‖ ≤ L * ‖x - y‖)
    {N : ℕ} (hN : 1 ≤ N) (x₀ x_star : WithLp 2 (H₁ × H₂)) (hx_star : IsSaddlePoint ϕ x_star) :
    ‖saddleGradOp gu gv (fegIter (saddleGradOp gu gv) L x₀ N)‖ ^ 2 ≤
      (4 * L ^ 2 / (N : ℝ) ^ 2) * ‖x₀ - x_star‖ ^ 2 :=
  feg_convergence (saddleGradOp_isMonotoneOperator hϕ hconv hconc) hL_pos
    (saddleGradOp_lipschitz_of_grad_lipschitz gu gv hLip) hN x₀ x_star
    ((isSaddlePoint_iff_saddleGradOp_eq_zero (hϕ x_star) (hconv x_star.ofLp.2)
      (hconc x_star.ofLp.1)).mp hx_star)
/-- Convergence rate of `Dual-FEG` for smooth convex-concave minimax saddle-point problems
(`1 ≤ N`). -/
theorem dualFeg_minimax_convergence {ϕ : WithLp 2 (H₁ × H₂) → ℝ}
    {gu : WithLp 2 (H₁ × H₂) → H₁} {gv : WithLp 2 (H₁ × H₂) → H₂}
    (hϕ : ∀ x : WithLp 2 (H₁ × H₂), HasGradientAt ϕ (WithLp.toLp 2 (gu x, gv x)) x)
    (hconv : ∀ v : H₂, ConvexOn ℝ univ (fun u : H₁ ↦ ϕ (WithLp.toLp 2 (u, v))))
    (hconc : ∀ u : H₁, ConcaveOn ℝ univ (fun v : H₂ ↦ ϕ (WithLp.toLp 2 (u, v))))
    {L : ℝ} (hL_pos : 0 < L)
    (hLip : ∀ x y : WithLp 2 (H₁ × H₂),
      ‖WithLp.toLp 2 (gu x, gv x) - WithLp.toLp 2 (gu y, gv y)‖ ≤ L * ‖x - y‖)
    {N : ℕ} (hN : 1 ≤ N) (x₀ x_star : WithLp 2 (H₁ × H₂)) (hx_star : IsSaddlePoint ϕ x_star) :
    ‖saddleGradOp gu gv (dualFegIter (saddleGradOp gu gv) L N x₀ N)‖ ^ 2 ≤
      (4 * L ^ 2 / (N : ℝ) ^ 2) * ‖x₀ - x_star‖ ^ 2 :=
  dualFeg_convergence (saddleGradOp_isMonotoneOperator hϕ hconv hconc) hL_pos
    (saddleGradOp_lipschitz_of_grad_lipschitz gu gv hLip) hN x₀ x_star
    ((isSaddlePoint_iff_saddleGradOp_eq_zero (hϕ x_star) (hconv x_star.ofLp.2)
      (hconc x_star.ofLp.1)).mp hx_star)
end MinimaxSaddle

end Papers.arxiv_2606_26077
