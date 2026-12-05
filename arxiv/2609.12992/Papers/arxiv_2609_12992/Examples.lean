module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Zaupa, Mikael Johansson, "An
   Adaptive Multi-Parameter ADMM Algorithm for Embedded MPC", arXiv:2609.12992 (v1),
   https://arxiv.org/abs/2609.12992. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_12992.SuperlinearConvergence

import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Sparse Formulation Superlinear Convergence, Erratum Counterexample, and Intended-Domain Witness

This module formalizes three remaining mathematical components for `arXiv:2609.12992v1`:

1. **Unclipped Sparse-Condensed Equivalence & Sparse KKT Residual Superlinear Convergence**
   (Section III.B, lines 576–582): Full-sequence equivalence for unclipped AMP-ADMM penalty updates
   (deriving $w_s^{(k+1)} = F w_d^{(k+1)} + e_0$ inductively from sparse $w$-update optimality and
   condensed $w$-update uniqueness) and transfer of the $e^{-\Theta(k^2)}$ superlinear KKT residual
   convergence rate from the condensed QP Eq. `(2)` to the sparse OCP formulation Eq. `(3)`
   (`\label{eq:sparse_qp}`), including a specialization to strictly convex QPs ($H \succ 0$).
2. **Full-Hypothesis Counterexample to Unshifted Theorem 1** (`README.md#formalization-notes` §1):
   On
   `EuclideanSpace ℝ (Fin 1)` with $f(w) = \frac{1}{2}\|w\|^2$, box $[0, 1]$,
   $(w^\star, z^\star, y^\star) = (0, 0, 0)$, and exact ADMM + unclipped AMP-ADMM iterates starting
   from $(w^{(0)}, z^{(0)}, y^{(0)}, \rho^{(0)}) = (0, 1, 0, 1)$, every standing and local
   hypothesis of Theorem 1 holds (even with $\bar{K} = 0$), yet the literal unshifted display
   $\|w^{(k+1)} - w^\star\| \le C \exp(-\theta k^2) \|w^{(0)} - w^\star\|$ fails for every
   $k \in \mathbb{N}$ and all $C, \theta \in \mathbb{R}$.
3. **2D Non-Degenerate Intended-Domain Non-Vacuity Witness**: On `EuclideanSpace ℝ (Fin 2)` with
   $f(w) = \frac{1}{2} \|w\|^2 - 2 w_0$, box $[-1, 1]^2$, and
   $(w^\star, z^\star, y^\star) = ((1, 0), (1, 0), (1, 0))$, both the active set
   $\mathbb{A} = \{0\}$ and inactive set $\mathbb{I} = \{1\}$ are nonempty, every hypothesis of
   `thm_superlinear_convergence`, `thm_superlinear_convergence_base`, and
   `thm_kkt_residuals_superlinear_convergence` holds simultaneously, and $w^{(k)} \neq w^\star$ for
   every $k \in \mathbb{N}$.

## Main declarations

- `Papers.«arxiv-2609.12992».sparse_condensed_admm_seq_equiv_unclipped`
- `Papers.«arxiv-2609.12992».sparse_admm_kkt_residuals_superlinear_convergence`
- `Papers.«arxiv-2609.12992».sparse_qp_admm_kkt_residuals_superlinear_convergence`
- `Papers.«arxiv-2609.12992».thm_superlinear_convergence_unshifted_counterexample`
- `Papers.«arxiv-2609.12992».thm_superlinear_convergence_nonvacuous_witness`

## Source correspondence

- `main.tex`, lines 576–582 (Section III.B sparse-condensed remark):
  `sparse_condensed_admm_seq_equiv_unclipped`, `sparse_admm_kkt_residuals_superlinear_convergence`,
  `sparse_qp_admm_kkt_residuals_superlinear_convergence`.
- `main.tex`, lines 399–410 (`\label{thm:superlinear_convergence}`):
  `thm_superlinear_convergence_unshifted_counterexample`,
  `thm_superlinear_convergence_nonvacuous_witness`.
-/

public section

namespace Papers.arxiv_2609_12992

open Matrix Set
open scoped Gradient InnerProductSpace

/-! ### Section III.B Remark: Unclipped Sparse-Condensed Equivalence and Sparse Superlinear Rate -/

section SparseSuperlinearRate

variable {n ns m : Type*}

/-- **Section III.B Remark (lines 576–582), unclipped penalty case**: Running AMP-ADMM with
unclipped penalty updates ($\underline{\rho} = 0, \overline{\rho} = +\infty$) on the sparse and
condensed formulations with compatible initialization $z_s^{(0)} = z_d^{(0)} + c_0$,
$y_s^{(0)} = y_d^{(0)}$, $\rho_s^{(0)} = \rho_d^{(0)}$, and sparse $w$-updates minimizing over
$\mathcal{X} = \mathrm{range}(\Phi)$ (with unique condensed $w$-minimizers) produces
$w_s^{(k+1)} = F w_d^{(k+1)} + e_0$, identical dual iterates $y_s^{(k)} = y_d^{(k)}$, shifted
$z$-iterates $z_s^{(k)} = z_d^{(k)} + c_0$, identical penalty sequences
$\rho_s^{(k)} = \rho_d^{(k)}$, identical primal residuals $r_{p,s}^{(k+1)} = r_{p,d}^{(k+1)}$,
identical $z$-increments, and $r_{d,d}^{(k+1)} = F^\top r_{d,s}^{(k+1)}$ for all
$k \in \mathbb{N}$. -/
theorem sparse_condensed_admm_seq_equiv_unclipped [Fintype n] [Fintype ns] [Fintype m]
    (fd : EuclideanSpace ℝ n → ℝ) (fs : EuclideanSpace ℝ ns → ℝ)
    (F : Matrix ns n ℝ) (e₀ : EuclideanSpace ℝ ns)
    (Gd : Matrix m n ℝ) (Gs : Matrix m ns ℝ)
    (ad bd : EuclideanSpace ℝ m) (hab : ∀ i, ad i ≤ bd i)
    (hf_eq : ∀ w, fs (affineRolloutMap F e₀ w) = fd w)
    (hG_eq : Gs * F = Gd)
    (η μ₁ μ₂ ε α : ℝ)
    {wd : ℕ → EuclideanSpace ℝ n} {ws : ℕ → EuclideanSpace ℝ ns}
    {zd zs yd ys : ℕ → EuclideanSpace ℝ m} {ρd ρs : ℕ → m → ℝ}
    (hwd_uniq : ∀ k w, IsAdmmWUpdate fd Gd (ρd k) (zd k) (yd k) w → w = wd (k + 1))
    (hws_step : ∀ k,
      ws (k + 1) ∈ Set.range (affineRolloutMap F e₀) ∧
        ∀ w ∈ Set.range (affineRolloutMap F e₀),
          admmWSubproblemObj fs Gs (ρs k) (zs k) (ys k) (ws (k + 1)) ≤
            admmWSubproblemObj fs Gs (ρs k) (zs k) (ys k) w)
    (hz₀ : zs 0 = zd 0 + WithLp.toLp 2 (Gs *ᵥ e₀.ofLp))
    (hy₀ : ys 0 = yd 0)
    (hρ₀ : ρs 0 = ρd 0)
    (hzd_step : ∀ k, zd (k + 1) = admmZUpdate Gd ad bd hab (ρd k) (wd (k + 1)) (yd k))
    (hzs_step : ∀ k, zs (k + 1) =
      admmZUpdate Gs (ad + WithLp.toLp 2 (Gs *ᵥ e₀.ofLp)) (bd + WithLp.toLp 2 (Gs *ᵥ e₀.ofLp))
        (fun i ↦ add_le_add_left (hab i) _) (ρs k) (ws (k + 1)) (ys k))
    (hyd_step : ∀ k, yd (k + 1) = admmYUpdate Gd (ρd k) (wd (k + 1)) (zd (k + 1)) (yd k))
    (hys_step : ∀ k, ys (k + 1) = admmYUpdate Gs (ρs k) (ws (k + 1)) (zs (k + 1)) (ys k))
    (hρd_step : ∀ k i, ρd (k + 1) i =
      ampAdmmRhoUpdateUnclipped Gd η μ₁ μ₂ ε α
        (wd (k + 1)) (zd (k + 1)) (zd k) (yd (k + 1)) (ρd k) i)
    (hρs_step : ∀ k i, ρs (k + 1) i =
      ampAdmmRhoUpdateUnclipped Gs η μ₁ μ₂ ε α
        (ws (k + 1)) (zs (k + 1)) (zs k) (ys (k + 1)) (ρs k) i) :
    let c₀ : EuclideanSpace ℝ m := WithLp.toLp 2 (Gs *ᵥ e₀.ofLp)
    (∀ k, zs k = zd k + c₀ ∧ ys k = yd k ∧ ρs k = ρd k) ∧
    (∀ k,
      ws (k + 1) = affineRolloutMap F e₀ (wd (k + 1)) ∧
      admmPrimalResidual Gs (ws (k + 1)) (zs (k + 1)) =
        admmPrimalResidual Gd (wd (k + 1)) (zd (k + 1)) ∧
      zs (k + 1) - zs k = zd (k + 1) - zd k ∧
      admmDualResidual Gd (ρd k) (zd (k + 1)) (zd k) =
        WithLp.toLp 2 (Fᵀ *ᵥ (admmDualResidual Gs (ρs k) (zs (k + 1)) (zs k)).ofLp)) := by
  intro c₀
  have hstep_w : ∀ k, zs k = zd k + c₀ → ys k = yd k → ρs k = ρd k →
      ws (k + 1) = affineRolloutMap F e₀ (wd (k + 1)) := by
    intro k hzk hyk hρk
    obtain ⟨⟨wTilde, hwTilde⟩, hmin_s⟩ := hws_step k
    rw [hzk, hyk, hρk, ← hwTilde] at hmin_s
    have hwTilde_min : IsAdmmWUpdate fd Gd (ρd k) (zd k) (yd k) wTilde :=
      (isAdmmWUpdate_sparse_iff_condensed fd fs F e₀ Gd Gs (ρd k) (zd k) (yd k)
        hf_eq hG_eq wTilde).mp hmin_s
    rw [← hwTilde, hwd_uniq k wTilde hwTilde_min]
  have hmain : ∀ k, zs k = zd k + c₀ ∧ ys k = yd k ∧ ρs k = ρd k := by
    intro k
    induction k with
    | zero => exact ⟨hz₀, hy₀, hρ₀⟩
    | succ k ih =>
      rcases ih with ⟨hz_ih, hy_ih, hρ_ih⟩
      have hw_k1 : ws (k + 1) = affineRolloutMap F e₀ (wd (k + 1)) :=
        hstep_w k hz_ih hy_ih hρ_ih
      have hstep :=
        (sparse_condensed_admm_step_equiv fd fs F e₀ Gd Gs ad bd hab (ρd k) (zd k) (yd k)
          hf_eq hG_eq).2 (wd (k + 1))
      have hzs_eq : zs (k + 1) = zd (k + 1) + c₀ := by
        rw [hzs_step k, hw_k1, hy_ih, hρ_ih, hzd_step k]
        exact hstep.1
      have hys_eq : ys (k + 1) = yd (k + 1) := by
        rw [hys_step k, hw_k1, hy_ih, hρ_ih, hzs_eq, hyd_step k, hzd_step k]
        simpa [hstep.1] using hstep.2.1
      have hz_diff : zs (k + 1) - zs k = zd (k + 1) - zd k := by
        rw [hzs_eq, hz_ih, add_sub_add_right_eq_sub]
      have hrp_eq :
          admmPrimalResidual Gs (ws (k + 1)) (zs (k + 1)) =
            admmPrimalResidual Gd (wd (k + 1)) (zd (k + 1)) := by
        rw [hw_k1, hzs_eq, hzd_step k]
        simpa [hstep.1] using hstep.2.2.2
      have hρ_eq : ρs (k + 1) = ρd (k + 1) := by
        funext i
        rw [hρs_step k i, hρd_step k i]
        simp only [ampAdmmRhoUpdateUnclipped_def, rhoTildeUpdate_def, rhoHatUpdate_def,
          safeguardedRatio_def, hρ_ih, hys_eq, hrp_eq, hz_diff]
      exact ⟨hzs_eq, hys_eq, hρ_eq⟩
  refine ⟨hmain, fun k ↦ ?_⟩
  rcases hmain k with ⟨hz_k, hy_k, hρ_k⟩
  rcases hmain (k + 1) with ⟨hz_k1, _, _⟩
  have hw_k1 : ws (k + 1) = affineRolloutMap F e₀ (wd (k + 1)) := hstep_w k hz_k hy_k hρ_k
  have hstep :=
    (sparse_condensed_admm_step_equiv fd fs F e₀ Gd Gs ad bd hab (ρd k) (zd k) (yd k)
      hf_eq hG_eq).2 (wd (k + 1))
  have hrp_eq :
      admmPrimalResidual Gs (ws (k + 1)) (zs (k + 1)) =
        admmPrimalResidual Gd (wd (k + 1)) (zd (k + 1)) := by
    rw [hw_k1, hz_k1, hzd_step k]
    simpa [hstep.1] using hstep.2.2.2
  have hz_diff : zs (k + 1) - zs k = zd (k + 1) - zd k := by
    rw [hz_k1, hz_k, add_sub_add_right_eq_sub]
  refine ⟨hw_k1, hrp_eq, hz_diff, ?_⟩
  rw [hρ_k]
  exact admmDualResidual_condensed_eq_transpose_sparse F Gd Gs hG_eq (ρd k) hz_diff

private lemma norm_toLp_mulVec_le_frobenius [Fintype ns] [Fintype m]
    (M : Matrix ns m ℝ) (v : EuclideanSpace ℝ m) :
    ‖WithLp.toLp 2 (M *ᵥ v.ofLp)‖ ≤ Real.sqrt (∑ i, ∑ j, (M i j) ^ 2) * ‖v‖ := by
  set S : ℝ := ∑ i, ∑ j, (M i j) ^ 2
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  have hfro_nn : 0 ≤ Real.sqrt S := Real.sqrt_nonneg S
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (mul_nonneg hfro_nn (norm_nonneg v))]
  refine Real.sqrt_le_sqrt ?_
  rw [mul_pow, Real.sq_sqrt hS_nn]
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, PiLp.inner_apply,
    PiLp.inner_apply, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hcs :
      (∑ j, M i j * v.ofLp j) ^ 2 ≤ (∑ j, (M i j) ^ 2) * (∑ j, (v.ofLp j) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ M i j) (fun j ↦ v.ofLp j)
  simpa [Matrix.mulVec, dotProduct, sq] using hcs

/-- **Section III.B Remark (lines 576–582)**: Superlinear convergence of the sparse OCP ADMM
KKT residuals Eq. `(3)` (`\label{eq:sparse_qp}`) transferred from the condensed box-constrained
formulation ($G_d = I$, $G_s F = I$) via compatible affine rollout initialization. -/
theorem sparse_admm_kkt_residuals_superlinear_convergence [Fintype ns] [Fintype m] [DecidableEq m]
    (fd : EuclideanSpace ℝ m → ℝ) (fs : EuclideanSpace ℝ ns → ℝ)
    (F : Matrix ns m ℝ) (e₀ : EuclideanSpace ℝ ns) (Gs : Matrix m ns ℝ)
    {ad bd wStar zStar yStar : EuclideanSpace ℝ m}
    (hab : ∀ i, ad i ≤ bd i)
    (hf_eq : ∀ w, fs (affineRolloutMap F e₀ w) = fd w)
    (hG_eq : Gs * F = (1 : Matrix m m ℝ))
    (hsol : IsBoxAdmmSolution (∇ fd) ad bd wStar zStar yStar)
    {r : ℝ} (hr : 0 ≤ r)
    (hf_c2 : ∀ x ∈ Metric.closedBall wStar r, ContDiffAt ℝ 2 fd x)
    (hf_pos : ∀ x ∈ Metric.closedBall wStar r, ∀ v ≠ 0, 0 < ⟪v, fderiv ℝ (∇ fd) x v⟫_ℝ)
    {Kbar : ℕ}
    {wd : ℕ → EuclideanSpace ℝ m} {ws : ℕ → EuclideanSpace ℝ ns}
    {zd zs yd ys : ℕ → EuclideanSpace ℝ m} {ρd ρs : ℕ → m → ℝ}
    (hw_mem : ∀ k ≥ Kbar, wd k ∈ Metric.closedBall wStar r)
    (hρ₀_pos : ∀ i, 0 < ρd 0 i)
    (hwd_step : ∀ k, IsAdmmWUpdate fd (1 : Matrix m m ℝ) (ρd k) (zd k) (yd k) (wd (k + 1)))
    (hwd_uniq : ∀ k w,
      IsAdmmWUpdate fd (1 : Matrix m m ℝ) (ρd k) (zd k) (yd k) w → w = wd (k + 1))
    (hws_step : ∀ k,
      ws (k + 1) ∈ Set.range (affineRolloutMap F e₀) ∧
        ∀ w ∈ Set.range (affineRolloutMap F e₀),
          admmWSubproblemObj fs Gs (ρs k) (zs k) (ys k) (ws (k + 1)) ≤
            admmWSubproblemObj fs Gs (ρs k) (zs k) (ys k) w)
    (hz₀ : zs 0 = zd 0 + WithLp.toLp 2 (Gs *ᵥ e₀.ofLp))
    (hy₀ : ys 0 = yd 0)
    (hρ₀ : ρs 0 = ρd 0)
    (hzd_step : ∀ k,
      zd (k + 1) = admmZUpdate (1 : Matrix m m ℝ) ad bd hab (ρd k) (wd (k + 1)) (yd k))
    (hzs_step : ∀ k, zs (k + 1) =
      admmZUpdate Gs (ad + WithLp.toLp 2 (Gs *ᵥ e₀.ofLp)) (bd + WithLp.toLp 2 (Gs *ᵥ e₀.ofLp))
        (fun i ↦ add_le_add_left (hab i) _) (ρs k) (ws (k + 1)) (ys k))
    (hyd_step : ∀ k,
      yd (k + 1) = admmYUpdate (1 : Matrix m m ℝ) (ρd k) (wd (k + 1)) (zd (k + 1)) (yd k))
    (hys_step : ∀ k, ys (k + 1) = admmYUpdate Gs (ρs k) (ws (k + 1)) (zs (k + 1)) (ys k))
    {η μ₁ μ₂ α : ℝ} (hη : 0 < η) (hμ₁₀ : 0 < μ₁) (hμ₁₁ : μ₁ < 1) (hμ₂ : 1 < μ₂) (hα : 0 < α)
    (hρd_step : ∀ k i, ρd (k + 1) i =
      ampAdmmRhoUpdateUnclipped (1 : Matrix m m ℝ) η μ₁ μ₂ 0 α
        (wd (k + 1)) (zd (k + 1)) (zd k) (yd (k + 1)) (ρd k) i)
    (hρs_step : ∀ k i, ρs (k + 1) i =
      ampAdmmRhoUpdateUnclipped Gs η μ₁ μ₂ 0 α
        (ws (k + 1)) (zs (k + 1)) (zs k) (ys (k + 1)) (ρs k) i)
    (hasm : InPostIdentificationRegime yStar Kbar yd) :
    ∃ C > 0, ∃ θ > 0, ∀ k : ℕ,
      ‖admmPrimalResidual Gs (ws (Kbar + 2 + k + 1)) (zs (Kbar + 2 + k + 1))‖ ≤
        C * Real.exp (-θ * (k : ℝ) ^ 2) * ‖wd (Kbar + 2) - wStar‖ ∧
      ‖(admmPrimalResidual Gs (ws (Kbar + 2 + k + 1)) (zs (Kbar + 2 + k + 1))).ofLp‖ ≤
        C * Real.exp (-θ * (k : ℝ) ^ 2) * ‖wd (Kbar + 2) - wStar‖ ∧
      ‖admmDualResidual Gs (ρs (Kbar + 2 + k))
          (zs (Kbar + 2 + k + 1)) (zs (Kbar + 2 + k))‖ ≤
        C * Real.exp (-θ * (k : ℝ) ^ 2) * ‖wd (Kbar + 2) - wStar‖ ∧
      ‖(admmDualResidual Gs (ρs (Kbar + 2 + k))
          (zs (Kbar + 2 + k + 1)) (zs (Kbar + 2 + k))).ofLp‖ ≤
        C * Real.exp (-θ * (k : ℝ) ^ 2) * ‖wd (Kbar + 2) - wStar‖ := by
  obtain ⟨heq_seq, heq_res⟩ :=
    sparse_condensed_admm_seq_equiv_unclipped fd fs F e₀ (1 : Matrix m m ℝ) Gs ad bd hab
      hf_eq hG_eq η μ₁ μ₂ 0 α hwd_uniq hws_step hz₀ hy₀ hρ₀ hzd_step hzs_step hyd_step hys_step
      hρd_step hρs_step
  obtain ⟨C₁, hC₁, θ, hθ, hres⟩ :=
    thm_kkt_residuals_superlinear_convergence hab hsol hr hf_c2 hf_pos hw_mem hρ₀_pos
      hwd_step hzd_step hyd_step hη hμ₁₀ hμ₁₁ hμ₂ hα hρd_step hasm
  set L : ℝ := Real.sqrt (∑ i, ∑ j, (Gsᵀ i j) ^ 2)
  set C : ℝ := max C₁ (L * C₁)
  have hC : 0 < C := lt_of_lt_of_le hC₁ (le_max_left _ _)
  refine ⟨C, hC, θ, hθ, fun k ↦ ?_⟩
  have hk := hres k
  have hrp_eq := (heq_res (Kbar + 2 + k)).2.1
  have hz_diff := (heq_res (Kbar + 2 + k)).2.2.1
  have hρ_eq := (heq_seq (Kbar + 2 + k)).2.2
  have hrp_l2 :
      ‖admmPrimalResidual Gs (ws (Kbar + 2 + k + 1)) (zs (Kbar + 2 + k + 1))‖ ≤
        C * Real.exp (-θ * (k : ℝ) ^ 2) * ‖wd (Kbar + 2) - wStar‖ := by
    rw [hrp_eq]
    exact hk.1.trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left C₁ (L * C₁)) (Real.exp_pos _).le) (norm_nonneg _))
  have hrd_eq :
      admmDualResidual Gs (ρs (Kbar + 2 + k)) (zs (Kbar + 2 + k + 1)) (zs (Kbar + 2 + k)) =
        WithLp.toLp 2 (Gsᵀ *ᵥ (admmDualResidual (1 : Matrix m m ℝ) (ρd (Kbar + 2 + k))
          (zd (Kbar + 2 + k + 1)) (zd (Kbar + 2 + k))).ofLp) := by
    rw [admmDualResidual_def, admmDualResidual_id, hρ_eq, hz_diff]
  have hrd_l2 :
      ‖admmDualResidual Gs (ρs (Kbar + 2 + k)) (zs (Kbar + 2 + k + 1)) (zs (Kbar + 2 + k))‖ ≤
        C * Real.exp (-θ * (k : ℝ) ^ 2) * ‖wd (Kbar + 2) - wStar‖ := by
    rw [hrd_eq]
    calc
      ‖WithLp.toLp 2 (Gsᵀ *ᵥ (admmDualResidual (1 : Matrix m m ℝ) (ρd (Kbar + 2 + k))
            (zd (Kbar + 2 + k + 1)) (zd (Kbar + 2 + k))).ofLp)‖
          ≤ L * ‖admmDualResidual (1 : Matrix m m ℝ) (ρd (Kbar + 2 + k))
              (zd (Kbar + 2 + k + 1)) (zd (Kbar + 2 + k))‖ :=
        norm_toLp_mulVec_le_frobenius Gsᵀ _
      _ ≤ L * (C₁ * Real.exp (-θ * (k : ℝ) ^ 2) * ‖wd (Kbar + 2) - wStar‖) :=
        mul_le_mul_of_nonneg_left hk.2.2.1 (Real.sqrt_nonneg _)
      _ = (L * C₁) * Real.exp (-θ * (k : ℝ) ^ 2) * ‖wd (Kbar + 2) - wStar‖ := by ring
      _ ≤ C * Real.exp (-θ * (k : ℝ) ^ 2) * ‖wd (Kbar + 2) - wStar‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right C₁ (L * C₁)) (Real.exp_pos _).le)
          (norm_nonneg _)
  exact ⟨hrp_l2, (norm_ofLp_le_norm _).trans hrp_l2, hrd_l2, (norm_ofLp_le_norm _).trans hrd_l2⟩

private noncomputable def matrixOp [Fintype m] (H : Matrix m m ℝ) :
    EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 (H *ᵥ v.ofLp)
      map_add' := fun u v ↦ by ext i; simp [mulVec_add]
      map_smul' := fun c u ↦ by ext i; simp [mulVec_smul] }

private lemma contDiffAt_condensedQp [Fintype m] (H : Matrix m m ℝ)
    (g x : EuclideanSpace ℝ m) :
    ContDiffAt ℝ 2 (condensedQpObjective H g) x := by
  have h1 : ContDiff ℝ 2 (fun u : EuclideanSpace ℝ m ↦ (1 / 2 : ℝ) * ⟪u, matrixOp H u⟫_ℝ) :=
    contDiff_const.mul (contDiff_id.inner ℝ (matrixOp H).contDiff)
  have h2 : ContDiff ℝ 2 (fun u : EuclideanSpace ℝ m ↦ ⟪g, u⟫_ℝ) :=
    contDiff_const.inner ℝ contDiff_id
  exact (h1.add h2).contDiffAt

private lemma hasGradientAt_condensedQp [Fintype m] {H : Matrix m m ℝ} (hH : H.IsSymm)
    (g u : EuclideanSpace ℝ m) :
    HasGradientAt (condensedQpObjective H g) (matrixOp H u + g) u := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hsymm : ∀ a b : EuclideanSpace ℝ m, ⟪a, matrixOp H b⟫_ℝ = ⟪b, matrixOp H a⟫_ℝ := by
    intro a b
    simp only [PiLp.inner_apply, matrixOp, LinearMap.coe_toContinuousLinearMap',
      LinearMap.coe_mk, AddHom.coe_mk, RCLike.inner_apply, conj_trivial]
    change dotProduct (H *ᵥ b.ofLp) a.ofLp = dotProduct (H *ᵥ a.ofLp) b.ofLp
    rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hH.eq]
  have hquad : HasFDerivAt (fun v : EuclideanSpace ℝ m ↦ ⟪v, matrixOp H v⟫_ℝ)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ m) (matrixOp H u) +
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ m) (matrixOp H u)) u := by
    have h := (hasFDerivAt_id u).inner ℝ (matrixOp H).hasFDerivAt
    refine h.congr_fderiv ?_
    ext v
    simp only [ContinuousLinearMap.comp_apply, add_apply,
      InnerProductSpace.toDual_apply_apply]
    have hcomm : ⟪u, matrixOp H v⟫_ℝ = ⟪matrixOp H u, v⟫_ℝ := by
      rw [hsymm u v, real_inner_comm]
    have hcomm2 : ⟪v, matrixOp H u⟫_ℝ = ⟪matrixOp H u, v⟫_ℝ := real_inner_comm _ _
    simp [hcomm, hcomm2]
  have h1 := hquad.const_mul (1 / 2 : ℝ)
  have h2 : HasFDerivAt (fun v : EuclideanSpace ℝ m ↦ ⟪g, v⟫_ℝ)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ m) g) u :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ m) g).hasFDerivAt
  refine (h1.add h2).congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, InnerProductSpace.toDual_apply_apply, smul_eq_mul,
    inner_add_left]
  ring

private lemma fderiv_gradient_condensedQp_pos [Fintype m] {H : Matrix m m ℝ} (hH : H.PosDef)
    (g x : EuclideanSpace ℝ m) {v : EuclideanSpace ℝ m} (hv : v ≠ 0) :
    0 < ⟪v, fderiv ℝ (∇ (condensedQpObjective H g)) x v⟫_ℝ := by
  have hsymm : H.IsSymm := (Matrix.posDef_iff_dotProduct_mulVec.mp hH).1
  have hgrad : ∇ (condensedQpObjective H g) = fun u ↦ matrixOp H u + g := by
    funext u
    exact (hasGradientAt_condensedQp hsymm g u).gradient
  have hfd : fderiv ℝ (∇ (condensedQpObjective H g)) x = matrixOp H := by
    rw [hgrad]
    exact ((matrixOp H).hasFDerivAt.add_const g).fderiv
  rw [hfd]
  have hv_ofLp : v.ofLp ≠ 0 := fun h0 ↦ hv (WithLp.ofLp_injective 2 h0)
  have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hH).2 hv_ofLp
  change 0 < dotProduct v.ofLp (H *ᵥ v.ofLp) at hpos
  rw [PiLp.inner_apply]
  simpa [dotProduct, matrixOp, mul_comm] using hpos

/-- **Section III.B Remark (lines 576–582), strictly convex QP specialization**: For a positive
definite condensed Hessian $H \succ 0$, uniqueness of the condensed $w$-update, $C^2$ regularity,
and strict Hessian positivity all hold automatically, so compatible sparse and condensed AMP-ADMM
iterates inherit the $e^{-\Theta(k^2)}$ superlinear KKT residual decay rate without extra
uniqueness or smoothness hypotheses. -/
theorem sparse_qp_admm_kkt_residuals_superlinear_convergence
    [Fintype ns] [Fintype m] [DecidableEq m]
    (H : Matrix m m ℝ) (hH : H.PosDef) (g : EuclideanSpace ℝ m)
    (fs : EuclideanSpace ℝ ns → ℝ)
    (F : Matrix ns m ℝ) (e₀ : EuclideanSpace ℝ ns) (Gs : Matrix m ns ℝ)
    {ad bd wStar zStar yStar : EuclideanSpace ℝ m}
    (hab : ∀ i, ad i ≤ bd i)
    (hf_eq : ∀ w, fs (affineRolloutMap F e₀ w) = condensedQpObjective H g w)
    (hG_eq : Gs * F = (1 : Matrix m m ℝ))
    (hsol : IsBoxAdmmSolution (∇ (condensedQpObjective H g)) ad bd wStar zStar yStar)
    {r : ℝ} (hr : 0 ≤ r)
    {Kbar : ℕ}
    {wd : ℕ → EuclideanSpace ℝ m} {ws : ℕ → EuclideanSpace ℝ ns}
    {zd zs yd ys : ℕ → EuclideanSpace ℝ m} {ρd ρs : ℕ → m → ℝ}
    (hw_mem : ∀ k ≥ Kbar, wd k ∈ Metric.closedBall wStar r)
    (hρ₀_pos : ∀ i, 0 < ρd 0 i)
    (hwd_step : ∀ k,
      IsAdmmWUpdate (condensedQpObjective H g) (1 : Matrix m m ℝ) (ρd k) (zd k) (yd k) (wd (k + 1)))
    (hws_step : ∀ k,
      ws (k + 1) ∈ Set.range (affineRolloutMap F e₀) ∧
        ∀ w ∈ Set.range (affineRolloutMap F e₀),
          admmWSubproblemObj fs Gs (ρs k) (zs k) (ys k) (ws (k + 1)) ≤
            admmWSubproblemObj fs Gs (ρs k) (zs k) (ys k) w)
    (hz₀ : zs 0 = zd 0 + WithLp.toLp 2 (Gs *ᵥ e₀.ofLp))
    (hy₀ : ys 0 = yd 0)
    (hρ₀ : ρs 0 = ρd 0)
    (hzd_step : ∀ k,
      zd (k + 1) = admmZUpdate (1 : Matrix m m ℝ) ad bd hab (ρd k) (wd (k + 1)) (yd k))
    (hzs_step : ∀ k, zs (k + 1) =
      admmZUpdate Gs (ad + WithLp.toLp 2 (Gs *ᵥ e₀.ofLp)) (bd + WithLp.toLp 2 (Gs *ᵥ e₀.ofLp))
        (fun i ↦ add_le_add_left (hab i) _) (ρs k) (ws (k + 1)) (ys k))
    (hyd_step : ∀ k,
      yd (k + 1) = admmYUpdate (1 : Matrix m m ℝ) (ρd k) (wd (k + 1)) (zd (k + 1)) (yd k))
    (hys_step : ∀ k, ys (k + 1) = admmYUpdate Gs (ρs k) (ws (k + 1)) (zs (k + 1)) (ys k))
    {η μ₁ μ₂ α : ℝ} (hη : 0 < η) (hμ₁₀ : 0 < μ₁) (hμ₁₁ : μ₁ < 1) (hμ₂ : 1 < μ₂) (hα : 0 < α)
    (hρd_step : ∀ k i, ρd (k + 1) i =
      ampAdmmRhoUpdateUnclipped (1 : Matrix m m ℝ) η μ₁ μ₂ 0 α
        (wd (k + 1)) (zd (k + 1)) (zd k) (yd (k + 1)) (ρd k) i)
    (hρs_step : ∀ k i, ρs (k + 1) i =
      ampAdmmRhoUpdateUnclipped Gs η μ₁ μ₂ 0 α
        (ws (k + 1)) (zs (k + 1)) (zs k) (ys (k + 1)) (ρs k) i)
    (hasm : InPostIdentificationRegime yStar Kbar yd) :
    ∃ C > 0, ∃ θ > 0, ∀ k : ℕ,
      ‖admmPrimalResidual Gs (ws (Kbar + 2 + k + 1)) (zs (Kbar + 2 + k + 1))‖ ≤
        C * Real.exp (-θ * (k : ℝ) ^ 2) * ‖wd (Kbar + 2) - wStar‖ ∧
      ‖(admmPrimalResidual Gs (ws (Kbar + 2 + k + 1)) (zs (Kbar + 2 + k + 1))).ofLp‖ ≤
        C * Real.exp (-θ * (k : ℝ) ^ 2) * ‖wd (Kbar + 2) - wStar‖ ∧
      ‖admmDualResidual Gs (ρs (Kbar + 2 + k))
          (zs (Kbar + 2 + k + 1)) (zs (Kbar + 2 + k))‖ ≤
        C * Real.exp (-θ * (k : ℝ) ^ 2) * ‖wd (Kbar + 2) - wStar‖ ∧
      ‖(admmDualResidual Gs (ρs (Kbar + 2 + k))
          (zs (Kbar + 2 + k + 1)) (zs (Kbar + 2 + k))).ofLp‖ ≤
        C * Real.exp (-θ * (k : ℝ) ^ 2) * ‖wd (Kbar + 2) - wStar‖ := by
  have hρ_pos : ∀ k i, 0 < ρd k i :=
    rho_pos_of_init_pos (1 : Matrix m m ℝ) hη hμ₁₀ hρ₀_pos hρd_step
  have hwd_uniq : ∀ k w,
      IsAdmmWUpdate (condensedQpObjective H g) (1 : Matrix m m ℝ) (ρd k) (zd k) (yd k) w →
        w = wd (k + 1) := by
    intro k w hw
    have h1 := (isAdmmWUpdate_condensedQp_iff_eq_neg_inv_mulVec hH (1 : Matrix m m ℝ)
      (hρ_pos k) g (zd k) (yd k) w).mp hw
    have h2 := (isAdmmWUpdate_condensedQp_iff_eq_neg_inv_mulVec hH (1 : Matrix m m ℝ)
      (hρ_pos k) g (zd k) (yd k) (wd (k + 1))).mp (hwd_step k)
    exact h1.trans h2.symm
  exact sparse_admm_kkt_residuals_superlinear_convergence (condensedQpObjective H g) fs F e₀ Gs
    hab hf_eq hG_eq hsol hr (fun x _ ↦ contDiffAt_condensedQp H g x)
    (fun x _ v hv ↦ fderiv_gradient_condensedQp_pos hH g x hv) hw_mem hρ₀_pos hwd_step hwd_uniq
    hws_step hz₀ hy₀ hρ₀ hzd_step hzs_step hyd_step hys_step hη hμ₁₀ hμ₁₁ hμ₂ hα hρd_step
    hρs_step hasm

end SparseSuperlinearRate

/-! ### Shared Quadratic Model for Counterexample and Intended-Domain Witness -/

section QuadModelHelpers

variable {m : Type*} [Fintype m]

private noncomputable def quadModel (c u : EuclideanSpace ℝ m) : ℝ :=
  (1 / 2 : ℝ) * ⟪u, u⟫_ℝ - ⟪c, u⟫_ℝ

private lemma contDiffAt_quadModel (c x : EuclideanSpace ℝ m) :
    ContDiffAt ℝ 2 (quadModel c) x := by
  have h1 : ContDiff ℝ 2 (fun u : EuclideanSpace ℝ m ↦ (1 / 2 : ℝ) * ⟪u, u⟫_ℝ) :=
    contDiff_const.mul (contDiff_id.inner ℝ contDiff_id)
  have h2 : ContDiff ℝ 2 (fun u : EuclideanSpace ℝ m ↦ ⟪c, u⟫_ℝ) :=
    contDiff_const.inner ℝ contDiff_id
  exact (h1.sub h2).contDiffAt

private lemma hasGradientAt_quadModel (c u : EuclideanSpace ℝ m) :
    HasGradientAt (quadModel c) (u - c) u := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hsq : HasFDerivAt (fun v : EuclideanSpace ℝ m ↦ ⟪v, v⟫_ℝ)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ m) u +
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ m) u) u := by
    have h := (hasFDerivAt_id u).inner ℝ (hasFDerivAt_id u)
    refine h.congr_fderiv ?_
    ext v
    simp [real_inner_comm]
  have h1 := hsq.const_mul (1 / 2 : ℝ)
  have h2 : HasFDerivAt (fun v : EuclideanSpace ℝ m ↦ ⟪c, v⟫_ℝ)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ m) c) u :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ m) c).hasFDerivAt
  refine (h1.sub h2).congr_fderiv ?_
  ext v
  simp only [sub_apply, smul_apply, add_apply, InnerProductSpace.toDual_apply_apply, smul_eq_mul,
    inner_sub_left]
  ring

private lemma gradient_quadModel_eq (c : EuclideanSpace ℝ m) :
    ∇ (quadModel c) = fun u ↦ u - c := by
  funext u
  exact (hasGradientAt_quadModel c u).gradient

private lemma fderiv_gradient_quadModel_pos (c x : EuclideanSpace ℝ m) {v : EuclideanSpace ℝ m}
    (hv : v ≠ 0) :
    0 < ⟪v, fderiv ℝ (∇ (quadModel c)) x v⟫_ℝ := by
  have hfd : fderiv ℝ (∇ (quadModel c)) x = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ m) := by
    rw [gradient_quadModel_eq]
    exact ((hasFDerivAt_id x).sub_const c).fderiv
  rw [hfd, ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq]
  exact sq_pos_of_pos (norm_pos_iff.mpr hv)

private lemma isAdmmWUpdate_quadModel [DecidableEq m] (c : EuclideanSpace ℝ m)
    {ρ : m → ℝ} (hρ : ∀ i, 0 < ρ i) (z y wNext : EuclideanSpace ℝ m)
    (hw : ∀ i, wNext i = (c i + ρ i * z i - y i) / (1 + ρ i)) :
    IsAdmmWUpdate (quadModel c) (1 : Matrix m m ℝ) ρ z y wNext := by
  intro w
  have hdiff :
      admmWSubproblemObj (quadModel c) (1 : Matrix m m ℝ) ρ z y w -
        admmWSubproblemObj (quadModel c) (1 : Matrix m m ℝ) ρ z y wNext =
      (1 / 2 : ℝ) * ∑ i, (1 + ρ i) * (w i - wNext i) ^ 2 := by
    rw [admmWSubproblemObj_def, admmWSubproblemObj_def, diagWeightedNormSq_def,
      diagWeightedNormSq_def, quadModel, quadModel, PiLp.inner_apply, PiLp.inner_apply,
      PiLp.inner_apply, PiLp.inner_apply, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      Finset.mul_sum, Finset.mul_sum]
    simp only [one_mulVec, PiLp.add_apply, PiLp.sub_apply, invDiagSmul_apply,
      RCLike.inner_apply, conj_trivial]
    have hsum :
        ((∑ i, (1 / 2 : ℝ) * (w i * w i)) - ∑ i, w i * c i +
            ∑ i, (1 / 2 : ℝ) * (ρ i * (w i - z i + (ρ i)⁻¹ * y i) ^ 2)) -
          ((∑ i, (1 / 2 : ℝ) * (wNext i * wNext i)) - ∑ i, wNext i * c i +
            ∑ i, (1 / 2 : ℝ) * (ρ i * (wNext i - z i + (ρ i)⁻¹ * y i) ^ 2)) =
          ∑ i, (1 / 2 : ℝ) * ((1 + ρ i) * (w i - wNext i) ^ 2) := by
      simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hρi : ρ i ≠ 0 := (hρ i).ne'
      have h1ρ : 1 + ρ i ≠ 0 := by linarith [hρ i]
      rw [hw i]
      field_simp [hρi, h1ρ]
      ring
    exact hsum
  have hnn : 0 ≤ (1 / 2 : ℝ) * ∑ i, (1 + ρ i) * (w i - wNext i) ^ 2 :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦
      mul_nonneg (by linarith [hρ i]) (sq_nonneg _))
  linarith

end QuadModelHelpers

/-! ### Full-Hypothesis Counterexample to Unshifted Theorem 1 (`README.md#formalization-notes`
§1) -/

section CounterexampleUnshifted

private noncomputable def cexA : EuclideanSpace ℝ (Fin 1) := 0
private noncomputable def cexB : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 1)

private lemma cex_hab : ∀ i : Fin 1, cexA i ≤ cexB i := fun _ ↦ zero_le_one

private noncomputable def cexState :
    ℕ → EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ×
        EuclideanSpace ℝ (Fin 1) × (Fin 1 → ℝ)
  | 0 => (0, cexB, 0, fun _ ↦ 1)
  | k + 1 =>
    let s := cexState k
    let wNext : EuclideanSpace ℝ (Fin 1) :=
      WithLp.toLp 2 (fun i ↦ (s.2.2.2 i * s.2.1 i - s.2.2.1 i) / (1 + s.2.2.2 i))
    let zNext := admmZUpdate (1 : Matrix (Fin 1) (Fin 1) ℝ) cexA cexB cex_hab
      s.2.2.2 wNext s.2.2.1
    let yNext := admmYUpdate (1 : Matrix (Fin 1) (Fin 1) ℝ) s.2.2.2 wNext zNext s.2.2.1
    let ρNext := fun i ↦ ampAdmmRhoUpdateUnclipped (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (1 / 2) (1 / 2) 2 0 (1 / 2) wNext zNext s.2.1 yNext s.2.2.2 i
    (wNext, zNext, yNext, ρNext)

/-- **Counterexample to the literal unshifted display in Theorem 1 (`README.md#formalization-notes`
§1)**:
On `EuclideanSpace ℝ (Fin 1)` with $f(w) = \frac{1}{2} \|w\|^2$, box $[0, 1]$, and
$(w^\star, z^\star, y^\star) = (0, 0, 0)$, the exact ADMM + unclipped AMP-ADMM iterate sequence
starting from $(w^{(0)}, z^{(0)}, y^{(0)}, \rho^{(0)}) = (0, 1, 0, 1)$ satisfies EVERY standing
and local hypothesis of Theorem 1 (even with $\bar{K} = 0$, closed ball $\overline{B}(0, 1)$),
yet $w^{(0)} = w^\star$ while $w^{(k+1)} \neq w^\star$ for every $k \in \mathbb{N}$, so the literal
unshifted display $\|w^{(k+1)} - w^\star\| \le C \exp(-\theta k^2) \|w^{(0)} - w^\star\|$ fails
for all $k \in \mathbb{N}$ and all $C, \theta \in \mathbb{R}$. -/
theorem thm_superlinear_convergence_unshifted_counterexample :
    ∃ (f : EuclideanSpace ℝ (Fin 1) → ℝ) (a b wStar zStar yStar : EuclideanSpace ℝ (Fin 1))
      (hab : ∀ i, a i ≤ b i) (r : ℝ)
      (w z y : ℕ → EuclideanSpace ℝ (Fin 1)) (ρ : ℕ → Fin 1 → ℝ)
      (η μ₁ μ₂ α : ℝ),
      IsBoxAdmmSolution (∇ f) a b wStar zStar yStar ∧
      0 ≤ r ∧
      (∀ x ∈ Metric.closedBall wStar r, ContDiffAt ℝ 2 f x) ∧
      (∀ x ∈ Metric.closedBall wStar r, ∀ v ≠ 0, 0 < ⟪v, fderiv ℝ (∇ f) x v⟫_ℝ) ∧
      (∀ k, w k ∈ Metric.closedBall wStar r) ∧
      (∀ i, 0 < ρ 0 i) ∧
      (∀ k, IsAdmmWUpdate f (1 : Matrix (Fin 1) (Fin 1) ℝ) (ρ k) (z k) (y k) (w (k + 1))) ∧
      (∀ k, z (k + 1) =
        admmZUpdate (1 : Matrix (Fin 1) (Fin 1) ℝ) a b hab (ρ k) (w (k + 1)) (y k)) ∧
      (∀ k, y (k + 1) =
        admmYUpdate (1 : Matrix (Fin 1) (Fin 1) ℝ) (ρ k) (w (k + 1)) (z (k + 1)) (y k)) ∧
      0 < η ∧ 0 < μ₁ ∧ μ₁ < 1 ∧ 1 < μ₂ ∧ 0 < α ∧ α ≤ 1 ∧
      (∀ k i, ρ (k + 1) i = ampAdmmRhoUpdateUnclipped (1 : Matrix (Fin 1) (Fin 1) ℝ)
        η μ₁ μ₂ 0 α (w (k + 1)) (z (k + 1)) (z k) (y (k + 1)) (ρ k) i) ∧
      InPostIdentificationRegime yStar 0 y ∧
      ∀ k : ℕ, ∀ C θ : ℝ,
        ¬(‖w (k + 1) - wStar‖ ≤ C * Real.exp (-θ * (k : ℝ) ^ 2) * ‖w 0 - wStar‖) := by
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := quadModel 0
  let w : ℕ → EuclideanSpace ℝ (Fin 1) := fun k ↦ (cexState k).1
  let z : ℕ → EuclideanSpace ℝ (Fin 1) := fun k ↦ (cexState k).2.1
  let y : ℕ → EuclideanSpace ℝ (Fin 1) := fun k ↦ (cexState k).2.2.1
  let ρ : ℕ → Fin 1 → ℝ := fun k ↦ (cexState k).2.2.2
  have hinv : ∀ k, (0 ≤ w k 0 ∧ w k 0 ≤ 1) ∧ (0 < z k 0 ∧ z k 0 ≤ 1) ∧
      y k 0 = 0 ∧ 0 < ρ k 0 ∧ (k ≥ 1 → 0 < w k 0) := by
    intro k
    induction k with
    | zero =>
      refine ⟨⟨le_rfl, zero_le_one⟩, ⟨zero_lt_one, le_rfl⟩, rfl, zero_lt_one, fun h ↦ by omega⟩
    | succ k ih =>
      rcases ih with ⟨_, ⟨hz0, hz1⟩, hy0, hρ0, _⟩
      have hw_eq : w (k + 1) 0 = (ρ k 0 * z k 0 - y k 0) / (1 + ρ k 0) := rfl
      rw [hy0, sub_zero] at hw_eq
      have h1ρ_pos : 0 < 1 + ρ k 0 := by linarith
      have hw_pos : 0 < w (k + 1) 0 := by
        rw [hw_eq]
        exact div_pos (mul_pos hρ0 hz0) h1ρ_pos
      have hw_le : w (k + 1) 0 ≤ 1 := by
        rw [hw_eq, div_le_one h1ρ_pos]
        nlinarith
      have hz_eq : z (k + 1) 0 = w (k + 1) 0 := by
        change (Set.projIcc (cexA 0) (cexB 0) (cex_hab 0)
            (((1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ (w (k + 1)).ofLp) 0 + (ρ k 0)⁻¹ * y k 0) : ℝ) =
          w (k + 1) 0
        simp only [one_mulVec, hy0, mul_zero, add_zero]
        exact congrArg Subtype.val (Set.projIcc_of_mem (cex_hab 0) ⟨hw_pos.le, hw_le⟩)
      have hy_eq : y (k + 1) 0 = 0 := by
        change y k 0 + ρ k 0 * (((1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ (w (k + 1)).ofLp) 0 -
          z (k + 1) 0) = 0
        simp [one_mulVec, hy0, hz_eq]
      have hρ_all : ∀ j : Fin 1, 0 < ρ k j := fun j ↦ by fin_cases j; exact hρ0
      have hρ_pos : 0 < ρ (k + 1) 0 :=
        ampAdmmRhoUpdateUnclipped_pos (1 : Matrix (Fin 1) (Fin 1) ℝ) (by norm_num) (by norm_num)
          (w (k + 1)) (z (k + 1)) (z k) (y (k + 1)) hρ_all 0
      refine ⟨⟨hw_pos.le, hw_le⟩, ⟨by rwa [hz_eq], by rwa [hz_eq]⟩, hy_eq, hρ_pos, fun _ ↦ hw_pos⟩
  refine ⟨f, cexA, cexB, 0, 0, 0, cex_hab, 1, w, z, y, ρ, 1 / 2, 1 / 2, 2, 1 / 2,
    ?_, zero_le_one, fun x _ ↦ contDiffAt_quadModel 0 x,
    fun x _ v hv ↦ fderiv_gradient_quadModel_pos 0 x hv, ?_, fun _ ↦ zero_lt_one, ?_,
    fun _ ↦ rfl, fun _ ↦ rfl, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, fun _ _ ↦ rfl, ?_, ?_⟩
  · refine ⟨rfl, fun i ↦ by fin_cases i; exact ⟨le_rfl, zero_le_one⟩, fun _ _ ↦ by simp, ?_⟩
    rw [gradient_quadModel_eq]
    simp
  · intro k
    rw [Metric.mem_closedBall, dist_zero_right]
    have hk := (hinv k).1
    have hsq : ‖w k‖ ^ 2 ≤ 1 ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_one]
      simp only [RCLike.inner_apply, conj_trivial]
      change w k 0 * w k 0 ≤ 1 ^ 2
      nlinarith [hk.1, hk.2]
    nlinarith [norm_nonneg (w k)]
  · intro k
    refine isAdmmWUpdate_quadModel 0 (fun i ↦ by fin_cases i; exact (hinv k).2.2.2.1)
      (z k) (y k) (w (k + 1)) (fun i ↦ ?_)
    fin_cases i
    change (ρ k 0 * z k 0 - y k 0) / (1 + ρ k 0) = ((0 : ℝ) + ρ k 0 * z k 0 - y k 0) / (1 + ρ k 0)
    ring
  · intro k _ i
    fin_cases i
    simp [(hinv k).2.2.1]
  · intro k C θ hle
    have hw0 : ‖w 0 - (0 : EuclideanSpace ℝ (Fin 1))‖ = 0 := by simp [w, cexState]
    rw [hw0, mul_zero] at hle
    have hw_pos : 0 < w (k + 1) 0 := (hinv (k + 1)).2.2.2.2 (Nat.succ_pos k)
    have hnorm_pos : 0 < ‖w (k + 1) - (0 : EuclideanSpace ℝ (Fin 1))‖ := by
      rw [sub_zero, norm_pos_iff]
      intro h0
      have hcoord : w (k + 1) 0 = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h0
      linarith
    linarith

end CounterexampleUnshifted

/-! ### 2D Non-Degenerate Intended-Domain Non-Vacuity Witness -/

section NonVacuityWitness

private noncomputable def witC : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
private noncomputable def witA : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, -1]
private noncomputable def witB : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
private noncomputable def witWStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
private noncomputable def witYStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]

private lemma wit_hab : ∀ i : Fin 2, witA i ≤ witB i := fun i ↦ by
  fin_cases i <;> simp [witA, witB]

private noncomputable def witState :
    ℕ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ×
        EuclideanSpace ℝ (Fin 2) × (Fin 2 → ℝ)
  | 0 =>
    (WithLp.toLp 2 ![3 / 2, 1 / 2], WithLp.toLp 2 ![1, 1 / 2],
      WithLp.toLp 2 ![1 / 2, 0], fun _ ↦ 1)
  | k + 1 =>
    let s := witState k
    let wNext : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 (fun i ↦ (witC i + s.2.2.2 i * s.2.1 i - s.2.2.1 i) / (1 + s.2.2.2 i))
    let zNext := admmZUpdate (1 : Matrix (Fin 2) (Fin 2) ℝ) witA witB wit_hab
      s.2.2.2 wNext s.2.2.1
    let yNext := admmYUpdate (1 : Matrix (Fin 2) (Fin 2) ℝ) s.2.2.2 wNext zNext s.2.2.1
    let ρNext := fun i ↦ ampAdmmRhoUpdateUnclipped (1 : Matrix (Fin 2) (Fin 2) ℝ)
      (1 / 2) (1 / 2) 2 0 (1 / 2) wNext zNext s.2.1 yNext s.2.2.2 i
    (wNext, zNext, yNext, ρNext)

/-- **2D Non-Degenerate Intended-Domain Witness for Theorem 1**:
On `EuclideanSpace ℝ (Fin 2)` with $f(w) = \frac{1}{2} \|w\|^2 - 2 w_0$, box $[-1, 1]^2$, and
$(w^\star, z^\star, y^\star) = ((1, 0), (1, 0), (1, 0))$, BOTH the active constraint set
$\mathbb{A} = \{0\}$ and inactive constraint set $\mathbb{I} = \{1\}$ are nonempty, EVERY
hypothesis of `thm_superlinear_convergence`, `thm_superlinear_convergence_base`, and
`thm_kkt_residuals_superlinear_convergence` holds simultaneously, and $w^{(k)} \neq w^\star$
for every $k \in \mathbb{N}$. -/
theorem thm_superlinear_convergence_nonvacuous_witness :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ) (a b wStar zStar yStar : EuclideanSpace ℝ (Fin 2))
      (hab : ∀ i, a i ≤ b i) (r : ℝ)
      (w z y : ℕ → EuclideanSpace ℝ (Fin 2)) (ρ : ℕ → Fin 2 → ℝ)
      (η μ₁ μ₂ α : ℝ),
      IsBoxAdmmSolution (∇ f) a b wStar zStar yStar ∧
      (0 : Fin 2) ∈ activeSet yStar ∧
      (1 : Fin 2) ∈ inactiveSet yStar ∧
      0 ≤ r ∧
      (∀ x ∈ Metric.closedBall wStar r, ContDiffAt ℝ 2 f x) ∧
      (∀ x ∈ Metric.closedBall wStar r, ∀ v ≠ 0, 0 < ⟪v, fderiv ℝ (∇ f) x v⟫_ℝ) ∧
      (∀ k, w k ∈ Metric.closedBall wStar r) ∧
      (∀ i, 0 < ρ 0 i) ∧
      (∀ k, IsAdmmWUpdate f (1 : Matrix (Fin 2) (Fin 2) ℝ) (ρ k) (z k) (y k) (w (k + 1))) ∧
      (∀ k, z (k + 1) =
        admmZUpdate (1 : Matrix (Fin 2) (Fin 2) ℝ) a b hab (ρ k) (w (k + 1)) (y k)) ∧
      (∀ k, y (k + 1) =
        admmYUpdate (1 : Matrix (Fin 2) (Fin 2) ℝ) (ρ k) (w (k + 1)) (z (k + 1)) (y k)) ∧
      0 < η ∧ 0 < μ₁ ∧ μ₁ < 1 ∧ 1 < μ₂ ∧ 0 < α ∧ α ≤ 1 ∧
      (∀ k i, ρ (k + 1) i = ampAdmmRhoUpdateUnclipped (1 : Matrix (Fin 2) (Fin 2) ℝ)
        η μ₁ μ₂ 0 α (w (k + 1)) (z (k + 1)) (z k) (y (k + 1)) (ρ k) i) ∧
      InPostIdentificationRegime yStar 0 y ∧
      (∀ i ∈ activeSet yStar, z 0 i = zStar i) ∧
      (∀ i ∈ inactiveSet yStar, z 0 i = w 0 i) ∧
      activeSlice yStar (∇ f (w 0)) + activeSlice yStar (y 0) = 0 ∧
      ∀ k : ℕ, w k ≠ wStar := by
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := quadModel witC
  let w : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ (witState k).1
  let z : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ (witState k).2.1
  let y : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ (witState k).2.2.1
  let ρ : ℕ → Fin 2 → ℝ := fun k ↦ (witState k).2.2.2
  have hinv : ∀ k,
      (1 < w k 0 ∧ w k 0 ≤ 2 ∧ z k 0 = 1 ∧ 0 < y k 0 ∧ y k 0 < 1 ∧ 0 < ρ k 0) ∧
      (0 < w k 1 ∧ w k 1 ≤ 1 / 2 ∧ z k 1 = w k 1 ∧ y k 1 = 0 ∧ 0 < ρ k 1) := by
    intro k
    induction k with
    | zero =>
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, zero_lt_one⟩, ⟨?_, ?_, ?_, ?_, zero_lt_one⟩⟩
      all_goals simp [w, z, y, witState]
      all_goals norm_num
    | succ k ih =>
      rcases ih with ⟨⟨_, _, hz0, hy0_pos, hy0_lt, hρ0⟩, ⟨hw1_pos, hw1_le, hz1, hy1, hρ1⟩⟩
      have h1ρ0 : 0 < 1 + ρ k 0 := by linarith
      have h1ρ1 : 0 < 1 + ρ k 1 := by linarith
      have hw0_eq : w (k + 1) 0 = (2 + ρ k 0 * 1 - y k 0) / (1 + ρ k 0) := by
        change (witC 0 + ρ k 0 * z k 0 - y k 0) / (1 + ρ k 0) = _
        simp [witC, hz0]
      have hw0_gt : 1 < w (k + 1) 0 := by
        rw [hw0_eq, one_lt_div h1ρ0]
        linarith
      have hw0_le : w (k + 1) 0 ≤ 2 := by
        rw [hw0_eq, div_le_iff₀ h1ρ0]
        linarith
      have harg0_gt : 1 < w (k + 1) 0 + (ρ k 0)⁻¹ * y k 0 := by
        have hpos : 0 < (ρ k 0)⁻¹ * y k 0 := mul_pos (inv_pos.mpr hρ0) hy0_pos
        linarith
      have hz0_next : z (k + 1) 0 = 1 := by
        change (Set.projIcc (witA 0) (witB 0) (wit_hab 0)
            (((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ (w (k + 1)).ofLp) 0 + (ρ k 0)⁻¹ * y k 0) : ℝ) = 1
        simp only [one_mulVec, Set.coe_projIcc]
        have hA0 : witA 0 = -1 := by simp [witA]
        have hB0 : witB 0 = 1 := by simp [witB]
        rw [hA0, hB0, min_eq_left harg0_gt.le, max_eq_right (by norm_num)]
      have hy0_eq : y (k + 1) 0 = (y k 0 + ρ k 0) / (1 + ρ k 0) := by
        change y k 0 + ρ k 0 * (((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ (w (k + 1)).ofLp) 0 -
          z (k + 1) 0) = _
        rw [one_mulVec, hw0_eq, hz0_next]
        field_simp [h1ρ0.ne']
        ring
      have hy0_pos' : 0 < y (k + 1) 0 := by
        rw [hy0_eq]
        exact div_pos (by linarith) h1ρ0
      have hy0_lt' : y (k + 1) 0 < 1 := by
        rw [hy0_eq, div_lt_one h1ρ0]
        linarith
      have hw1_eq : w (k + 1) 1 = (ρ k 1 * w k 1) / (1 + ρ k 1) := by
        change (witC 1 + ρ k 1 * z k 1 - y k 1) / (1 + ρ k 1) = _
        simp [witC, hz1, hy1]
      have hw1_pos' : 0 < w (k + 1) 1 := by
        rw [hw1_eq]
        exact div_pos (mul_pos hρ1 hw1_pos) h1ρ1
      have hw1_le' : w (k + 1) 1 ≤ 1 / 2 := by
        rw [hw1_eq, div_le_iff₀ h1ρ1]
        nlinarith
      have hz1_next : z (k + 1) 1 = w (k + 1) 1 := by
        change (Set.projIcc (witA 1) (witB 1) (wit_hab 1)
            (((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ (w (k + 1)).ofLp) 1 + (ρ k 1)⁻¹ * y k 1) : ℝ) =
          w (k + 1) 1
        simp only [one_mulVec, hy1, mul_zero, add_zero]
        refine congrArg Subtype.val (Set.projIcc_of_mem (wit_hab 1) ⟨?_, ?_⟩)
        · have hA1 : witA 1 = -1 := by simp [witA]
          linarith
        · have hB1 : witB 1 = 1 := by simp [witB]
          linarith
      have hy1_next : y (k + 1) 1 = 0 := by
        change y k 1 + ρ k 1 * (((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ (w (k + 1)).ofLp) 1 -
          z (k + 1) 1) = 0
        simp [one_mulVec, hy1, hz1_next]
      have hρ_all : ∀ j : Fin 2, 0 < ρ k j := fun j ↦ by
        fin_cases j
        · exact hρ0
        · exact hρ1
      have hρ0' : 0 < ρ (k + 1) 0 :=
        ampAdmmRhoUpdateUnclipped_pos (1 : Matrix (Fin 2) (Fin 2) ℝ) (by norm_num) (by norm_num)
          (w (k + 1)) (z (k + 1)) (z k) (y (k + 1)) hρ_all 0
      have hρ1' : 0 < ρ (k + 1) 1 :=
        ampAdmmRhoUpdateUnclipped_pos (1 : Matrix (Fin 2) (Fin 2) ℝ) (by norm_num) (by norm_num)
          (w (k + 1)) (z (k + 1)) (z k) (y (k + 1)) hρ_all 1
      exact ⟨⟨hw0_gt, hw0_le, hz0_next, hy0_pos', hy0_lt', hρ0'⟩,
        ⟨hw1_pos', hw1_le', hz1_next, hy1_next, hρ1'⟩⟩
  refine ⟨f, witA, witB, witWStar, witWStar, witYStar, wit_hab, 2, w, z, y, ρ,
    1 / 2, 1 / 2, 2, 1 / 2,
    ?_, ?_, ?_, by norm_num, fun x _ ↦ contDiffAt_quadModel witC x,
    fun x _ v hv ↦ fderiv_gradient_quadModel_pos witC x hv, ?_, fun _ ↦ zero_lt_one, ?_,
    fun _ ↦ rfl, fun _ ↦ rfl, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, fun _ _ ↦ rfl, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨rfl, fun i ↦ ?_, fun v hv ↦ ?_, ?_⟩
    · fin_cases i <;> simp [witA, witB, witWStar]
    · rw [PiLp.inner_apply, Fin.sum_univ_two]
      have hv0 : v 0 ≤ 1 := by simpa [witB] using (hv 0).2
      simp only [witYStar, witWStar, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        RCLike.inner_apply, conj_trivial]
      linarith
    · rw [gradient_quadModel_eq]
      ext i
      fin_cases i <;> simp [witWStar, witC, witYStar]; norm_num
  · change witYStar 0 ≠ 0
    simp [witYStar]
  · change witYStar 1 = 0
    simp [witYStar]
  · intro k
    rw [Metric.mem_closedBall, dist_eq_norm]
    have h0 := (hinv k).1
    have h1 := (hinv k).2
    have hsq : ‖w k - witWStar‖ ^ 2 ≤ 2 ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
      simp only [RCLike.inner_apply, conj_trivial]
      have hwS0 : witWStar 0 = 1 := by simp [witWStar]
      have hwS1 : witWStar 1 = 0 := by simp [witWStar]
      change (w k 0 - witWStar 0) * (w k 0 - witWStar 0) +
        (w k 1 - witWStar 1) * (w k 1 - witWStar 1) ≤ 2 ^ 2
      rw [hwS0, hwS1]
      nlinarith [h0.1, h0.2.1, h1.1, h1.2.1]
    nlinarith [norm_nonneg (w k - witWStar)]
  · intro k
    refine isAdmmWUpdate_quadModel witC
      (fun i ↦ by
        fin_cases i
        · exact (hinv k).1.2.2.2.2.2
        · exact (hinv k).2.2.2.2.2)
      (z k) (y k) (w (k + 1)) (fun _ ↦ rfl)
  · intro k _ i
    fin_cases i
    · change Real.sign (y k 0) = Real.sign (witYStar 0)
      have hyS0 : (0 : ℝ) < witYStar 0 := by simp [witYStar]
      rw [Real.sign_of_pos (hinv k).1.2.2.2.1, Real.sign_of_pos hyS0]
    · change Real.sign (y k 1) = Real.sign (witYStar 1)
      have hyS1 : witYStar 1 = 0 := by simp [witYStar]
      rw [(hinv k).2.2.2.2.1, hyS1]
  · intro i hi
    fin_cases i
    · simp [z, witState, witWStar]
    · exact absurd (by simp [witYStar] : witYStar 1 = 0) (mem_activeSet_iff.mp hi)
  · intro i hi
    fin_cases i
    · exact absurd (mem_inactiveSet_iff.mp hi) (by simp [witYStar])
    · simp [z, w, witState]
  · rw [gradient_quadModel_eq]
    ext i
    fin_cases i <;> simp [witYStar, witC, w, y, witState]; norm_num
  · intro k hEq
    have h0 : w k 0 = witWStar 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hEq
    have hwS0 : witWStar 0 = 1 := by simp [witWStar]
    linarith [(hinv k).1.1]

end NonVacuityWitness

end Papers.arxiv_2609_12992
