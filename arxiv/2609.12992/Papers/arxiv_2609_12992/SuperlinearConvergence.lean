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

public import Papers.arxiv_2609_12992.SchurComplement

/-!
# Superlinear Convergence of Adaptive Multi-Parameter ADMM

This module completes the proof of Theorem 1 (`\label{thm:superlinear_convergence}`) in
Section III.B of Zaupa and Johansson, *An Adaptive Multi-Parameter ADMM Algorithm for
Embedded MPC* (`arXiv:2609.12992v1`):

1. **Unrolling the one-step superlinear error recursion (Eq. `(30)`, lines 558–570)**:
   - Triangular exponent identity $(k (k - 1)) / 2 + k = (k + 1) k / 2$.
   - Unrolled product bound
     $\|e^{(k+1)}\| \le c_2^{k+1} \bar{\gamma}^{(k+1)k/2} \|e^{(0)}\|$ (lines 561–565).
   - Exponential upper bound
     $c_2^{k+1} \bar{\gamma}^{(k+1)k/2} \|e^{(0)}\| \le
      \exp\!\left(\frac{\log \bar{\gamma}}{2}(k+1)k + |\log c_2|(k+1)\right)\|e^{(0)}\|$
     (line 566).
   - Quadratic-rate Gaussian envelope
     $\exp\!\left(\frac{\log \bar{\gamma}}{2}(k+1)k + |\log c_2|(k+1)\right) \le
      C \exp(-\theta k^2)$ with explicit constants $\theta = -(\log \bar{\gamma}) / 4 > 0$ and
     $C = \exp\!\left(|\log c_2| + |\log c_2|^2 / (-\log \bar{\gamma})\right) > 0$ (line 567).
2. **Main Result — Theorem 1 (`\label{thm:superlinear_convergence}`, lines 399–406)**:
   - Post-identification base case ($\bar{K} = 0$, line 409) and general post-identification
     statement for arbitrary $\bar{K} \in \mathbb{N}$:
     $\|w^{(\bar{K}+2+k+1)} - w^\star\| \le C \exp(-\theta k^2) \|w^{(\bar{K}+2)} - w^\star\|$.
3. **Extension to KKT Primal and Dual Residuals (line 571)**:
   - Exact post-identification decompositions
     $r_p^{(k+1)} = e_{\mathbb{A}}^{(k+1)}$ and
     $r_d^{(k+1)} = \rho_{\mathbb{I}}^{(k)} (e_{\mathbb{I}}^{(k+1)} - e_{\mathbb{I}}^{(k)})$,
     together with their end-to-end $e^{-\Theta(k^2)}$ superlinear decay bounds in both
     $\ell_2$ and $\ell_\infty$ norms (`thm_kkt_residuals_superlinear_convergence`).

## Main declarations

- `Papers.«arxiv-2609.12992».unrolled_superlinear_error_bound`,
  `Papers.«arxiv-2609.12992».unrolled_superlinear_exp_bound`,
  `Papers.«arxiv-2609.12992».exp_quadratic_rate_bound`.
- `Papers.«arxiv-2609.12992».admm_step_superlinear_contraction`,
  `Papers.«arxiv-2609.12992».thm_superlinear_convergence_base`,
  `Papers.«arxiv-2609.12992».thm_superlinear_convergence`.
- `Papers.«arxiv-2609.12992».admmPrimalResidual_eq_activeSlice_error`,
  `Papers.«arxiv-2609.12992».admmDualResidual_eq_inactiveSlice_diagSmul_error_sub`,
  `Papers.«arxiv-2609.12992».primal_residual_superlinear_convergence`,
  `Papers.«arxiv-2609.12992».dual_residual_superlinear_convergence`,
  `Papers.«arxiv-2609.12992».thm_kkt_residuals_superlinear_convergence`.

## Source correspondence

- `main.tex`, lines 399–406 (`\label{thm:superlinear_convergence}`):
  `thm_superlinear_convergence_base`, `thm_superlinear_convergence`.
- `main.tex`, lines 558–572 (Eq. `(30)` and residual extension):
  `unrolled_superlinear_error_bound`, `unrolled_superlinear_exp_bound`,
  `exp_quadratic_rate_bound`, `admmPrimalResidual_eq_activeSlice_error`,
  `admmDualResidual_eq_inactiveSlice_diagSmul_error_sub`,
  `primal_residual_superlinear_convergence`, `dual_residual_superlinear_convergence`,
  `thm_kkt_residuals_superlinear_convergence`.
-/

@[expose] public section

namespace Papers.arxiv_2609_12992

open Filter Matrix MeasureTheory Set Topology
open scoped Gradient InnerProductSpace

/-! ### Unrolling the Superlinear Contraction Recursion (Eq. `(30)`, lines 558–570) -/

section UnrolledSuperlinearBound

variable {E : Type*} [SeminormedAddCommGroup E]

/-- Triangular sum identity $2 \sum_{s=0}^{k-1} s = k (k - 1)$ in $\mathbb{N}$. -/
private lemma two_mul_sum_range_id (k : ℕ) :
    2 * ∑ s ∈ Finset.range k, s = k * (k - 1) := by
  simpa [mul_comm] using Finset.sum_range_id_mul_two k

/-- Arithmetic identity $(k * (k - 1)) / 2 + k = (k + 1) * k / 2$ for all $k \in \mathbb{N}$. -/
theorem triangular_step_nat (k : ℕ) :
    k * (k - 1) / 2 + k = (k + 1) * k / 2 := by
  induction k with
  | zero => rfl
  | succ n _ =>
    simp only [Nat.add_sub_cancel]
    have h1 : (n + 1) * n + 2 * (n + 1) = (n + 1 + 1) * (n + 1) := by ring
    omega

/-- Cast of the triangular number $(k + 1) k / 2$ to $\mathbb{R}$. -/
theorem cast_triangular_eq (k : ℕ) :
    (((k + 1) * k / 2 : ℕ) : ℝ) = ((k : ℝ) + 1) * (k : ℝ) / 2 := by
  have h2 : 2 ∣ (k + 1) * k := by
    rcases Nat.even_or_odd k with ⟨n, rfl⟩ | ⟨n, rfl⟩
    · refine ⟨(2 * n + 1) * n, by ring⟩
    · refine ⟨(n + 1) * (2 * n + 1), by ring⟩
  rw [Nat.cast_div h2 (by norm_num)]
  push_cast
  ring

/-- **Unrolled product bound (Eq. `(30)`, lines 560–565)**: If a sequence of error vectors
$e : \mathbb{N} \to E$ satisfies the one-step recursion
$\|e^{(s+1)}\| \le c_2 \bar{\gamma}^s \|e^{(s)}\|$ for all $s \in \mathbb{N}$ with
$c_2 \ge 0$ and $\bar{\gamma} \ge 0$, then for every $k \in \mathbb{N}$:
$$\|e^{(k+1)}\| \le c_2^{k+1} \bar{\gamma}^{(k+1)k/2} \|e^{(0)}\|.$$ -/
theorem unrolled_superlinear_error_bound
    {e : ℕ → E} {c₂ γBar : ℝ}
    (hc₂ : 0 ≤ c₂) (hγBar : 0 ≤ γBar)
    (hstep : ∀ s : ℕ, ‖e (s + 1)‖ ≤ c₂ * γBar ^ s * ‖e s‖) (k : ℕ) :
    ‖e (k + 1)‖ ≤ c₂ ^ (k + 1) * γBar ^ ((k + 1) * k / 2) * ‖e 0‖ := by
  have hprefix :
      ∀ n : ℕ, ‖e n‖ ≤ c₂ ^ n * γBar ^ (n * (n - 1) / 2) * ‖e 0‖ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      calc
        ‖e (n + 1)‖ ≤ c₂ * γBar ^ n * ‖e n‖ := hstep n
        _ ≤ c₂ * γBar ^ n * (c₂ ^ n * γBar ^ (n * (n - 1) / 2) * ‖e 0‖) :=
          mul_le_mul_of_nonneg_left ih (mul_nonneg hc₂ (pow_nonneg hγBar n))
        _ = (c₂ ^ n * c₂) * (γBar ^ (n * (n - 1) / 2) * γBar ^ n) * ‖e 0‖ := by ring
        _ = c₂ ^ (n + 1) * γBar ^ (n * (n - 1) / 2 + n) * ‖e 0‖ := by
          rw [← pow_succ, ← pow_add]
        _ = c₂ ^ (n + 1) * γBar ^ ((n + 1) * n / 2) * ‖e 0‖ := by
          rw [triangular_step_nat]
  simpa using hprefix (k + 1)

/-- **Exponential form of the unrolled superlinear bound (Eq. `(30)`, line 566)**:
For $c_2 > 0$ and $\bar{\gamma} > 0$,
$$c_2^{k+1} \bar{\gamma}^{(k+1)k/2} \|e^{(0)}\| \le
\exp\!\left(\frac{\log \bar{\gamma}}{2}(k+1)k + |\log c_2|(k+1)\right)\|e^{(0)}\|.$$ -/
theorem unrolled_superlinear_exp_bound
    {c₂ γBar : ℝ} (hc₂ : 0 < c₂) (hγBar : 0 < γBar)
    (e₀ : E) (k : ℕ) :
    c₂ ^ (k + 1) * γBar ^ ((k + 1) * k / 2) * ‖e₀‖ ≤
      Real.exp ((Real.log γBar / 2) * ((k : ℝ) + 1) * (k : ℝ) +
        |Real.log c₂| * ((k : ℝ) + 1)) * ‖e₀‖ := by
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg e₀)
  have hc₂_pow : c₂ ^ (k + 1) = Real.exp (Real.log c₂ * ((k : ℝ) + 1)) := by
    conv_lhs => rw [← Real.exp_log hc₂]
    rw [← Real.exp_nat_mul, Nat.cast_add, Nat.cast_one, mul_comm]
  have hγ_pow :
      γBar ^ ((k + 1) * k / 2) =
        Real.exp ((Real.log γBar / 2) * ((k : ℝ) + 1) * (k : ℝ)) := by
    conv_lhs => rw [← Real.exp_log hγBar]
    rw [← Real.exp_nat_mul, cast_triangular_eq]
    congr 1
    ring
  rw [hc₂_pow, hγ_pow, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hle : Real.log c₂ ≤ |Real.log c₂| := le_abs_self (Real.log c₂)
  have hk_pos : 0 ≤ (k : ℝ) + 1 := by positivity
  have hmul : Real.log c₂ * ((k : ℝ) + 1) ≤ |Real.log c₂| * ((k : ℝ) + 1) :=
    mul_le_mul_of_nonneg_right hle hk_pos
  linarith

/-- **Quadratic-rate Gaussian envelope (Eq. `(30)`, line 567)**:
When $\bar{\gamma} \in (0, 1)$ and $c_2 > 0$, setting
$\theta = -(\log \bar{\gamma}) / 4 > 0$ and
$C = \exp\!\left(|\log c_2| + |\log c_2|^2 / (-\log \bar{\gamma})\right) > 0$, we have for all
$k \in \mathbb{N}$:
$$\exp\!\left(\frac{\log \bar{\gamma}}{2}(k+1)k + |\log c_2|(k+1)\right) \le
C \exp(-\theta k^2).$$ -/
theorem exp_quadratic_rate_bound
    {c₂ γBar : ℝ} (hγBar_pos : 0 < γBar) (hγBar_lt : γBar < 1) (k : ℕ) :
    let θ := -Real.log γBar / 4
    let C := Real.exp (|Real.log c₂| + |Real.log c₂| ^ 2 / (-Real.log γBar))
    Real.exp ((Real.log γBar / 2) * ((k : ℝ) + 1) * (k : ℝ) +
        |Real.log c₂| * ((k : ℝ) + 1)) ≤
      C * Real.exp (-θ * (k : ℝ) ^ 2) := by
  intro θ C
  dsimp only [θ, C]
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hlog_neg : Real.log γBar < 0 := Real.log_neg hγBar_pos hγBar_lt
  set η := -Real.log γBar
  have hη_pos : 0 < η := neg_pos.mpr hlog_neg
  have hlog_eq : Real.log γBar = -η := by dsimp [η]; ring
  set L := |Real.log c₂|
  set x := (k : ℝ)
  have hx_nn : 0 ≤ x := Nat.cast_nonneg k
  have hsq : 0 ≤ (η * x - 2 * L) ^ 2 / (4 * η) :=
    div_nonneg (sq_nonneg _) (by positivity)
  have hpos2 : 0 ≤ η * x / 2 := by positivity
  rw [hlog_eq, neg_neg]
  have hident :
      (L + L ^ 2 / η + -(η / 4) * x ^ 2) -
        ((-η / 2) * (x + 1) * x + L * (x + 1)) =
      (η * x - 2 * L) ^ 2 / (4 * η) + η * x / 2 := by
    field_simp [hη_pos.ne']
    ring
  linarith

/-- Combined unrolling lemma turning the one-step recursion
$\|e^{(s+1)}\| \le c_2 \bar{\gamma}^s \|e^{(s)}\|$ with $c_2 > 0$ and $\bar{\gamma} \in (0, 1)$
into the Gaussian superlinear decay bound
$\|e^{(k+1)}\| \le C \exp(-\theta k^2) \|e^{(0)}\|$. -/
theorem unrolled_gaussian_superlinear_bound
    {e : ℕ → E} {c₂ γBar : ℝ}
    (hc₂ : 0 < c₂) (hγBar_pos : 0 < γBar) (hγBar_lt : γBar < 1)
    (hstep : ∀ s : ℕ, ‖e (s + 1)‖ ≤ c₂ * γBar ^ s * ‖e s‖) :
    let θ := -Real.log γBar / 4
    let C := Real.exp (|Real.log c₂| + |Real.log c₂| ^ 2 / (-Real.log γBar))
    0 < C ∧ 0 < θ ∧
      ∀ k : ℕ, ‖e (k + 1)‖ ≤ C * Real.exp (-θ * (k : ℝ) ^ 2) * ‖e 0‖ := by
  intro θ C
  have hlog_neg : Real.log γBar < 0 := Real.log_neg hγBar_pos hγBar_lt
  refine ⟨Real.exp_pos _, by dsimp only [θ]; linarith, fun k ↦ ?_⟩
  have h1 := unrolled_superlinear_error_bound hc₂.le hγBar_pos.le hstep k
  have h2 := unrolled_superlinear_exp_bound hc₂ hγBar_pos (e 0) k
  have h3 :=
    mul_le_mul_of_nonneg_right
      (exp_quadratic_rate_bound (c₂ := c₂) hγBar_pos hγBar_lt k) (norm_nonneg (e 0))
  exact (h1.trans h2).trans h3

end UnrolledSuperlinearBound

/-! ### Theorem 1: Superlinear Convergence of AMP-ADMM (`\label{thm:superlinear_convergence}`) -/

section MainSuperlinearTheorem

variable {m : Type*}

/-- Uniform positive lower and upper bounds on a positive penalty vector $\rho_0 : m \to \mathbb{R}$
over a finite index type `m`. -/
theorem exists_pos_lower_upper_rho_bounds [Finite m]
    {ρ₀ : m → ℝ} (hρ₀ : ∀ i, 0 < ρ₀ i) :
    ∃ c₀ ρMax₀ : ℝ, 0 < c₀ ∧ 0 < ρMax₀ ∧ (∀ i, c₀ ≤ ρ₀ i) ∧ (∀ i, ρ₀ i ≤ ρMax₀) := by
  classical
  cases nonempty_fintype m
  by_cases hne : (Finset.univ : Finset m).Nonempty
  · refine ⟨Finset.univ.inf' hne ρ₀, Finset.univ.sup' hne ρ₀, ?_, ?_, ?_, ?_⟩
    · exact (Finset.lt_inf'_iff hne).mpr fun i _ ↦ hρ₀ i
    · exact lt_of_lt_of_le (hρ₀ hne.choose) (Finset.le_sup' ρ₀ hne.choose_spec)
    · intro i
      exact Finset.inf'_le ρ₀ (Finset.mem_univ i)
    · intro i
      exact Finset.le_sup' ρ₀ (Finset.mem_univ i)
  · refine ⟨1, 1, zero_lt_one, zero_lt_one, ?_, ?_⟩
    · intro i
      exact False.elim (hne ⟨i, Finset.mem_univ i⟩)
    · intro i
      exact False.elim (hne ⟨i, Finset.mem_univ i⟩)

/-- **One-step error contraction from the ADMM iterate hypotheses (lines 411–557)**:
If at iteration $k$, the iterates lie in a ball $\overline{B}(w^\star, r)$ where
$f$ is $C^2$ with averaged-Hessian spectral bounds $0 < m_{\min} \le M_{\max}$, satisfy the
post-identification conditions of Assumption 1 and Proposition 1, and the penalties satisfy
$\rho_i^{(k)} \ge c_0 \beta^k$ on $\mathbb{A}$ and
$0 \le \rho_i^{(k)} \le \gamma^k \bar{\rho}_0$ on $\mathbb{I}$ with $\gamma \in [0, 1]$, then
the primal errors $e^{(k)} = w^{(k)} - w^\star$ satisfy Eq. `(29)`:
$$\|e^{(k+1)}\| \le c_2 \bar{\gamma}^k \|e^{(k)}\|.$$ -/
theorem admm_step_superlinear_contraction [Fintype m]
    {f : EuclideanSpace ℝ m → ℝ} {a b wStar zStar yStar : EuclideanSpace ℝ m}
    (hsol : IsBoxAdmmSolution (∇ f) a b wStar zStar yStar)
    {r mMin MMax : ℝ} (hmMin : 0 < mMin) (hMMax : 0 ≤ MMax)
    (hf : ∀ x ∈ Metric.closedBall wStar r, ContDiffAt ℝ 2 f x)
    {wNext w z y : EuclideanSpace ℝ m} {ρ : m → ℝ}
    (hwNext : wNext ∈ Metric.closedBall wStar r)
    (hw : w ∈ Metric.closedBall wStar r)
    (hHNext_low : ∀ v, mMin * ‖v‖ ^ 2 ≤ ⟪v, averagedHessian f wStar wNext v⟫_ℝ)
    (hHNext_norm : ∀ v, ‖averagedHessian f wStar wNext v‖ ≤ MMax * ‖v‖)
    (hH_norm : ∀ v, ‖averagedHessian f wStar w v‖ ≤ MMax * ‖v‖)
    (hopt : ∇ f wNext + y + diagSmul ρ (wNext - z) = 0)
    (hzA : ∀ i ∈ activeSet yStar, z i = zStar i)
    (hzI : ∀ i ∈ inactiveSet yStar, z i = w i)
    (hyI : ∀ i ∈ inactiveSet yStar, y i = 0)
    (hyA_prev : activeSlice yStar (∇ f w) + activeSlice yStar y = 0)
    {c₀ ρMax₀ β γ : ℝ} {k : ℕ}
    (hc₀ : 0 < c₀) (hρMax₀ : 0 ≤ ρMax₀) (hβ : 0 < β) (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (hρA : ∀ i ∈ activeSet yStar, c₀ * β ^ k ≤ ρ i)
    (hρI_low : ∀ i ∈ inactiveSet yStar, 0 ≤ ρ i)
    (hρI_high : ∀ i ∈ inactiveSet yStar, ρ i ≤ γ ^ k * ρMax₀) :
    let c₁ := MMax * (1 + ρMax₀ / mMin) / c₀
    let c₂ := (1 + MMax / mMin) * c₁ + ρMax₀ / mMin
    let γBar := max γ (1 / β)
    ‖admmPrimalError wStar wNext‖ ≤ c₂ * γBar ^ k * ‖admmPrimalError wStar w‖ := by
  intro c₁ c₂ γBar
  have hrec := admm_error_recursion hsol hf hwNext hw hopt hzA hzI hyI hyA_prev
  have hρI_high₀ : ∀ i ∈ inactiveSet yStar, ρ i ≤ ρMax₀ := fun i hi ↦
    (hρI_high i hi).trans
      ((mul_le_mul_of_nonneg_right (pow_le_one₀ hγ₀ hγ₁) hρMax₀).trans (one_mul ρMax₀).le)
  have heA :=
    active_error_norm_bound hmMin hMMax hc₀ hρMax₀ hβ hHNext_low hHNext_norm hH_norm
      hρA hρI_low hρI_high₀ hrec
  have heI :=
    inactive_error_norm_bound hmMin hMMax hρMax₀ hγ₀ hHNext_low hHNext_norm
      hρI_low hρI_high heA hrec
  have hc₁_nn : 0 ≤ c₁ := by
    dsimp only [c₁]
    positivity
  exact combined_error_norm_bound hmMin hMMax hc₁_nn hρMax₀ hβ hγ₀ heA heI

private lemma admmZUpdate_id_coord [Fintype m] [DecidableEq m]
    {a b : EuclideanSpace ℝ m} {hab : ∀ i, a i ≤ b i}
    {w z y : ℕ → EuclideanSpace ℝ m} {ρ : ℕ → m → ℝ}
    (hz_step : ∀ k, z (k + 1) = admmZUpdate (1 : Matrix m m ℝ) a b hab (ρ k) (w (k + 1)) (y k)) :
    ∀ k i, z (k + 1) i =
      (Set.projIcc (a i) (b i) (hab i) (w (k + 1) i + (ρ k i)⁻¹ * y k i) : ℝ) := by
  intro k i
  rw [hz_step k]
  simp [admmZUpdate_apply]

private lemma admmYUpdate_id_coord [Fintype m] [DecidableEq m]
    {w z y : ℕ → EuclideanSpace ℝ m} {ρ : ℕ → m → ℝ}
    (hy_step : ∀ k,
      y (k + 1) = admmYUpdate (1 : Matrix m m ℝ) (ρ k) (w (k + 1)) (z (k + 1)) (y k)) :
    ∀ k i, y (k + 1) i = y k i + ρ k i * (w (k + 1) i - z (k + 1) i) := by
  intro k i
  rw [hy_step k]
  simp [admmYUpdate_apply]

/-- **Theorem 1, $\bar{K} = 0$ Base Case (`\label{thm:superlinear_convergence}`, lines 399–410)**:
When $\bar{K} = 0$ (the post-identification regime from iteration $0$, with initial
post-identification consistency $z_{\mathbb{A}}^{(0)} = z_{\mathbb{A}}^\star$,
$z_{\mathbb{I}}^{(0)} = w_{\mathbb{I}}^{(0)}$, and
$\nabla_{w_{\mathbb{A}}} f(w^{(0)}) + y_{\mathbb{A}}^{(0)} = 0$), under Assumption 1, the
unclipped AMP-ADMM penalty update Eq. `(15)` ($\underline{\rho} = 0$,
$\overline{\rho} = +\infty$, $\epsilon = 0$), and $C^2$ strict convexity
$\nabla^2 f(x) \succ 0$ on the closed ball $\mathcal{N} = \overline{B}(w^\star, r)$ containing
$\{w^{(k)}\}_{k \ge 0}$, there exist constants $C > 0$ and $\theta > 0$ such that for all
$k \in \mathbb{N}$:
$$\|w^{(k+1)} - w^\star\| \le C \exp(-\theta k^2) \|w^{(0)} - w^\star\|.$$ -/
theorem thm_superlinear_convergence_base [Fintype m] [DecidableEq m]
    {f : EuclideanSpace ℝ m → ℝ} {a b wStar zStar yStar : EuclideanSpace ℝ m}
    (hab : ∀ i, a i ≤ b i)
    (hsol : IsBoxAdmmSolution (∇ f) a b wStar zStar yStar)
    {r : ℝ} (hr : 0 ≤ r)
    (hf_c2 : ∀ x ∈ Metric.closedBall wStar r, ContDiffAt ℝ 2 f x)
    (hf_pos : ∀ x ∈ Metric.closedBall wStar r, ∀ v ≠ 0, 0 < ⟪v, fderiv ℝ (∇ f) x v⟫_ℝ)
    {w z y : ℕ → EuclideanSpace ℝ m} {ρ : ℕ → m → ℝ}
    (hw_mem : ∀ k, w k ∈ Metric.closedBall wStar r)
    (hρ₀ : ∀ i, 0 < ρ 0 i)
    (hw_step : ∀ k, IsAdmmWUpdate f (1 : Matrix m m ℝ) (ρ k) (z k) (y k) (w (k + 1)))
    (hz_step : ∀ k, z (k + 1) = admmZUpdate (1 : Matrix m m ℝ) a b hab (ρ k) (w (k + 1)) (y k))
    (hy_step : ∀ k, y (k + 1) = admmYUpdate (1 : Matrix m m ℝ) (ρ k) (w (k + 1)) (z (k + 1)) (y k))
    {η μ₁ μ₂ α : ℝ} (hη : 0 < η) (hμ₁₀ : 0 < μ₁) (hμ₁₁ : μ₁ < 1) (hμ₂ : 1 < μ₂) (hα : 0 < α)
    (hρ_step : ∀ k i,
      ρ (k + 1) i =
        ampAdmmRhoUpdateUnclipped (1 : Matrix m m ℝ) η μ₁ μ₂ 0 α
          (w (k + 1)) (z (k + 1)) (z k) (y (k + 1)) (ρ k) i)
    (hasm : InPostIdentificationRegime yStar 0 y)
    (hzA₀ : ∀ i ∈ activeSet yStar, z 0 i = zStar i)
    (hzI₀ : ∀ i ∈ inactiveSet yStar, z 0 i = w 0 i)
    (hyA₀ : activeSlice yStar (∇ f (w 0)) + activeSlice yStar (y 0) = 0) :
    ∃ C > 0, ∃ θ > 0, ∀ k : ℕ,
      ‖w (k + 1) - wStar‖ ≤ C * Real.exp (-θ * (k : ℝ) ^ 2) * ‖w 0 - wStar‖ := by
  have hρ_pos : ∀ k i, 0 < ρ k i :=
    rho_pos_of_init_pos (1 : Matrix m m ℝ) hη hμ₁₀ hρ₀ hρ_step
  obtain ⟨mMin, MMax, hmMin, hmM_lt, hH_bounds⟩ :=
    exists_averagedHessian_spectral_bounds hr hf_c2 hf_pos
  have hMMax_pos : 0 < MMax := hmMin.trans hmM_lt
  obtain ⟨c₀, ρMax₀, hc₀, hρMax₀, hc₀_le, hρMax₀_ge⟩ :=
    exists_pos_lower_upper_rho_bounds hρ₀
  obtain ⟨β, hβ_gt1, γ, ⟨hγ_pos, hγ_lt1⟩, hρ_dyn⟩ :=
    prop_rho_dynamics (1 : Matrix m m ℝ) hη hμ₁₀ hμ₁₁ hμ₂ hα hρ₀ hρ_step hasm
  have hβ_pos : 0 < β := zero_lt_one.trans hβ_gt1
  have hz_coord := admmZUpdate_id_coord hz_step
  have hy_coord := admmYUpdate_id_coord hy_step
  have hzA_all : ∀ k, ∀ i ∈ activeSet yStar, z k i = zStar i := by
    intro k
    cases k with
    | zero => exact hzA₀
    | succ k =>
      intro i hi
      exact prop_assumption_1_active hab hsol hρ_pos hz_coord hy_coord hasm
        (Nat.succ_pos k) hi
  have hzI_all : ∀ k, ∀ i ∈ inactiveSet yStar, z k i = w k i := by
    intro k
    cases k with
    | zero => exact hzI₀
    | succ k =>
      intro i hi
      exact prop_assumption_1_inactive hρ_pos hy_coord hasm (Nat.succ_pos k) hi
  have hopt_all : ∀ k, ∇ f (w (k + 1)) + y k + diagSmul (ρ k) (w (k + 1) - z k) = 0 := by
    intro k
    have hdiff : DifferentiableAt ℝ f (w (k + 1)) :=
      (hf_c2 (w (k + 1)) (hw_mem (k + 1))).differentiableAt (by norm_num)
    exact admmWUpdate_first_order_optimality (fun i ↦ (hρ_pos k i).ne') (hw_step k) hdiff
  have hyA_all : ∀ k, activeSlice yStar (∇ f (w k)) + activeSlice yStar (y k) = 0 := by
    intro k
    cases k with
    | zero => exact hyA₀
    | succ k =>
      refine w_opt_manipulation_2 (hopt_all k) (hy_step k) ?_
      intro i hi
      rw [hzA_all k i hi, hzA_all (k + 1) i hi]
  have hρA_step : ∀ k ≥ 0, ∀ i ∈ activeSet yStar, β * ρ k i ≤ ρ (k + 1) i :=
    fun k hk ↦ (hρ_dyn k hk).1
  have hρI_step : ∀ k ≥ 0, ∀ i ∈ inactiveSet yStar, ρ (k + 1) i ≤ γ * ρ k i :=
    fun k hk ↦ (hρ_dyn k hk).2
  have hρA_bound : ∀ k, ∀ i ∈ activeSet yStar, c₀ * β ^ k ≤ ρ k i := by
    intro k i hi
    have h1 := rho_active_ge_pow_mul hβ_pos.le hρA_step k hi
    simpa [mul_comm] using (mul_le_mul_of_nonneg_left (hc₀_le i) (pow_nonneg hβ_pos.le k)).trans h1
  have hρI_bound : ∀ k, ∀ i ∈ inactiveSet yStar, ρ k i ≤ γ ^ k * ρMax₀ := by
    intro k i hi
    have h1 := rho_inactive_le_pow_mul hγ_pos.le hρI_step k hi
    simpa using h1.trans (mul_le_mul_of_nonneg_left (hρMax₀_ge i) (pow_nonneg hγ_pos.le k))
  set c₁ := MMax * (1 + ρMax₀ / mMin) / c₀
  set c₂ := (1 + MMax / mMin) * c₁ + ρMax₀ / mMin
  set γBar := max γ (1 / β)
  have hc₁_pos : 0 < c₁ := by dsimp only [c₁]; positivity
  have hc₂_pos : 0 < c₂ := by dsimp only [c₂]; positivity
  have hγBar_pos : 0 < γBar := lt_of_lt_of_le hγ_pos (le_max_left _ _)
  have hγBar_lt1 : γBar < 1 := max_lt hγ_lt1 (div_lt_one hβ_pos |>.mpr hβ_gt1)
  have hstep_err :
      ∀ s : ℕ, ‖admmPrimalError wStar (w (s + 1))‖ ≤
        c₂ * γBar ^ s * ‖admmPrimalError wStar (w s)‖ := by
    intro s
    exact admm_step_superlinear_contraction hsol hmMin hMMax_pos.le hf_c2
      (hw_mem (s + 1)) (hw_mem s)
      (fun v ↦ (hH_bounds (w (s + 1)) (hw_mem (s + 1)) v).1)
      (fun v ↦ (hH_bounds (w (s + 1)) (hw_mem (s + 1)) v).2.2)
      (fun v ↦ (hH_bounds (w s) (hw_mem s) v).2.2)
      (hopt_all s) (hzA_all s) (hzI_all s)
      (fun i hi ↦ hasm.y_eq_zero_of_inactive (Nat.zero_le s) hi)
      (hyA_all s) hc₀ hρMax₀.le hβ_pos hγ_pos.le hγ_lt1.le
      (hρA_bound s) (fun i _ ↦ (hρ_pos s i).le) (hρI_bound s)
  obtain ⟨hC_pos, hθ_pos, hbound⟩ :=
    unrolled_gaussian_superlinear_bound (e := fun k ↦ admmPrimalError wStar (w k))
      hc₂_pos hγBar_pos hγBar_lt1 hstep_err
  exact ⟨_, hC_pos, _, hθ_pos, hbound⟩

/-- **Theorem 1 (`\label{thm:superlinear_convergence}`, lines 399–406)**:
For general active-set identification time $\bar{K} \in \mathbb{N}$, under Assumption 1 from
iteration $\bar{K}$ onward (`InPostIdentificationRegime yStar Kbar y`), the unclipped AMP-ADMM
penalty update Eq. `(15)` with $\underline{\rho} = 0$, $\overline{\rho} = +\infty$, and
$\epsilon = 0$, and $C^2$ strict convexity $\nabla^2 f(x) \succ 0$ on the closed ball
$\mathcal{N} = \overline{B}(w^\star, r)$ containing $\{w^{(k)}\}_{k \ge \bar{K}}$, the
post-identification stationarity invariants hold automatically from iteration $K_0 = \bar{K} + 2$
onward (with zero extra initial-condition assumptions at $\bar{K}$), and there exist constants
$C > 0$ and $\theta > 0$ such that for all $k \in \mathbb{N}$:
$$\|w^{(\bar{K} + 2 + k + 1)} - w^\star\| \le
  C \exp(-\theta k^2) \|w^{(\bar{K} + 2)} - w^\star\|.$$ -/
theorem thm_superlinear_convergence [Fintype m] [DecidableEq m]
    {f : EuclideanSpace ℝ m → ℝ} {a b wStar zStar yStar : EuclideanSpace ℝ m}
    (hab : ∀ i, a i ≤ b i)
    (hsol : IsBoxAdmmSolution (∇ f) a b wStar zStar yStar)
    {r : ℝ} (hr : 0 ≤ r)
    (hf_c2 : ∀ x ∈ Metric.closedBall wStar r, ContDiffAt ℝ 2 f x)
    (hf_pos : ∀ x ∈ Metric.closedBall wStar r, ∀ v ≠ 0, 0 < ⟪v, fderiv ℝ (∇ f) x v⟫_ℝ)
    {Kbar : ℕ}
    {w z y : ℕ → EuclideanSpace ℝ m} {ρ : ℕ → m → ℝ}
    (hw_mem : ∀ k ≥ Kbar, w k ∈ Metric.closedBall wStar r)
    (hρ₀ : ∀ i, 0 < ρ 0 i)
    (hw_step : ∀ k, IsAdmmWUpdate f (1 : Matrix m m ℝ) (ρ k) (z k) (y k) (w (k + 1)))
    (hz_step : ∀ k, z (k + 1) = admmZUpdate (1 : Matrix m m ℝ) a b hab (ρ k) (w (k + 1)) (y k))
    (hy_step : ∀ k, y (k + 1) = admmYUpdate (1 : Matrix m m ℝ) (ρ k) (w (k + 1)) (z (k + 1)) (y k))
    {η μ₁ μ₂ α : ℝ} (hη : 0 < η) (hμ₁₀ : 0 < μ₁) (hμ₁₁ : μ₁ < 1) (hμ₂ : 1 < μ₂) (hα : 0 < α)
    (hρ_step : ∀ k i,
      ρ (k + 1) i =
        ampAdmmRhoUpdateUnclipped (1 : Matrix m m ℝ) η μ₁ μ₂ 0 α
          (w (k + 1)) (z (k + 1)) (z k) (y (k + 1)) (ρ k) i)
    (hasm : InPostIdentificationRegime yStar Kbar y) :
    ∃ C > 0, ∃ θ > 0, ∀ k : ℕ,
      ‖w (Kbar + 2 + k + 1) - wStar‖ ≤
        C * Real.exp (-θ * (k : ℝ) ^ 2) * ‖w (Kbar + 2) - wStar‖ := by
  have hρ_pos : ∀ k i, 0 < ρ k i :=
    rho_pos_of_init_pos (1 : Matrix m m ℝ) hη hμ₁₀ hρ₀ hρ_step
  let K₀ := Kbar + 2
  let w' : ℕ → EuclideanSpace ℝ m := fun k ↦ w (K₀ + k)
  let z' : ℕ → EuclideanSpace ℝ m := fun k ↦ z (K₀ + k)
  let y' : ℕ → EuclideanSpace ℝ m := fun k ↦ y (K₀ + k)
  let ρ' : ℕ → m → ℝ := fun k ↦ ρ (K₀ + k)
  have hz_coord := admmZUpdate_id_coord hz_step
  have hy_coord := admmYUpdate_id_coord hy_step
  have hasm' : InPostIdentificationRegime yStar 0 y' :=
    fun k _ i ↦ hasm (K₀ + k) (by omega) i
  have hzA₀' : ∀ i ∈ activeSet yStar, z' 0 i = zStar i := by
    intro i hi
    dsimp only [z', K₀]
    exact prop_assumption_1_active hab hsol hρ_pos hz_coord hy_coord hasm (by omega) hi
  have hzI₀' : ∀ i ∈ inactiveSet yStar, z' 0 i = w' 0 i := by
    intro i hi
    dsimp only [z', w', K₀]
    exact prop_assumption_1_inactive hρ_pos hy_coord hasm (by omega) hi
  have hyA₀' : activeSlice yStar (∇ f (w' 0)) + activeSlice yStar (y' 0) = 0 := by
    dsimp only [w', y', K₀]
    have hdiff : DifferentiableAt ℝ f (w (Kbar + 2)) :=
      (hf_c2 (w (Kbar + 2)) (hw_mem (Kbar + 2) (by omega))).differentiableAt (by norm_num)
    have hopt1 :
        ∇ f (w (Kbar + 2)) + y (Kbar + 1) +
          diagSmul (ρ (Kbar + 1)) (w (Kbar + 2) - z (Kbar + 1)) = 0 :=
      admmWUpdate_first_order_optimality (fun i ↦ (hρ_pos (Kbar + 1) i).ne')
        (hw_step (Kbar + 1)) hdiff
    refine w_opt_manipulation_2 hopt1 (hy_step (Kbar + 1)) ?_
    intro i hi
    have hz1 := prop_assumption_1_active hab hsol hρ_pos hz_coord hy_coord hasm
      (show Kbar < Kbar + 1 by omega) hi
    have hz2 := prop_assumption_1_active hab hsol hρ_pos hz_coord hy_coord hasm
      (show Kbar < Kbar + 2 by omega) hi
    rw [hz1, hz2]
  exact thm_superlinear_convergence_base hab hsol hr hf_c2 hf_pos
    (w := w') (z := z') (y := y') (ρ := ρ')
    (fun k ↦ hw_mem (K₀ + k) (by omega))
    (fun i ↦ hρ_pos K₀ i)
    (fun k ↦ by simpa [w', z', y', ρ', K₀, Nat.add_assoc] using hw_step (K₀ + k))
    (fun k ↦ by simpa [w', z', y', ρ', K₀, Nat.add_assoc] using hz_step (K₀ + k))
    (fun k ↦ by simpa [w', z', y', ρ', K₀, Nat.add_assoc] using hy_step (K₀ + k))
    hη hμ₁₀ hμ₁₁ hμ₂ hα
    (fun k i ↦ by simpa [w', z', y', ρ', K₀, Nat.add_assoc] using hρ_step (K₀ + k) i)
    hasm' hzA₀' hzI₀' hyA₀'

end MainSuperlinearTheorem

/-! ### Extension to KKT Primal and Dual Residuals (line 571) -/

section ResidualSuperlinearConvergence

variable {m : Type*}

/-- **Post-identification primal residual identity (line 571)**:
When $G = I$, $w^\star = z^\star$, $z_{\mathbb{A}}^{(k+1)} = z_{\mathbb{A}}^\star$, and
$z_{\mathbb{I}}^{(k+1)} = w_{\mathbb{I}}^{(k+1)}$, the ADMM primal residual
$r_p^{(k+1)} = w^{(k+1)} - z^{(k+1)}$ satisfies
$$r_p^{(k+1)} = \mathrm{activeSlice}\, y^\star (w^{(k+1)} - w^\star) = e_{\mathbb{A}}^{(k+1)}.$$
-/
theorem admmPrimalResidual_eq_activeSlice_error [Fintype m] [DecidableEq m]
    {wStar zStar yStar wNext zNext : EuclideanSpace ℝ m}
    (hwzStar : wStar = zStar)
    (hzA : ∀ i ∈ activeSet yStar, zNext i = zStar i)
    (hzI : ∀ i ∈ inactiveSet yStar, zNext i = wNext i) :
    admmPrimalResidual (1 : Matrix m m ℝ) wNext zNext =
      activeSlice yStar (admmPrimalError wStar wNext) := by
  subst hwzStar
  ext i
  simp only [admmPrimalResidual_apply, one_mulVec, activeSlice_apply, admmPrimalError_apply]
  by_cases h : yStar i = 0
  · have hiI : i ∈ inactiveSet yStar := h
    simp [h, hzI i hiI]
  · have hiA : i ∈ activeSet yStar := h
    simp [h, hzA i hiA]

/-- **Post-identification dual residual identity (line 571)**:
When $G = I$, $z_{\mathbb{A}}^{(k+1)} = z_{\mathbb{A}}^\star = z_{\mathbb{A}}^{(k)}$,
$z_{\mathbb{I}}^{(k+1)} = w_{\mathbb{I}}^{(k+1)}$, and
$z_{\mathbb{I}}^{(k)} = w_{\mathbb{I}}^{(k)}$, the ADMM dual residual
$r_d^{(k+1)} = \rho^{(k)} (z^{(k+1)} - z^{(k)})$ satisfies
$$r_d^{(k+1)} = \mathrm{inactiveSlice}\, y^\star
  (\mathrm{diagSmul}\, \rho^{(k)} (e^{(k+1)} - e^{(k)})).$$ -/
theorem admmDualResidual_eq_inactiveSlice_diagSmul_error_sub [Fintype m] [DecidableEq m]
    {wStar zStar yStar wNext w zNext z : EuclideanSpace ℝ m} {ρ : m → ℝ}
    (hzA_next : ∀ i ∈ activeSet yStar, zNext i = zStar i)
    (hzA_curr : ∀ i ∈ activeSet yStar, z i = zStar i)
    (hzI_next : ∀ i ∈ inactiveSet yStar, zNext i = wNext i)
    (hzI_curr : ∀ i ∈ inactiveSet yStar, z i = w i) :
    admmDualResidual (1 : Matrix m m ℝ) ρ zNext z =
      inactiveSlice yStar
        (diagSmul ρ (admmPrimalError wStar wNext - admmPrimalError wStar w)) := by
  rw [admmDualResidual_id]
  ext i
  simp only [inactiveSlice_apply, diagSmul_apply, PiLp.sub_apply, admmPrimalError_apply]
  by_cases h : yStar i = 0
  · have hiI : i ∈ inactiveSet yStar := h
    simp only [h, ↓reduceIte]
    rw [hzI_next i hiI, hzI_curr i hiI]
    ring
  · have hiA : i ∈ activeSet yStar := h
    simp [h, hzA_next i hiA, hzA_curr i hiA]

/-- **Superlinear convergence of the primal residual $\|r_p^{(k+1)}\|$ (line 571)**:
In the post-identification regime, $\|r_p^{(k+1)}\| \le \|w^{(k+1)} - w^\star\|$, so any
Gaussian superlinear bound $\|w^{(k+1)} - w^\star\| \le C \exp(-\theta k^2) \|w^{(0)} - w^\star\|$
immediately yields
$$\|r_p^{(k+1)}\| \le C \exp(-\theta k^2) \|w^{(0)} - w^\star\|.$$ -/
theorem primal_residual_superlinear_convergence [Fintype m] [DecidableEq m]
    {wStar zStar yStar wNext zNext w₀ : EuclideanSpace ℝ m}
    (hwzStar : wStar = zStar)
    (hzA : ∀ i ∈ activeSet yStar, zNext i = zStar i)
    (hzI : ∀ i ∈ inactiveSet yStar, zNext i = wNext i)
    {C θ : ℝ} {k : ℕ}
    (hw_bound : ‖wNext - wStar‖ ≤ C * Real.exp (-θ * (k : ℝ) ^ 2) * ‖w₀ - wStar‖) :
    ‖admmPrimalResidual (1 : Matrix m m ℝ) wNext zNext‖ ≤
      C * Real.exp (-θ * (k : ℝ) ^ 2) * ‖w₀ - wStar‖ := by
  rw [admmPrimalResidual_eq_activeSlice_error hwzStar hzA hzI]
  exact (norm_activeSlice_le yStar (admmPrimalError wStar wNext)).trans hw_bound

/-- **Superlinear convergence of the dual residual $\|r_d^{(k+1)}\|$ (line 571)**:
In the post-identification regime with $0 \le \rho_i^{(k)} \le \gamma^k \bar{\rho}_0$ on
$\mathbb{I}$,
$$\|r_d^{(k+1)}\| \le \gamma^k \bar{\rho}_0 (\|w^{(k+1)} - w^\star\| + \|w^{(k)} - w^\star\|).$$ -/
theorem dual_residual_superlinear_convergence [Fintype m] [DecidableEq m]
    {wStar zStar yStar wNext w zNext z : EuclideanSpace ℝ m} {ρ : m → ℝ}
    {γ ρMax₀ : ℝ} {k : ℕ} (hγ : 0 ≤ γ) (hρMax₀ : 0 ≤ ρMax₀)
    (hzA_next : ∀ i ∈ activeSet yStar, zNext i = zStar i)
    (hzA_curr : ∀ i ∈ activeSet yStar, z i = zStar i)
    (hzI_next : ∀ i ∈ inactiveSet yStar, zNext i = wNext i)
    (hzI_curr : ∀ i ∈ inactiveSet yStar, z i = w i)
    (hρI_low : ∀ i ∈ inactiveSet yStar, 0 ≤ ρ i)
    (hρI_high : ∀ i ∈ inactiveSet yStar, ρ i ≤ γ ^ k * ρMax₀) :
    ‖admmDualResidual (1 : Matrix m m ℝ) ρ zNext z‖ ≤
      γ ^ k * ρMax₀ * (‖wNext - wStar‖ + ‖w - wStar‖) := by
  rw [admmDualResidual_eq_inactiveSlice_diagSmul_error_sub
    (wStar := wStar) hzA_next hzA_curr hzI_next hzI_curr]
  have h1 :=
    norm_inactiveSlice_diagSmul_le (mul_nonneg (pow_nonneg hγ k) hρMax₀) hρI_low hρI_high
      (admmPrimalError wStar wNext - admmPrimalError wStar w)
  have h2 :
      ‖inactiveSlice yStar (admmPrimalError wStar wNext - admmPrimalError wStar w)‖ ≤
        ‖wNext - wStar‖ + ‖w - wStar‖ :=
    (norm_inactiveSlice_le yStar _).trans (norm_sub_le _ _)
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (mul_nonneg (pow_nonneg hγ k) hρMax₀))

/-- The $\ell_\infty$ norm (`‖x.ofLp‖`) on `EuclideanSpace ℝ m` is bounded above by the
Euclidean $\ell_2$ norm (`‖x‖`). -/
theorem norm_ofLp_le_norm [Fintype m] (x : EuclideanSpace ℝ m) :
    ‖x.ofLp‖ ≤ ‖x‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg x)]
  intro i
  exact PiLp.norm_apply_le x i

/-- **End-to-end KKT Residual Superlinear Convergence (`main.tex`, line 571)**:
Under the exact hypotheses of Theorem 1 (`thm_superlinear_convergence`), both the primal KKT
residual $r_p^{(\bar{K}+2+k+1)}$ and the dual KKT residual $r_d^{(\bar{K}+2+k+1)}$ converge at
the same $C \exp(-\theta k^2)$ superlinear rate in both the Euclidean ($\ell_2$) norm and the
$\ell_\infty$ norm (`‖(...).ofLp‖`) stated in `main.tex` line 571. -/
theorem thm_kkt_residuals_superlinear_convergence [Fintype m] [DecidableEq m]
    {f : EuclideanSpace ℝ m → ℝ} {a b wStar zStar yStar : EuclideanSpace ℝ m}
    (hab : ∀ i, a i ≤ b i)
    (hsol : IsBoxAdmmSolution (∇ f) a b wStar zStar yStar)
    {r : ℝ} (hr : 0 ≤ r)
    (hf_c2 : ∀ x ∈ Metric.closedBall wStar r, ContDiffAt ℝ 2 f x)
    (hf_pos : ∀ x ∈ Metric.closedBall wStar r, ∀ v ≠ 0, 0 < ⟪v, fderiv ℝ (∇ f) x v⟫_ℝ)
    {Kbar : ℕ}
    {w z y : ℕ → EuclideanSpace ℝ m} {ρ : ℕ → m → ℝ}
    (hw_mem : ∀ k ≥ Kbar, w k ∈ Metric.closedBall wStar r)
    (hρ₀ : ∀ i, 0 < ρ 0 i)
    (hw_step : ∀ k, IsAdmmWUpdate f (1 : Matrix m m ℝ) (ρ k) (z k) (y k) (w (k + 1)))
    (hz_step : ∀ k, z (k + 1) = admmZUpdate (1 : Matrix m m ℝ) a b hab (ρ k) (w (k + 1)) (y k))
    (hy_step : ∀ k, y (k + 1) = admmYUpdate (1 : Matrix m m ℝ) (ρ k) (w (k + 1)) (z (k + 1)) (y k))
    {η μ₁ μ₂ α : ℝ} (hη : 0 < η) (hμ₁₀ : 0 < μ₁) (hμ₁₁ : μ₁ < 1) (hμ₂ : 1 < μ₂) (hα : 0 < α)
    (hρ_step : ∀ k i,
      ρ (k + 1) i =
        ampAdmmRhoUpdateUnclipped (1 : Matrix m m ℝ) η μ₁ μ₂ 0 α
          (w (k + 1)) (z (k + 1)) (z k) (y (k + 1)) (ρ k) i)
    (hasm : InPostIdentificationRegime yStar Kbar y) :
    ∃ C > 0, ∃ θ > 0, ∀ k : ℕ,
      ‖admmPrimalResidual (1 : Matrix m m ℝ)
          (w (Kbar + 2 + k + 1)) (z (Kbar + 2 + k + 1))‖ ≤
        C * Real.exp (-θ * (k : ℝ) ^ 2) * ‖w (Kbar + 2) - wStar‖ ∧
      ‖(admmPrimalResidual (1 : Matrix m m ℝ)
          (w (Kbar + 2 + k + 1)) (z (Kbar + 2 + k + 1))).ofLp‖ ≤
        C * Real.exp (-θ * (k : ℝ) ^ 2) * ‖w (Kbar + 2) - wStar‖ ∧
      ‖admmDualResidual (1 : Matrix m m ℝ) (ρ (Kbar + 2 + k))
          (z (Kbar + 2 + k + 1)) (z (Kbar + 2 + k))‖ ≤
        C * Real.exp (-θ * (k : ℝ) ^ 2) * ‖w (Kbar + 2) - wStar‖ ∧
      ‖(admmDualResidual (1 : Matrix m m ℝ) (ρ (Kbar + 2 + k))
          (z (Kbar + 2 + k + 1)) (z (Kbar + 2 + k))).ofLp‖ ≤
        C * Real.exp (-θ * (k : ℝ) ^ 2) * ‖w (Kbar + 2) - wStar‖ := by
  have hρ_pos : ∀ k i, 0 < ρ k i :=
    rho_pos_of_init_pos (1 : Matrix m m ℝ) hη hμ₁₀ hρ₀ hρ_step
  obtain ⟨C₁, hC₁, θ₁, hθ₁, hw_bound⟩ :=
    thm_superlinear_convergence hab hsol hr hf_c2 hf_pos hw_mem hρ₀
      hw_step hz_step hy_step hη hμ₁₀ hμ₁₁ hμ₂ hα hρ_step hasm
  let K₀ := Kbar + 2
  obtain ⟨_, ρMax₀, _, hρMax₀, _, hρMax₀_ge⟩ :=
    exists_pos_lower_upper_rho_bounds (hρ_pos K₀)
  obtain ⟨_, _, γ, ⟨hγ_pos, hγ_lt1⟩, hρ_dyn⟩ :=
    prop_rho_dynamics (1 : Matrix m m ℝ) hη hμ₁₀ hμ₁₁ hμ₂ hα hρ₀ hρ_step hasm
  have hz_coord := admmZUpdate_id_coord hz_step
  have hy_coord := admmYUpdate_id_coord hy_step
  have hρI_step' : ∀ k ≥ 0, ∀ i ∈ inactiveSet yStar, ρ (K₀ + k + 1) i ≤ γ * ρ (K₀ + k) i := by
    intro k _ i hi
    have hk : Kbar ≤ K₀ + k := by omega
    simpa [K₀, Nat.add_assoc] using (hρ_dyn (K₀ + k) hk).2 i hi
  have hρI_bound : ∀ k, ∀ i ∈ inactiveSet yStar, ρ (K₀ + k) i ≤ γ ^ k * ρMax₀ := by
    intro k i hi
    have h1 := rho_inactive_le_pow_mul (ρ := fun j ↦ ρ (K₀ + j)) (Kbar := 0) hγ_pos.le
      (fun j _ ↦ hρI_step' j (Nat.zero_le j)) k hi
    simpa using h1.trans (mul_le_mul_of_nonneg_left (hρMax₀_ge i) (pow_nonneg hγ_pos.le k))
  set θ := θ₁ / 2
  have hθ : 0 < θ := by positivity
  set Cprev := max 1 (C₁ * Real.exp θ₁)
  set C := max C₁ (ρMax₀ * (C₁ + Cprev))
  have hCprev_pos : 0 < Cprev := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hC : 0 < C := lt_of_lt_of_le hC₁ (le_max_left _ _)
  refine ⟨C, hC, θ, hθ, fun k ↦ ?_⟩
  have hpow_le_one : γ ^ k ≤ 1 := pow_le_one₀ hγ_pos.le hγ_lt1.le
  have hexp_half : Real.exp (-θ₁ * (k : ℝ) ^ 2) ≤ Real.exp (-θ * (k : ℝ) ^ 2) := by
    refine Real.exp_le_exp.mpr ?_
    have hsq : 0 ≤ (k : ℝ) ^ 2 := sq_nonneg _
    dsimp only [θ]
    nlinarith
  have hw_next :
      ‖w (K₀ + k + 1) - wStar‖ ≤ C₁ * Real.exp (-θ * (k : ℝ) ^ 2) * ‖w K₀ - wStar‖ := by
    have h1 := hw_bound k
    have h2 :
        C₁ * Real.exp (-θ₁ * (k : ℝ) ^ 2) * ‖w K₀ - wStar‖ ≤
          C₁ * Real.exp (-θ * (k : ℝ) ^ 2) * ‖w K₀ - wStar‖ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hexp_half hC₁.le) (norm_nonneg _)
    exact h1.trans h2
  have hw_curr :
      ‖w (K₀ + k) - wStar‖ ≤ Cprev * Real.exp (-θ * (k : ℝ) ^ 2) * ‖w K₀ - wStar‖ := by
    cases k with
    | zero =>
      simp only [Nat.add_zero, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, mul_zero, Real.exp_zero, mul_one]
      have h1 : (1 : ℝ) ≤ Cprev := le_max_left _ _
      simpa using mul_le_mul_of_nonneg_right h1 (norm_nonneg (w K₀ - wStar))
    | succ n =>
      have h1 := hw_bound n
      have hquad :
          -θ₁ * (n : ℝ) ^ 2 ≤ θ₁ + -θ * ((n : ℝ) + 1) ^ 2 := by
        have hsq : 0 ≤ ((n : ℝ) - 1) ^ 2 := sq_nonneg _
        dsimp only [θ]
        nlinarith
      have hexp_shift :
          Real.exp (-θ₁ * (n : ℝ) ^ 2) ≤
            Real.exp θ₁ * Real.exp (-θ * (((n + 1 : ℕ) : ℝ)) ^ 2) := by
        rw [← Real.exp_add, Nat.cast_add, Nat.cast_one]
        exact Real.exp_le_exp.mpr hquad
      have hCprev_ge : C₁ * Real.exp θ₁ ≤ Cprev := le_max_right _ _
      calc
        ‖w (K₀ + (n + 1)) - wStar‖
            = ‖w (K₀ + n + 1) - wStar‖ := by congr 2
        _ ≤ C₁ * Real.exp (-θ₁ * (n : ℝ) ^ 2) * ‖w K₀ - wStar‖ := h1
        _ ≤ C₁ * (Real.exp θ₁ * Real.exp (-θ * (((n + 1 : ℕ) : ℝ)) ^ 2)) *
              ‖w K₀ - wStar‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hexp_shift hC₁.le) (norm_nonneg _)
        _ = (C₁ * Real.exp θ₁) * Real.exp (-θ * (((n + 1 : ℕ) : ℝ)) ^ 2) *
              ‖w K₀ - wStar‖ := by ring
        _ ≤ Cprev * Real.exp (-θ * (((n + 1 : ℕ) : ℝ)) ^ 2) * ‖w K₀ - wStar‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hCprev_ge (Real.exp_pos _).le) (norm_nonneg _)
  have hzA_next : ∀ i ∈ activeSet yStar, z (K₀ + k + 1) i = zStar i := fun i hi ↦
    prop_assumption_1_active hab hsol hρ_pos hz_coord hy_coord hasm (by omega) hi
  have hzA_curr : ∀ i ∈ activeSet yStar, z (K₀ + k) i = zStar i := fun i hi ↦
    prop_assumption_1_active hab hsol hρ_pos hz_coord hy_coord hasm (by omega) hi
  have hzI_next : ∀ i ∈ inactiveSet yStar, z (K₀ + k + 1) i = w (K₀ + k + 1) i := fun i hi ↦
    prop_assumption_1_inactive hρ_pos hy_coord hasm (by omega) hi
  have hzI_curr : ∀ i ∈ inactiveSet yStar, z (K₀ + k) i = w (K₀ + k) i := fun i hi ↦
    prop_assumption_1_inactive hρ_pos hy_coord hasm (by omega) hi
  have hrp_l2 :
      ‖admmPrimalResidual (1 : Matrix m m ℝ) (w (K₀ + k + 1)) (z (K₀ + k + 1))‖ ≤
        C * Real.exp (-θ * (k : ℝ) ^ 2) * ‖w K₀ - wStar‖ := by
    have h1 := primal_residual_superlinear_convergence hsol.1 hzA_next hzI_next hw_next
    have hC_ge : C₁ ≤ C := le_max_left _ _
    exact h1.trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hC_ge (Real.exp_pos _).le) (norm_nonneg _))
  have hrd_l2 :
      ‖admmDualResidual (1 : Matrix m m ℝ) (ρ (K₀ + k)) (z (K₀ + k + 1)) (z (K₀ + k))‖ ≤
        C * Real.exp (-θ * (k : ℝ) ^ 2) * ‖w K₀ - wStar‖ := by
    have h1 := dual_residual_superlinear_convergence (wStar := wStar) hγ_pos.le hρMax₀.le
      hzA_next hzA_curr hzI_next hzI_curr
      (fun i _ ↦ (hρ_pos (K₀ + k) i).le) (hρI_bound k)
    have hsum :
        ‖w (K₀ + k + 1) - wStar‖ + ‖w (K₀ + k) - wStar‖ ≤
          (C₁ + Cprev) * Real.exp (-θ * (k : ℝ) ^ 2) * ‖w K₀ - wStar‖ := by
      linarith
    have hmul1 :
        γ ^ k * ρMax₀ * (‖w (K₀ + k + 1) - wStar‖ + ‖w (K₀ + k) - wStar‖) ≤
          ρMax₀ * ((C₁ + Cprev) * Real.exp (-θ * (k : ℝ) ^ 2) * ‖w K₀ - wStar‖) := by
      have hcoef : γ ^ k * ρMax₀ ≤ ρMax₀ := by
        simpa using mul_le_mul_of_nonneg_right hpow_le_one hρMax₀.le
      calc
        γ ^ k * ρMax₀ * (‖w (K₀ + k + 1) - wStar‖ + ‖w (K₀ + k) - wStar‖)
            ≤ γ ^ k * ρMax₀ *
                ((C₁ + Cprev) * Real.exp (-θ * (k : ℝ) ^ 2) * ‖w K₀ - wStar‖) :=
              mul_le_mul_of_nonneg_left hsum (mul_nonneg (pow_nonneg hγ_pos.le k) hρMax₀.le)
        _ ≤ ρMax₀ * ((C₁ + Cprev) * Real.exp (-θ * (k : ℝ) ^ 2) * ‖w K₀ - wStar‖) :=
              mul_le_mul_of_nonneg_right hcoef (by positivity)
    have hC_ge : ρMax₀ * (C₁ + Cprev) ≤ C := le_max_right _ _
    have hmul2 :
        ρMax₀ * ((C₁ + Cprev) * Real.exp (-θ * (k : ℝ) ^ 2) * ‖w K₀ - wStar‖) ≤
          C * Real.exp (-θ * (k : ℝ) ^ 2) * ‖w K₀ - wStar‖ := by
      have heq :
          ρMax₀ * ((C₁ + Cprev) * Real.exp (-θ * (k : ℝ) ^ 2) * ‖w K₀ - wStar‖) =
            (ρMax₀ * (C₁ + Cprev)) * Real.exp (-θ * (k : ℝ) ^ 2) * ‖w K₀ - wStar‖ := by ring
      rw [heq]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hC_ge (Real.exp_pos _).le) (norm_nonneg _)
    exact (h1.trans hmul1).trans hmul2
  exact ⟨hrp_l2, (norm_ofLp_le_norm _).trans hrp_l2, hrd_l2, (norm_ofLp_le_norm _).trans hrd_l2⟩

end ResidualSuperlinearConvergence

end Papers.arxiv_2609_12992
