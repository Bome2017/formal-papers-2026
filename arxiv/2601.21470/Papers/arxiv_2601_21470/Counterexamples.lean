module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruicheng Ao, Hongyu Chen, Haoyang Liu,
   David Simchi-Levi, Will Wei Sun, "PPI-SVRG: Unifying Prediction-Powered Inference and
   Variance Reduction for Semi-Supervised Optimization", arXiv:2601.21470 (v1),
   https://arxiv.org/abs/2601.21470. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_21470.GeneralConvexity

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Counterexamples Documenting Formalization Notes in `arXiv:2601.21470v1`

Provides public, `sorry`-free counterexample theorems proved strictly under standard Lean axioms
documenting the three statement discrepancies logged in `Papers/arxiv_2601_21470/README.md`
(`## Formalization Notes`, each repaired in `StrongConvexity.lean` and
`ProjectedGeneralConvexity.lean`):

1. **Omitted component convexity in Assumption 5.1**:
   `not_gradient_diff_upper_bound_without_component_convexity` and
   `not_ppiSvrg_convergence_without_component_convexity` show that assuming only component
   $\lambda$-smoothness and empirical $\gamma$-strong convexity (without convexity of each
   component loss $\ell_i$) falsifies both the Appendix A gradient-difference bound and Theorem 5.2
   itself, even for perfect predictions $g = \ell$ ($F = Y$).
2. **Pooled empirical snapshot anchor in Algorithm 1 vs exact-expectation anchor in Theorem 5.2**:
   `not_ppiSvrg_convergence_with_biased_pooled_anchor` shows that running Algorithm 1
   with its finite-sample pooled snapshot gradient
   $\tilde\mu_s = \frac{1}{N+n}\sum_{j=1}^{N+n} \nabla g_{\tilde\theta_s}(X^j, F^j)$ can violate
   the zero-bias bound of Theorem 5.2 even when every component and
   auxiliary loss is convex and $1$-smooth, $L^n$ is $1$-strongly convex, and predictions are
   perfect on the labeled set.
3. **Unconstrained Theorem 5.5 divergence when $\epsilon_{\mathrm{bias}} > 0$ and Appendix B
   factor-of-2 constant**:
   `not_appendixA2_svrg_var_bound_const_two` falsifies the constant $2L$ in Appendix B
   (`appendix/A02_proofs_general.tex:52-54`), and `exists_unconstrained_ppiSvrgPlus_diverges`
   proves that unconstrained Algorithm 2 with nonzero constant PPI
   bias $\epsilon_{\mathrm{bias}} = 2$ and $\sigma_{\mathrm{PPI}}^2 = 0$ diverges linearly in $T$,
   violating Theorem 5.5 for every choice of constants
   $C_0, C, D$ and every step size $\eta > 0$.

## Main declarations

* `Papers.arxiv_2601_21470.not_gradient_diff_upper_bound_without_component_convexity`
* `Papers.arxiv_2601_21470.not_ppiSvrg_convergence_without_component_convexity`
* `Papers.arxiv_2601_21470.not_ppiSvrg_convergence_with_biased_pooled_anchor`
* `Papers.arxiv_2601_21470.not_appendixA2_svrg_var_bound_const_two`
* `Papers.arxiv_2601_21470.exists_unconstrained_ppiSvrgPlus_diverges`

## Source correspondence

From `arXiv:2601.21470`:

* Section 5.1 (`sections/04_theory_warmup.tex:8-25`, Assumption 5.1, Theorem 5.2) and Appendix A
  (`appendix/A01_proofs_warmup.tex:24-25`):
  `not_gradient_diff_upper_bound_without_component_convexity`,
  `not_ppiSvrg_convergence_without_component_convexity`.
* Section 4.1 (`sections/03_algorithm_warmup.tex:79`, Algorithm 1) vs. Section 5.1
  (`sections/04_theory_warmup.tex:15-25`, Theorem 5.2):
  `not_ppiSvrg_convergence_with_biased_pooled_anchor`.
* Section 4.2 (`sections/03_algorithm_general.tex:21-39`, Algorithm 2), Section 5.2
  (`sections/04_theory_general.tex:5-14`, Theorem 5.5), and Appendix B
  (`appendix/A02_proofs_general.tex:52-54,99`):
  `not_appendixA2_svrg_var_bound_const_two`, `exists_unconstrained_ppiSvrgPlus_diverges`.
-/

public section

noncomputable section

open Finset Set
open scoped RealInnerProductSpace

namespace Papers.arxiv_2601_21470

/-! ### Helper smoothness and strong convexity lemmas for scalar quadratics -/

private lemma hasLipschitzGrad_mul_sq {a L : ℝ} (hL : 0 ≤ L) (ha : |2 * a| ≤ L) :
    TauCeti.HasLipschitzGrad L (fun θ : ℝ ↦ a * θ ^ 2) (fun θ : ℝ ↦ 2 * a * θ) := by
  refine ⟨hL, fun θ ↦ ?_, fun x z ↦ ?_⟩
  · have h1 := ((hasFDerivAt_id (𝕜 := ℝ) θ).fun_mul (hasFDerivAt_id (𝕜 := ℝ) θ)).const_mul a
    have hfun : (fun y : ℝ ↦ a * (id y * id y)) = (fun t : ℝ ↦ a * t ^ 2) := by
      ext t; simp [sq]
    have hlin : a • (id θ • ContinuousLinearMap.id ℝ ℝ + id θ • ContinuousLinearMap.id ℝ ℝ) =
        innerSL ℝ (2 * a * θ) := by
      ext; simp [innerSL_apply_apply]; ring
    rw [hfun, hlin] at h1
    exact h1
  · have hsub : 2 * a * x - 2 * a * z = (2 * a) * (x - z) := by ring
    rw [hsub, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right ha (abs_nonneg _)

private lemma strongConvexOn_half_gam_sq (gam : ℝ) :
    StrongConvexOn univ gam (fun θ : ℝ ↦ (gam / 2) * θ ^ 2) := by
  refine ⟨convex_univ, fun x _ z _ a b ha hb hab ↦ ?_⟩
  simp only [Real.norm_eq_abs, sq_abs, smul_eq_mul]
  have hb' : b = 1 - a := by linarith
  subst hb'
  have heq : (gam / 2) * (a * x + (1 - a) * z) ^ 2 =
      a * ((gam / 2) * x ^ 2) + (1 - a) * ((gam / 2) * z ^ 2) -
        a * (1 - a) * (gam / 2 * (x - z) ^ 2) := by ring
  linarith

private lemma ppiSvrgMultiEpochGapWithAnchor_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (n m : ℕ) (ell : Fin n → E → ℝ) (gradEll gradG : Fin n → E → E)
    (μSnapFn : E → E) (η : ℝ) (θStar θ₀ : E) :
    ppiSvrgMultiEpochGapWithAnchor n m ell gradEll gradG μSnapFn η θStar θ₀ 1 =
      ppiSvrgEpochGap n m ell gradEll gradG (μSnapFn θ₀) η θStar θ₀ θ₀ := by
  rw [ppiSvrgMultiEpochGapWithAnchor_succ]
  simp only [pow_zero, inv_one, one_mul, ppiSvrgMultiSnapWithAnchor_zero, sum_const, card_univ,
    Fintype.card_pi, prod_const, nsmul_eq_mul]
  simp

private lemma ppiSvrgMultiEpochGap_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (n m : ℕ) (ell : Fin n → E → ℝ) (gradEll gradG : Fin n → E → E)
    (η : ℝ) (θStar θ₀ : E) :
    ppiSvrgMultiEpochGap n m ell gradEll gradG η θStar θ₀ 1 =
      ppiSvrgEpochGap n m ell gradEll gradG (empiricalGrad n gradG θ₀) η θStar θ₀ θ₀ := by
  rw [ppiSvrgMultiEpochGap_def]
  exact ppiSvrgMultiEpochGapWithAnchor_one n m ell gradEll gradG (empiricalGrad n gradG) η
    θStar θ₀

private lemma ppiSvrgEpochSumGap_ge_last_term {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n m : ℕ} (hn : 0 < n) (hm : 0 < m) {ell : Fin n → E → ℝ}
    (gradEll gradG : Fin n → E → E) (μSnap : E) (η : ℝ) {θStar : E}
    (hmin : IsMinOn (empiricalLoss n ell) univ θStar) (θInit θSnap : E) :
    ((n : ℝ) ^ (m - 1))⁻¹ * ∑ ω₀ : Fin (m - 1) → Fin n,
        (empiricalLoss n ell
          (ppiSvrgPath n gradEll gradG μSnap η θInit θSnap ω₀ (Fin.last (m - 1))) -
          empiricalLoss n ell θStar) ≤
      ppiSvrgEpochSumGap n m ell gradEll gradG μSnap η θStar θInit θSnap := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [Nat.succ_sub_one, ppiSvrgEpochSumGap_succ hn]
  have hnonneg : 0 ≤ ppiSvrgEpochSumGap n k ell gradEll gradG μSnap η θStar θInit θSnap :=
    ppiSvrgEpochSumGap_nonneg gradEll gradG μSnap η hmin θInit θSnap
  linarith

/-! ### Formalization Note 1: Omitted component convexity -/

/-- Counterexample to the Appendix A gradient-difference bound without component convexity:
with $\ell_0(\theta) = \theta^2$ and $\ell_1(\theta) = -\frac{1}{2}\theta^2$, each component is
$2$-smooth and $L^2(\theta) = \frac{1}{4}\theta^2$ is $\frac{1}{2}$-strongly convex with minimizer
$\theta_\star = 0$, yet at $\theta = 1$,
$\frac{1}{2}\sum_{i=0}^1 \|\nabla \ell_i(1) - \nabla \ell_i(0)\|^2 = \frac{5}{2} > 1 =
2 \cdot 2 \cdot (L^2(1) - L^2(0))$. -/
theorem not_gradient_diff_upper_bound_without_component_convexity :
    ∃ (ell : Fin 2 → ℝ → ℝ) (gradEll : Fin 2 → ℝ → ℝ) (lam gam θStar θ : ℝ),
      0 < lam ∧ 0 < gam ∧
      (∀ i : Fin 2, TauCeti.HasLipschitzGrad lam (ell i) (gradEll i)) ∧
      StrongConvexOn univ gam (empiricalLoss 2 ell) ∧
      IsMinOn (empiricalLoss 2 ell) univ θStar ∧
      2 * lam * (empiricalLoss 2 ell θ - empiricalLoss 2 ell θStar) <
        empSecondMoment (fun i ↦ gradEll i θ - gradEll i θStar) := by
  let c : Fin 2 → ℝ := ![1, -(1 / 2 : ℝ)]
  let ell : Fin 2 → ℝ → ℝ := fun i θ ↦ c i * θ ^ 2
  let gradEll : Fin 2 → ℝ → ℝ := fun i θ ↦ 2 * c i * θ
  have hs : ∀ i : Fin 2, TauCeti.HasLipschitzGrad 2 (ell i) (gradEll i) := fun i ↦ by
    fin_cases i
    · exact hasLipschitzGrad_mul_sq (by norm_num) (by norm_num [c])
    · exact hasLipschitzGrad_mul_sq (by norm_num) (by norm_num [c])
  have hL : empiricalLoss 2 ell = fun θ : ℝ ↦ ((1 / 2 : ℝ) / 2) * θ ^ 2 := by
    ext θ
    simp only [empiricalLoss_def, ell, Fin.sum_univ_two, c, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    ring
  refine ⟨ell, gradEll, 2, 1 / 2, 0, 1, by norm_num, by norm_num, hs, ?_, ?_, ?_⟩
  · rw [hL]
    exact strongConvexOn_half_gam_sq (1 / 2)
  · intro x _
    change empiricalLoss 2 ell 0 ≤ empiricalLoss 2 ell x
    rw [hL]
    nlinarith [sq_nonneg x]
  · rw [hL]
    simp only [empSecondMoment_def, gradEll, c, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    norm_num

private lemma binomial_quad_le_one_add_pow {δ : ℝ} (hδ : 0 ≤ δ) :
    ∀ k : ℕ, 1 + (k : ℝ) * δ + ((k : ℝ) * ((k : ℝ) - 1) / 2) * δ ^ 2 ≤ (1 + δ) ^ k
  | 0 => by norm_num
  | 1 => by simp
  | k + 2 => by
    have ih := binomial_quad_le_one_add_pow hδ (k + 1)
    have hmul : (1 + δ) * (1 + ((k + 1 : ℕ) : ℝ) * δ +
        (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) - 1) / 2) * δ ^ 2) ≤ (1 + δ) ^ (k + 2) := by
      calc
        (1 + δ) * (1 + ((k + 1 : ℕ) : ℝ) * δ +
            (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) - 1) / 2) * δ ^ 2)
          ≤ (1 + δ) * (1 + δ) ^ (k + 1) := mul_le_mul_of_nonneg_left ih (by linarith)
        _ = (1 + δ) ^ (k + 2) := (pow_succ' (1 + δ) (k + 1)).symm
    have hnonneg : 0 ≤ (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) - 1) / 2) * δ ^ 3 := by
      have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      have : 0 ≤ ((k + 1 : ℕ) : ℝ) - 1 := by linarith
      positivity
    push_cast at hmul hnonneg ⊢
    linarith

/-- Counterexample to Theorem 5.2 without component
convexity: with $n = 2$, $\ell_0(\theta) = \frac{1}{2}\theta^2$,
$\ell_1(\theta) = -\frac{49}{100}\theta^2$, $\lambda = 1$, $\gamma = \frac{1}{100}$,
$\eta = \frac{1}{5}$, and perfect predictions $g = \ell$
($\mathrm{Var}(\nabla \ell_{\theta_\star} \mid X, F) = 0$), component $\lambda$-smoothness,
empirical $\gamma$-strong convexity, and $\alpha < 1$ all hold, yet the inner-loop second moment
grows exponentially like $(129401 / 125000)^t$ and violates the convergence bound of Theorem 5.2 at
$s = 1$. -/
theorem not_ppiSvrg_convergence_without_component_convexity :
    ∃ (ell : Fin 2 → ℝ → ℝ) (gradEll : Fin 2 → ℝ → ℝ) (lam gam η : ℝ) (m : ℕ) (θStar θ₀ : ℝ),
      0 < m ∧ 0 < lam ∧ 0 < gam ∧ 0 < η ∧ 0 < 1 - 2 * lam * η ∧
      ppiSvrgAlpha lam gam η m < 1 ∧
      (∀ i : Fin 2, TauCeti.HasLipschitzGrad lam (ell i) (gradEll i)) ∧
      StrongConvexOn univ gam (empiricalLoss 2 ell) ∧
      IsMinOn (empiricalLoss 2 ell) univ θStar ∧
      (∀ θ i, gradEll i θ = condExpFin id (fun j ↦ gradEll j θ) i) ∧
      ppiSvrgAlpha lam gam η m ^ 1 * (empiricalLoss 2 ell θ₀ - empiricalLoss 2 ell θStar) +
        ppiSvrgBeta lam η *
          ((1 - ppiSvrgAlpha lam gam η m ^ 1) / (1 - ppiSvrgAlpha lam gam η m)) *
          empScalarMean (condVarFin id (fun i ↦ gradEll i θStar)) <
        ppiSvrgMultiEpochGap 2 m ell gradEll gradEll η θStar θ₀ 1 := by
  let c : Fin 2 → ℝ := ![1 / 2, -(49 / 100 : ℝ)]
  let ell : Fin 2 → ℝ → ℝ := fun i θ ↦ c i * θ ^ 2
  let gradEll : Fin 2 → ℝ → ℝ := fun i θ ↦ 2 * c i * θ
  have hs : ∀ i : Fin 2, TauCeti.HasLipschitzGrad 1 (ell i) (gradEll i) := fun i ↦ by
    fin_cases i
    · exact hasLipschitzGrad_mul_sq zero_le_one (by norm_num [c])
    · exact hasLipschitzGrad_mul_sq zero_le_one (by norm_num [c])
  have hL : empiricalLoss 2 ell = fun θ : ℝ ↦ ((1 / 100 : ℝ) / 2) * θ ^ 2 := by
    ext θ
    simp only [empiricalLoss_def, ell, Fin.sum_univ_two, c, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    ring
  have hmin : IsMinOn (empiricalLoss 2 ell) univ (0 : ℝ) := fun x _ ↦ by
    change empiricalLoss 2 ell 0 ≤ empiricalLoss 2 ell x
    rw [hL]
    nlinarith [sq_nonneg x]
  have hgrad1 : empiricalGrad 2 gradEll 1 = (1 / 100 : ℝ) := by
    simp only [empiricalGrad_def, gradEll, c, Fin.sum_univ_two, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hstep0 : ∀ θ : ℝ, ppiSvrgStep 2 gradEll gradEll (empiricalGrad 2 gradEll 1) (1 / 5) θ 1 0 =
      (4 / 5 : ℝ) * θ + 99 / 500 := fun θ ↦ by
    rw [ppiSvrgStep_def, ppiSvrgDir_def, hgrad1]
    simp only [gradEll, c, Matrix.cons_val_zero, smul_eq_mul]
    ring
  have hstep1 : ∀ θ : ℝ, ppiSvrgStep 2 gradEll gradEll (empiricalGrad 2 gradEll 1) (1 / 5) θ 1 1 =
      (299 / 250 : ℝ) * θ - 99 / 500 := fun θ ↦ by
    rw [ppiSvrgStep_def, ppiSvrgDir_def, hgrad1]
    simp only [gradEll, c, Matrix.cons_val_one, Matrix.cons_val_zero, smul_eq_mul]
    ring
  let p : ℝ := 499 / 500
  let r : ℝ := 129401 / 125000
  let B : ℝ := 9801 / 4651
  let C : ℝ := -(363 / 326 : ℝ)
  let A : ℝ := 9413 / 1516226
  have hmean : ∀ k : ℕ,
      ((2 : ℝ) ^ k)⁻¹ * ∑ ω : Fin k → Fin 2,
        ppiSvrgPath 2 gradEll gradEll (empiricalGrad 2 gradEll 1) (1 / 5) 1 1 ω (Fin.last k) =
      p ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hlast := sum_ppiSvrgPath_last_succ (m := k) gradEll gradEll
        (empiricalGrad 2 gradEll 1) (1 / 5) (1 : ℝ) (1 : ℝ) (fun θ ↦ θ)
      rw [hlast]
      simp_rw [Fin.sum_univ_two, hstep0, hstep1]
      have hcomb : ∀ ω₀ : Fin k → Fin 2,
          ((4 / 5 : ℝ) * ppiSvrgPath 2 gradEll gradEll (empiricalGrad 2 gradEll 1) (1 / 5) 1 1 ω₀
              (Fin.last k) + 99 / 500) +
          ((299 / 250 : ℝ) * ppiSvrgPath 2 gradEll gradEll (empiricalGrad 2 gradEll 1) (1 / 5) 1 1
              ω₀ (Fin.last k) - 99 / 500) =
          (2 * p) * ppiSvrgPath 2 gradEll gradEll (empiricalGrad 2 gradEll 1) (1 / 5) 1 1 ω₀
              (Fin.last k) := fun ω₀ ↦ by dsimp [p]; ring
      simp_rw [hcomb, ← mul_sum]
      rw [pow_succ, mul_inv, pow_succ]
      have h2 : (2 : ℝ) ≠ 0 := two_ne_zero
      calc
        ((2 : ℝ) ^ k)⁻¹ * (2 : ℝ)⁻¹ * (2 * p * ∑ x : Fin k → Fin 2,
            ppiSvrgPath 2 gradEll gradEll (empiricalGrad 2 gradEll 1) (1 / 5) 1 1 x (Fin.last k))
          = p * (((2 : ℝ) ^ k)⁻¹ * ∑ x : Fin k → Fin 2,
              ppiSvrgPath 2 gradEll gradEll (empiricalGrad 2 gradEll 1) (1 / 5) 1 1 x
                (Fin.last k)) := by field_simp [h2]
        _ = p ^ k * p := by rw [ih]; ring
  have hsq : ∀ k : ℕ,
      ((2 : ℝ) ^ k)⁻¹ * ∑ ω : Fin k → Fin 2,
        (ppiSvrgPath 2 gradEll gradEll (empiricalGrad 2 gradEll 1) (1 / 5) 1 1 ω
          (Fin.last k)) ^ 2 =
      A * r ^ k + B * p ^ k + C := by
    intro k
    induction k with
    | zero =>
      simp only [pow_zero, inv_one, one_mul, sum_const, card_univ, Fintype.card_pi, prod_const,
        Fintype.card_fin, nsmul_eq_mul, ppiSvrgPath_zero]
      dsimp [A, B, C]
      norm_num
    | succ k ih =>
      have hlast := sum_ppiSvrgPath_last_succ (m := k) gradEll gradEll
        (empiricalGrad 2 gradEll 1) (1 / 5) (1 : ℝ) (1 : ℝ) (fun θ ↦ θ ^ 2)
      rw [hlast]
      simp_rw [Fin.sum_univ_two, hstep0, hstep1]
      have hcomb : ∀ ω₀ : Fin k → Fin 2,
          ((4 / 5 : ℝ) * ppiSvrgPath 2 gradEll gradEll (empiricalGrad 2 gradEll 1) (1 / 5) 1 1 ω₀
              (Fin.last k) + 99 / 500) ^ 2 +
          ((299 / 250 : ℝ) * ppiSvrgPath 2 gradEll gradEll (empiricalGrad 2 gradEll 1) (1 / 5) 1 1
              ω₀ (Fin.last k) - 99 / 500) ^ 2 =
          (2 * r) * (ppiSvrgPath 2 gradEll gradEll (empiricalGrad 2 gradEll 1) (1 / 5) 1 1 ω₀
              (Fin.last k)) ^ 2 -
          (19602 / 125000 : ℝ) * ppiSvrgPath 2 gradEll gradEll (empiricalGrad 2 gradEll 1) (1 / 5)
              1 1 ω₀ (Fin.last k) +
          (9801 / 125000 : ℝ) := fun ω₀ ↦ by dsimp [r]; ring
      simp_rw [hcomb, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ,
        Fintype.card_pi, prod_const, card_fin, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
        Nat.cast_ofNat]
      have hpow_ne : (2 : ℝ) ^ k ≠ 0 := by positivity
      have hstep_eq : ((2 : ℝ) ^ (k + 1))⁻¹ *
          (2 * r * ∑ x : Fin k → Fin 2,
              (ppiSvrgPath 2 gradEll gradEll (empiricalGrad 2 gradEll 1) (1 / 5) 1 1 x
                (Fin.last k)) ^ 2 -
            19602 / 125000 * ∑ x : Fin k → Fin 2,
              ppiSvrgPath 2 gradEll gradEll (empiricalGrad 2 gradEll 1) (1 / 5) 1 1 x (Fin.last k) +
            (2 : ℝ) ^ k * (9801 / 125000)) =
          r * (((2 : ℝ) ^ k)⁻¹ * ∑ x : Fin k → Fin 2,
              (ppiSvrgPath 2 gradEll gradEll (empiricalGrad 2 gradEll 1) (1 / 5) 1 1 x
                (Fin.last k)) ^ 2) -
          (9801 / 125000) * (((2 : ℝ) ^ k)⁻¹ * ∑ x : Fin k → Fin 2,
              ppiSvrgPath 2 gradEll gradEll (empiricalGrad 2 gradEll 1) (1 / 5) 1 1 x
                (Fin.last k)) +
          9801 / 250000 := by
        rw [pow_succ, mul_inv]
        field_simp [hpow_ne]
        ring
      rw [hstep_eq, ih, hmean k, pow_succ, pow_succ]
      dsimp [A, B, C, r, p]
      ring
  have hvar0 : empScalarMean (condVarFin id (fun i ↦ gradEll i 0)) = 0 :=
    empScalarMean_condVarFin_eq_zero_of_const_on_fibers id _
      (fun _ _ h ↦ congrArg (fun j ↦ gradEll j 0) h)
  have hgap_lb_gen : ∀ m : ℕ, 0 < m →
      (m : ℝ)⁻¹ * ((1 / 200 : ℝ) *
          (A * (1 + ((m - 1 : ℕ) : ℝ) * (4401 / 125000 : ℝ) +
            (((m - 1 : ℕ) : ℝ) * (((m - 1 : ℕ) : ℝ) - 1) / 2) * (4401 / 125000 : ℝ) ^ 2) + C)) ≤
        ppiSvrgEpochGap 2 m ell gradEll gradEll (empiricalGrad 2 gradEll 1) (1 / 5) 0 1 1 := by
    intro m hm
    have hsum_ge := ppiSvrgEpochSumGap_ge_last_term (n := 2) (m := m) (by decide) hm
      gradEll gradEll (empiricalGrad 2 gradEll 1) (1 / 5) hmin 1 1
    simp only [Nat.cast_ofNat] at hsum_ge
    have hlast_val : ((2 : ℝ) ^ (m - 1))⁻¹ * ∑ ω₀ : Fin (m - 1) → Fin 2,
        (empiricalLoss 2 ell
          (ppiSvrgPath 2 gradEll gradEll (empiricalGrad 2 gradEll 1) (1 / 5) 1 1 ω₀
            (Fin.last (m - 1))) - empiricalLoss 2 ell 0) =
        (1 / 200 : ℝ) * (A * r ^ (m - 1) + B * p ^ (m - 1) + C) := by
      have hsimp : ∀ ω₀ : Fin (m - 1) → Fin 2,
          empiricalLoss 2 ell
            (ppiSvrgPath 2 gradEll gradEll (empiricalGrad 2 gradEll 1) (1 / 5) 1 1 ω₀
              (Fin.last (m - 1))) - empiricalLoss 2 ell 0 =
          (1 / 200 : ℝ) *
            (ppiSvrgPath 2 gradEll gradEll (empiricalGrad 2 gradEll 1) (1 / 5) 1 1 ω₀
              (Fin.last (m - 1))) ^ 2 := fun ω₀ ↦ by rw [hL]; ring
      simp_rw [hsimp, ← mul_sum, mul_left_comm ((2 : ℝ) ^ (m - 1))⁻¹ (1 / 200 : ℝ)]
      rw [hsq (m - 1)]
    have hr_lb := binomial_quad_le_one_add_pow (δ := 4401 / 125000) (by norm_num) (m - 1)
    have hr_eq : r = 1 + (4401 / 125000 : ℝ) := by dsimp [r]; norm_num
    have hBp_nonneg : 0 ≤ B * p ^ (m - 1) := by dsimp [B, p]; positivity
    have hA_pos : 0 < A := by dsimp [A]; norm_num
    rw [ppiSvrgEpochGap_def]
    have hmul := mul_le_mul_of_nonneg_left hsum_ge (inv_nonneg.2 (Nat.cast_nonneg m))
    rw [hlast_val, hr_eq] at hmul
    refine le_trans ?_ hmul
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      (inv_nonneg.2 (Nat.cast_nonneg m))
    have hA_mul := mul_le_mul_of_nonneg_left hr_lb hA_pos.le
    exact add_le_add (hA_mul.trans (le_add_of_nonneg_right hBp_nonneg)) le_rfl
  have hα_lt : ppiSvrgAlpha 1 (1 / 100) (1 / 5) 1000000 < 1 := by
    rw [ppiSvrgAlpha_def]; norm_num
  have hnum : (1 / 200 : ℝ) < (1000000 : ℝ)⁻¹ * ((1 / 200 : ℝ) *
      (A * (1 + ((1000000 - 1 : ℕ) : ℝ) * (4401 / 125000 : ℝ) +
        (((1000000 - 1 : ℕ) : ℝ) * (((1000000 - 1 : ℕ) : ℝ) - 1) / 2) *
          (4401 / 125000 : ℝ) ^ 2) + C)) := by
    dsimp [A, C]; norm_num
  have hgap_gt : (1 / 200 : ℝ) <
      ppiSvrgEpochGap 2 1000000 ell gradEll gradEll (empiricalGrad 2 gradEll 1) (1 / 5) 0 1 1 :=
    lt_of_lt_of_le hnum (hgap_lb_gen 1000000 (by omega))
  refine ⟨ell, gradEll, 1, 1 / 100, 1 / 5, 1000000, 0, 1, by omega, zero_lt_one,
    by norm_num, by norm_num, by norm_num, hα_lt, hs, ?_, hmin, ?_, ?_⟩
  · rw [hL]
    exact strongConvexOn_half_gam_sq (1 / 100)
  · intro θ i
    exact (condExpFin_eq_self_of_const_on_fibers id (fun j ↦ gradEll j θ)
      (fun _ _ h ↦ congrArg (fun j ↦ gradEll j θ) h) i).symm
  · rw [hvar0, mul_zero, add_zero, pow_one, ppiSvrgMultiEpochGap_one]
    have hL10 : empiricalLoss 2 ell 1 - empiricalLoss 2 ell 0 = (1 / 200 : ℝ) := by
      rw [hL]; norm_num
    rw [hL10]
    nlinarith

/-! ### Formalization Note 2: Pooled empirical snapshot anchor in Algorithm 1 vs Theorem 5.2 -/

/-- Counterexample showing that Algorithm 1
(`sections/03_algorithm_warmup.tex:79`) run with its finite-sample pooled snapshot anchor
$\tilde\mu_s = \frac{1}{N+n}\sum_{j=1}^{N+n} \nabla g_{\tilde\theta_s}(X^j, F^j)$ can violate
the zero-bias bound of Theorem 5.2 (`sections/04_theory_warmup.tex:15-25`), even when every
component is convex, $1$-smooth, and $1$-strongly convex, $\theta_0 = \theta_\star = 0$, and
predictions are perfect on the labeled set ($\mathrm{Var}(\nabla \ell_{\theta_\star} \mid X, F)
= 0$). -/
theorem not_ppiSvrg_convergence_with_biased_pooled_anchor :
    ∃ (ell : Fin 1 → ℝ → ℝ) (gradEll : Fin 1 → ℝ → ℝ)
      (gAll : Fin 2 → ℝ → ℝ) (gradGAll : Fin 2 → ℝ → ℝ)
      (lam gam η : ℝ) (m : ℕ) (θStar θ₀ : ℝ),
      0 < m ∧ 0 < lam ∧ 0 < gam ∧ 0 < η ∧ 0 < 1 - 2 * lam * η ∧
      ppiSvrgAlpha lam gam η m < 1 ∧
      (∀ i : Fin 1, ConvexOn ℝ univ (ell i)) ∧
      (∀ i : Fin 1, TauCeti.HasLipschitzGrad lam (ell i) (gradEll i)) ∧
      (∀ j : Fin 2, ConvexOn ℝ univ (gAll j)) ∧
      (∀ j : Fin 2, TauCeti.HasLipschitzGrad lam (gAll j) (gradGAll j)) ∧
      StrongConvexOn univ gam (empiricalLoss 1 ell) ∧
      IsMinOn (empiricalLoss 1 ell) univ θStar ∧
      (∀ θ i, gradEll i θ = condExpFin id (fun j ↦ gradEll j θ) i) ∧
      (∀ θ, gAll 0 θ = ell 0 θ) ∧
      (∀ θ, gradGAll 0 θ = gradEll 0 θ) ∧
      ppiSvrgAlpha lam gam η m ^ 1 * (empiricalLoss 1 ell θ₀ - empiricalLoss 1 ell θStar) +
        ppiSvrgBeta lam η *
          ((1 - ppiSvrgAlpha lam gam η m ^ 1) / (1 - ppiSvrgAlpha lam gam η m)) *
          empScalarMean (condVarFin id (fun i ↦ gradEll i θStar)) <
        ppiSvrgMultiEpochGapWithAnchor 1 m ell gradEll gradEll (ppiSnapGrad 2 gradGAll) η
          θStar θ₀ 1 := by
  let ell : Fin 1 → ℝ → ℝ := fun _ θ ↦ (1 / 2 : ℝ) * θ ^ 2
  let gradEll : Fin 1 → ℝ → ℝ := fun _ θ ↦ θ
  let fAll : Fin 2 → ℝ := ![0, 2]
  let gAll : Fin 2 → ℝ → ℝ := fun j θ ↦ (1 / 2 : ℝ) * (θ - fAll j) ^ 2
  let gradGAll : Fin 2 → ℝ → ℝ := fun j θ ↦ θ - fAll j
  have hL : empiricalLoss 1 ell = fun θ : ℝ ↦ (1 / 2 : ℝ) * θ ^ 2 := by
    ext θ; simp [empiricalLoss_def, ell]
  have hconv : ∀ i : Fin 1, ConvexOn ℝ univ (ell i) := fun _ ↦ by
    refine ⟨convex_univ, fun x _ z _ a b ha hb hab ↦ ?_⟩
    simp only [ell, smul_eq_mul]
    have hb' : b = 1 - a := by linarith
    subst hb'
    nlinarith [sq_nonneg (x - z), mul_nonneg ha (sub_nonneg.2 (show a ≤ 1 by linarith))]
  have hs : ∀ i : Fin 1, TauCeti.HasLipschitzGrad 1 (ell i) (gradEll i) := fun _ ↦ by
    have h := hasLipschitzGrad_mul_sq (a := 1 / 2) (L := 1) zero_le_one (by norm_num)
    convert h using 1
    ext θ; simp [gradEll]
  have hgConv : ∀ j : Fin 2, ConvexOn ℝ univ (gAll j) := fun j ↦ by
    refine ⟨convex_univ, fun x _ z _ a b ha hb hab ↦ ?_⟩
    simp only [gAll, smul_eq_mul]
    have hb' : b = 1 - a := by linarith
    subst hb'
    nlinarith [sq_nonneg (x - z), mul_nonneg ha (sub_nonneg.2 (show a ≤ 1 by linarith))]
  have hgSmooth : ∀ j : Fin 2, TauCeti.HasLipschitzGrad 1 (gAll j) (gradGAll j) := fun j ↦ by
    refine ⟨zero_le_one, fun θ ↦ ?_, fun x z ↦ ?_⟩
    · have hd1 : HasDerivAt (fun t : ℝ ↦ t - fAll j) 1 θ := (hasDerivAt_id θ).sub_const (fAll j)
      have hd2 : HasDerivAt (gAll j) (gradGAll j θ) θ := by
        have hsq := (hd1.pow 2).const_mul (1 / 2 : ℝ)
        convert hsq using 1
        simp [gradGAll]
      convert hd2.hasFDerivAt using 1
      ext; simp [innerSL_apply_apply]
    · simp only [gradGAll, sub_sub_sub_cancel_right, one_mul, le_rfl]
  have hmin : IsMinOn (empiricalLoss 1 ell) univ (0 : ℝ) := fun x _ ↦ by
    change empiricalLoss 1 ell 0 ≤ empiricalLoss 1 ell x
    rw [hL]; nlinarith [sq_nonneg x]
  have hμ0 : ppiSnapGrad 2 gradGAll 0 = -1 := by
    simp only [ppiSnapGrad_def, empiricalGrad_def, gradGAll, fAll, Fin.sum_univ_two, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hvar0 : empScalarMean (condVarFin id (fun i ↦ gradEll i 0)) = 0 :=
    empScalarMean_condVarFin_eq_zero_of_const_on_fibers id _
      (fun _ _ h ↦ congrArg (fun j ↦ gradEll j 0) h)
  have hα_lt : ppiSvrgAlpha 1 1 (1 / 6) 20 < 1 := by
    rw [ppiSvrgAlpha_def]; norm_num
  have hgap_pos : 0 < ppiSvrgMultiEpochGapWithAnchor 1 20 ell gradEll gradEll
      (ppiSnapGrad 2 gradGAll) (1 / 6) 0 0 1 := by
    rw [ppiSvrgMultiEpochGapWithAnchor_one, hμ0, ppiSvrgEpochGap_def, ppiSvrgEpochSumGap_def]
    refine mul_pos (by norm_num) (mul_pos (by norm_num) ?_)
    let ω₀ : Fin 20 → Fin 1 := fun _ ↦ 0
    have hterm_ge : (empiricalLoss 1 ell
        (ppiSvrgPath 1 gradEll gradEll (-1) (1 / 6) 0 0 ω₀ (Fin.castSucc (1 : Fin 20))) -
        empiricalLoss 1 ell 0) ≤
        ∑ ω : Fin 20 → Fin 1, ∑ τ : Fin 20,
          (empiricalLoss 1 ell
            (ppiSvrgPath 1 gradEll gradEll (-1) (1 / 6) 0 0 ω (Fin.castSucc τ)) -
            empiricalLoss 1 ell 0) := by
      have h1 := single_le_sum (f := fun τ : Fin 20 ↦
          empiricalLoss 1 ell
            (ppiSvrgPath 1 gradEll gradEll (-1) (1 / 6) 0 0 ω₀ (Fin.castSucc τ)) -
            empiricalLoss 1 ell 0)
        (fun τ _ ↦ sub_nonneg.2 (hmin (mem_univ _))) (mem_univ (1 : Fin 20))
      have h2 := single_le_sum (f := fun ω : Fin 20 → Fin 1 ↦ ∑ τ : Fin 20,
          (empiricalLoss 1 ell
            (ppiSvrgPath 1 gradEll gradEll (-1) (1 / 6) 0 0 ω (Fin.castSucc τ)) -
            empiricalLoss 1 ell 0))
        (fun ω _ ↦ sum_nonneg fun τ _ ↦ sub_nonneg.2 (hmin (mem_univ _))) (mem_univ ω₀)
      exact h1.trans h2
    have hpath1 : ppiSvrgPath 1 gradEll gradEll (-1) (1 / 6) 0 0 ω₀
        (Fin.castSucc (1 : Fin 20)) = 1 / 6 := by
      have hgen : ∀ k : ℕ, (hk : 1 ≤ k) → ∀ ω : Fin k → Fin 1,
          ppiSvrgPath 1 gradEll gradEll (-1) (1 / 6) 0 0 ω ⟨1, Nat.lt_succ_of_le hk⟩ = 1 / 6 := by
        intro k hk
        induction k with
        | zero => omega
        | succ k ih =>
          intro ω
          cases k with
          | zero =>
            change ppiSvrgPath 1 gradEll gradEll (-1) (1 / 6) 0 0 ω (Fin.last 1) = 1 / 6
            rw [ppiSvrgPath_last_succ, ppiSvrgStep_def, ppiSvrgDir_def]
            simp [ppiSvrgPath_zero, gradEll]
          | succ k =>
            have hcs : (⟨1, Nat.lt_succ_of_le hk⟩ : Fin (k + 3)) =
                Fin.castSucc ⟨1, by omega⟩ := rfl
            rw [hcs, ppiSvrgPath_castSucc]
            exact ih (by omega) (ω ∘ Fin.castSucc)
      exact hgen 20 (by omega) ω₀
    have hval_pos : (0 : ℝ) < empiricalLoss 1 ell
        (ppiSvrgPath 1 gradEll gradEll (-1) (1 / 6) 0 0 ω₀ (Fin.castSucc (1 : Fin 20))) -
        empiricalLoss 1 ell 0 := by
      rw [hpath1, hL]; norm_num
    exact lt_of_lt_of_le hval_pos hterm_ge
  refine ⟨ell, gradEll, gAll, gradGAll, 1, 1, 1 / 6, 20, 0, 0, by decide, zero_lt_one, zero_lt_one,
    by norm_num, by norm_num, hα_lt, hconv, hs, hgConv, hgSmooth, ?_, hmin, ?_,
    fun θ ↦ by simp [gAll, fAll, ell], fun θ ↦ by simp [gradGAll, fAll, gradEll], ?_⟩
  · rw [hL]
    have hsc := strongConvexOn_half_gam_sq (gam := 1)
    simpa using hsc
  · intro θ i
    exact (condExpFin_eq_self_of_const_on_fibers id (fun j ↦ gradEll j θ)
      (fun _ _ h ↦ congrArg (fun j ↦ gradEll j θ) h) i).symm
  · rw [hvar0, mul_zero, add_zero, sub_self, mul_zero]
    exact hgap_pos

/-! ### Formalization Note 3: Appendix B constant & unconstrained Theorem 5.5 divergence -/

/-- Counterexample to the constant $2L$ in Appendix B lines 52–54
(`appendix/A02_proofs_general.tex:52-54`): for $n = 1$, $\ell_0(\theta) = \frac{1}{2}\theta^2$
(convex, $1$-smooth, minimizer $\theta_\star = 0$), at $x = 1, y = -1$,
$\|\nabla \ell_0(1) - \nabla \ell_0(-1)\|^2 = 4 > 2 = 2 \cdot 1 \cdot ((\ell_0(1) - \ell_0(0)) +
(\ell_0(-1) - \ell_0(0)))$. -/
theorem not_appendixA2_svrg_var_bound_const_two :
    ∃ (ell : Fin 1 → ℝ → ℝ) (gradEll : Fin 1 → ℝ → ℝ) (lam θStar x y : ℝ),
      0 < lam ∧
      (∀ i : Fin 1, ConvexOn ℝ univ (ell i)) ∧
      (∀ i : Fin 1, TauCeti.HasLipschitzGrad lam (ell i) (gradEll i)) ∧
      IsMinOn (empiricalLoss 1 ell) univ θStar ∧
      2 * lam * ((empiricalLoss 1 ell x - empiricalLoss 1 ell θStar) +
          (empiricalLoss 1 ell y - empiricalLoss 1 ell θStar)) <
        empSecondMoment (fun i ↦ gradEll i x - gradEll i y) := by
  let ell : Fin 1 → ℝ → ℝ := fun _ θ ↦ (1 / 2 : ℝ) * θ ^ 2
  let gradEll : Fin 1 → ℝ → ℝ := fun _ θ ↦ θ
  refine ⟨ell, gradEll, 1, 0, 1, -1, zero_lt_one, ?_, ?_, ?_, ?_⟩
  · intro _
    refine ⟨convex_univ, fun a _ b _ t s ht hs hts ↦ ?_⟩
    simp only [ell, smul_eq_mul]
    have hs' : s = 1 - t := by linarith
    subst hs'
    nlinarith [sq_nonneg (a - b), mul_nonneg ht (sub_nonneg.2 (show t ≤ 1 by linarith))]
  · intro _
    have h := hasLipschitzGrad_mul_sq (a := 1 / 2) (L := 1) zero_le_one (by norm_num)
    convert h using 1
    ext θ; simp [gradEll]
  · intro θ _
    change empiricalLoss 1 ell 0 ≤ empiricalLoss 1 ell θ
    simp only [empiricalLoss_def, ell, Fin.sum_univ_one]
    nlinarith [sq_nonneg θ]
  · simp only [empiricalLoss_def, empSecondMoment_def, ell, gradEll, Fin.sum_univ_one,
      Real.norm_eq_abs, sq_abs]
    norm_num

private def smoothAbs (θ : ℝ) : ℝ :=
  Real.sqrt (1 + θ ^ 2) - 1

private def smoothAbsGrad (θ : ℝ) : ℝ :=
  θ / Real.sqrt (1 + θ ^ 2)

private lemma hasDerivAt_smoothAbs (θ : ℝ) :
    HasDerivAt smoothAbs (smoothAbsGrad θ) θ := by
  have hpos : 1 + θ ^ 2 ≠ 0 := by positivity
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (2 * θ) θ := by
    simpa using (hasDerivAt_pow 2 θ).const_add 1
  have h2 := (h1.sqrt hpos).sub_const 1
  have heq : 2 * θ / (2 * Real.sqrt (1 + θ ^ 2)) = smoothAbsGrad θ := by
    rw [smoothAbsGrad]
    field_simp [Real.sqrt_ne_zero'.2 (by positivity : 0 < 1 + θ ^ 2)]
  exact heq ▸ h2

private lemma hasDerivAt_smoothAbsGrad (θ : ℝ) :
    HasDerivAt smoothAbsGrad (1 / ((1 + θ ^ 2) * Real.sqrt (1 + θ ^ 2))) θ := by
  have hpos : 0 < 1 + θ ^ 2 := by positivity
  have hspos : 0 < Real.sqrt (1 + θ ^ 2) := Real.sqrt_pos.2 hpos
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (2 * θ) θ := by
    simpa using (hasDerivAt_pow 2 θ).const_add 1
  have hsqrt := h1.sqrt hpos.ne'
  have hq := (hasDerivAt_id θ).fun_div hsqrt hspos.ne'
  have heq : (1 * Real.sqrt (1 + θ ^ 2) - θ * (2 * θ / (2 * Real.sqrt (1 + θ ^ 2)))) /
      Real.sqrt (1 + θ ^ 2) ^ 2 = 1 / ((1 + θ ^ 2) * Real.sqrt (1 + θ ^ 2)) := by
    have hsq : Real.sqrt (1 + θ ^ 2) ^ 2 = 1 + θ ^ 2 := Real.sq_sqrt hpos.le
    field_simp [hspos.ne', hpos.ne']
    nlinarith [hsq]
  exact heq ▸ hq

private lemma convexOn_smoothAbs : ConvexOn ℝ univ smoothAbs := by
  refine convexOn_of_hasDerivWithinAt2_nonneg convex_univ
    (fun θ _ ↦ (hasDerivAt_smoothAbs θ).continuousAt.continuousWithinAt)
    (fun θ _ ↦ (hasDerivAt_smoothAbs θ).hasDerivWithinAt)
    (fun θ _ ↦ (hasDerivAt_smoothAbsGrad θ).hasDerivWithinAt)
    (fun θ _ ↦ ?_)
  have hpos : 0 < 1 + θ ^ 2 := by positivity
  have hspos : 0 < Real.sqrt (1 + θ ^ 2) := Real.sqrt_pos.2 hpos
  positivity

private lemma hasLipschitzGrad_smoothAbs :
    TauCeti.HasLipschitzGrad 1 smoothAbs smoothAbsGrad := by
  refine ⟨zero_le_one, fun θ ↦ ?_, fun x z ↦ ?_⟩
  · have hd := (hasDerivAt_smoothAbs θ).hasFDerivAt
    convert hd using 1
    ext
    simp [innerSL_apply_apply]
  · have hlip : LipschitzWith (1 : NNReal) smoothAbsGrad := by
      refine lipschitzWith_of_nnNorm_deriv_le
        (fun t ↦ (hasDerivAt_smoothAbsGrad t).differentiableAt) fun t ↦ ?_
      rw [(hasDerivAt_smoothAbsGrad t).deriv]
      have h1 : (1 : ℝ) ≤ 1 + t ^ 2 := by nlinarith [sq_nonneg t]
      have h2 : (1 : ℝ) ≤ Real.sqrt (1 + t ^ 2) :=
        Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt h1)
      have hprod : (1 : ℝ) ≤ (1 + t ^ 2) * Real.sqrt (1 + t ^ 2) := by nlinarith
      have hle : 1 / ((1 + t ^ 2) * Real.sqrt (1 + t ^ 2)) ≤ 1 :=
        (div_le_one (by positivity)).2 hprod
      have hnn : 0 ≤ 1 / ((1 + t ^ 2) * Real.sqrt (1 + t ^ 2)) := by positivity
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_of_nonneg hnn]
      simpa using hle
    simpa [dist_eq_norm] using hlip.dist_le_mul x z

private lemma abs_smoothAbsGrad_lt_one (θ : ℝ) : |smoothAbsGrad θ| < 1 := by
  dsimp [smoothAbsGrad]
  have hspos : 0 < Real.sqrt (1 + θ ^ 2) := Real.sqrt_pos.2 (by positivity)
  rw [abs_div, abs_of_pos hspos, div_lt_one hspos]
  have hlt : θ ^ 2 < 1 + θ ^ 2 := by linarith
  have hsq := Real.sqrt_lt_sqrt (sq_nonneg θ) hlt
  rwa [Real.sqrt_sq_eq_abs] at hsq

private lemma neg_sub_one_le_smoothAbs (θ : ℝ) : -θ - 1 ≤ smoothAbs θ := by
  dsimp [smoothAbs]
  have hle : (-θ) ^ 2 ≤ 1 + θ ^ 2 := by nlinarith
  have h1 : -θ ≤ Real.sqrt (1 + θ ^ 2) := by
    have h := Real.sqrt_le_sqrt hle
    rw [Real.sqrt_sq_eq_abs] at h
    exact (le_abs_self (-θ)).trans h
  linarith

/-- Counterexample to unconstrained Theorem 5.5
(`sections/04_theory_general.tex:5-14`) when $\epsilon_{\mathrm{bias}} > 0$:
with $n = 1$, $N = 1$, $\ell_0(\theta) = \sqrt{1 + \theta^2} - 1$ (convex, $1$-smooth, unique
minimizer $\theta_\star = 0$), $g_0 = \ell_0$ (so $\sigma_{\mathrm{PPI}}^2 = 0$ and
$\nabla g_0 = \mathbb{E}[\nabla \ell \mid X, F]$), and unlabeled auxiliary loss
$g_1(\theta) = \ell_0(\theta) + 4\theta$ (convex, $1$-smooth, constant bias
$\epsilon_{\mathrm{bias}} = 2$), starting from $\theta_0 = \theta_\star = 0$, unconstrained
Algorithm 2 (`ppiSvrgPlusState`) diverges linearly in $T$ and violates
the convergence bound of Theorem 5.5 for every $\eta > 0$, every $m_0 > 0$, and every choice of
finite constants $C_0, C, D$. -/
theorem exists_unconstrained_ppiSvrgPlus_diverges :
    ∃ (ell : Fin 1 → ℝ → ℝ) (gradEll : Fin 1 → ℝ → ℝ)
      (gAll : Fin 2 → ℝ → ℝ) (gradGAll : Fin 2 → ℝ → ℝ) (θStar : ℝ),
      (∀ i : Fin 1, ConvexOn ℝ univ (ell i)) ∧
      (∀ i : Fin 1, TauCeti.HasLipschitzGrad 1 (ell i) (gradEll i)) ∧
      (∀ j : Fin 2, ConvexOn ℝ univ (gAll j)) ∧
      (∀ j : Fin 2, TauCeti.HasLipschitzGrad 1 (gAll j) (gradGAll j)) ∧
      (∀ θ, gAll 0 θ = ell 0 θ) ∧
      (∀ θ, gradGAll 0 θ = gradEll 0 θ) ∧
      IsMinOn (empiricalLoss 1 ell) univ θStar ∧
      (∀ θ, empSecondMoment (fun i ↦ gradEll i θ - gradEll i θ) = 0) ∧
      (∀ θ, ‖ppiBias 1 gradEll (ppiSnapGrad 2 gradGAll θ) θ‖ = 2) ∧
      (∀ (η : ℝ) (m₀ : ℕ) (C₀ C D : ℝ), 0 < η → 0 < m₀ →
        ∃ S : ℕ, 0 < S ∧
          C₀ * (‖θStar - θStar‖ ^ 2 / (η * (ppiSvrgPlusTotalIter m₀ S : ℝ))) +
              C * (η * 0 + D * 2) <
            ppiSvrgPlusExpGap 1 m₀ ell gradEll gradEll (ppiSnapGrad 2 gradGAll) η θStar θStar
              S) := by
  let ell : Fin 1 → ℝ → ℝ := fun _ ↦ smoothAbs
  let gradEll : Fin 1 → ℝ → ℝ := fun _ ↦ smoothAbsGrad
  let gAll : Fin 2 → ℝ → ℝ := ![smoothAbs, fun θ ↦ smoothAbs θ + 4 * θ]
  let gradGAll : Fin 2 → ℝ → ℝ := ![smoothAbsGrad, fun θ ↦ smoothAbsGrad θ + 4]
  have hgConv : ∀ j : Fin 2, ConvexOn ℝ univ (gAll j) := fun j ↦ by
    fin_cases j
    · exact convexOn_smoothAbs
    · refine convexOn_smoothAbs.add ⟨convex_univ, fun x _ z _ a b _ _ _ ↦ ?_⟩
      simp only [smul_eq_mul]; linarith
  have hgSmooth : ∀ j : Fin 2, TauCeti.HasLipschitzGrad 1 (gAll j) (gradGAll j) := fun j ↦ by
    fin_cases j
    · exact hasLipschitzGrad_smoothAbs
    · refine ⟨zero_le_one, fun θ ↦ ?_, fun x z ↦ ?_⟩
      · have h1 := hasLipschitzGrad_smoothAbs.hasFDerivAt θ
        have h2 : HasFDerivAt (fun t : ℝ ↦ 4 * t) (innerSL ℝ (4 : ℝ)) θ := by
          have hd := (hasFDerivAt_id (𝕜 := ℝ) θ).const_mul (4 : ℝ)
          have hlin : (4 : ℝ) • ContinuousLinearMap.id ℝ ℝ = innerSL ℝ (4 : ℝ) := by
            ext; simp [innerSL_apply_apply]
          rw [hlin] at hd
          exact hd
        have hlin : innerSL ℝ (smoothAbsGrad θ) + innerSL ℝ (4 : ℝ) =
            innerSL ℝ (smoothAbsGrad θ + 4) := (map_add (innerSL ℝ) _ _).symm
        exact hlin ▸ (h1.add h2)
      · change ‖(smoothAbsGrad x + 4) - (smoothAbsGrad z + 4)‖ ≤ 1 * ‖x - z‖
        rw [add_sub_add_right_eq_sub]
        exact hasLipschitzGrad_smoothAbs.lipschitz x z
  have hmin : IsMinOn (empiricalLoss 1 ell) univ (0 : ℝ) := fun x _ ↦ by
    change empiricalLoss 1 ell 0 ≤ empiricalLoss 1 ell x
    simp only [empiricalLoss_def, ell, Fin.sum_univ_one, smoothAbs]
    norm_num
    exact sq_nonneg x
  have hμ : ∀ θ : ℝ, ppiSnapGrad 2 gradGAll θ = smoothAbsGrad θ + 2 := fun θ ↦ by
    simp only [ppiSnapGrad_def, empiricalGrad_def, gradGAll, Fin.sum_univ_two, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hbias : ∀ θ : ℝ, ‖ppiBias 1 gradEll (ppiSnapGrad 2 gradGAll θ) θ‖ = 2 := fun θ ↦ by
    rw [ppiBias_def, hμ θ]
    simp only [empiricalGrad_def, gradEll, Fin.sum_univ_one, Nat.cast_one, inv_one, one_smul,
      add_sub_cancel_left, Real.norm_eq_abs]
    norm_num
  refine ⟨ell, gradEll, gAll, gradGAll, 0, fun _ ↦ convexOn_smoothAbs,
    fun _ ↦ hasLipschitzGrad_smoothAbs, hgConv, hgSmooth, fun _ ↦ rfl, fun _ ↦ rfl, hmin,
    fun θ ↦ by simp [empSecondMoment_def], hbias, fun η m₀ C₀ C D hη hm₀ ↦ ?_⟩
  have hstep_le : ∀ θ θSnap : ℝ, ∀ i : Fin 1,
      ppiSvrgStep 1 gradEll gradEll (ppiSnapGrad 2 gradGAll θSnap) η θ θSnap i ≤ θ - η := by
    intro θ θSnap i
    rw [ppiSvrgStep_def, ppiSvrgDir_def, hμ θSnap]
    simp only [gradEll, smul_eq_mul]
    have habs := abs_smoothAbsGrad_lt_one θ
    have hgt : 1 < smoothAbsGrad θ + 2 := by linarith [(abs_lt.1 habs).1]
    nlinarith
  have hpath_le : ∀ (m : ℕ) (θInit θSnap : ℝ) (ω : Fin m → Fin 1) (k : Fin (m + 1)),
      ppiSvrgPath 1 gradEll gradEll (ppiSnapGrad 2 gradGAll θSnap) η θInit θSnap ω k ≤
        θInit - (k : ℝ) * η := by
    intro m
    induction m with
    | zero =>
      intro θInit θSnap ω k
      fin_cases k
      simp [ppiSvrgPath_zero]
    | succ m ih =>
      intro θInit θSnap ω k
      refine Fin.lastCases ?_ ?_ k
      · rw [ppiSvrgPath_last_succ]
        have h1 := hstep_le
          (ppiSvrgPath 1 gradEll gradEll (ppiSnapGrad 2 gradGAll θSnap) η θInit θSnap
            (ω ∘ Fin.castSucc) (Fin.last m)) θSnap (ω (Fin.last m))
        have h2 := ih θInit θSnap (ω ∘ Fin.castSucc) (Fin.last m)
        simp only [Fin.val_last, Nat.cast_add, Nat.cast_one] at h2 ⊢
        linarith
      · intro j
        rw [ppiSvrgPath_castSucc]
        simpa using ih θInit θSnap (ω ∘ Fin.castSucc) j
  have hsnap_le : ∀ (m : ℕ) (_hm : 0 < m) (θInit θSnap : ℝ) (ω : Fin m → Fin 1),
      ppiSvrgPlusSnap 1 m gradEll gradEll (ppiSnapGrad 2 gradGAll θSnap) η θInit θSnap ω ≤
        θInit := by
    intro m hm θInit θSnap ω
    rw [ppiSvrgPlusSnap_def, smul_eq_mul]
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
    have hsum : ∑ τ : Fin m, ppiSvrgPath 1 gradEll gradEll (ppiSnapGrad 2 gradGAll θSnap) η
        θInit θSnap ω (Fin.castSucc τ) ≤ (m : ℝ) * θInit := by
      calc
        ∑ τ : Fin m, ppiSvrgPath 1 gradEll gradEll (ppiSnapGrad 2 gradGAll θSnap) η
            θInit θSnap ω (Fin.castSucc τ)
          ≤ ∑ _τ : Fin m, θInit := sum_le_sum fun τ _ ↦ by
              have h := hpath_le m θInit θSnap ω (Fin.castSucc τ)
              have hnn : (0 : ℝ) ≤ (Fin.castSucc τ : ℕ) * η :=
                mul_nonneg (Nat.cast_nonneg _) hη.le
              linarith
        _ = (m : ℝ) * θInit := by simp
    have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 (Nat.cast_nonneg m))
    rwa [← mul_assoc, inv_mul_cancel₀ hm0, one_mul] at hmul
  have hstate_le : ∀ (s : ℕ) (H : PpiSvrgPlusHist 1 m₀ s),
      (ppiSvrgPlusState 1 m₀ gradEll gradEll (ppiSnapGrad 2 gradGAll) η 0 s H).1 ≤
        -(ppiSvrgPlusTotalIter m₀ s : ℝ) * η := by
    intro s
    induction s with
    | zero =>
      intro H
      simp [ppiSvrgPlusState_zero]
    | succ s ih =>
      rintro ⟨H, ω⟩
      rw [ppiSvrgPlusState_succ]
      dsimp only
      rw [ppiSvrgPlusNextStart_def, ppiSvrgPlusTotalIter_succ, Nat.cast_add]
      have h1 := hpath_le (ppiSvrgPlusEpochLen m₀ s)
        (ppiSvrgPlusState 1 m₀ gradEll gradEll (ppiSnapGrad 2 gradGAll) η 0 s H).1
        (ppiSvrgPlusState 1 m₀ gradEll gradEll (ppiSnapGrad 2 gradGAll) η 0 s H).2 ω
        (Fin.last _)
      have h2 := ih H
      simp only [Fin.val_last] at h1
      linarith
  have hgap_ge : ∀ s : ℕ,
      (ppiSvrgPlusTotalIter m₀ s : ℝ) * η - 1 ≤
        ppiSvrgPlusExpGap 1 m₀ ell gradEll gradEll (ppiSnapGrad 2 gradGAll) η 0 0 (s + 1) := by
    intro s
    rw [ppiSvrgPlusExpGap_def, ppiSvrgPlusHistMean_def]
    have hcard_pos : (0 : ℝ) < Fintype.card (PpiSvrgPlusHist 1 m₀ (s + 1)) :=
      Nat.cast_pos.2 (card_ppiSvrgPlusHist_pos (by decide) m₀ (s + 1))
    have hpt : ∀ H' : PpiSvrgPlusHist 1 m₀ (s + 1),
        (ppiSvrgPlusTotalIter m₀ s : ℝ) * η - 1 ≤
          empiricalLoss 1 ell
            (ppiSvrgPlusState 1 m₀ gradEll gradEll (ppiSnapGrad 2 gradGAll) η 0 (s + 1) H').2 -
          empiricalLoss 1 ell 0 := by
      rintro ⟨H, ω⟩
      rw [ppiSvrgPlusState_succ]
      have h1 := hsnap_le (ppiSvrgPlusEpochLen m₀ s) (ppiSvrgPlusEpochLen_pos hm₀ s)
        (ppiSvrgPlusState 1 m₀ gradEll gradEll (ppiSnapGrad 2 gradGAll) η 0 s H).1
        (ppiSvrgPlusState 1 m₀ gradEll gradEll (ppiSnapGrad 2 gradGAll) η 0 s H).2 ω
      have h2 := hstate_le s H
      have h3 := neg_sub_one_le_smoothAbs
        (ppiSvrgPlusSnap 1 (ppiSvrgPlusEpochLen m₀ s) gradEll gradEll
          (ppiSnapGrad 2 gradGAll
            (ppiSvrgPlusState 1 m₀ gradEll gradEll (ppiSnapGrad 2 gradGAll) η 0 s H).2) η
          (ppiSvrgPlusState 1 m₀ gradEll gradEll (ppiSnapGrad 2 gradGAll) η 0 s H).1
          (ppiSvrgPlusState 1 m₀ gradEll gradEll (ppiSnapGrad 2 gradGAll) η 0 s H).2 ω)
      simp only [empiricalLoss_def, ell, Fin.sum_univ_one, Nat.cast_one, inv_one, one_mul]
      have h0 : smoothAbs 0 = 0 := by simp [smoothAbs]
      rw [h0, sub_zero]
      linarith
    have hsum := sum_le_sum fun H' (_ : H' ∈ (univ : Finset (PpiSvrgPlusHist 1 m₀ (s + 1)))) ↦
      hpt H'
    rw [sum_const, card_univ, nsmul_eq_mul] at hsum
    have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hcard_pos.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hcard_pos.ne', one_mul] at hmul
  obtain ⟨s, hs⟩ := exists_nat_gt ((C * (D * 2) + 2) / ((m₀ : ℝ) * η))
  refine ⟨s + 1, Nat.succ_pos s, ?_⟩
  have h1 : (s : ℝ) ≤ (2 ^ s - 1 : ℕ) := by
    have hnat : s ≤ 2 ^ s - 1 := by
      have hlt : s < 2 ^ s := Nat.lt_two_pow_self
      omega
    exact_mod_cast hnat
  have hT_ge : (m₀ : ℝ) * (s : ℝ) ≤ (ppiSvrgPlusTotalIter m₀ s : ℝ) := by
    rw [ppiSvrgPlusTotalIter_eq, Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg m₀)
  have hm₀η_pos : 0 < (m₀ : ℝ) * η := mul_pos (Nat.cast_pos.2 hm₀) hη
  have hgt1 : C * (D * 2) + 2 < (s : ℝ) * ((m₀ : ℝ) * η) := (div_lt_iff₀ hm₀η_pos).1 hs
  have hgt2 : (s : ℝ) * ((m₀ : ℝ) * η) ≤ (ppiSvrgPlusTotalIter m₀ s : ℝ) * η := by
    have := mul_le_mul_of_nonneg_right hT_ge hη.le
    linarith
  have hgap := hgap_ge s
  simp only [sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_div, mul_zero, zero_add]
  linarith

end Papers.arxiv_2601_21470
