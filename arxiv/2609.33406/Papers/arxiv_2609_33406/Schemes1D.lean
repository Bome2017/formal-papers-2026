module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dakang Cen, Caixia Ou, Seakweng Vong, Zhibo
   Wang, "Some new numerical schemes for delay sub-diffusion equations via the idea of
   symmetry", arXiv:2609.33406, https://arxiv.org/abs/2609.33406. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.FractionalL1Gronwall
public import Papers.arxiv_2609_33406.GradedMesh
public import Papers.arxiv_2609_33406.DiscreteOperators

import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Order.IntermediateValue

/-!
# One-Dimensional SYM L1 Finite-Difference Scheme and Unconditional Convergence

Formalizes spatial consistency (`centeredSecondDiff_error_le`, `Lemma L-3`), discrete Poincaré and
L1 coercivity (`norm_le_discreteGrad1DCLM`, `norm_le_discreteGrad2DCLM`,
`inner_l1CaputoDiff_self_ge_discreteL2`, `Lemma FD-ineq`), the 1D SYM L1 scheme (`IsSymL1Scheme1D`,
`exists_isSymL1Scheme1D`, `num-scheme-1`), its error system (`IsSymL1ErrorSystem1D`,
`symL1ErrorSystem1D_of_scheme`, `error-system-1`), unconditional convergence for all $N \ge 1$
(`symL1_1D_step_energy_ineq`, `symL1_1D_unconditional_convergence`, `Theorem thm-conv-1`), and the
benchmark (`example1D_data`, `symL1_1D_concrete_witness`, `Example ex-test`) from
`arXiv:2609.33406v1`.

## Formalization Notes

- `Lemma FD-ineq` (L681) writes `$1 \le n \le N$` in prose vs. `$2N + 1 \le n \le 2(K + 1)N$` in the
  display; `inner_l1CaputoDiff_self_ge_discreteL2` holds for all $n \in \mathbb{N}$.
- In `num-scheme-1` (L708) and `error-system-1` (L718), $V_h^0 = 0$ and $\bar v_h^0 = 0$ denote
  physical time $t = 0 = t_{2N}$ (mesh index $2N$).
- In `error-system-1` (L716), $\mathcal{R}_v^n = \partial_t^\beta v^n - \bar\partial_t^\beta v^n$
  and $\bar v_h^n = v_h^n - V_h^n$ give $-\mathcal{R}_v^n + R_s^n$; in L748, $\|\nabla_h
  \mathcal{R}_u^{n-\theta}\|$ is a misprint for $\|\nabla_h \mathcal{R}_u^n\|$ from L747.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped RealInnerProductSpace Topology

namespace Papers.arxiv_2609_33406

/-! ### 1. Centered Second-Difference Consistency (`Lemma L-3`) -/

/-- **Uniform centered second-difference error bound (`Lemma L-3`, L670–677)**. -/
theorem centeredSecondDiff_error_le {f : ℝ → ℝ} {x h₁ M₄ : ℝ} (hh₁ : 0 < h₁)
    (hf : ContDiffOn ℝ 4 f (Icc (x - h₁) (x + h₁)))
    (hM : ∀ t ∈ Icc (x - h₁) (x + h₁), |iteratedDeriv 4 f t| ≤ M₄) :
    |(f (x + h₁) - 2 * f x + f (x - h₁)) / h₁ ^ 2 - iteratedDeriv 2 f x| ≤ (M₄ / 12) * h₁ ^ 2 :=
  NumericalAnalysis.centeredSecondDiff_sub_iteratedDeriv_two_le hh₁ hf hM

private lemma taylorWithinEval_three_eq {f : ℝ → ℝ} {a b : ℝ} (hab : a ≠ b)
    (hf : ContDiffAt ℝ 4 f a) :
    taylorWithinEval f 3 (uIcc a b) a b =
      f a + iteratedDeriv 1 f a * (b - a) +
        (1 / 2 : ℝ) * iteratedDeriv 2 f a * (b - a) ^ 2 +
        (1 / 6 : ℝ) * iteratedDeriv 3 f a * (b - a) ^ 3 := by
  have hu : UniqueDiffOn ℝ (uIcc a b) := uniqueDiffOn_uIcc hab
  have hmem : a ∈ uIcc a b := left_mem_uIcc
  have hid : ∀ k ≤ 3, iteratedDerivWithin k f (uIcc a b) a = iteratedDeriv k f a := by
    intro k hk
    rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDerivWithin_eq_iteratedFDerivWithin,
      iteratedFDerivWithin_eq_iteratedFDeriv hu
        (hf.of_le (by exact_mod_cast Nat.le_succ_of_le hk)) hmem]
  rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  simp only [smul_eq_mul, Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two,
    Nat.cast_one, Nat.cast_ofNat, pow_zero, pow_one, inv_one, mul_one,
    hid 0 (by omega), hid 1 (by omega), hid 2 (by omega), hid 3 (by omega), iteratedDeriv_zero]
  norm_num [Nat.factorial]
  ring

/-- **Exact mean-value form of centered second-difference consistency (`Lemma L-3`)**:
for `f ∈ C⁴([x - h₁, x + h₁])` with `0 < h₁`, there exists `ξ ∈ (x - h₁, x + h₁)` such that
`f''(x) = (f(x - h₁) - 2 f(x) + f(x + h₁)) / h₁² - (h₁² / 12) f⁽⁴⁾(ξ)`. -/
theorem centeredSecondDiff_eq_sub_fourth_deriv {f : ℝ → ℝ} {x h₁ : ℝ} (hh₁ : 0 < h₁)
    (hf : ContDiffOn ℝ 4 f (Icc (x - h₁) (x + h₁))) :
    ∃ ξ ∈ Ioo (x - h₁) (x + h₁),
      iteratedDeriv 2 f x =
        (f (x - h₁) - 2 * f x + f (x + h₁)) / h₁ ^ 2 - (h₁ ^ 2 / 12) * iteratedDeriv 4 f ξ := by
  have hfx : ContDiffAt ℝ 4 f x :=
    hf.contDiffAt (Icc_mem_nhds (by linarith) (by linarith))
  have hsub_p : uIcc x (x + h₁) ⊆ Icc (x - h₁) (x + h₁) := by
    rw [uIcc_of_le (by linarith)]; exact Icc_subset_Icc (by linarith) le_rfl
  have hsub_m : uIcc x (x - h₁) ⊆ Icc (x - h₁) (x + h₁) := by
    rw [uIcc_of_ge (by linarith)]; exact Icc_subset_Icc le_rfl (by linarith)
  have hne_p : x ≠ x + h₁ := by linarith
  have hne_m : x ≠ x - h₁ := by linarith
  obtain ⟨ξ₁, hξ₁_mem, hξ₁⟩ :=
    taylor_mean_remainder_lagrange_iteratedDeriv (n := 3) hne_p (hf.mono hsub_p)
  obtain ⟨ξ₂, hξ₂_mem, hξ₂⟩ :=
    taylor_mean_remainder_lagrange_iteratedDeriv (n := 3) hne_m (hf.mono hsub_m)
  rw [taylorWithinEval_three_eq hne_p hfx] at hξ₁
  rw [taylorWithinEval_three_eq hne_m hfx] at hξ₂
  rw [uIoo_of_le (by linarith)] at hξ₁_mem
  rw [uIoo_of_ge (by linarith)] at hξ₂_mem
  have hξ₂_le_ξ₁ : ξ₂ ≤ ξ₁ := (hξ₂_mem.2.trans hξ₁_mem.1).le
  have hsub_ξ : Icc ξ₂ ξ₁ ⊆ Ioo (x - h₁) (x + h₁) := fun t ht ↦
    ⟨hξ₂_mem.1.trans_le ht.1, ht.2.trans_lt hξ₁_mem.2⟩
  have hfac : ((3 + 1 : ℕ).factorial : ℝ) = 24 := by norm_num [Nat.factorial]
  have hrem1 :
      f (x + h₁) - (f x + iteratedDeriv 1 f x * h₁ +
          (1 / 2 : ℝ) * iteratedDeriv 2 f x * h₁ ^ 2 +
          (1 / 6 : ℝ) * iteratedDeriv 3 f x * h₁ ^ 3) =
        iteratedDeriv 4 f ξ₁ * h₁ ^ 4 / 24 := by
    simpa only [add_sub_cancel_left, hfac] using hξ₁
  have hrem2 :
      f (x - h₁) - (f x - iteratedDeriv 1 f x * h₁ +
          (1 / 2 : ℝ) * iteratedDeriv 2 f x * h₁ ^ 2 -
          (1 / 6 : ℝ) * iteratedDeriv 3 f x * h₁ ^ 3) =
        iteratedDeriv 4 f ξ₂ * h₁ ^ 4 / 24 := by
    have hsub : (x - h₁) - x = -h₁ := by ring
    rw [hsub] at hξ₂
    calc f (x - h₁) - (f x - iteratedDeriv 1 f x * h₁ +
            (1 / 2 : ℝ) * iteratedDeriv 2 f x * h₁ ^ 2 -
            (1 / 6 : ℝ) * iteratedDeriv 3 f x * h₁ ^ 3)
        = f (x - h₁) - (f x + iteratedDeriv 1 f x * (-h₁) +
            (1 / 2 : ℝ) * iteratedDeriv 2 f x * (-h₁) ^ 2 +
            (1 / 6 : ℝ) * iteratedDeriv 3 f x * (-h₁) ^ 3) := by ring
      _ = iteratedDeriv 4 f ξ₂ * (-h₁) ^ (3 + 1) / ((3 + 1 : ℕ).factorial : ℝ) := hξ₂
      _ = iteratedDeriv 4 f ξ₂ * h₁ ^ 4 / 24 := by rw [hfac]; ring
  have hdiff_eq :
      (f (x - h₁) - 2 * f x + f (x + h₁)) / h₁ ^ 2 - iteratedDeriv 2 f x =
        (h₁ ^ 2 / 12) * ((iteratedDeriv 4 f ξ₁ + iteratedDeriv 4 f ξ₂) / 2) := by
    have hh_ne : h₁ ≠ 0 := hh₁.ne'
    have hsum :
        f (x - h₁) - 2 * f x + f (x + h₁) - iteratedDeriv 2 f x * h₁ ^ 2 =
          (iteratedDeriv 4 f ξ₁ + iteratedDeriv 4 f ξ₂) * h₁ ^ 4 / 24 := by linarith
    field_simp
    linarith
  have hcont4 : ContinuousOn (iteratedDeriv 4 f) (Icc ξ₂ ξ₁) := by
    have hu_open : ContinuousOn (iteratedDerivWithin 4 f (Ioo (x - h₁) (x + h₁)))
        (Ioo (x - h₁) (x + h₁)) :=
      (hf.mono Ioo_subset_Icc_self).continuousOn_iteratedDerivWithin (by norm_num)
        isOpen_Ioo.uniqueDiffOn
    refine (hu_open.mono hsub_ξ).congr fun t ht ↦ ?_
    rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDerivWithin_eq_iteratedFDerivWithin,
      iteratedFDerivWithin_of_isOpen (4 : ℕ) isOpen_Ioo (hsub_ξ ht)]
  set m : ℝ := (iteratedDeriv 4 f ξ₁ + iteratedDeriv 4 f ξ₂) / 2
  have hex : ∃ ξ ∈ Icc ξ₂ ξ₁, iteratedDeriv 4 f ξ = m := by
    rcases le_total (iteratedDeriv 4 f ξ₂) (iteratedDeriv 4 f ξ₁) with hle | hle
    · exact intermediate_value_Icc hξ₂_le_ξ₁ hcont4
        ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
    · exact intermediate_value_Icc' hξ₂_le_ξ₁ hcont4
        ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
  obtain ⟨ξ, hξ_Icc, hξ_eq⟩ := hex
  refine ⟨ξ, hsub_ξ hξ_Icc, ?_⟩
  rw [hξ_eq]
  linarith

/-! ### 2. Discrete Poincaré Inequalities and L1 Discrete-$L^2$ Coercivity (`Lemma FD-ineq`) -/

section PoincareAndCoercivity

private lemma dotProduct_dirichletLaplacian1D_ge (m : ℕ) (h : ℝ) (u : Fin m → ℝ) :
    ((4 / h ^ 2) * Real.sin (Real.pi / (2 * ((m : ℝ) + 1))) ^ 2) * dotProduct u u ≤
      dotProduct u ((Matrix.dirichletLaplacian1D m h).mulVec u) := by
  let w : Fin m × Fin 1 → ℝ := fun p ↦ u p.1
  have h2d := NumericalAnalysis.dotProduct_dirichletLaplacian2DMatrix_ge m 1 h 1 w
  have hw_dot : dotProduct w w = dotProduct u u := by simp [dotProduct, Fintype.sum_prod_type, w]
  have hsin_one : (4 / (1 : ℝ) ^ 2) * Real.sin (Real.pi / (2 * (((1 : ℕ) : ℝ) + 1))) ^ 2 = 2 := by
    have hp4 : Real.pi / (2 * (((1 : ℕ) : ℝ) + 1)) = Real.pi / 4 := by norm_num
    rw [hp4, Real.sin_pi_div_four, div_pow, Real.sq_sqrt zero_le_two]; norm_num
  have hrhs : dotProduct w ((NumericalAnalysis.dirichletLaplacian2DMatrix m 1 h 1).mulVec w) =
      dotProduct u ((Matrix.dirichletLaplacian1D m h).mulVec u) + 2 * dotProduct u u := by
    rw [NumericalAnalysis.dirichletLaplacian2DMatrix_def, Matrix.dotProduct_kroneckerSum_mulVec]
    have hs2 : (∑ i₁ : Fin m, dotProduct (fun _ : Fin 1 ↦ u i₁)
          ((Matrix.dirichletLaplacian1D 1 1).mulVec fun _ : Fin 1 ↦ u i₁)) =
        2 * dotProduct u u := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, Matrix.dirichletLaplacian1D_apply,
        Matrix.poissonTridiag_apply, Fin.val_zero, ↓reduceIte, one_pow, div_one, one_mul,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    dsimp only [w]; rw [Fin.sum_univ_one, hs2]
  rw [hw_dot, hsin_one, hrhs] at h2d; linarith

/-- Sharp DST-I spectral coercivity bound for `dirichletLaplacian1DCLM m h`. -/
theorem inner_dirichletLaplacian1DCLM_ge (m : ℕ) (h : ℝ) [Fact (0 < h)]
    (u : NumericalAnalysis.DiscreteL2Space (Fin m) h) :
    ((4 / h ^ 2) * Real.sin (Real.pi / (2 * ((m : ℝ) + 1))) ^ 2) * ‖u‖ ^ 2 ≤
      ⟪dirichletLaplacian1DCLM m h u, u⟫ := by
  have hh : 0 ≤ h := (Fact.out : 0 < h).le
  rw [NumericalAnalysis.DiscreteL2Space.norm_sq_eq_sum,
    NumericalAnalysis.DiscreteL2Space.inner_eq_dotProduct]
  have hdot : (∑ i : Fin m, u i ^ 2) = dotProduct u u := by simp [dotProduct, sq]
  have hL : (⇑(dirichletLaplacian1DCLM m h u) : Fin m → ℝ) =
      (Matrix.dirichletLaplacian1D m h).mulVec u := funext (dirichletLaplacian1DCLM_apply m h u)
  rw [hdot, hL, dotProduct_comm ((Matrix.dirichletLaplacian1D m h).mulVec u) u]
  calc ((4 / h ^ 2) * Real.sin (Real.pi / (2 * ((m : ℝ) + 1))) ^ 2) * (h * dotProduct u u)
      = h * (((4 / h ^ 2) * Real.sin (Real.pi / (2 * ((m : ℝ) + 1))) ^ 2) * dotProduct u u) := by
        ring
    _ ≤ h * dotProduct u ((Matrix.dirichletLaplacian1D m h).mulVec u) :=
        mul_le_mul_of_nonneg_left (dotProduct_dirichletLaplacian1D_ge m h u) hh

/-- **1D discrete Poincaré inequality**: `((2 / h) * sin(π / (2(m + 1)))) * ‖u‖ ≤ ‖∇_h u‖`. -/
theorem norm_le_discreteGrad1DCLM (m : ℕ) (h : ℝ) [Fact (0 < h)]
    (u : NumericalAnalysis.DiscreteL2Space (Fin m) h) :
    ((2 / h) * Real.sin (Real.pi / (2 * ((m : ℝ) + 1)))) * ‖u‖ ≤ ‖discreteGrad1DCLM m h u‖ := by
  have hh : 0 < h := Fact.out
  have hang_pi : Real.pi / (2 * ((m : ℝ) + 1)) ≤ Real.pi := by
    rw [div_le_iff₀ (by positivity)]; nlinarith [Real.pi_pos, Nat.cast_nonneg (α := ℝ) m]
  have hsin_nn := Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) hang_pi
  have hcoer := inner_dirichletLaplacian1DCLM_ge m h u
  rw [inner_dirichletLaplacian1DCLM_eq_inner_grad, real_inner_self_eq_norm_sq] at hcoer
  have hsq : (((2 / h) * Real.sin (Real.pi / (2 * ((m : ℝ) + 1)))) * ‖u‖) ^ 2 ≤
      ‖discreteGrad1DCLM m h u‖ ^ 2 := by
    have heq : (((2 / h) * Real.sin (Real.pi / (2 * ((m : ℝ) + 1)))) * ‖u‖) ^ 2 =
        ((4 / h ^ 2) * Real.sin (Real.pi / (2 * ((m : ℝ) + 1))) ^ 2) * ‖u‖ ^ 2 := by ring
    linarith
  exact le_trans (le_abs_self _) ((sq_le_sq.mp hsq).trans_eq (abs_of_nonneg (norm_nonneg _)))

/-- Mesh-independent 1D discrete Poincaré bound on an interval of length at most `L₁`. -/
theorem norm_le_domain_mul_discreteGrad1DCLM {m : ℕ} {h₁ L₁ : ℝ} [Fact (0 < h₁)] (hL₁ : 0 < L₁)
    (hmh : ((m : ℝ) + 1) * h₁ ≤ L₁) (u : NumericalAnalysis.DiscreteL2Space (Fin m) h₁) :
    ‖u‖ ≤ (L₁ / 2) * ‖discreteGrad1DCLM m h₁ u‖ := by
  have hh₁ : 0 < h₁ := Fact.out
  let θ : ℝ := Real.pi / (2 * ((m : ℝ) + 1))
  have hθ_pi2 : θ ≤ Real.pi / 2 := by
    dsimp [θ]; rw [div_le_div_iff₀ (by positivity) two_pos]
    nlinarith [Real.pi_pos, Nat.cast_nonneg (α := ℝ) m]
  have hjordan := Real.mul_le_sin (by dsimp [θ]; positivity) hθ_pi2
  have hsin_ge : 1 / ((m : ℝ) + 1) ≤ Real.sin θ := by
    have heq : (2 / Real.pi) * θ = 1 / ((m : ℝ) + 1) := by dsimp [θ]; field_simp [Real.pi_ne_zero]
    linarith
  have hcoeff_ge : 2 / L₁ ≤ (2 / h₁) * Real.sin θ := by
    calc 2 / L₁ ≤ 2 / (((m : ℝ) + 1) * h₁) :=
          div_le_div_of_nonneg_left two_pos.le (by positivity) hmh
      _ = (2 / h₁) * (1 / ((m : ℝ) + 1)) := by field_simp
      _ ≤ (2 / h₁) * Real.sin θ := mul_le_mul_of_nonneg_left hsin_ge (by positivity)
  have hle : (2 / L₁) * ‖u‖ ≤ ‖discreteGrad1DCLM m h₁ u‖ :=
    (mul_le_mul_of_nonneg_right hcoeff_ge (norm_nonneg u)).trans (norm_le_discreteGrad1DCLM m h₁ u)
  exact ((le_div_iff₀' (div_pos two_pos hL₁)).mpr hle).trans_eq (by field_simp)

/-- **2D discrete Poincaré inequality** on `DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂)`. -/
theorem norm_le_discreteGrad2DCLM (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) (hh₁ : 0 < h₁) (hh₂ : 0 < h₂)
    [Fact (0 < h₁ * h₂)] (u : NumericalAnalysis.DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂)) :
    Real.sqrt ((4 / h₁ ^ 2) * Real.sin (Real.pi / (2 * ((m₁ : ℝ) + 1))) ^ 2 +
        (4 / h₂ ^ 2) * Real.sin (Real.pi / (2 * ((m₂ : ℝ) + 1))) ^ 2) * ‖u‖ ≤
      ‖discreteGrad2DCLM m₁ m₂ h₁ h₂ u‖ := by
  set μ : ℝ := (4 / h₁ ^ 2) * Real.sin (Real.pi / (2 * ((m₁ : ℝ) + 1))) ^ 2 +
    (4 / h₂ ^ 2) * Real.sin (Real.pi / (2 * ((m₂ : ℝ) + 1))) ^ 2
  have hcoer := NumericalAnalysis.inner_dirichletLaplacian2DCLM_ge m₁ m₂ h₁ h₂ hh₁ hh₂ u
  rw [inner_dirichletLaplacian2DCLM_eq_inner_grad, real_inner_self_eq_norm_sq] at hcoer
  have hsq : (Real.sqrt μ * ‖u‖) ^ 2 ≤ ‖discreteGrad2DCLM m₁ m₂ h₁ h₂ u‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by dsimp [μ]; positivity)]; exact hcoer
  exact le_trans (le_abs_self _) ((sq_le_sq.mp hsq).trans_eq (abs_of_nonneg (norm_nonneg _)))

/-- **Discrete-$L^2$ L1 Caputo coercivity (`Lemma FD-ineq`, L680–686)** on `symGradedNode τ γ N`. -/
theorem inner_l1CaputoDiff_self_ge_discreteL2 {ι : Type*} [Fintype ι] {w : ℝ} [Fact (0 < w)]
    {τ γ β : ℝ} {N : ℕ} (hτ : 0 < τ) (hγ : 0 < γ) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hN : 1 ≤ N)
    (v : ℕ → NumericalAnalysis.DiscreteL2Space ι w) (n : ℕ) :
    (1 / 2 : ℝ) *
        NumericalAnalysis.l1CaputoDiff (symGradedNode τ γ N) β (2 * N) (fun k ↦ ‖v k‖ ^ 2) n ≤
      ⟪NumericalAnalysis.l1CaputoDiff (symGradedNode τ γ N) β (2 * N) v n, v n⟫ :=
  NumericalAnalysis.inner_l1CaputoDiff_self_ge hβ0 hβ1
    (strictMonoOn_symGradedNode_Ici hτ hγ hN (2 * N)) v

/-- **Discrete fractional Grönwall inequality on the symmetric graded mesh
(`Lemma grownwall`)**: instantiates `NumericalAnalysis.l1_gronwall_coupled_sq_ratio` on
`symGradedNode τ γ N` with base index `n₀ = 2 * N` (`t_{2N} = 0`) for
`2 * N + 1 ≤ n ≤ 2 * (K + 1) * N` and exact paper constants `(4, 4)`. -/
theorem symGraded_l1_gronwall_coupled_sq {τ γ β Λ ϱ : ℝ} {K N : ℕ}
    (hτ : 0 < τ) (hγ : 0 < γ) (hβ0 : 0 < β) (hβ1 : β < 1) (hN : 1 ≤ N) (hΛ : 0 ≤ Λ)
    (hstep : ∀ k ∈ Finset.Icc (2 * N + 1) (2 * (K + 1) * N),
      4 * Λ * Real.Gamma (2 - β) *
        (symGradedNode τ γ N k - symGradedNode τ γ N (k - 1)) ^ β ≤ 1)
    {lam g u v : ℕ → ℝ}
    (hlam_nn : ∀ m < 2 * K * N, 0 ≤ lam m)
    (hlam_sum : ∑ m ∈ Finset.range (2 * K * N), lam m ≤ Λ)
    (hg_nn : ∀ j ∈ Finset.Icc (2 * N + 1) (2 * (K + 1) * N), 0 ≤ g j)
    (hu_nn : ∀ k ∈ Finset.Icc (2 * N) (2 * (K + 1) * N), 0 ≤ u k)
    (hv_nn : ∀ k ∈ Finset.Icc (2 * N) (2 * (K + 1) * N), 0 ≤ v k)
    (hineq : ∀ j ∈ Finset.Icc (2 * N + 1) (2 * (K + 1) * N),
      NumericalAnalysis.l1CaputoDiff (symGradedNode τ γ N) β (2 * N)
          (fun k ↦ u k ^ 2 + v k ^ 2) j ≤
        (∑ k ∈ Finset.Icc (2 * N + 1) j, lam (j - k) * (u k + v k) ^ 2) + (u j + v j) * g j)
    {n : ℕ} (hn : n ∈ Finset.Icc (2 * N + 1) (2 * (K + 1) * N)) :
    u n + v n ≤ 4 * Real.mittagLefflerOne β (4 * max 1 ϱ * Λ * symGradedNode τ γ N n ^ β) *
      (u (2 * N) + v (2 * N) +
        (Finset.Icc (2 * N + 1) n).sup' ⟨n, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hn).1, le_rfl⟩⟩
          (fun k ↦ ∑ j ∈ Finset.Icc (2 * N + 1) k,
            NumericalAnalysis.l1CompKernelP (symGradedNode τ γ N) β (2 * N) k j * g j)) := by
  have hn_mem := Finset.mem_Icc.mp hn
  have hlt : 2 * N < n := by omega
  have hsub_le : n - 2 * N ≤ 2 * K * N := by
    have hmul : 2 * (K + 1) * N = 2 * K * N + 2 * N := by ring
    omega
  have hht := strictMonoOn_symGradedNode_Ici hτ hγ hN (2 * N)
  have ht0 : symGradedNode τ γ N (2 * N) = 0 := symGradedNode_two_mul τ hN hγ.ne'
  have hlam_sum_n : ∑ m ∈ Finset.range (n - 2 * N), lam m ≤ Λ :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hsub_le) fun m hm _ ↦
      hlam_nn m (Finset.mem_range.mp hm)).trans hlam_sum
  have hres := NumericalAnalysis.l1_gronwall_coupled_sq_ratio (ϱ := ϱ) hβ0 hβ1 hΛ hht hlt
    (fun k hk ↦ hstep k (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1,
      (Finset.mem_Icc.mp hk).2.trans hn_mem.2⟩))
    (fun m hm ↦ hlam_nn m (hm.trans_le hsub_le)) hlam_sum_n
    (fun j hj ↦ hg_nn j (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1,
      (Finset.mem_Icc.mp hj).2.trans hn_mem.2⟩))
    (fun k hk ↦ hu_nn k (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1,
      (Finset.mem_Icc.mp hk).2.trans hn_mem.2⟩))
    (fun k hk ↦ hv_nn k (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1,
      (Finset.mem_Icc.mp hk).2.trans hn_mem.2⟩))
    (fun j hj ↦ hineq j (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1,
      (Finset.mem_Icc.mp hj).2.trans hn_mem.2⟩))
  simpa only [ht0, sub_zero] using hres

end PoincareAndCoercivity

/-! ### 3. 1D SYM L1 Scheme (`num-scheme-1`), Solvability, and Error System (`error-system-1`) -/

section SchemeAndErrorSystem

/-- **1D SYM L1 numerical scheme (`num-scheme-1`, L704–711)** on `DiscreteL2Space (Fin m) h₁`. -/
structure IsSymL1Scheme1D (m : ℕ) (h₁ : ℝ) [Fact (0 < h₁)] (τ γ β : ℝ) (K N : ℕ)
    (a₀ f U V : ℕ → NumericalAnalysis.DiscreteL2Space (Fin m) h₁) : Prop where
  v_eq : ∀ n ∈ Finset.Icc (2 * N + 1) (2 * (K + 1) * N),
    NumericalAnalysis.l1CaputoDiff (symGradedNode τ γ N) β (2 * N) V n +
      dirichletLaplacian1DCLM m h₁ (U n) + U (n - 2 * N) = f n
  u_eq : ∀ n ∈ Finset.Icc (2 * N + 1) (2 * (K + 1) * N),
    V n = NumericalAnalysis.l1CaputoDiff (symGradedNode τ γ N) β (2 * N) U n
  u_hist : ∀ n ∈ Finset.Icc 1 (2 * N), U n = a₀ n
  v_init : V (2 * N) = 0

/-- **1D SYM L1 error system (`error-system-1`, L715–721)** for `eU` and `eV`. -/
structure IsSymL1ErrorSystem1D (m : ℕ) (h₁ : ℝ) [Fact (0 < h₁)] (τ γ β : ℝ) (K N : ℕ)
    (R_u R_v R_s eU eV : ℕ → NumericalAnalysis.DiscreteL2Space (Fin m) h₁) : Prop where
  v_err : ∀ n ∈ Finset.Icc (2 * N + 1) (2 * (K + 1) * N),
    NumericalAnalysis.l1CaputoDiff (symGradedNode τ γ N) β (2 * N) eV n +
      dirichletLaplacian1DCLM m h₁ (eU n) + eU (n - 2 * N) = -R_v n + R_s n
  u_err : ∀ n ∈ Finset.Icc (2 * N + 1) (2 * (K + 1) * N),
    eV n = NumericalAnalysis.l1CaputoDiff (symGradedNode τ γ N) β (2 * N) eU n + R_u n
  u_hist : ∀ n ∈ Finset.Icc 1 (2 * N), eU n = 0
  v_init : eV (2 * N) = 0

/-- **Derivation of `error-system-1` from exact SFOR PDE and `num-scheme-1`**. -/
theorem symL1ErrorSystem1D_of_scheme {m : ℕ} {h₁ : ℝ} [Fact (0 < h₁)] {τ γ β : ℝ} {K N : ℕ}
    (hγ : γ ≠ 0) (hN : 1 ≤ N) {u v : ℝ → NumericalAnalysis.DiscreteL2Space (Fin m) h₁}
    {a₀ f R_s U V : ℕ → NumericalAnalysis.DiscreteL2Space (Fin m) h₁} (hv0 : v 0 = 0)
    (hu_hist : ∀ n ∈ Finset.Icc 1 (2 * N), u (symGradedNode τ γ N n) = a₀ n)
    (hv_eq : ∀ n ∈ Finset.Icc (2 * N + 1) (2 * (K + 1) * N),
      v (symGradedNode τ γ N n) = caputoDeriv β 0 u (symGradedNode τ γ N n))
    (hpde : ∀ n ∈ Finset.Icc (2 * N + 1) (2 * (K + 1) * N),
      caputoDeriv β 0 v (symGradedNode τ γ N n) +
        dirichletLaplacian1DCLM m h₁ (u (symGradedNode τ γ N n)) +
        u (symGradedNode τ γ N n - τ) = f n + R_s n)
    (hscheme : IsSymL1Scheme1D m h₁ τ γ β K N a₀ f U V) :
    IsSymL1ErrorSystem1D m h₁ τ γ β K N
      (fun n ↦ l1CaputoError τ γ β N n u) (fun n ↦ l1CaputoError τ γ β N n v) R_s
      (fun n ↦ u (symGradedNode τ γ N n) - U n) (fun n ↦ v (symGradedNode τ γ N n) - V n) := by
  let t := symGradedNode τ γ N
  refine ⟨fun n hn ↦ ?_, fun n hn ↦ ?_, fun n hn ↦ ?_, ?_⟩
  · have hn_ge : 2 * N ≤ n := by have := (Finset.mem_Icc.mp hn).1; omega
    have hdelay : u (t (n - 2 * N)) = u (t n - τ) := by
      dsimp [t]; rw [symGradedNode_sub_two_mul τ hN hγ hn_ge]
    change NumericalAnalysis.l1CaputoDiff t β (2 * N) ((fun k ↦ v (t k)) - V) n +
        dirichletLaplacian1DCLM m h₁ (u (t n) - U n) + (u (t (n - 2 * N)) - U (n - 2 * N)) =
      -l1CaputoError τ γ β N n v + R_s n
    rw [NumericalAnalysis.l1CaputoDiff_sub, map_sub, hdelay, l1CaputoError_def]; ext i
    have h1 := congrArg (fun x ↦ x i) (hpde n hn)
    have h2 := congrArg (fun x ↦ x i) (hscheme.v_eq n hn)
    simp only [t, NumericalAnalysis.DiscreteL2Space.add_apply,
      NumericalAnalysis.DiscreteL2Space.sub_apply,
      NumericalAnalysis.DiscreteL2Space.neg_apply] at h1 h2 ⊢; linarith
  · change v (t n) - V n = NumericalAnalysis.l1CaputoDiff t β (2 * N) ((fun k ↦ u (t k)) - U) n +
      l1CaputoError τ γ β N n u
    rw [NumericalAnalysis.l1CaputoDiff_sub, hv_eq n hn, hscheme.u_eq n hn, l1CaputoError_def]
    dsimp [t]; abel
  · rw [hu_hist n hn, hscheme.u_hist n hn, sub_self]
  · rw [symGradedNode_two_mul τ hN hγ, hv0, hscheme.v_init, sub_self]

private lemma l1CaputoDiff_split_last {E : Type*} [AddCommGroup E] [Module ℝ E]
    (t : ℕ → ℝ) (β : ℝ) {N n : ℕ} (hn : 2 * N + 1 ≤ n) (w : ℕ → E) :
    NumericalAnalysis.l1CaputoDiff t β (2 * N) w n =
      NumericalAnalysis.l1MeshWeight t β n n • (w n - w (n - 1)) +
        ∑ k ∈ Finset.Icc (2 * N + 1) (n - 1),
          NumericalAnalysis.l1MeshWeight t β n k • (w k - w (k - 1)) := by
  have hIcc : Finset.Icc (2 * N + 1) n = insert n (Finset.Icc (2 * N + 1) (n - 1)) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [NumericalAnalysis.l1CaputoDiff_def, hIcc,
    Finset.sum_insert (by simp only [Finset.mem_Icc, not_and, not_le]; omega)]

private noncomputable def symL1StepPair (m : ℕ) (h₁ τ γ β : ℝ) (N : ℕ)
    (hN : 1 ≤ N) (a₀ f : ℕ → NumericalAnalysis.DiscreteL2Space (Fin m) h₁) :
    ℕ → NumericalAnalysis.DiscreteL2Space (Fin m) h₁ ×
      NumericalAnalysis.DiscreteL2Space (Fin m) h₁
  | n => if hn : n ≤ 2 * N then (a₀ n, 0) else
      let t := symGradedNode τ γ N; let a := NumericalAnalysis.l1MeshWeight t β n n
      let prev := symL1StepPair m h₁ τ γ β N hN a₀ f (n - 1)
      let delayU := (symL1StepPair m h₁ τ γ β N hN a₀ f (n - 2 * N)).1
      let tailU := ∑ k ∈ (Finset.Icc (2 * N + 1) (n - 1)).attach,
        NumericalAnalysis.l1MeshWeight t β n k.1 • ((symL1StepPair m h₁ τ γ β N hN a₀ f k.1).1 -
          (symL1StepPair m h₁ τ γ β N hN a₀ f (k.1 - 1)).1)
      let tailV := ∑ k ∈ (Finset.Icc (2 * N + 1) (n - 1)).attach,
        NumericalAnalysis.l1MeshWeight t β n k.1 • ((symL1StepPair m h₁ τ γ β N hN a₀ f k.1).2 -
          (symL1StepPair m h₁ τ γ β N hN a₀ f (k.1 - 1)).2)
      let rhs := f n - delayU - tailV + a • prev.2 + (a ^ 2) • prev.1 - a • tailU
      let M := Matrix.diagonal (fun _ ↦ a ^ 2) + Matrix.dirichletLaplacian1D m h₁
      (⟨M⁻¹.mulVec rhs⟩, a • ((⟨M⁻¹.mulVec rhs⟩ : _) - prev.1) + tailU)
termination_by n => n
decreasing_by all_goals (try have := (Finset.mem_Icc.mp k.2).2); omega

/-- **Existence of a discrete solution to the 1D SYM L1 scheme (`num-scheme-1`)**. -/
theorem exists_isSymL1Scheme1D (m : ℕ) (h₁ : ℝ) [Fact (0 < h₁)] {τ γ β : ℝ} (K : ℕ) {N : ℕ}
    (hτ : 0 < τ) (hγ : 0 < γ) (hβ1 : β < 1) (hN : 1 ≤ N)
    (a₀ f : ℕ → NumericalAnalysis.DiscreteL2Space (Fin m) h₁) :
    ∃ U V : ℕ → NumericalAnalysis.DiscreteL2Space (Fin m) h₁,
      IsSymL1Scheme1D m h₁ τ γ β K N a₀ f U V := by
  let P := symL1StepPair m h₁ τ γ β N hN a₀ f
  let U : ℕ → NumericalAnalysis.DiscreteL2Space (Fin m) h₁ := fun n ↦ (P n).1
  let V : ℕ → NumericalAnalysis.DiscreteL2Space (Fin m) h₁ := fun n ↦ (P n).2
  have ht := strictMonoOn_symGradedNode_Ici hτ hγ hN (2 * N)
  have hstep_eq : ∀ n : ℕ, 2 * N + 1 ≤ n →
      V n = NumericalAnalysis.l1CaputoDiff (symGradedNode τ γ N) β (2 * N) U n ∧
      NumericalAnalysis.l1CaputoDiff (symGradedNode τ γ N) β (2 * N) V n +
        dirichletLaplacian1DCLM m h₁ (U n) + U (n - 2 * N) = f n := by
    intro n hn; have hn_not : ¬ n ≤ 2 * N := by omega
    let t := symGradedNode τ γ N; let a := NumericalAnalysis.l1MeshWeight t β n n
    have ha_pos : 0 < a := NumericalAnalysis.l1MeshWeight_pos hβ1 ht (by omega) le_rfl
    let tailU := ∑ k ∈ Finset.Icc (2 * N + 1) (n - 1),
      NumericalAnalysis.l1MeshWeight t β n k • (U k - U (k - 1))
    let tailV := ∑ k ∈ Finset.Icc (2 * N + 1) (n - 1),
      NumericalAnalysis.l1MeshWeight t β n k • (V k - V (k - 1))
    let rhs := f n - U (n - 2 * N) - tailV + a • V (n - 1) + (a ^ 2) • U (n - 1) - a • tailU
    let M := Matrix.diagonal (fun _ ↦ a ^ 2) + Matrix.dirichletLaplacian1D m h₁
    have hP_unfold : P n = (⟨M⁻¹.mulVec rhs⟩, a • ((⟨M⁻¹.mulVec rhs⟩ :
        NumericalAnalysis.DiscreteL2Space (Fin m) h₁) - U (n - 1)) + tailU) := by
      dsimp only [P]; conv_lhs => rw [symL1StepPair]
      simp only [hn_not, ↓reduceDIte]
      have htU := Finset.sum_attach (Finset.Icc (2 * N + 1) (n - 1))
        (fun k ↦ NumericalAnalysis.l1MeshWeight t β n k • (U k - U (k - 1)))
      have htV := Finset.sum_attach (Finset.Icc (2 * N + 1) (n - 1))
        (fun k ↦ NumericalAnalysis.l1MeshWeight t β n k • (V k - V (k - 1)))
      simp only [U, V, P] at htU htV rhs ⊢; rw [htU, htV]
    have hUn : U n = ⟨M⁻¹.mulVec rhs⟩ := congrArg Prod.fst hP_unfold
    have hVn : V n = a • (U n - U (n - 1)) + tailU := hUn ▸ congrArg Prod.snd hP_unfold
    have hM_pd : M.PosDef := (Matrix.PosDef.diagonal fun _ ↦ sq_pos_of_pos ha_pos).add
      (Matrix.posDef_dirichletLaplacian1D m (Fact.out : 0 < h₁).ne')
    have hM_solve : (a ^ 2) • U n + dirichletLaplacian1DCLM m h₁ (U n) = rhs := by
      ext i; let x : Fin m → ℝ := M⁻¹.mulVec rhs
      have hmv : M.mulVec x i = rhs i := by
        dsimp only [x]; rw [Matrix.mulVec_mulVec,
          Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hM_pd.isUnit),
          Matrix.one_mulVec]
      have hlhs : ((a ^ 2) • U n + dirichletLaplacian1DCLM m h₁ (U n)) i = M.mulVec x i := by
        rw [NumericalAnalysis.DiscreteL2Space.add_apply,
          NumericalAnalysis.DiscreteL2Space.smul_apply, dirichletLaplacian1DCLM_apply, hUn,
          NumericalAnalysis.DiscreteL2Space.coe_mk]
        simp only [M, x, Matrix.add_mulVec, Matrix.mulVec_diagonal, Pi.add_apply]
      exact hlhs.trans hmv
    refine ⟨by rw [l1CaputoDiff_split_last t β hn U]; exact hVn, ?_⟩
    rw [l1CaputoDiff_split_last t β hn V]
    change a • (V n - V (n - 1)) + tailV + dirichletLaplacian1DCLM m h₁ (U n) + U (n - 2 * N) = f n
    rw [hVn]; ext i; have hs := congrArg (fun x ↦ x i) hM_solve
    simp only [rhs, NumericalAnalysis.DiscreteL2Space.add_apply,
      NumericalAnalysis.DiscreteL2Space.sub_apply,
      NumericalAnalysis.DiscreteL2Space.smul_apply] at hs ⊢; nlinarith
  refine ⟨U, V, fun n hn ↦ (hstep_eq n (Finset.mem_Icc.mp hn).1).2,
    fun n hn ↦ (hstep_eq n (Finset.mem_Icc.mp hn).1).1, fun n hn ↦ ?_, ?_⟩
  · have hn_le : n ≤ 2 * N := (Finset.mem_Icc.mp hn).2
    dsimp only [U, P]; rw [symL1StepPair]; simp only [hn_le, ↓reduceDIte]
  · dsimp only [V, P]; rw [symL1StepPair]; simp only [le_rfl, ↓reduceDIte]

end SchemeAndErrorSystem

/-! ### 4. Step Energy Inequality and Unconditional Convergence (`Theorem thm-conv-1`) -/

section UnconditionalConvergence

private lemma clm_l1CaputoDiff_eq {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (D : E₁ →L[ℝ] E₂) (t : ℕ → ℝ) (β : ℝ) (n₀ : ℕ) (u : ℕ → E₁) (n : ℕ) :
    D (NumericalAnalysis.l1CaputoDiff t β n₀ u n) =
      NumericalAnalysis.l1CaputoDiff t β n₀ (fun k ↦ D (u k)) n := by
  simp only [NumericalAnalysis.l1CaputoDiff_def, map_sum, map_smul, map_sub]

/-- **Discrete step energy inequality (`Theorem thm-conv-1`, L735–749)**. -/
theorem symL1_1D_step_energy_ineq {m : ℕ} {h₁ : ℝ} [Fact (0 < h₁)] {τ γ β : ℝ} {K N : ℕ}
    (hτ : 0 < τ) (hγ : 0 < γ) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hN : 1 ≤ N)
    {R_u R_v R_s eU eV : ℕ → NumericalAnalysis.DiscreteL2Space (Fin m) h₁}
    (herr : IsSymL1ErrorSystem1D m h₁ τ γ β K N R_u R_v R_s eU eV)
    {n : ℕ} (hn : n ∈ Finset.Icc (2 * N + 1) (2 * (K + 1) * N)) :
    (1 / 2 : ℝ) * NumericalAnalysis.l1CaputoDiff (symGradedNode τ γ N) β (2 * N)
        (fun k ↦ ‖eV k‖ ^ 2 + ‖discreteGrad1DCLM m h₁ (eU k)‖ ^ 2) n ≤
      (‖R_v n‖ + ‖R_s n‖ + ‖eU (n - 2 * N)‖ + ‖discreteGrad1DCLM m h₁ (R_u n)‖) *
        (‖eV n‖ + ‖discreteGrad1DCLM m h₁ (eU n)‖) := by
  let t := symGradedNode τ γ N; let D := discreteGrad1DCLM m h₁
  have hv_eq := herr.v_err n hn; have hu_eq := congrArg D (herr.u_err n hn)
  rw [map_add, clm_l1CaputoDiff_eq D t β (2 * N) eU n] at hu_eq
  have h1 : ⟪NumericalAnalysis.l1CaputoDiff t β (2 * N) eV n, eV n⟫ +
      ⟪D (eU n), D (eV n)⟫ + ⟪eU (n - 2 * N), eV n⟫ = ⟪-R_v n + R_s n, eV n⟫ := by
    rw [← inner_dirichletLaplacian1DCLM_eq_inner_grad m h₁ (eU n) (eV n), ← inner_add_left,
      ← inner_add_left, hv_eq]
  have h2 : ⟪D (eU n), D (eV n)⟫ =
      ⟪NumericalAnalysis.l1CaputoDiff t β (2 * N) (fun k ↦ D (eU k)) n, D (eU n)⟫ +
        ⟪D (R_u n), D (eU n)⟫ := by
    rw [real_inner_comm (D (eV n)) (D (eU n)), hu_eq, inner_add_left]
  have hid : ⟪NumericalAnalysis.l1CaputoDiff t β (2 * N) eV n, eV n⟫ +
      ⟪NumericalAnalysis.l1CaputoDiff t β (2 * N) (fun k ↦ D (eU k)) n, D (eU n)⟫ =
      ⟪-R_v n + R_s n - eU (n - 2 * N), eV n⟫ + ⟪-D (R_u n), D (eU n)⟫ := by
    rw [inner_sub_left, inner_neg_left]; linarith
  have hcoer_v := inner_l1CaputoDiff_self_ge_discreteL2 hτ hγ hβ0 hβ1 hN eV n
  have hcoer_u := inner_l1CaputoDiff_self_ge_discreteL2 hτ hγ hβ0 hβ1 hN (fun k ↦ D (eU k)) n
  have hadd_diff := NumericalAnalysis.l1CaputoDiff_add t β (2 * N) (fun k ↦ ‖eV k‖ ^ 2)
    (fun k ↦ ‖D (eU k)‖ ^ 2) n
  have hcs1 : ⟪-R_v n + R_s n - eU (n - 2 * N), eV n⟫ ≤
      (‖R_v n‖ + ‖R_s n‖ + ‖eU (n - 2 * N)‖) * ‖eV n‖ := by
    refine (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    have htri1 := norm_sub_le (-R_v n + R_s n) (eU (n - 2 * N))
    have htri2 := norm_add_le (-R_v n) (R_s n); rw [norm_neg] at htri2; linarith
  have hcs2 : ⟪-D (R_u n), D (eU n)⟫ ≤ ‖D (R_u n)‖ * ‖D (eU n)‖ := by
    simpa [norm_neg] using real_inner_le_norm (-D (R_u n)) (D (eU n))
  have hprod : (‖R_v n‖ + ‖R_s n‖ + ‖eU (n - 2 * N)‖) * ‖eV n‖ + ‖D (R_u n)‖ * ‖D (eU n)‖ ≤
      (‖R_v n‖ + ‖R_s n‖ + ‖eU (n - 2 * N)‖ + ‖D (R_u n)‖) * (‖eV n‖ + ‖D (eU n)‖) := by
    have hnn1 : 0 ≤ ‖R_v n‖ + ‖R_s n‖ + ‖eU (n - 2 * N)‖ := by positivity
    nlinarith [norm_nonneg (D (R_u n)), norm_nonneg (eV n), norm_nonneg (D (eU n))]
  change (1 / 2 : ℝ) * NumericalAnalysis.l1CaputoDiff t β (2 * N)
      ((fun k ↦ ‖eV k‖ ^ 2) + fun k ↦ ‖D (eU k)‖ ^ 2) n ≤ _
  dsimp only [t, D] at hadd_diff hcoer_v hcoer_u hid hcs1 hcs2 hprod ⊢; linarith

private lemma l1_gronwall_coupled_sq_zero {t : ℕ → ℝ} {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    {n₀ n : ℕ} (ht : StrictMonoOn t (Ici n₀)) (hn : n₀ < n) (u v g : ℕ → ℝ)
    (hu0 : u n₀ = 0) (hv0 : v n₀ = 0) (hg_nn : ∀ j ∈ Finset.Icc (n₀ + 1) n, 0 ≤ g j)
    (hineq : ∀ j ∈ Finset.Icc (n₀ + 1) n,
      NumericalAnalysis.l1CaputoDiff t β n₀ (fun k ↦ u k ^ 2 + v k ^ 2) j ≤ (u j + v j) * g j) :
    u n + v n ≤ 2 * (Finset.Icc (n₀ + 1) n).sup' ⟨n, Finset.mem_Icc.mpr ⟨hn, le_rfl⟩⟩
      fun k ↦ ∑ j ∈ Finset.Icc (n₀ + 1) k, NumericalAnalysis.l1CompKernelP t β n₀ k j * g j := by
  let w : ℕ → ℝ := fun k ↦ u k + v k
  let F : ℕ → ℝ :=
    fun k ↦ ∑ j ∈ Finset.Icc (n₀ + 1) k, NumericalAnalysis.l1CompKernelP t β n₀ k j * g j
  let S : ℝ := (Finset.Icc (n₀ + 1) n).sup' ⟨n, Finset.mem_Icc.mpr ⟨hn, le_rfl⟩⟩ F
  have hS_nn : 0 ≤ S :=
    (Finset.sum_nonneg fun j hj ↦ mul_nonneg (NumericalAnalysis.l1CompKernelP_nonneg hβ0 hβ1 ht)
      (hg_nn j hj)).trans (Finset.le_sup' F (Finset.mem_Icc.mpr ⟨hn, le_rfl⟩))
  obtain ⟨m, hm_mem, hm_max⟩ :=
    (Finset.Icc n₀ n).exists_max_image w ⟨n, Finset.mem_Icc.mpr ⟨hn.le, le_rfl⟩⟩
  have hwn_le : w n ≤ w m := hm_max n (Finset.mem_Icc.mpr ⟨hn.le, le_rfl⟩)
  rcases le_or_gt (w m) 0 with hwm0 | hwm_pos
  · dsimp only [w] at hwn_le; linarith
  · have hm_gt : n₀ < m := by
      rcases eq_or_lt_of_le (Finset.mem_Icc.mp hm_mem).1 with rfl | hgt
      · dsimp only [w] at hwm_pos; linarith [hu0, hv0]
      · exact hgt
    have hm_Icc : m ∈ Finset.Icc (n₀ + 1) n :=
      Finset.mem_Icc.mpr ⟨hm_gt, (Finset.mem_Icc.mp hm_mem).2⟩
    have hker := NumericalAnalysis.sum_l1CompKernelP_mul_l1CaputoDiff hβ1 ht hm_gt.le
      (fun k ↦ u k ^ 2 + v k ^ 2)
    have h0 : u n₀ ^ 2 + v n₀ ^ 2 = 0 := by simp [hu0, hv0]
    rw [h0, sub_zero] at hker
    have hsum_le : u m ^ 2 + v m ^ 2 ≤ w m * F m := by
      rw [← hker, Finset.mul_sum]; refine Finset.sum_le_sum fun j hj ↦ ?_
      have hj_mem := Finset.mem_Icc.mp hj
      have hj_in : j ∈ Finset.Icc (n₀ + 1) n :=
        Finset.mem_Icc.mpr ⟨hj_mem.1, hj_mem.2.trans (Finset.mem_Icc.mp hm_mem).2⟩
      have hwj : w j ≤ w m := hm_max j (Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_Icc.mp hj_in).2⟩)
      have hP_nn := NumericalAnalysis.l1CompKernelP_nonneg hβ0 hβ1 ht (n := m) (j := j)
      calc NumericalAnalysis.l1CompKernelP t β n₀ m j *
              NumericalAnalysis.l1CaputoDiff t β n₀ (fun k ↦ u k ^ 2 + v k ^ 2) j
          ≤ NumericalAnalysis.l1CompKernelP t β n₀ m j * (w j * g j) :=
            mul_le_mul_of_nonneg_left (hineq j hj_in) hP_nn
        _ ≤ NumericalAnalysis.l1CompKernelP t β n₀ m j * (w m * g j) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hwj (hg_nn j hj_in)) hP_nn
        _ = w m * (NumericalAnalysis.l1CompKernelP t β n₀ m j * g j) := by ring
    have hFm_le : F m ≤ S := Finset.le_sup' F hm_Icc
    have hsq_lb : (1 / 2 : ℝ) * w m ^ 2 ≤ u m ^ 2 + v m ^ 2 := by
      dsimp only [w]; nlinarith [sq_nonneg (u m - v m)]
    have hwm_le : w m ≤ 2 * S := by nlinarith [mul_le_mul_of_nonneg_left hFm_le hwm_pos.le]
    dsimp only [w] at hwn_le; linarith

private lemma affine_iterate_nonneg {A₀ q : ℝ} (hA₀ : 0 ≤ A₀) (hq : 0 ≤ q) (ℓ : ℕ) :
    0 ≤ (fun x ↦ A₀ + q * x)^[ℓ] 0 := by
  induction ℓ with
  | zero => simp
  | succ ℓ ih => rw [Function.iterate_succ_apply']; positivity

/-- Explicit mesh-independent convergence constant $C_{\mathrm{conv}}$ for `Theorem thm-conv-1`. -/
noncomputable def symL1ConvConst1D (τ β : ℝ) (K : ℕ) (L₁ C_u C_v C_s : ℝ) : ℝ :=
  let M_P := ((K : ℝ) * τ) ^ β / Real.Gamma (1 + β)
  (fun x ↦ 4 * max (max C_v C_u) (M_P * C_s) + (2 * L₁ * M_P) * x)^[K] 0

theorem symL1ConvConst1D_def (τ β : ℝ) (K : ℕ) (L₁ C_u C_v C_s : ℝ) :
    symL1ConvConst1D τ β K L₁ C_u C_v C_s =
      let M_P := ((K : ℝ) * τ) ^ β / Real.Gamma (1 + β)
      (fun x ↦ 4 * max (max C_v C_u) (M_P * C_s) + (2 * L₁ * M_P) * x)^[K] 0 := rfl

private lemma sum_l1CompKernelP_symGraded_le {τ γ β : ℝ} {K N k : ℕ}
    (hτ : 0 < τ) (hγ : 0 < γ) (hβ0 : 0 < β) (hβ1 : β < 1) (hN : 1 ≤ N)
    (hk : k ∈ Finset.Icc (2 * N + 1) (2 * (K + 1) * N)) :
    ∑ j ∈ Finset.Icc (2 * N + 1) k,
        NumericalAnalysis.l1CompKernelP (symGradedNode τ γ N) β (2 * N) k j ≤
      ((K : ℝ) * τ) ^ β / Real.Gamma (1 + β) := by
  have hk_mem := Finset.mem_Icc.mp hk; have ht := strictMonoOn_symGradedNode_Ici hτ hγ hN (2 * N)
  have hsum := NumericalAnalysis.sum_l1CompKernelP_le hβ0 hβ1 ht (by omega : 2 * N ≤ k)
  have ht0 : symGradedNode τ γ N (2 * N) = 0 := symGradedNode_two_mul τ hN hγ.ne'
  have htK : symGradedNode τ γ N (2 * (K + 1) * N) = (K : ℝ) * τ := by
    simpa using symGradedNode_two_mul_mul τ hN hγ.ne' (K + 1)
  have htk_nn : 0 ≤ symGradedNode τ γ N k - symGradedNode τ γ N (2 * N) :=
    sub_nonneg.mpr (ht.monotoneOn (mem_Ici.mpr le_rfl) (mem_Ici.mpr (by omega)) (by omega))
  have htk_le : symGradedNode τ γ N k - symGradedNode τ γ N (2 * N) ≤ (K : ℝ) * τ := by
    rw [ht0, sub_zero, ← htK]
    exact ht.monotoneOn (mem_Ici.mpr (by omega)) (mem_Ici.mpr (by omega)) hk_mem.2
  exact hsum.trans (div_le_div_of_nonneg_right (Real.rpow_le_rpow htk_nn htk_le hβ0.le)
    (Real.Gamma_pos_of_pos (by linarith)).le)

/-- **Unconditional convergence of the 1D SYM L1 scheme (`Theorem thm-conv-1`, L724–731)**:
proved unconditionally for all $N \ge 1$ across $2N + 1 \le n \le 2(K + 1)N$. -/
theorem symL1_1D_unconditional_convergence {m : ℕ} {h₁ L₁ : ℝ} [Fact (0 < h₁)]
    {τ γ α β C_u C_v C_s : ℝ} {K N : ℕ} (hL₁ : 0 < L₁) (hmh : ((m : ℝ) + 1) * h₁ ≤ L₁)
    (hτ : 0 < τ) (hγ : 0 < γ) (hβ0 : 0 < β) (hβ1 : β < 1) (hN : 1 ≤ N) (hCs : 0 ≤ C_s)
    {R_u R_v R_s eU eV : ℕ → NumericalAnalysis.DiscreteL2Space (Fin m) h₁}
    (herr : IsSymL1ErrorSystem1D m h₁ τ γ β K N R_u R_v R_s eU eV)
    (hRu : ∀ k ∈ Finset.Icc (2 * N + 1) (2 * (K + 1) * N),
      ∑ j ∈ Finset.Icc (2 * N + 1) k,
        NumericalAnalysis.l1CompKernelP (symGradedNode τ γ N) β (2 * N) k j *
          ‖discreteGrad1DCLM m h₁ (R_u j)‖ ≤ C_u * (N : ℝ) ^ (-min (γ * α) (2 - β)))
    (hRv : ∀ k ∈ Finset.Icc (2 * N + 1) (2 * (K + 1) * N),
      ∑ j ∈ Finset.Icc (2 * N + 1) k,
        NumericalAnalysis.l1CompKernelP (symGradedNode τ γ N) β (2 * N) k j *
          ‖R_v j‖ ≤ C_v * (N : ℝ) ^ (-min (γ * β) (2 - β)))
    (hRs : ∀ j ∈ Finset.Icc (2 * N + 1) (2 * (K + 1) * N), ‖R_s j‖ ≤ C_s * h₁ ^ 2) :
    ∀ n ∈ Finset.Icc (2 * N + 1) (2 * (K + 1) * N),
      ‖eV n‖ + ‖discreteGrad1DCLM m h₁ (eU n)‖ ≤
        symL1ConvConst1D τ β K L₁ C_u C_v C_s *
          ((N : ℝ) ^ (-min (γ * β) (2 - β)) + (N : ℝ) ^ (-min (γ * α) (2 - β)) + h₁ ^ 2) := by
  let t := symGradedNode τ γ N; let D := discreteGrad1DCLM m h₁
  let M_P : ℝ := ((K : ℝ) * τ) ^ β / Real.Gamma (1 + β)
  let A₀ : ℝ := 4 * max (max C_v C_u) (M_P * C_s); let q : ℝ := 2 * L₁ * M_P
  let stepF : ℝ → ℝ := fun x ↦ A₀ + q * x
  let E_err : ℝ := (N : ℝ) ^ (-min (γ * β) (2 - β)) + (N : ℝ) ^ (-min (γ * α) (2 - β)) + h₁ ^ 2
  have hG : 0 < Real.Gamma (1 + β) := Real.Gamma_pos_of_pos (by linarith)
  have hMP_nn : 0 ≤ M_P := by dsimp [M_P]; positivity
  have hA₀_nn : 0 ≤ A₀ := mul_nonneg (by norm_num) (le_max_of_le_right (mul_nonneg hMP_nn hCs))
  have hq_nn : 0 ≤ q := by dsimp [q]; positivity
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  have hE_nn : 0 ≤ E_err := by dsimp [E_err]; positivity
  have ht : StrictMonoOn t (Ici (2 * N)) := strictMonoOn_symGradedNode_Ici hτ hγ hN (2 * N)
  let g : ℕ → ℝ := fun j ↦ 2 * (‖R_v j‖ + ‖R_s j‖ + ‖eU (j - 2 * N)‖ + ‖D (R_u j)‖)
  have hgron : ∀ (n : ℕ) (hn : n ∈ Finset.Icc (2 * N + 1) (2 * (K + 1) * N)),
      ‖eV n‖ + ‖D (eU n)‖ ≤ 2 * (Finset.Icc (2 * N + 1) n).sup'
        ⟨n, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hn).1, le_rfl⟩⟩
        (fun k ↦ ∑ j ∈ Finset.Icc (2 * N + 1) k,
          NumericalAnalysis.l1CompKernelP t β (2 * N) k j * g j) := by
    intro n hn; have hn_mem := Finset.mem_Icc.mp hn
    have heV0 : ‖eV (2 * N)‖ = 0 := by rw [herr.v_init, norm_zero]
    have heU0 : ‖D (eU (2 * N))‖ = 0 := by
      rw [herr.u_hist (2 * N) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩), map_zero, norm_zero]
    refine l1_gronwall_coupled_sq_zero hβ0.le hβ1 ht hn_mem.1 (fun k ↦ ‖eV k‖)
      (fun k ↦ ‖D (eU k)‖) g heV0 heU0 (fun _ _ ↦ by positivity) fun j hj ↦ ?_
    have hj_in : j ∈ Finset.Icc (2 * N + 1) (2 * (K + 1) * N) :=
      Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, (Finset.mem_Icc.mp hj).2.trans hn_mem.2⟩
    have hst := symL1_1D_step_energy_ineq hτ hγ hβ0.le hβ1 hN herr hj_in
    dsimp only [t, D, g] at hst ⊢; linarith
  have hblock : ∀ ℓ : ℕ, ℓ ≤ K → ∀ n ∈ Finset.Icc (2 * N + 1) (2 * (ℓ + 1) * N),
      ‖eV n‖ + ‖D (eU n)‖ ≤ stepF^[ℓ] 0 * E_err := by
    intro ℓ; induction ℓ with
    | zero => intro _ n hn; have := Finset.mem_Icc.mp hn; omega
    | succ ℓ ih =>
      intro hℓK n hn; have hn_mem := Finset.mem_Icc.mp hn
      have hn_all : n ∈ Finset.Icc (2 * N + 1) (2 * (K + 1) * N) :=
        Finset.mem_Icc.mpr ⟨hn_mem.1, hn_mem.2.trans (by nlinarith)⟩
      have hih := ih (Nat.le_of_succ_le hℓK)
      have hB_nn : 0 ≤ stepF^[ℓ] 0 := affine_iterate_nonneg hA₀_nn hq_nn ℓ
      refine (hgron n hn_all).trans ?_
      have hsup_le : (Finset.Icc (2 * N + 1) n).sup' ⟨n, Finset.mem_Icc.mpr ⟨hn_mem.1, le_rfl⟩⟩
            (fun k ↦ ∑ j ∈ Finset.Icc (2 * N + 1) k,
              NumericalAnalysis.l1CompKernelP t β (2 * N) k j * g j) ≤
          2 * (max (max C_v C_u) (M_P * C_s) * E_err +
            M_P * ((L₁ / 2) * (stepF^[ℓ] 0 * E_err))) := by
        refine Finset.sup'_le _ _ fun k hk ↦ ?_
        have hk_mem := Finset.mem_Icc.mp hk
        have hk_all : k ∈ Finset.Icc (2 * N + 1) (2 * (K + 1) * N) :=
          Finset.mem_Icc.mpr ⟨hk_mem.1, hk_mem.2.trans (hn_mem.2.trans (by nlinarith))⟩
        have hP_sum := sum_l1CompKernelP_symGraded_le hτ hγ hβ0 hβ1 hN hk_all
        have hdelay_pt : ∀ j ∈ Finset.Icc (2 * N + 1) k,
            ‖eU (j - 2 * N)‖ ≤ (L₁ / 2) * (stepF^[ℓ] 0 * E_err) := fun j hj ↦ by
          have hj_mem := Finset.mem_Icc.mp hj
          rcases le_or_gt j (4 * N) with hj4 | hj4
          · rw [herr.u_hist (j - 2 * N) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), norm_zero]
            positivity
          · have hk_hi : k ≤ 2 * (ℓ + 1) * N + 2 * N := by
              have := hk_mem.2.trans hn_mem.2; linarith
            have hgrad_le : ‖D (eU (j - 2 * N))‖ ≤ stepF^[ℓ] 0 * E_err :=
              (le_add_of_nonneg_left (norm_nonneg _)).trans
                (hih (j - 2 * N) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
            exact (norm_le_domain_mul_discreteGrad1DCLM hL₁ hmh (eU (j - 2 * N))).trans
              (mul_le_mul_of_nonneg_left hgrad_le (by positivity))
        let P : ℕ → ℝ := NumericalAnalysis.l1CompKernelP t β (2 * N) k
        have hP_nn : ∀ j, 0 ≤ P j := fun _ ↦ NumericalAnalysis.l1CompKernelP_nonneg hβ0.le hβ1 ht
        have hsum_Rs : ∑ j ∈ Finset.Icc (2 * N + 1) k, P j * ‖R_s j‖ ≤ M_P * C_s * h₁ ^ 2 := by
          refine (Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left
            (hRs j (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1,
              (Finset.mem_Icc.mp hj).2.trans (Finset.mem_Icc.mp hk_all).2⟩)) (hP_nn j)).trans ?_
          rw [← Finset.sum_mul]
          nlinarith [mul_le_mul_of_nonneg_right hP_sum (mul_nonneg hCs (sq_nonneg h₁))]
        have hsum_del : ∑ j ∈ Finset.Icc (2 * N + 1) k, P j * ‖eU (j - 2 * N)‖ ≤
            M_P * ((L₁ / 2) * (stepF^[ℓ] 0 * E_err)) := by
          refine (Finset.sum_le_sum fun j hj ↦
            mul_le_mul_of_nonneg_left (hdelay_pt j hj) (hP_nn j)).trans ?_
          rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right hP_sum (by positivity)
        have hsplit : ∑ j ∈ Finset.Icc (2 * N + 1) k, P j * g j =
            2 * ((∑ j ∈ Finset.Icc (2 * N + 1) k, P j * ‖R_v j‖) +
              (∑ j ∈ Finset.Icc (2 * N + 1) k, P j * ‖R_s j‖) +
              (∑ j ∈ Finset.Icc (2 * N + 1) k, P j * ‖eU (j - 2 * N)‖) +
              (∑ j ∈ Finset.Icc (2 * N + 1) k, P j * ‖D (R_u j)‖)) := by
          trans ∑ j ∈ Finset.Icc (2 * N + 1) k,
            2 * (P j * ‖R_v j‖ + P j * ‖R_s j‖ + P j * ‖eU (j - 2 * N)‖ + P j * ‖D (R_u j)‖)
          · exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [g]; ring
          · rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
              Finset.sum_add_distrib]
        change ∑ j ∈ Finset.Icc (2 * N + 1) k, P j * g j ≤ _; rw [hsplit]
        have hp1 : 0 ≤ (N : ℝ) ^ (-min (γ * β) (2 - β)) := Real.rpow_nonneg hN_pos.le _
        have hp2 : 0 ≤ (N : ℝ) ^ (-min (γ * α) (2 - β)) := Real.rpow_nonneg hN_pos.le _
        have h3terms : C_v * (N : ℝ) ^ (-min (γ * β) (2 - β)) + M_P * C_s * h₁ ^ 2 +
            C_u * (N : ℝ) ^ (-min (γ * α) (2 - β)) ≤ max (max C_v C_u) (M_P * C_s) * E_err := by
          dsimp only [E_err]
          nlinarith [sq_nonneg h₁, le_max_of_le_left (le_max_left C_v C_u) (c := M_P * C_s),
            le_max_of_le_left (le_max_right C_v C_u) (c := M_P * C_s),
            le_max_right (max C_v C_u) (M_P * C_s)]
        have hRv_k := hRv k hk_all; have hRu_k := hRu k hk_all
        dsimp only [P, t, D] at hsum_Rs hsum_del hRv_k hRu_k hP_sum ⊢; linarith
      rw [Function.iterate_succ_apply']; dsimp only [stepF, A₀, q]; nlinarith
  intro n hn; simpa only [symL1ConvConst1D_def] using hblock K le_rfl n hn

end UnconditionalConvergence

/-! ### 5. Numerical Benchmark (`Example ex-test`) and Concrete Witness -/

section ConcreteWitness

/-- Initial delay history $a_0(x, t) = \sin(x) \exp(t)$ from `Example ex-test` (L1483–1487). -/
noncomputable def example1DHistory (x t : ℝ) : ℝ := Real.sin x * Real.exp t

/-- Source term $f(x, t) = \sin(x) t^2$ from `Example ex-test` (L1483–1487). -/
noncomputable def example1DSource (x t : ℝ) : ℝ := Real.sin x * t ^ 2

@[simp, grind =]
theorem example1DHistory_apply (x t : ℝ) : example1DHistory x t = Real.sin x * Real.exp t := rfl

@[simp, grind =]
theorem example1DSource_apply (x t : ℝ) : example1DSource x t = Real.sin x * t ^ 2 := rfl

/-- **1D numerical test problem (`Example ex-test`, L1483–1487)** on $\Omega = (0, \pi)$ with
$\tau = 1/2$ and $K = 2$. -/
theorem example1D_data {γ β : ℝ} (hγ : 0 < γ) (hβ1 : β < 1) {m N : ℕ} (hN : 1 ≤ N) :
    let h₁ : ℝ := Real.pi / ((m : ℝ) + 1)
    let hfact : Fact (0 < h₁) := ⟨by dsimp [h₁]; positivity⟩
    let a₀_h : ℕ → NumericalAnalysis.DiscreteL2Space (Fin m) h₁ :=
      fun n ↦ ⟨fun i ↦ example1DHistory (((i : ℝ) + 1) * h₁) (symGradedNode (1 / 2) γ N n)⟩
    let f_h : ℕ → NumericalAnalysis.DiscreteL2Space (Fin m) h₁ :=
      fun n ↦ ⟨fun i ↦ example1DSource (((i : ℝ) + 1) * h₁) (symGradedNode (1 / 2) γ N n)⟩
    (∀ t : ℝ, example1DHistory 0 t = 0 ∧ example1DHistory Real.pi t = 0) ∧
      (∀ t : ℝ, example1DSource 0 t = 0 ∧ example1DSource Real.pi t = 0) ∧
      (∀ t : ℝ, ContDiff ℝ 4 (fun x ↦ example1DHistory x t)) ∧
      (∃ U V : ℕ → NumericalAnalysis.DiscreteL2Space (Fin m) h₁,
        IsSymL1Scheme1D m h₁ (1 / 2) γ β 2 N a₀_h f_h U V) := by
  intro h₁ hfact a₀_h f_h
  exact ⟨fun t ↦ by simp [example1DHistory], fun t ↦ by simp [example1DSource],
    fun _ ↦ Real.contDiff_sin.mul contDiff_const,
    exists_isSymL1Scheme1D m h₁ 2 (by norm_num) hγ hβ1 hN a₀_h f_h⟩

private lemma caputoDeriv_quad_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) (φ : E) :
    caputoDeriv (1 / 4 : ℝ) 0 (fun t : ℝ ↦ ((t - 0) ^ (2 : ℝ)) • φ) x =
      ((2 / Real.Gamma (11 / 4)) * x ^ (7 / 4 : ℝ)) • φ ∧
    caputoDeriv (1 / 4 : ℝ) 0
        (fun t : ℝ ↦ ((2 / Real.Gamma (11 / 4)) * t ^ (7 / 4 : ℝ)) • φ) x =
      ((2 / Real.Gamma (5 / 2)) * x ^ (3 / 2 : ℝ)) • φ := by
  let S : ℝ →L[ℝ] E := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) φ
  have hS_app : ∀ r : ℝ, S r = r • φ := fun r ↦ by simp [S]
  have hcd1 : ContDiffOn ℝ 1 (fun t : ℝ ↦ (t - 0) ^ (2 : ℝ)) (Icc 0 1) := by
    simpa using (Real.contDiff_rpow_const_of_le (p := 2) (n := 1) (by norm_num)).contDiffOn
  have hS1 := (clm_caputoDeriv_eq S (β := 1 / 4) (T := 1) (s := x) (by norm_num)
    hcd1 ⟨hx0.le, hx1⟩).symm
  have hS2 := (clm_caputoDeriv_eq S (β := 1 / 4) (T := 1) (s := x) (by norm_num)
    (u := fun t : ℝ ↦ (2 / Real.Gamma (11 / 4)) * t ^ (7 / 4 : ℝ))
    (contDiff_const.mul (Real.contDiff_rpow_const_of_le (n := 1) (by norm_num))).contDiffOn
    ⟨hx0.le, hx1⟩).symm
  simp only [hS_app] at hS1 hS2
  have hG3 : Real.Gamma ((2 : ℝ) + 1) = 2 := by
    have h21 : (2 : ℝ) + 1 = ((2 : ℕ) : ℝ) + 1 := by norm_num
    rw [h21, Real.Gamma_nat_eq_factorial]; norm_num [Nat.factorial]
  have hc1 : caputoDeriv (1 / 4 : ℝ) 0 (fun t : ℝ ↦ (t - 0) ^ (2 : ℝ)) x =
      (2 / Real.Gamma (11 / 4)) * x ^ (7 / 4 : ℝ) := by
    rw [caputoDeriv_sub_rpow (by norm_num) (by norm_num) hx0, hG3]; norm_num
  have hc2 : caputoDeriv (1 / 4 : ℝ) 0
      (fun t : ℝ ↦ (2 / Real.Gamma (11 / 4)) * t ^ (7 / 4 : ℝ)) x =
      (2 / Real.Gamma (5 / 2)) * x ^ (3 / 2 : ℝ) := by
    have hfun : (fun t : ℝ ↦ (2 / Real.Gamma (11 / 4)) * t ^ (7 / 4 : ℝ)) =
        ((2 / Real.Gamma (11 / 4)) • fun t : ℝ ↦ (t - 0) ^ (7 / 4 : ℝ)) := by ext t; simp
    rw [hfun, ← caputoDerivOrder_one, caputoDerivOrder_const_smul, caputoDerivOrder_one,
      caputoDeriv_sub_rpow (by norm_num) (by norm_num) hx0]
    have hG : Real.Gamma (11 / 4) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    simp only [sub_zero, smul_eq_mul]; norm_num; field_simp [hG]
  exact ⟨hS1.trans (hc1 ▸ rfl), hS2.trans (hc2 ▸ rfl)⟩

/-- **Concrete inhabitation and convergence witness (`N = 1`, `m = 1`, `h₁ = π / 2`, `γ = 2`,
`α = 1 / 2`, `β = 1 / 4`, `τ = 1 / 2`, `K = 2`)**. -/
theorem symL1_1D_concrete_witness :
    let h₁ : ℝ := Real.pi / 2; let hfact : Fact (0 < h₁) := ⟨by dsimp [h₁]; positivity⟩
    let t := symGradedNode (1 / 2) 2 1
    let φ : NumericalAnalysis.DiscreteL2Space (Fin 1) h₁ := ⟨fun _ ↦ 1⟩
    let u : ℝ → NumericalAnalysis.DiscreteL2Space (Fin 1) h₁ := fun s ↦ ((s - 0) ^ (2 : ℝ)) • φ
    let v : ℝ → NumericalAnalysis.DiscreteL2Space (Fin 1) h₁ :=
      fun s ↦ ((2 / Real.Gamma (11 / 4)) * s ^ (7 / 4 : ℝ)) • φ
    let f_pde : ℕ → NumericalAnalysis.DiscreteL2Space (Fin 1) h₁ :=
      fun n ↦ ((2 / Real.Gamma (5 / 2)) * (t n) ^ (3 / 2 : ℝ)) • φ +
        dirichletLaplacian1DCLM 1 h₁ (u (t n)) + u (t n - 1 / 2)
    0 < ‖v (t 6)‖ ∧ 0 < ‖discreteGrad1DCLM 1 h₁ (u (t 6))‖ ∧
    ∃ U V : ℕ → NumericalAnalysis.DiscreteL2Space (Fin 1) h₁, ∃ C_u C_v : ℝ, 0 ≤ C_u ∧ 0 ≤ C_v ∧
      IsSymL1Scheme1D 1 h₁ (1 / 2) 2 (1 / 4) 2 1 (fun n ↦ u (t n)) f_pde U V ∧
      IsSymL1ErrorSystem1D 1 h₁ (1 / 2) 2 (1 / 4) 2 1
        (fun n ↦ l1CaputoError (1 / 2) 2 (1 / 4) 1 n u)
        (fun n ↦ l1CaputoError (1 / 2) 2 (1 / 4) 1 n v)
        0 (fun n ↦ u (t n) - U n) (fun n ↦ v (t n) - V n) ∧
      (∀ n ∈ Finset.Icc 3 6, ‖v (t n) - V n‖ + ‖discreteGrad1DCLM 1 h₁ (u (t n) - U n)‖ ≤
        symL1ConvConst1D (1 / 2) (1 / 4) 2 Real.pi C_u C_v 0 *
          ((1 : ℝ) ^ (-min (2 * (1 / 4 : ℝ)) (2 - 1 / 4)) +
            (1 : ℝ) ^ (-min (2 * (1 / 2 : ℝ)) (2 - 1 / 4)) + h₁ ^ 2)) := by
  intro h₁ hfact t φ u v f_pde
  have ht2 : t 2 = 0 := by
    simpa [t] using symGradedNode_two_mul (1 / 2) (γ := 2) (N := 1) le_rfl (by norm_num)
  have ht6 : t 6 = 1 := by
    have h := symGradedNode_two_mul_mul (1 / 2) (γ := 2) (N := 1) le_rfl (by norm_num) 3
    dsimp [t]; linarith
  have hφ_norm : ‖φ‖ = Real.sqrt h₁ := by
    have hsq : ‖φ‖ ^ 2 = h₁ := by rw [NumericalAnalysis.DiscreteL2Space.norm_sq_eq_sum]; simp [φ]
    rw [← Real.sqrt_sq (norm_nonneg φ), hsq]
  have hv6_pos : 0 < ‖v (t 6)‖ := by
    rw [ht6]; dsimp only [v]; rw [norm_smul, Real.norm_of_nonneg (by positivity), hφ_norm]
    exact mul_pos (mul_pos (div_pos two_pos (Real.Gamma_pos_of_pos (by norm_num))) (by norm_num))
      (Real.sqrt_pos.mpr Fact.out)
  have hDu6_pos : 0 < ‖discreteGrad1DCLM 1 h₁ (u (t 6))‖ := by
    have hpoinc := norm_le_domain_mul_discreteGrad1DCLM (m := 1) (h₁ := h₁) (L₁ := Real.pi)
      Real.pi_pos (by dsimp [h₁]; linarith) (u (t 6))
    have hu6_pos : 0 < ‖u (t 6)‖ := by
      rw [ht6]; dsimp only [u]; rw [sub_zero, Real.one_rpow, one_smul, hφ_norm]
      exact Real.sqrt_pos.mpr Fact.out
    nlinarith [Real.pi_pos]
  obtain ⟨U, V, hsch⟩ := exists_isSymL1Scheme1D 1 h₁ 2 (τ := 1 / 2) (γ := 2) (β := 1 / 4)
    (N := 1) (by norm_num) (by norm_num) (by norm_num) le_rfl (fun n ↦ u (t n)) f_pde
  have ht_mono : StrictMono t := strictMono_symGradedNode (by norm_num) (by norm_num) le_rfl
  have hv0 : v 0 = 0 := by dsimp [v]; rw [Real.zero_rpow (by norm_num), mul_zero, zero_smul]
  have ht_bds : ∀ n ∈ Finset.Icc 3 6, 0 < t n ∧ t n ≤ 1 := fun n hn ↦
    ⟨by rw [← ht2]; exact ht_mono (by have := (Finset.mem_Icc.mp hn).1; omega),
      by rw [← ht6]; exact ht_mono.monotone (Finset.mem_Icc.mp hn).2⟩
  have hv_eq : ∀ n ∈ Finset.Icc 3 6, v (t n) = caputoDeriv (1 / 4 : ℝ) 0 u (t n) := fun n hn ↦
    (caputoDeriv_quad_smul (ht_bds n hn).1 (ht_bds n hn).2 φ).1.symm
  have hpde : ∀ n ∈ Finset.Icc 3 6, caputoDeriv (1 / 4 : ℝ) 0 v (t n) +
      dirichletLaplacian1DCLM 1 h₁ (u (t n)) + u (t n - 1 / 2) = f_pde n + (0 : ℕ → _) n :=
    fun n hn ↦ by rw [(caputoDeriv_quad_smul (ht_bds n hn).1 (ht_bds n hn).2 φ).2]; simp [f_pde]
  have herr := symL1ErrorSystem1D_of_scheme (m := 1) (h₁ := h₁) (τ := 1 / 2) (γ := 2)
    (β := 1 / 4) (K := 2) (N := 1) (by norm_num) le_rfl hv0 (fun _ _ ↦ rfl) hv_eq hpde hsch
  let f_u : ℕ → ℝ := fun k ↦ ∑ j ∈ Finset.Icc 3 k, NumericalAnalysis.l1CompKernelP t (1 / 4) 2 k j *
    ‖discreteGrad1DCLM 1 h₁ (l1CaputoError (1 / 2) 2 (1 / 4) 1 j u)‖
  let f_v : ℕ → ℝ := fun k ↦ ∑ j ∈ Finset.Icc 3 k,
    NumericalAnalysis.l1CompKernelP t (1 / 4) 2 k j * ‖l1CaputoError (1 / 2) 2 (1 / 4) 1 j v‖
  let C_u : ℝ := (Finset.Icc 3 6).sup' ⟨3, by decide⟩ f_u
  let C_v : ℝ := (Finset.Icc 3 6).sup' ⟨3, by decide⟩ f_v
  have ht_Ici : StrictMonoOn t (Ici 2) :=
    strictMonoOn_symGradedNode_Ici (by norm_num) (by norm_num) le_rfl 2
  have hCu_nn : 0 ≤ C_u := (Finset.sum_nonneg fun _ _ ↦ mul_nonneg
    (NumericalAnalysis.l1CompKernelP_nonneg (β := 1 / 4) (by norm_num) (by norm_num) ht_Ici)
    (norm_nonneg _)).trans (Finset.le_sup' f_u (by decide : 3 ∈ Finset.Icc 3 6))
  have hCv_nn : 0 ≤ C_v := (Finset.sum_nonneg fun _ _ ↦ mul_nonneg
    (NumericalAnalysis.l1CompKernelP_nonneg (β := 1 / 4) (by norm_num) (by norm_num) ht_Ici)
    (norm_nonneg _)).trans (Finset.le_sup' f_v (by decide : 3 ∈ Finset.Icc 3 6))
  have h3_eq : 2 * 1 + 1 = 3 := rfl; have h2_eq : 2 * 1 = 2 := rfl
  have hRu : ∀ k ∈ Finset.Icc (2 * 1 + 1) (2 * (2 + 1) * 1), ∑ j ∈ Finset.Icc (2 * 1 + 1) k,
      NumericalAnalysis.l1CompKernelP t (1 / 4) (2 * 1) k j *
        ‖discreteGrad1DCLM 1 h₁ (l1CaputoError (1 / 2) 2 (1 / 4) 1 j u)‖ ≤
      C_u * ((1 : ℕ) : ℝ) ^ (-min (2 * (1 / 2 : ℝ)) (2 - 1 / 4)) := fun k hk ↦ by
    have hle := Finset.le_sup' f_u (hk : k ∈ Finset.Icc 3 6); dsimp only [f_u] at hle
    simpa only [h3_eq, h2_eq, Nat.cast_one, Real.one_rpow, mul_one] using hle
  have hRv : ∀ k ∈ Finset.Icc (2 * 1 + 1) (2 * (2 + 1) * 1), ∑ j ∈ Finset.Icc (2 * 1 + 1) k,
      NumericalAnalysis.l1CompKernelP t (1 / 4) (2 * 1) k j *
        ‖l1CaputoError (1 / 2) 2 (1 / 4) 1 j v‖ ≤
      C_v * ((1 : ℕ) : ℝ) ^ (-min (2 * (1 / 4 : ℝ)) (2 - 1 / 4)) := fun k hk ↦ by
    have hle := Finset.le_sup' f_v (hk : k ∈ Finset.Icc 3 6); dsimp only [f_v] at hle
    simpa only [h3_eq, h2_eq, Nat.cast_one, Real.one_rpow, mul_one] using hle
  have hconv := symL1_1D_unconditional_convergence (m := 1) (h₁ := h₁) (L₁ := Real.pi)
    (τ := 1 / 2) (γ := 2) (α := 1 / 2) (β := 1 / 4) (K := 2) (N := 1)
    Real.pi_pos (by dsimp [h₁]; linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    le_rfl le_rfl herr hRu hRv (fun _ _ ↦ by simp)
  refine ⟨hv6_pos, hDu6_pos, U, V, C_u, C_v, hCu_nn, hCv_nn, hsch, herr, fun n hn ↦ ?_⟩
  simpa only [Nat.cast_one] using hconv n (hn : n ∈ Finset.Icc (2 * 1 + 1) (2 * (2 + 1) * 1))

end ConcreteWitness

end Papers.arxiv_2609_33406
