module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tong Sun, "Numerical Smoothness and Error
   Analysis for Evolution Equations", arXiv:2610.12888v1, https://arxiv.org/abs/2610.12888v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.AutonomousJet
public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Basic
public import Papers.arxiv_2610_12888.AutonomousJetTensors

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Taylor

/-!
# Classical RK3 Local Truncation Error and Stage Expansions

This module formalizes Chapter 3, Section 3.2 of Tong Sun, *Numerical Smoothness and Error
Analysis for Evolution Equations* (`arXiv:2610.12888`).

## Main declarations

- `Papers.«arxiv-2610.12888».kuttaRK3Tableau`, `rk3Stage1`–`rk3Stage3`, `kuttaRK3Step`: the
  classical 3-stage, 3rd-order Kutta Runge–Kutta Butcher tableau and explicit step operator.
- `Papers.«arxiv-2610.12888».elemDiffT1`–`elemDiffT4`, `autonomousJet_four_eq_elemDiff`: order-4
  elementary differentials and expanded jet decomposition.
- `Papers.«arxiv-2610.12888».kuttaRK3Taylor4`, `kuttaRK3PrincipalLocalError`,
  `autonomousTaylorStep4_sub_kuttaRK3Taylor4`: 4th-order RK3 Taylor expansion, principal local
  truncation error, and exact algebraic cancellation up to order 4.
- `Papers.«arxiv-2610.12888».norm_rk3Stage2_sub_taylor3_le`,
  `norm_rk3Stage3_sub_taylor3_le`, `norm_kuttaRK3Step_sub_taylor4_le`, and
  `norm_kuttaRK3_localError_sub_principal_le_on`: quantitative `O(|τ|^4)` stage remainder bounds
  and `O(|τ|^5)` local truncation error bound on bounded convex neighborhoods.

## Source correspondence

- Section 3.2 (`chapter03.tex`, lines 29–36, 125–236): classical RK3 scheme `
ef{RK3}` (lines
  30–35, 160–165), stage expansions of `k_2` and `k_3` (lines 167–190), 4th-order numerical
  coefficient `
ef{RK3FourthOrderTerm}` (lines 198–200), elementary differential cancellation
  table (lines 211–227), and principal local error `
ef{localError}` (line 233).

-/

namespace Papers.arxiv_2610_12888

open Set Filter
open scoped ContDiff Topology

public section
noncomputable section

section ClassicalRK3LocalError

/-- The classical 3-stage, 3rd-order Kutta Runge–Kutta Butcher tableau with nodes `c = (0, 1/2, 1)`,
weights `b = (1/6, 2/3, 1/6)`, and coefficients `a_{10} = 1/2`, `a_{20} = -1`, `a_{21} = 2`
(`chapter03.tex`, lines 30–35, 160–165). -/
@[expose] def kuttaRK3Tableau : ButcherTableau 3 where
  matrix := Matrix.of fun i j ↦
    match i.1, j.1 with | 1, 0 => (1 / 2 : ℝ) | 2, 0 => -1 | 2, 1 => 2 | _, _ => 0
  weights := fun i ↦ match i.1 with | 0 => 1 / 6 | 1 => 2 / 3 | _ => 1 / 6
  nodes := fun i ↦ match i.1 with | 0 => 0 | 1 => 1 / 2 | _ => 1

/-- The classical Kutta RK3 Butcher tableau is explicit (`a_{ij} = 0` for `i ≤ j`). -/
theorem kuttaRK3Tableau_isExplicit : kuttaRK3Tableau.IsExplicit := fun i j hij ↦ by
  fin_cases i <;> fin_cases j <;> simp_all [kuttaRK3Tableau]

/-- The classical Kutta RK3 Butcher tableau is node-consistent (`c_i = ∑_j a_{ij}`). -/
theorem kuttaRK3Tableau_isNodeConsistent : kuttaRK3Tableau.IsNodeConsistent := by
  rw [ButcherTableau.isNodeConsistent_iff]; intro i; rw [Fin.sum_univ_three]
  fin_cases i <;> norm_num [kuttaRK3Tableau]

/-- The classical Kutta RK3 Butcher tableau satisfies all four order-3 Butcher conditions. -/
theorem kuttaRK3Tableau_isOrderThree : kuttaRK3Tableau.IsOrderThree := by
  rw [ButcherTableau.isOrderThree_iff, ButcherTableau.isOrderTwo_iff,
    ButcherTableau.isOrderOne_iff]
  simp only [Fin.sum_univ_three]; norm_num [kuttaRK3Tableau]

/-- The classical Kutta RK3 Butcher tableau satisfies the order-2 Butcher conditions. -/
theorem kuttaRK3Tableau_isOrderTwo : kuttaRK3Tableau.IsOrderTwo :=
  kuttaRK3Tableau_isOrderThree.1

/-- The classical Kutta RK3 Butcher tableau satisfies the order-1 Butcher condition. -/
theorem kuttaRK3Tableau_isOrderOne : kuttaRK3Tableau.IsOrderOne :=
  kuttaRK3Tableau_isOrderTwo.1

section RK3SchemeAndError

section Stage1
variable {E : Type*}

/-- First stage slope `k_1 = f(u)` of the classical RK3 scheme (`chapter03.tex`, line 31). -/
@[expose] def rk3Stage1 (f : E → E) (u : E) : E := f u

/-- Evaluation of `rk3Stage1`. -/
@[simp] lemma rk3Stage1_apply (f : E → E) (u : E) : rk3Stage1 f u = f u := rfl

end Stage1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Second stage slope `k_2 = f(u + (τ/2) k_1)` of the classical RK3 scheme
(`chapter03.tex`, line 32). -/
@[expose] def rk3Stage2 (f : E → E) (τ : ℝ) (u : E) : E :=
  f (u + (τ / 2) • rk3Stage1 f u)

/-- Evaluation of `rk3Stage2`. -/
@[simp] lemma rk3Stage2_apply (f : E → E) (τ : ℝ) (u : E) :
    rk3Stage2 f τ u = f (u + (τ / 2) • rk3Stage1 f u) := rfl

/-- Third stage slope `k_3 = f(u - τ k_1 + 2 τ k_2)` of the classical RK3 scheme
(`chapter03.tex`, line 33). -/
@[expose] def rk3Stage3 (f : E → E) (τ : ℝ) (u : E) : E :=
  f (u - τ • rk3Stage1 f u + (2 * τ) • rk3Stage2 f τ u)

/-- Evaluation of `rk3Stage3`. -/
@[simp] lemma rk3Stage3_apply (f : E → E) (τ : ℝ) (u : E) :
    rk3Stage3 f τ u = f (u - τ • rk3Stage1 f u + (2 * τ) • rk3Stage2 f τ u) := rfl

/-- One-step update `u_{n+1} = u + (τ / 6)(k_1 + 4 k_2 + k_3)` of the classical RK3 scheme
(`\ref{RK3}`, `chapter03.tex`, line 34). -/
@[expose] def kuttaRK3Step (f : E → E) (τ : ℝ) (u : E) : E :=
  u + (τ / 6) • (rk3Stage1 f u + (4 : ℝ) • rk3Stage2 f τ u + rk3Stage3 f τ u)

/-- Evaluation of `kuttaRK3Step`. -/
@[simp] lemma kuttaRK3Step_apply (f : E → E) (τ : ℝ) (u : E) :
    kuttaRK3Step f τ u =
      u + (τ / 6) • (rk3Stage1 f u + (4 : ℝ) • rk3Stage2 f τ u + rk3Stage3 f τ u) := rfl

/-- The explicit RK3 stage values form a `ButcherTableau.IsStageSolution` for `kuttaRK3Tableau`. -/
theorem kuttaRK3Tableau_isStageSolution (f : E → E) (τ : ℝ) (u : E) :
    kuttaRK3Tableau.IsStageSolution f τ u
      ![u, u + (τ / 2) • rk3Stage1 f u, u - τ • rk3Stage1 f u + (2 * τ) • rk3Stage2 f τ u] := by
  rw [ButcherTableau.isStageSolution_iff_forall]; intro i; rw [Fin.sum_univ_three]
  fin_cases i <;> simp [kuttaRK3Tableau, rk3Stage1, rk3Stage2] <;> module

/-- `kuttaRK3Step` coincides with the Butcher tableau readout `kuttaRK3Tableau.stageOut`. -/
theorem kuttaRK3Step_eq_stageOut (f : E → E) (τ : ℝ) (u : E) :
    kuttaRK3Step f τ u =
      kuttaRK3Tableau.stageOut f τ u
        ![u, u + (τ / 2) • rk3Stage1 f u, u - τ • rk3Stage1 f u + (2 * τ) • rk3Stage2 f τ u] := by
  rw [kuttaRK3Step_apply, ButcherTableau.stageOut_apply, Fin.sum_univ_three]
  simp [kuttaRK3Tableau, rk3Stage1, rk3Stage2, rk3Stage3]; module

/-! #### Order-4 Elementary Differentials and Principal Error (`chapter03.tex`, lines 198–233) -/

/-- First order-4 elementary differential `T_1 = f'''(u)(f(u), f(u), f(u))`
(`chapter03.tex`, line 218). -/
@[expose] def elemDiffT1 (f : E → E) (u : E) : E := fDeriv3 f u (f u) (f u) (f u)

/-- Second order-4 elementary differential `T_2 = f''(u)(f'(u) f(u), f(u))`
(`chapter03.tex`, line 220). -/
@[expose] def elemDiffT2 (f : E → E) (u : E) : E := fDeriv2 f u (fDeriv1 f u (f u)) (f u)

/-- Third order-4 elementary differential `T_3 = f'(u)(f''(u)(f(u), f(u)))`
(`chapter03.tex`, line 222). -/
@[expose] def elemDiffT3 (f : E → E) (u : E) : E := fDeriv1 f u (fDeriv2 f u (f u) (f u))

/-- Fourth order-4 elementary differential `T_4 = f'(u)(f'(u)(f'(u) f(u)))`
(`chapter03.tex`, line 224). -/
@[expose] def elemDiffT4 (f : E → E) (u : E) : E := fDeriv1 f u (fDeriv1 f u (fDeriv1 f u (f u)))

/-- Decomposition of the 4th-order autonomous jet `u^{(4)} = T_1 + 3 T_2 + T_3 + T_4`
(`chapter03.tex`, lines 117, 218–224). -/
theorem autonomousJet_four_eq_elemDiff {f : E → E} (hf : ContDiff ℝ 3 f) (u : E) :
    ODE.autonomousJet f 4 u =
      elemDiffT1 f u + (3 : ℝ) • elemDiffT2 f u + elemDiffT3 f u + elemDiffT4 f u := by
  rw [autonomousJet_four_expanded hf u,
    fDeriv2_symm (hf.of_le (by norm_num)).contDiffAt (f u) (fDeriv1 f u (f u))]
  rfl

/-- Fourth-order Taylor expansion of the classical RK3 numerical step (`\ref{RK3FourthOrderTerm}`,
`chapter03.tex`, lines 198–200). -/
@[expose] def kuttaRK3Taylor4 (f : E → E) (u : E) (τ : ℝ) : E :=
  u + τ • f u + (τ ^ 2 / 2) • fDeriv1 f u (f u) +
    (τ ^ 3 / 6) • (fDeriv2 f u (f u) (f u) + fDeriv1 f u (fDeriv1 f u (f u))) +
    τ ^ 4 • ((1 / 24 : ℝ) • elemDiffT1 f u + (1 / 6 : ℝ) • elemDiffT2 f u +
      (1 / 24 : ℝ) • elemDiffT3 f u)

/-- Principal local truncation error `τ^4 (-(1/24) T_2 + (1/24) T_4)` of the classical RK3 scheme
(`\ref{localError}`, `chapter03.tex`, line 233). -/
@[expose] def kuttaRK3PrincipalLocalError (f : E → E) (u : E) (τ : ℝ) : E :=
  τ ^ 4 • (-(1 / 24 : ℝ) • elemDiffT2 f u + (1 / 24 : ℝ) • elemDiffT4 f u)

/-- Exact algebraic cancellation up to order 3 between the 4th-order autonomous Taylor step and
`kuttaRK3Taylor4`, leaving `kuttaRK3PrincipalLocalError` (`chapter03.tex`, lines 211–233). -/
theorem autonomousTaylorStep4_sub_kuttaRK3Taylor4 {f : E → E} (hf : ContDiff ℝ 3 f)
    (u : E) (τ : ℝ) :
    ODE.autonomousTaylorStep f 4 u τ - kuttaRK3Taylor4 f u τ =
      kuttaRK3PrincipalLocalError f u τ := by
  have hf2 : ContDiff ℝ 2 f := hf.of_le (by norm_num)
  rw [ODE.autonomousTaylorStep4, autonomousJet_one_eq, autonomousJet_two_eq, autonomousJet_one_eq,
    autonomousJet_three_expanded hf2, autonomousJet_four_eq_elemDiff hf]
  simp only [kuttaRK3Taylor4, kuttaRK3PrincipalLocalError]
  module

/-! #### Quantitative Stage and Local Error Bounds (`chapter03.tex`, lines 167–234) -/

/-- Third-order Taylor expansion of stage `k_2` (`chapter03.tex`, line 169). -/
@[expose] def rk3Stage2Taylor3 (f : E → E) (u : E) (τ : ℝ) : E :=
  f u + (τ / 2) • fDeriv1 f u (f u) + (τ ^ 2 / 8) • fDeriv2 f u (f u) (f u) +
    (τ ^ 3 / 48) • fDeriv3 f u (f u) (f u) (f u)

/-- Third-order Taylor expansion of stage `k_3` (`chapter03.tex`, line 189). -/
@[expose] def rk3Stage3Taylor3 (f : E → E) (u : E) (τ : ℝ) : E :=
  f u + τ • fDeriv1 f u (f u) +
    τ ^ 2 • (fDeriv1 f u (fDeriv1 f u (f u)) + (1 / 2 : ℝ) • fDeriv2 f u (f u) (f u)) +
    τ ^ 3 • ((1 / 4 : ℝ) • fDeriv1 f u (fDeriv2 f u (f u) (f u)) +
      fDeriv2 f u (fDeriv1 f u (f u)) (f u) +
      (1 / 6 : ℝ) • fDeriv3 f u (f u) (f u) (f u))

private lemma kuttaRK3Taylor4_eq_stageTaylor3 (f : E → E) (u : E) (τ : ℝ) :
    u + (τ / 6) • (rk3Stage1 f u + (4 : ℝ) • rk3Stage2Taylor3 f u τ +
      rk3Stage3Taylor3 f u τ) = kuttaRK3Taylor4 f u τ := by
  simp only [rk3Stage1_apply, rk3Stage2Taylor3, rk3Stage3Taylor3, kuttaRK3Taylor4,
    elemDiffT1, elemDiffT2, elemDiffT3]
  module

private lemma norm_fDeriv1_le {f : E → E} {u v : E} {M₁ : ℝ} (h : ‖fTensor f 1 u‖ ≤ M₁) :
    ‖fDeriv1 f u v‖ ≤ M₁ * ‖v‖ := by
  refine ((fTensor f 1 u).le_opNorm ![v]).trans ?_
  simp only [Fin.prod_univ_one, Matrix.cons_val_zero]; gcongr

private lemma norm_fDeriv2_le {f : E → E} {u v w : E} {M₂ : ℝ} (h : ‖fTensor f 2 u‖ ≤ M₂) :
    ‖fDeriv2 f u v w‖ ≤ M₂ * ‖v‖ * ‖w‖ := by
  refine ((fTensor f 2 u).le_opNorm ![v, w]).trans ?_
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, ← mul_assoc]; gcongr

private lemma norm_fDeriv3_le {f : E → E} {u v w z : E} {M₃ : ℝ} (h : ‖fTensor f 3 u‖ ≤ M₃) :
    ‖fDeriv3 f u v w z‖ ≤ M₃ * ‖v‖ * ‖w‖ * ‖z‖ := by
  refine ((fTensor f 3 u).le_opNorm ![v, w, z]).trans ?_
  simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h (norm_nonneg v)) (norm_nonneg w)) (norm_nonneg z)

private lemma norm_fDeriv2_diff_le {f : E → E} {u δ Δ : E} {M₂ : ℝ}
    (hM₂ : ‖fTensor f 2 u‖ ≤ M₂) :
    ‖fDeriv2 f u δ δ - fDeriv2 f u Δ Δ‖ ≤ 2 * M₂ * max ‖δ‖ ‖Δ‖ * ‖δ - Δ‖ := by
  have hvec (x : E) : (![x, x] : Fin 2 → E) = fun _ ↦ x := by funext i; fin_cases i <;> rfl
  have hm := (fTensor f 2 u).norm_image_sub_le (fun _ ↦ δ) (fun _ ↦ Δ)
  have hpi : ‖(fun _ : Fin 2 ↦ δ) - (fun _ : Fin 2 ↦ Δ)‖ = ‖δ - Δ‖ := pi_norm_const (δ - Δ)
  simp only [Fintype.card_fin, Nat.cast_ofNat, Nat.reduceSub, pow_one, hpi, pi_norm_const] at hm
  rw [fDeriv2_apply, fDeriv2_apply, hvec, hvec]
  have hnn : 0 ≤ 2 * max ‖δ‖ ‖Δ‖ * ‖δ - Δ‖ := by positivity
  exact hm.trans (by nlinarith)

private lemma norm_fDeriv3_diff_le {f : E → E} {u δ Δ : E} {M₃ : ℝ}
    (hM₃ : ‖fTensor f 3 u‖ ≤ M₃) :
    ‖fDeriv3 f u δ δ δ - fDeriv3 f u Δ Δ Δ‖ ≤ 3 * M₃ * max ‖δ‖ ‖Δ‖ ^ 2 * ‖δ - Δ‖ := by
  have hvec (x : E) : (![x, x, x] : Fin 3 → E) = fun _ ↦ x := by funext i; fin_cases i <;> rfl
  have hm := (fTensor f 3 u).norm_image_sub_le (fun _ ↦ δ) (fun _ ↦ Δ)
  have hpi : ‖(fun _ : Fin 3 ↦ δ) - (fun _ : Fin 3 ↦ Δ)‖ = ‖δ - Δ‖ := pi_norm_const (δ - Δ)
  simp only [Fintype.card_fin, Nat.cast_ofNat, Nat.reduceSub, hpi, pi_norm_const] at hm
  rw [fDeriv3_apply, fDeriv3_apply, hvec, hvec]
  have hnn : 0 ≤ 3 * max ‖δ‖ ‖Δ‖ ^ 2 * ‖δ - Δ‖ := by positivity
  exact hm.trans (by nlinarith)

private lemma iteratedDeriv_line_comp :
    ∀ (k : ℕ) {f : E → E}, ContDiff ℝ (k : ℕ∞ω) f → ∀ (u δ : E) (s : ℝ),
      iteratedDeriv k (fun t ↦ f (u + t • δ)) s = fTensor f k (u + s • δ) (fun _ ↦ δ)
  | 0, _, _, _, _, _ => rfl
  | k + 1, f, hf, u, δ, s => by
    have hfk : ContDiff ℝ (k : ℕ∞ω) f := hf.of_le (by norm_cast; omega)
    have heq : iteratedDeriv k (fun t ↦ f (u + t • δ)) =
        fun t ↦ fTensor f k (u + t • δ) (fun _ ↦ δ) :=
      funext (iteratedDeriv_line_comp k hfk u δ)
    rw [iteratedDeriv_succ, heq]
    let G : E → E := fun y ↦ fTensor f k y (fun _ : Fin k ↦ δ)
    have hdG : DifferentiableAt ℝ G (u + s • δ) :=
      differentiableAt_fTensor_comp hf (fun _ ↦ differentiableAt_const _)
    have hγ : HasDerivAt (fun t : ℝ ↦ u + t • δ) δ s := by
      simpa using ((hasDerivAt_id s).smul_const δ).const_add u
    have hcomp := hdG.hasFDerivAt.comp_hasDerivAt s hγ
    have hzero : ∀ i : Fin k, fTensor f k (u + s • δ)
        (Function.update (fun _ : Fin k ↦ δ) i (fderiv ℝ (fun _ : E ↦ δ) (u + s • δ) δ)) = 0 :=
      fun i ↦ (fTensor f k (u + s • δ)).map_coord_zero i (by simp)
    rw [show deriv (fun t : ℝ ↦ G (u + t • δ)) s = deriv (G ∘ fun t : ℝ ↦ u + t • δ) s from rfl,
      hcomp.deriv, fderiv_fTensor_comp_apply hf (fun _ ↦ differentiableAt_const _) δ]
    simp only [hzero, Finset.sum_const_zero, add_zero]
    congr 1; funext i; refine Fin.cases rfl (fun _ ↦ rfl) i

private lemma norm_f_add_sub_taylor3_le {f : E → E} (hf : ContDiff ℝ 4 f) {u δ : E} {M₄ : ℝ}
    (hM₄ : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖fTensor f 4 (u + s • δ)‖ ≤ M₄) :
    ‖f (u + δ) - (f u + fDeriv1 f u δ + (1 / 2 : ℝ) • fDeriv2 f u δ δ +
      (1 / 6 : ℝ) • fDeriv3 f u δ δ δ)‖ ≤ M₄ * ‖δ‖ ^ 4 / 6 := by
  let g : ℝ → E := fun t ↦ f (u + t • δ)
  have hg : ContDiff ℝ 4 g :=
    hf.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hrem := taylor_mean_remainder_bound (f := g) (a := 0) (b := 1) (x := 1) (n := 3)
    (C := M₄ * ‖δ‖ ^ 4) (hg.contDiffOn.of_le (by norm_num)) ⟨zero_le_one, le_rfl⟩ ?_
  · have hg1 : g 1 = f (u + δ) := by simp [g]
    have htay : taylorWithinEval g 3 (Set.Icc 0 1) 0 1 =
        f u + fDeriv1 f u δ + (1 / 2 : ℝ) • fDeriv2 f u δ δ +
          (1 / 6 : ℝ) • fDeriv3 f u δ δ δ := by
      rw [taylor_within_apply]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        sub_zero, one_pow, one_div]
      have hit : ∀ k ≤ 3, iteratedDerivWithin k g (Set.Icc 0 1) 0 =
          fTensor f k u (fun _ ↦ δ) := fun k hk ↦ by
        rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
          (hg.contDiffAt.of_le (by norm_cast; omega)) (Set.left_mem_Icc.mpr zero_le_one),
          iteratedDeriv_line_comp k (hf.of_le (by norm_cast; omega)) u δ 0]
        simp [fTensor_def]
      rw [hit 0 (by norm_num), hit 1 (by norm_num), hit 2 (by norm_num), hit 3 (by norm_num)]
      have h1eq : (fTensor f 1 u fun _ ↦ δ) = fDeriv1 f u δ :=
        congrArg (fTensor f 1 u) (by funext i; fin_cases i; rfl)
      have h2eq : (fTensor f 2 u fun _ ↦ δ) = fDeriv2 f u δ δ :=
        congrArg (fTensor f 2 u) (by funext i; fin_cases i <;> rfl)
      have h3eq : (fTensor f 3 u fun _ ↦ δ) = fDeriv3 f u δ δ δ :=
        congrArg (fTensor f 3 u) (by funext i; fin_cases i <;> rfl)
      rw [fTensor_zero_apply, h1eq, h2eq, h3eq]; norm_num [Nat.factorial]
    rw [hg1, htay] at hrem; simpa [Nat.factorial] using hrem
  · intro s hs
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
      (hg.contDiffAt.of_le (by norm_num)) hs, iteratedDeriv_line_comp 4 hf u δ s]
    refine ((fTensor f 4 (u + s • δ)).le_opNorm _).trans ?_
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact mul_le_mul_of_nonneg_right (hM₄ s hs) (by positivity)

private lemma segment_mem_convex {U : Set E} (hU : Convex ℝ U) {u δ : E}
    (hu : u ∈ U) (huδ : u + δ ∈ U) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) : u + s • δ ∈ U := by
  simpa [add_sub_cancel_left] using hU.add_smul_sub_mem hu huδ hs

private lemma mul_sq_le {M x B : ℝ} (hM : 0 ≤ M) (hx : 0 ≤ x) (hxB : x ≤ B) :
    M * x * x ≤ M * B ^ 2 := by
  have := mul_le_mul_of_nonneg_left hxB (mul_nonneg hM hx)
  have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hxB hM) (hx.trans hxB)
  linarith [show M * B * B = M * B ^ 2 by ring]

private lemma mul_cube_le {M x B : ℝ} (hM : 0 ≤ M) (hx : 0 ≤ x) (hxB : x ≤ B) :
    M * x * x * x ≤ M * B ^ 3 := by
  have := mul_le_mul_of_nonneg_right (mul_sq_le hM hx hxB) hx
  have := mul_le_mul_of_nonneg_left hxB (mul_nonneg hM (sq_nonneg B))
  linarith [show M * B ^ 2 * B = M * B ^ 3 by ring]

/-- `O(|τ|^4)` Taylor remainder bound for stage `k_2` on a convex set `U`
(`chapter03.tex`, line 169). -/
theorem norm_rk3Stage2_sub_taylor3_le {f : E → E} (hf : ContDiff ℝ 4 f) {U : Set E}
    (hU : Convex ℝ U) {M₀ M₄ : ℝ} (hM₀ : ∀ y ∈ U, ‖f y‖ ≤ M₀)
    (hM₄ : ∀ y ∈ U, ‖fTensor f 4 y‖ ≤ M₄) {u : E} {τ : ℝ}
    (hu : u ∈ U) (hu2 : u + (τ / 2) • rk3Stage1 f u ∈ U) :
    ‖rk3Stage2 f τ u - rk3Stage2Taylor3 f u τ‖ ≤ (M₄ * M₀ ^ 4 / 96) * |τ| ^ 4 := by
  have hM₀_nn : 0 ≤ M₀ := (norm_nonneg _).trans (hM₀ u hu)
  have hM₄_nn : 0 ≤ M₄ := (norm_nonneg _).trans (hM₄ u hu)
  let δ : E := (τ / 2) • f u
  have c2 : (1 / 2 : ℝ) • ((τ / 2) • ((τ / 2) • fDeriv2 f u (f u) (f u))) =
      (τ ^ 2 / 8) • fDeriv2 f u (f u) (f u) := by rw [smul_smul, smul_smul]; congr 1; ring
  have c3 : (1 / 6 : ℝ) • ((τ / 2) • ((τ / 2) • ((τ / 2) • fDeriv3 f u (f u) (f u) (f u)))) =
      (τ ^ 3 / 48) • fDeriv3 f u (f u) (f u) (f u) := by
    rw [smul_smul, smul_smul, smul_smul]; congr 1; ring
  have heq : f u + fDeriv1 f u δ + (1 / 2 : ℝ) • fDeriv2 f u δ δ +
      (1 / 6 : ℝ) • fDeriv3 f u δ δ δ = rk3Stage2Taylor3 f u τ := by
    simp only [δ, rk3Stage2Taylor3, fDeriv1_smul, fDeriv2_smul_left, fDeriv2_smul_right,
      fDeriv3_smul_left, fDeriv3_smul_mid, fDeriv3_smul_right, c2, c3]
  have hrem := norm_f_add_sub_taylor3_le hf (u := u) (δ := δ) (M₄ := M₄) fun s hs ↦
    hM₄ _ (segment_mem_convex hU hu hu2 hs)
  rw [heq] at hrem
  have hδ : ‖δ‖ ≤ |τ| / 2 * M₀ := by
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_two]
    exact mul_le_mul_of_nonneg_left (hM₀ u hu) (by positivity)
  rw [rk3Stage2_apply, rk3Stage1_apply]
  have h1 := hrem.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hδ 4) hM₄_nn) (by norm_num))
  linarith [show M₄ * (|τ| / 2 * M₀) ^ 4 / 6 = (M₄ * M₀ ^ 4 / 96) * |τ| ^ 4 by ring]

/-- `O(|τ|^4)` Taylor remainder bound for stage `k_3` on a convex set `U`
(`chapter03.tex`, lines 173–190). -/
theorem norm_rk3Stage3_sub_taylor3_le {f : E → E} (hf : ContDiff ℝ 4 f) {U : Set E}
    (hU : Convex ℝ U) {M₀ M₁ M₂ M₃ M₄ : ℝ}
    (hM₀ : ∀ y ∈ U, ‖f y‖ ≤ M₀) (hM₁ : ∀ y ∈ U, ‖fTensor f 1 y‖ ≤ M₁)
    (hM₂ : ∀ y ∈ U, ‖fTensor f 2 y‖ ≤ M₂) (hM₃ : ∀ y ∈ U, ‖fTensor f 3 y‖ ≤ M₃)
    (hM₄ : ∀ y ∈ U, ‖fTensor f 4 y‖ ≤ M₄) :
    ∃ C ≥ 0, ∀ {u : E} {τ : ℝ},
      u ∈ U → u + (τ / 2) • rk3Stage1 f u ∈ U →
        u - τ • rk3Stage1 f u + (2 * τ) • rk3Stage2 f τ u ∈ U → |τ| ≤ 1 →
          ‖rk3Stage3 f τ u - rk3Stage3Taylor3 f u τ‖ ≤ C * |τ| ^ 4 := by
  let C₂ : ℝ := M₄ * M₀ ^ 4 / 96; let Ce : ℝ := M₃ * M₀ ^ 3 / 24 + 2 * C₂
  let Cbc : ℝ := M₁ * M₀ + M₂ * M₀ ^ 2 / 4; let CΔ : ℝ := M₀ + Cbc; let Cδ : ℝ := CΔ + Ce
  let C_tay : ℝ := M₄ * Cδ ^ 4 / 6
  let C_pert : ℝ := (M₁ + M₂ * max Cδ CΔ + M₃ * max Cδ CΔ ^ 2 / 2) * Ce
  let C_quad : ℝ := M₂ * (M₀ * (M₂ * M₀ ^ 2 / 4) + (M₁ * M₀) ^ 2 / 2 +
    (M₁ * M₀) * (M₂ * M₀ ^ 2 / 4) + (M₂ * M₀ ^ 2 / 4) ^ 2 / 2) + M₃ * max CΔ M₀ ^ 2 * Cbc / 2
  refine ⟨max 0 (C_tay + C_pert + C_quad), le_max_left 0 _, ?_⟩
  intro u τ hu hu2 hu3 hτ
  have h0 : 0 ≤ M₀ := (norm_nonneg _).trans (hM₀ u hu)
  have h1 : 0 ≤ M₁ := (norm_nonneg _).trans (hM₁ u hu)
  have h2 : 0 ≤ M₂ := (norm_nonneg _).trans (hM₂ u hu)
  have h3 : 0 ≤ M₃ := (norm_nonneg _).trans (hM₃ u hu)
  have h4 : 0 ≤ M₄ := (norm_nonneg _).trans (hM₄ u hu)
  have hτ_nn : 0 ≤ |τ| := abs_nonneg τ
  have hpow4 : ∀ m ≥ 4, |τ| ^ m ≤ |τ| ^ 4 := fun m hm ↦ pow_le_pow_of_le_one hτ_nn hτ hm
  let a : E := τ • f u; let b : E := τ ^ 2 • fDeriv1 f u (f u)
  let c : E := (τ ^ 3 / 4) • fDeriv2 f u (f u) (f u); let Δ : E := a + b + c
  let e₂ : E := rk3Stage2 f τ u - rk3Stage2Taylor3 f u τ
  let eδ : E := (τ ^ 4 / 24) • fDeriv3 f u (f u) (f u) (f u) + (2 * τ) • e₂
  let δ : E := -τ • rk3Stage1 f u + (2 * τ) • rk3Stage2 f τ u
  have hδ_eq : δ = Δ + eδ := by
    have he2 : rk3Stage2 f τ u = rk3Stage2Taylor3 f u τ + e₂ := (add_sub_cancel _ _).symm
    simp only [δ, Δ, a, b, c, eδ, he2, rk3Stage1_apply, rk3Stage2Taylor3]; module
  have ha_norm : ‖a‖ ≤ M₀ * |τ| := by
    rw [norm_smul, Real.norm_eq_abs, mul_comm]; exact mul_le_mul_of_nonneg_right (hM₀ u hu) hτ_nn
  have hb_norm : ‖b‖ ≤ M₁ * M₀ * |τ| ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_pow, mul_comm]
    exact mul_le_mul_of_nonneg_right
      ((norm_fDeriv1_le (hM₁ u hu)).trans (mul_le_mul_of_nonneg_left (hM₀ u hu) h1)) (by positivity)
  have hc_norm : ‖c‖ ≤ (M₂ * M₀ ^ 2 / 4) * |τ| ^ 3 := by
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have hf2 : ‖fDeriv2 f u (f u) (f u)‖ ≤ M₂ * M₀ ^ 2 :=
      (norm_fDeriv2_le (hM₂ u hu)).trans (mul_sq_le h2 (norm_nonneg _) (hM₀ u hu))
    exact (mul_le_mul_of_nonneg_left hf2 (by positivity)).trans
      (by linarith [show |τ| ^ 3 / 4 * (M₂ * M₀ ^ 2) = (M₂ * M₀ ^ 2 / 4) * |τ| ^ 3 by ring])
  have hbc_norm : ‖b + c‖ ≤ Cbc * |τ| ^ 2 := by
    have hpow3 : |τ| ^ 3 ≤ |τ| ^ 2 := pow_le_pow_of_le_one hτ_nn hτ (by norm_num)
    have hsum := (norm_add_le b c).trans (add_le_add hb_norm
      (hc_norm.trans (mul_le_mul_of_nonneg_left hpow3 (by positivity))))
    dsimp only [Cbc]; linarith
  have hΔ_norm : ‖Δ‖ ≤ CΔ * |τ| := by
    have hpow2 : |τ| ^ 2 ≤ |τ| := by simpa using pow_le_pow_of_le_one hτ_nn hτ (by norm_num : 1 ≤ 2)
    have hsum := (norm_add_le a (b + c)).trans (add_le_add ha_norm
      (hbc_norm.trans (mul_le_mul_of_nonneg_left hpow2 (by dsimp only [Cbc]; positivity))))
    rw [← add_assoc] at hsum; dsimp only [CΔ]; linarith
  have he2_norm : ‖e₂‖ ≤ C₂ * |τ| ^ 4 := norm_rk3Stage2_sub_taylor3_le hf hU hM₀ hM₄ hu hu2
  have heδ_norm : ‖eδ‖ ≤ Ce * |τ| ^ 4 := by
    have hf3 : ‖fDeriv3 f u (f u) (f u) (f u)‖ ≤ M₃ * M₀ ^ 3 :=
      (norm_fDeriv3_le (hM₃ u hu)).trans (mul_cube_le h3 (norm_nonneg _) (hM₀ u hu))
    have hpow5 : |τ| ^ 5 ≤ |τ| ^ 4 := hpow4 5 (by norm_num)
    have htri : ‖(τ ^ 4 / 24) • fDeriv3 f u (f u) (f u) (f u) + (2 * τ) • e₂‖ ≤
        |τ| ^ 4 / 24 * ‖fDeriv3 f u (f u) (f u) (f u)‖ + 2 * |τ| * ‖e₂‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_pow,
        abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 24), abs_two]
    have hb1 : |τ| ^ 4 / 24 * ‖fDeriv3 f u (f u) (f u) (f u)‖ ≤ |τ| ^ 4 / 24 * (M₃ * M₀ ^ 3) := by
      gcongr
    have hb2 : 2 * |τ| * ‖e₂‖ ≤ 2 * C₂ * |τ| ^ 4 := by
      have : 2 * |τ| * ‖e₂‖ ≤ 2 * |τ| * (C₂ * |τ| ^ 4) := by gcongr
      have : 2 * C₂ * |τ| ^ 5 ≤ 2 * C₂ * |τ| ^ 4 :=
        mul_le_mul_of_nonneg_left hpow5 (by dsimp only [C₂]; positivity)
      linarith [show 2 * |τ| * (C₂ * |τ| ^ 4) = 2 * C₂ * |τ| ^ 5 by ring]
    dsimp only [Ce]; linarith
  have hδ_norm : ‖δ‖ ≤ Cδ * |τ| := by
    have hpow4_1 : |τ| ^ 4 ≤ |τ| := by
      simpa using pow_le_pow_of_le_one hτ_nn hτ (by norm_num : 1 ≤ 4)
    have hsum := (norm_add_le Δ eδ).trans (add_le_add hΔ_norm
      (heδ_norm.trans (mul_le_mul_of_nonneg_left hpow4_1 (by dsimp only [Ce, C₂]; positivity))))
    rw [hδ_eq]; dsimp only [Cδ]; linarith
  let P : E → E := fun x ↦
    f u + fDeriv1 f u x + (1 / 2 : ℝ) • fDeriv2 f u x x + (1 / 6 : ℝ) • fDeriv3 f u x x x
  have h1_bound : ‖rk3Stage3 f τ u - P δ‖ ≤ C_tay * |τ| ^ 4 := by
    have huδ : u + δ ∈ U := by convert hu3 using 1; dsimp only [δ]; module
    have hst : rk3Stage3 f τ u = f (u + δ) := by
      rw [rk3Stage3_apply]; congr 1; dsimp only [δ]; module
    have hrem := norm_f_add_sub_taylor3_le hf (u := u) (δ := δ) (M₄ := M₄) fun s hs ↦
      hM₄ _ (segment_mem_convex hU hu huδ hs)
    rw [hst]
    have hmul : M₄ * ‖δ‖ ^ 4 / 6 ≤ C_tay * |τ| ^ 4 := by
      have : M₄ * ‖δ‖ ^ 4 / 6 ≤ M₄ * (Cδ * |τ|) ^ 4 / 6 := by gcongr
      linarith [show M₄ * (Cδ * |τ|) ^ 4 / 6 = C_tay * |τ| ^ 4 by dsimp only [C_tay]; ring]
    exact hrem.trans hmul
  have h2_bound : ‖P δ - P Δ‖ ≤ C_pert * |τ| ^ 4 := by
    have hδ1 : ‖δ‖ ≤ max Cδ CΔ := hδ_norm.trans
      ((mul_le_of_le_one_right (by dsimp only [Cδ, CΔ, Ce, Cbc]; positivity) hτ).trans
        (le_max_left _ _))
    have hΔ1 : ‖Δ‖ ≤ max Cδ CΔ := hΔ_norm.trans
      ((mul_le_of_le_one_right (by dsimp only [CΔ, Cbc]; positivity) hτ).trans (le_max_right _ _))
    have hm1 : max ‖δ‖ ‖Δ‖ ≤ max Cδ CΔ := max_le hδ1 hΔ1
    have hδΔ : δ - Δ = eδ := by rw [hδ_eq, add_sub_cancel_left]
    have hd1 : ‖fDeriv1 f u δ - fDeriv1 f u Δ‖ ≤ M₁ * Ce * |τ| ^ 4 := by
      rw [← fDeriv1_sub, hδΔ]; exact (norm_fDeriv1_le (hM₁ u hu)).trans (by nlinarith)
    have hd2 : ‖fDeriv2 f u δ δ - fDeriv2 f u Δ Δ‖ ≤ 2 * M₂ * max Cδ CΔ * Ce * |τ| ^ 4 := by
      refine (norm_fDeriv2_diff_le (hM₂ u hu)).trans ?_; rw [hδΔ]
      have : 2 * M₂ * max ‖δ‖ ‖Δ‖ * ‖eδ‖ ≤ 2 * M₂ * max Cδ CΔ * (Ce * |τ| ^ 4) := by gcongr
      linarith [show 2 * M₂ * max Cδ CΔ * (Ce * |τ| ^ 4) =
        2 * M₂ * max Cδ CΔ * Ce * |τ| ^ 4 by ring]
    have hd3 : ‖fDeriv3 f u δ δ δ - fDeriv3 f u Δ Δ Δ‖ ≤
        3 * M₃ * max Cδ CΔ ^ 2 * Ce * |τ| ^ 4 := by
      refine (norm_fDeriv3_diff_le (hM₃ u hu)).trans ?_; rw [hδΔ]
      have : 3 * M₃ * max ‖δ‖ ‖Δ‖ ^ 2 * ‖eδ‖ ≤ 3 * M₃ * max Cδ CΔ ^ 2 * (Ce * |τ| ^ 4) := by gcongr
      linarith [show 3 * M₃ * max Cδ CΔ ^ 2 * (Ce * |τ| ^ 4) =
        3 * M₃ * max Cδ CΔ ^ 2 * Ce * |τ| ^ 4 by ring]
    have hsplit : P δ - P Δ = (fDeriv1 f u δ - fDeriv1 f u Δ) +
        (1 / 2 : ℝ) • (fDeriv2 f u δ δ - fDeriv2 f u Δ Δ) +
        (1 / 6 : ℝ) • (fDeriv3 f u δ δ δ - fDeriv3 f u Δ Δ Δ) := by simp only [P]; module
    have htri : ‖P δ - P Δ‖ ≤ ‖fDeriv1 f u δ - fDeriv1 f u Δ‖ +
        (1 / 2 : ℝ) * ‖fDeriv2 f u δ δ - fDeriv2 f u Δ Δ‖ +
        (1 / 6 : ℝ) * ‖fDeriv3 f u δ δ δ - fDeriv3 f u Δ Δ Δ‖ := by
      rw [hsplit]
      refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
        (add_le_add le_rfl ?_)) ?_) <;>
        (rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)])
    dsimp only [C_pert]; linarith
  have h3_bound : ‖P Δ - rk3Stage3Taylor3 f u τ‖ ≤ C_quad * |τ| ^ 4 := by
    have hf2c : ContDiffAt ℝ 2 f u := (hf.of_le (by norm_num)).contDiffAt
    have hf2_exp : fDeriv2 f u Δ Δ = fDeriv2 f u a a + (2 : ℝ) • fDeriv2 f u b a +
        ((2 : ℝ) • fDeriv2 f u a c + fDeriv2 f u b b +
          (2 : ℝ) • fDeriv2 f u b c + fDeriv2 f u c c) := by
      simp only [Δ, fDeriv2_add_left, fDeriv2_add_right]
      rw [fDeriv2_symm hf2c a b, fDeriv2_symm hf2c c a, fDeriv2_symm hf2c c b]; module
    have hlow : f u + fDeriv1 f u Δ + (1 / 2 : ℝ) • (fDeriv2 f u a a + (2 : ℝ) • fDeriv2 f u b a) +
        (1 / 6 : ℝ) • fDeriv3 f u a a a = rk3Stage3Taylor3 f u τ := by
      simp only [Δ, a, b, c, rk3Stage3Taylor3, fDeriv1_add, fDeriv1_smul, fDeriv2_smul_left,
        fDeriv2_smul_right, fDeriv3_smul_left, fDeriv3_smul_mid, fDeriv3_smul_right,
        smul_smul, smul_add]
      have c3 : (1 / 2 : ℝ) * (2 * (τ * τ ^ 2)) = τ ^ 3 := by ring
      have c4 : (1 / 2 : ℝ) * (τ * τ) = τ ^ 2 / 2 := by ring
      have c5 : (1 / 6 : ℝ) * (τ * (τ * τ)) = τ ^ 3 / 6 := by ring
      rw [c3, c4, c5]; module
    have hdiff : P Δ - rk3Stage3Taylor3 f u τ = (1 / 2 : ℝ) • ((2 : ℝ) • fDeriv2 f u a c +
        fDeriv2 f u b b + (2 : ℝ) • fDeriv2 f u b c + fDeriv2 f u c c) +
        (1 / 6 : ℝ) • (fDeriv3 f u Δ Δ Δ - fDeriv3 f u a a a) := by
      rw [← hlow]; simp only [P, hf2_exp]; module
    have hrem2 : ‖(2 : ℝ) • fDeriv2 f u a c + fDeriv2 f u b b +
        (2 : ℝ) • fDeriv2 f u b c + fDeriv2 f u c c‖ ≤ 2 * M₂ * (M₀ * (M₂ * M₀ ^ 2 / 4) +
          (M₁ * M₀) ^ 2 / 2 + (M₁ * M₀) * (M₂ * M₀ ^ 2 / 4) +
          (M₂ * M₀ ^ 2 / 4) ^ 2 / 2) * |τ| ^ 4 := by
      let K : ℝ := M₂ * M₀ ^ 2 / 4
      have b_ac : ‖fDeriv2 f u a c‖ ≤ M₂ * (M₀ * K) * |τ| ^ 4 := by
        have := norm_fDeriv2_le (v := a) (w := c) (hM₂ u hu)
        have : M₂ * ‖a‖ * ‖c‖ ≤ M₂ * (M₀ * |τ|) * (K * |τ| ^ 3) := by gcongr
        linarith [show M₂ * (M₀ * |τ|) * (K * |τ| ^ 3) = M₂ * (M₀ * K) * |τ| ^ 4 by ring]
      have b_bb : ‖fDeriv2 f u b b‖ ≤ M₂ * (M₁ * M₀) ^ 2 * |τ| ^ 4 := by
        have := norm_fDeriv2_le (v := b) (w := b) (hM₂ u hu)
        have : M₂ * ‖b‖ * ‖b‖ ≤ M₂ * (M₁ * M₀ * |τ| ^ 2) * (M₁ * M₀ * |τ| ^ 2) := by gcongr
        linarith [show M₂ * (M₁ * M₀ * |τ| ^ 2) * (M₁ * M₀ * |τ| ^ 2) =
          M₂ * (M₁ * M₀) ^ 2 * |τ| ^ 4 by ring]
      have b_bc : ‖fDeriv2 f u b c‖ ≤ M₂ * ((M₁ * M₀) * K) * |τ| ^ 4 := by
        have := norm_fDeriv2_le (v := b) (w := c) (hM₂ u hu)
        have : M₂ * ‖b‖ * ‖c‖ ≤ M₂ * (M₁ * M₀ * |τ| ^ 2) * (K * |τ| ^ 3) := by gcongr
        have : M₂ * ((M₁ * M₀) * K) * |τ| ^ 5 ≤ M₂ * ((M₁ * M₀) * K) * |τ| ^ 4 :=
          mul_le_mul_of_nonneg_left (hpow4 5 (by norm_num)) (by dsimp only [K]; positivity)
        linarith [show M₂ * (M₁ * M₀ * |τ| ^ 2) * (K * |τ| ^ 3) =
          M₂ * ((M₁ * M₀) * K) * |τ| ^ 5 by ring]
      have b_cc : ‖fDeriv2 f u c c‖ ≤ M₂ * K ^ 2 * |τ| ^ 4 := by
        have := norm_fDeriv2_le (v := c) (w := c) (hM₂ u hu)
        have : M₂ * ‖c‖ * ‖c‖ ≤ M₂ * (K * |τ| ^ 3) * (K * |τ| ^ 3) := by gcongr
        have : M₂ * K ^ 2 * |τ| ^ 6 ≤ M₂ * K ^ 2 * |τ| ^ 4 :=
          mul_le_mul_of_nonneg_left (hpow4 6 (by norm_num)) (by positivity)
        linarith [show M₂ * (K * |τ| ^ 3) * (K * |τ| ^ 3) = M₂ * K ^ 2 * |τ| ^ 6 by ring]
      have htri : ‖(2 : ℝ) • fDeriv2 f u a c + fDeriv2 f u b b + (2 : ℝ) • fDeriv2 f u b c +
          fDeriv2 f u c c‖ ≤ 2 * ‖fDeriv2 f u a c‖ + ‖fDeriv2 f u b b‖ +
          2 * ‖fDeriv2 f u b c‖ + ‖fDeriv2 f u c c‖ := by
        refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
          (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ le_rfl)) ?_)) le_rfl) <;>
          (rw [norm_smul, Real.norm_eq_abs, abs_two])
      dsimp only [K] at b_ac b_bc b_cc; linarith
    have hrem3 : ‖fDeriv3 f u Δ Δ Δ - fDeriv3 f u a a a‖ ≤
        3 * M₃ * max CΔ M₀ ^ 2 * Cbc * |τ| ^ 4 := by
      refine (norm_fDeriv3_diff_le (hM₃ u hu)).trans ?_
      have hΔa : Δ - a = b + c := by simp only [Δ]; module
      have hm1 : max ‖Δ‖ ‖a‖ ≤ max CΔ M₀ * |τ| := max_le
        (hΔ_norm.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hτ_nn))
        (ha_norm.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hτ_nn))
      rw [hΔa]
      have : 3 * M₃ * max ‖Δ‖ ‖a‖ ^ 2 * ‖b + c‖ ≤
          3 * M₃ * (max CΔ M₀ * |τ|) ^ 2 * (Cbc * |τ| ^ 2) := by gcongr
      linarith [show 3 * M₃ * (max CΔ M₀ * |τ|) ^ 2 * (Cbc * |τ| ^ 2) =
        3 * M₃ * max CΔ M₀ ^ 2 * Cbc * |τ| ^ 4 by ring]
    rw [hdiff]; refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (by positivity), abs_of_pos (by positivity)]
    dsimp only [C_quad]; linarith
  have htot : ‖rk3Stage3 f τ u - rk3Stage3Taylor3 f u τ‖ ≤ (C_tay + C_pert + C_quad) * |τ| ^ 4 := by
    have htri : rk3Stage3 f τ u - rk3Stage3Taylor3 f u τ =
        (rk3Stage3 f τ u - P δ) + (P δ - P Δ) + (P Δ - rk3Stage3Taylor3 f u τ) := by module
    have h123 := (norm_add_le ((rk3Stage3 f τ u - P δ) + (P δ - P Δ))
      (P Δ - rk3Stage3Taylor3 f u τ)).trans
      (add_le_add (norm_add_le (rk3Stage3 f τ u - P δ) (P δ - P Δ)) le_rfl)
    rw [htri]; linarith
  exact htot.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

/-- `O(|τ|^5)` remainder bound between `kuttaRK3Step` and `kuttaRK3Taylor4` on a convex set `U`
(`chapter03.tex`, lines 192–200). -/
theorem norm_kuttaRK3Step_sub_taylor4_le {f : E → E} (hf : ContDiff ℝ 4 f) {U : Set E}
    (hU : Convex ℝ U) {M₀ M₁ M₂ M₃ M₄ : ℝ}
    (hM₀ : ∀ y ∈ U, ‖f y‖ ≤ M₀) (hM₁ : ∀ y ∈ U, ‖fTensor f 1 y‖ ≤ M₁)
    (hM₂ : ∀ y ∈ U, ‖fTensor f 2 y‖ ≤ M₂) (hM₃ : ∀ y ∈ U, ‖fTensor f 3 y‖ ≤ M₃)
    (hM₄ : ∀ y ∈ U, ‖fTensor f 4 y‖ ≤ M₄) :
    ∃ C ≥ 0, ∀ {u : E} {τ : ℝ},
      u ∈ U → u + (τ / 2) • rk3Stage1 f u ∈ U →
        u - τ • rk3Stage1 f u + (2 * τ) • rk3Stage2 f τ u ∈ U → |τ| ≤ 1 →
          ‖kuttaRK3Step f τ u - kuttaRK3Taylor4 f u τ‖ ≤ C * |τ| ^ 5 := by
  obtain ⟨C₃, hC₃, hstage3⟩ := norm_rk3Stage3_sub_taylor3_le hf hU hM₀ hM₁ hM₂ hM₃ hM₄
  let C₂ : ℝ := M₄ * M₀ ^ 4 / 96
  refine ⟨max 0 ((4 * C₂ + C₃) / 6), le_max_left 0 _, fun {u τ} hu hu2 hu3 hτ ↦ ?_⟩
  have heq : kuttaRK3Step f τ u - kuttaRK3Taylor4 f u τ =
      (τ / 6) • ((4 : ℝ) • (rk3Stage2 f τ u - rk3Stage2Taylor3 f u τ) +
        (rk3Stage3 f τ u - rk3Stage3Taylor3 f u τ)) := by
    rw [kuttaRK3Step_apply, ← kuttaRK3Taylor4_eq_stageTaylor3]; module
  rw [heq, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
  have hs2 : ‖rk3Stage2 f τ u - rk3Stage2Taylor3 f u τ‖ ≤ C₂ * |τ| ^ 4 :=
    norm_rk3Stage2_sub_taylor3_le hf hU hM₀ hM₄ hu hu2
  have hs3 := hstage3 hu hu2 hu3 hτ
  have hsum : ‖(4 : ℝ) • (rk3Stage2 f τ u - rk3Stage2Taylor3 f u τ) +
      (rk3Stage3 f τ u - rk3Stage3Taylor3 f u τ)‖ ≤ (4 * C₂ + C₃) * |τ| ^ 4 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; nlinarith
  have h1 : |τ| / 6 * ‖(4 : ℝ) • (rk3Stage2 f τ u - rk3Stage2Taylor3 f u τ) +
      (rk3Stage3 f τ u - rk3Stage3Taylor3 f u τ)‖ ≤ ((4 * C₂ + C₃) / 6) * |τ| ^ 5 := by
    have := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ |τ| / 6)
    linarith [show |τ| / 6 * ((4 * C₂ + C₃) * |τ| ^ 4) = ((4 * C₂ + C₃) / 6) * |τ| ^ 5 by ring]
  exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

private lemma norm_autonomousJet_five_le {f : E → E} (hf : ContDiff ℝ 4 f) {y : E}
    {M₀ M₁ M₂ M₃ M₄ : ℝ} (h0 : 0 ≤ M₀) (h1 : 0 ≤ M₁) (h2 : 0 ≤ M₂) (h3 : 0 ≤ M₃)
    (h4 : 0 ≤ M₄) (hM₀ : ‖f y‖ ≤ M₀) (hM₁ : ‖fTensor f 1 y‖ ≤ M₁)
    (hM₂ : ‖fTensor f 2 y‖ ≤ M₂) (hM₃ : ‖fTensor f 3 y‖ ≤ M₃) (hM₄ : ‖fTensor f 4 y‖ ≤ M₄) :
    ‖ODE.autonomousJet f 5 y‖ ≤
      M₄ * M₀ ^ 4 + 6 * M₃ * M₀ ^ 2 * (M₁ * M₀) + 3 * M₂ * (M₁ * M₀) ^ 2 +
        4 * M₂ * M₀ * (M₂ * M₀ ^ 2 + M₁ * (M₁ * M₀)) +
        M₁ * (M₃ * M₀ ^ 3 + 3 * M₂ * M₀ * (M₁ * M₀) +
          M₁ * (M₂ * M₀ ^ 2 + M₁ * (M₁ * M₀))) := by
  let B₂ : ℝ := M₁ * M₀; let B₃ : ℝ := M₂ * M₀ ^ 2 + M₁ * B₂
  let B₄ : ℝ := M₃ * M₀ ^ 3 + 3 * M₂ * M₀ * B₂ + M₁ * B₃
  have hj1 : ‖ODE.autonomousJet f 1 y‖ ≤ M₀ := by rw [autonomousJet_one_eq]; exact hM₀
  have hj2 : ‖ODE.autonomousJet f 2 y‖ ≤ B₂ := by
    rw [autonomousJet_two_eq]; exact (norm_fDeriv1_le hM₁).trans (mul_le_mul_of_nonneg_left hj1 h1)
  have hj3 : ‖ODE.autonomousJet f 3 y‖ ≤ B₃ := by
    rw [autonomousJet_three_eq (hf.of_le (by norm_num))]
    exact (norm_add_le _ _).trans (add_le_add
      ((norm_fDeriv2_le hM₂).trans (mul_sq_le h2 (norm_nonneg _) hj1))
      ((norm_fDeriv1_le hM₁).trans (mul_le_mul_of_nonneg_left hj2 h1)))
  have hj4 : ‖ODE.autonomousJet f 4 y‖ ≤ B₄ := by
    rw [autonomousJet_four_eq (hf.of_le (by norm_num))]
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · exact (norm_fDeriv3_le hM₃).trans (mul_cube_le h3 (norm_nonneg _) hj1)
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      have := mul_le_mul (mul_le_mul_of_nonneg_left hj1 h2) hj2 (norm_nonneg _) (mul_nonneg h2 h0)
      exact (mul_le_mul_of_nonneg_left (norm_fDeriv2_le hM₂) (by norm_num)).trans (by linarith)
    · exact (norm_fDeriv1_le hM₁).trans (mul_le_mul_of_nonneg_left hj3 h1)
  have hvec4 (x : E) : (![x, x, x, x] : Fin 4 → E) = fun _ ↦ x := by funext i; fin_cases i <;> rfl
  rw [autonomousJet_five_eq hf y]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add ?_ ?_)) ?_)) ?_)) ?_)
  · rw [fDeriv4_apply, hvec4]; refine ((fTensor f 4 y).le_opNorm _).trans ?_
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact (mul_le_mul_of_nonneg_right hM₄ (by positivity)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hj1 4) h4)
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
    have := mul_le_mul (mul_sq_le h3 (norm_nonneg _) hj1) hj2 (norm_nonneg _)
      (mul_nonneg h3 (sq_nonneg M₀))
    exact (mul_le_mul_of_nonneg_left (norm_fDeriv3_le hM₃) (by norm_num)).trans
      (by dsimp only [B₂] at this ⊢; linarith)
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    exact (mul_le_mul_of_nonneg_left ((norm_fDeriv2_le hM₂).trans
      (mul_sq_le h2 (norm_nonneg _) hj2)) (by norm_num)).trans (by dsimp only [B₂]; ring_nf; rfl)
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have := mul_le_mul (mul_le_mul_of_nonneg_left hj1 h2) hj3 (norm_nonneg _) (mul_nonneg h2 h0)
    exact (mul_le_mul_of_nonneg_left (norm_fDeriv2_le hM₂) (by norm_num)).trans
      (by dsimp only [B₃, B₂] at this ⊢; linarith)
  · exact (norm_fDeriv1_le hM₁).trans (mul_le_mul_of_nonneg_left hj4 h1)

/-- Quantitative `O(|τ|^5)` local truncation error remainder bound for the classical RK3 scheme on
a bounded convex set `U`:
`‖(u(t + τ) - kuttaRK3Step f τ (u t)) - kuttaRK3PrincipalLocalError f (u t) τ‖ ≤ C * |τ|^5`
(`\ref{localError}`, `chapter03.tex`, lines 233–234). -/
theorem norm_kuttaRK3_localError_sub_principal_le_on [CompleteSpace E] {f : E → E} {u : ℝ → E}
    {s : Set ℝ} (hs : IsOpen s) (hu : ∀ t ∈ s, HasDerivAt u (f (u t)) t) (hf : ContDiff ℝ 4 f)
    {U : Set E} (hU : Convex ℝ U) {M₀ M₁ M₂ M₃ M₄ : ℝ}
    (hM₀ : ∀ y ∈ U, ‖f y‖ ≤ M₀) (hM₁ : ∀ y ∈ U, ‖fTensor f 1 y‖ ≤ M₁)
    (hM₂ : ∀ y ∈ U, ‖fTensor f 2 y‖ ≤ M₂) (hM₃ : ∀ y ∈ U, ‖fTensor f 3 y‖ ≤ M₃)
    (hM₄ : ∀ y ∈ U, ‖fTensor f 4 y‖ ≤ M₄) :
    ∃ C ≥ 0, ∀ {t τ : ℝ},
      uIcc t (t + τ) ⊆ s → (∀ r ∈ uIcc t (t + τ), u r ∈ U) →
        u t + (τ / 2) • rk3Stage1 f (u t) ∈ U →
        u t - τ • rk3Stage1 f (u t) + (2 * τ) • rk3Stage2 f τ (u t) ∈ U → |τ| ≤ 1 →
          ‖(u (t + τ) - kuttaRK3Step f τ (u t)) -
            kuttaRK3PrincipalLocalError f (u t) τ‖ ≤ C * |τ| ^ 5 := by
  obtain ⟨C₄, hC₄, hrk⟩ := norm_kuttaRK3Step_sub_taylor4_le hf hU hM₀ hM₁ hM₂ hM₃ hM₄
  let M₅ : ℝ := M₄ * M₀ ^ 4 + 6 * M₃ * M₀ ^ 2 * (M₁ * M₀) + 3 * M₂ * (M₁ * M₀) ^ 2 +
    4 * M₂ * M₀ * (M₂ * M₀ ^ 2 + M₁ * (M₁ * M₀)) +
    M₁ * (M₃ * M₀ ^ 3 + 3 * M₂ * M₀ * (M₁ * M₀) + M₁ * (M₂ * M₀ ^ 2 + M₁ * (M₁ * M₀)))
  refine ⟨max 0 (M₅ / 120 + C₄), le_max_left 0 _, fun {t τ} hsub huU hu2 hu3 hτ ↦ ?_⟩
  have hut : u t ∈ U := huU t left_mem_uIcc
  have hM₅ : ∀ r ∈ uIcc t (t + τ), ‖ODE.autonomousJet f 5 (u r)‖ ≤ M₅ := fun r hr ↦
    norm_autonomousJet_five_le hf ((norm_nonneg _).trans (hM₀ _ hut))
      ((norm_nonneg _).trans (hM₁ _ hut)) ((norm_nonneg _).trans (hM₂ _ hut))
      ((norm_nonneg _).trans (hM₃ _ hut)) ((norm_nonneg _).trans (hM₄ _ hut))
      (hM₀ _ (huU r hr)) (hM₁ _ (huU r hr)) (hM₂ _ (huU r hr))
      (hM₃ _ (huU r hr)) (hM₄ _ (huU r hr))
  have htay := ODE.norm_sub_autonomousTaylorStep4_le_on hs hsub hu hf hM₅
  have hcancel := autonomousTaylorStep4_sub_kuttaRK3Taylor4 (hf.of_le (by norm_num)) (u t) τ
  have hstep := hrk hut hu2 hu3 hτ
  have hsplit : (u (t + τ) - kuttaRK3Step f τ (u t)) - kuttaRK3PrincipalLocalError f (u t) τ =
      (u (t + τ) - ODE.autonomousTaylorStep f 4 (u t) τ) -
        (kuttaRK3Step f τ (u t) - kuttaRK3Taylor4 f (u t) τ) := by rw [← hcancel]; module
  have h1 : ‖(u (t + τ) - kuttaRK3Step f τ (u t)) -
      kuttaRK3PrincipalLocalError f (u t) τ‖ ≤ (M₅ / 120 + C₄) * |τ| ^ 5 := by
    rw [hsplit]; have := (norm_sub_le _ _).trans (add_le_add htay hstep); linarith
  exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
end RK3SchemeAndError
end ClassicalRK3LocalError
end
end
end Papers.arxiv_2610_12888
