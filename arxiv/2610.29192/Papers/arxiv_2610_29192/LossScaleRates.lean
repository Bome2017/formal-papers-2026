module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitris Oikonomou, Nicolas Loizou,
   "Curvature-Scaled Sharpness-Aware Minimization: Convergence Beyond Smoothness",
   arXiv:2610.29192 (arXiv:2610.29192v1), https://arxiv.org/abs/2610.29192. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Data.Finset.Lattice.Fold
public import Papers.arxiv_2610_29192.AdmissibleStep
public import Papers.arxiv_2610_29192.CurvatureScales
public import Papers.arxiv_2610_29192.EndpointFailures

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Loss-Scale Inclusion and CS-SAM Convergence Rates (`arXiv:2610.29192v1`)

Pointwise dominance of the gradient curvature scale by the optimality gap and inclusion of
$(L_0, L_1)$-smooth objectives in the $(H_0, H_1)$-smooth class (Proposition 2.4(iv)), per-step
loss-scale descent (eq. (31)), nonconvex, convex, and Polyak–Łojasiewicz convergence rates for
Curvature-Scaled SAM under the loss-dependent curvature scale $M_H$ (Theorem 3.2), curvature-scaled
gradient descent recovery at $\rho = 0$ (including $\gamma = \log 2$), and algorithmic step
distinction between $M_L$ and $M_H$ on $(L_0, L_1)$-smooth objectives (Remark 3.3), from Dimitris
Oikonomou and Nicolas Loizou, *Curvature-Scaled Sharpness-Aware Minimization: Convergence Beyond
Smoothness* (`arXiv:2610.29192v1`, `main.tex`). All declarations
are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- Gradient-to-loss scale dominance & class inclusion: `norm_gradient_le_of_isL0L1Objective`,
  `gradCurvatureScale_le_lossBound`, `IsL0L1Objective.isH0H1Objective`, `prop_admissible`.
- Loss-scale trajectory bound & per-step descent: `lossCurvatureScale_csSamIter_le_init`,
  `descent_lossScale`.
- CS-SAM convergence rates under $M_H$: `thm_H_rates_nonconvex`,
  `exists_lt_norm_gradient_sq_le_of_lossScale`, `thm_H_rates_convex`,
  `lossScale_pl_contraction_bounds`, `thm_H_rates_pl`, `thm_H_rates`.
- Zero-perturbation CS-GD recovery & step distinction: `csSamStep_lossScale_zero_rho`,
  `csGd_H_rates`, `csGd_H_rates_log_two`, `isH0H1Objective_quarticObj`,
  `csSamStep_gradScale_ne_lossScale_quarticObj`.

## Source correspondence

-  (i)–(iv),  (`main.tex` L237–260, L1082–1106):
  `norm_gradient_le_of_isL0L1Objective`, `gradCurvatureScale_le_lossBound`,
  `IsL0L1Objective.isH0H1Objective`, `prop_admissible`.
-  (`main.tex` L1246–1263): `lossCurvatureScale_csSamIter_le_init`,
  `descent_lossScale`.
- , , ,
  (`main.tex` L389–420, L1265–1327): `thm_H_rates_nonconvex`,
  `exists_lt_norm_gradient_sq_le_of_lossScale`, `thm_H_rates_convex`,
  `lossScale_pl_contraction_bounds`, `thm_H_rates_pl`, `thm_H_rates`.
- Comparison at $\rho = 0$ & Remark 3.3 (`main.tex` L295, L422–427):
  `csSamStep_lossScale_zero_rho`, `csGd_H_rates`, `csGd_H_rates_log_two`,
  `isH0H1Objective_quarticObj`, `csSamStep_gradScale_ne_lossScale_quarticObj`.

## Formalization Notes

None.
-/

public section

open Set
open scoped InnerProductSpace

namespace Papers.arxiv_2610_29192

/-! ### Gradient-to-loss scale dominance and `(L₀, L₁) → (H₀, H₁)` inclusion -/

section ScaleInclusion

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma le_add_sqrt_of_sq_le {s A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hsq : s ^ 2 ≤ A + B * s) : s ≤ B + Real.sqrt A := by
  have hdisc_nonneg : 0 ≤ B ^ 2 + 4 * A := by positivity
  have hquad : (2 * s - B) ^ 2 ≤ (Real.sqrt (B ^ 2 + 4 * A)) ^ 2 := by
    rw [Real.sq_sqrt hdisc_nonneg]; linarith
  have h2s : 2 * s - B ≤ Real.sqrt (B ^ 2 + 4 * A) := by
    nlinarith [Real.sqrt_nonneg (B ^ 2 + 4 * A)]
  have hroot_le : Real.sqrt (B ^ 2 + 4 * A) ≤ B + 2 * Real.sqrt A := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ B + 2 * Real.sqrt A)]
    refine Real.sqrt_le_sqrt ?_
    have hAsq : (Real.sqrt A) ^ 2 = A := Real.sq_sqrt hA
    nlinarith [mul_nonneg hB (Real.sqrt_nonneg A)]
  linarith

private lemma sqrt_mul_le_half_add {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    Real.sqrt (A * B) ≤ (A + B) / 2 := by
  rw [Real.sqrt_mul hA]
  have hsq : 0 ≤ (Real.sqrt A - Real.sqrt B) ^ 2 := sq_nonneg _
  nlinarith [Real.sq_sqrt hA, Real.sq_sqrt hB]

/-- Under $(L_0, L_1)$-smoothness, the gradient norm at every $x$ is bounded by
$\frac{L_1 (f(x) - f_\star)}{2 \log 2 - 1} + \sqrt{\frac{L_0 (f(x) - f_\star)}{2 \log 2 - 1}}$. -/
theorem norm_gradient_le_of_isL0L1Objective {L₀ L₁ : ℝ} {f : H → ℝ}
    (hf : IsL0L1Objective L₀ L₁ f) (x : H) :
    ‖gradient f x‖ ≤
      L₁ * (f x - infVal f) / (2 * Real.log 2 - 1) +
        Real.sqrt (L₀ * (f x - infVal f) / (2 * Real.log 2 - 1)) := by
  set c := 2 * Real.log 2 - 1
  have hc : 0 < c := two_mul_log_two_sub_one_pos
  have hΔ : 0 ≤ f x - infVal f := sub_infVal_nonneg hf.bddBelow x
  have hL₀ : 0 ≤ L₀ := hf.L₀_pos.le
  have hL₁ : 0 ≤ L₁ := hf.L₁_nonneg
  have hM := prop_admissible_gradScale hf
  have hdiv := (div_le_iff₀ (hM.pos x)).mp (norm_gradient_sq_div_le_sub_infVal_div hM hf.bddBelow x)
  rw [gradCurvatureScale_apply] at hdiv
  have hsq : ‖gradient f x‖ ^ 2 ≤
      L₀ * (f x - infVal f) / c + (L₁ * (f x - infVal f) / c) * ‖gradient f x‖ :=
    hdiv.trans_eq (by ring)
  exact le_add_sqrt_of_sq_le (div_nonneg (mul_nonneg hL₀ hΔ) hc.le)
    (div_nonneg (mul_nonneg hL₁ hΔ) hc.le) hsq

/-- Pointwise dominance of the $(L_0, L_1)$ curvature scale by the optimality gap:
$L_0 + L_1 \|\nabla f(x)\| \le \frac{3}{2} L_0 + \frac{3 L_1^2}{2 (2 \log 2 - 1)} (f(x) - f_\star)$
for every $x \in H$. -/
theorem gradCurvatureScale_le_lossBound {L₀ L₁ : ℝ} {f : H → ℝ}
    (hf : IsL0L1Objective L₀ L₁ f) (x : H) :
    L₀ + L₁ * ‖gradient f x‖ ≤
      3 / 2 * L₀ + 3 * L₁ ^ 2 / (2 * (2 * Real.log 2 - 1)) * (f x - infVal f) := by
  set c := 2 * Real.log 2 - 1
  have hc : 0 < c := two_mul_log_two_sub_one_pos
  have hΔ : 0 ≤ f x - infVal f := sub_infVal_nonneg hf.bddBelow x
  have hL₀ : 0 ≤ L₀ := hf.L₀_pos.le
  have hL₁ : 0 ≤ L₁ := hf.L₁_nonneg
  have hg := mul_le_mul_of_nonneg_left (norm_gradient_le_of_isL0L1Objective hf x) hL₁
  have hprod : L₁ * Real.sqrt (L₀ * (f x - infVal f) / c) =
      Real.sqrt (L₀ * (L₁ ^ 2 * (f x - infVal f) / c)) := by
    calc L₁ * Real.sqrt (L₀ * (f x - infVal f) / c)
        = Real.sqrt (L₁ ^ 2) * Real.sqrt (L₀ * (f x - infVal f) / c) := by rw [Real.sqrt_sq hL₁]
      _ = Real.sqrt (L₁ ^ 2 * (L₀ * (f x - infVal f) / c)) :=
            (Real.sqrt_mul (sq_nonneg L₁) _).symm
      _ = Real.sqrt (L₀ * (L₁ ^ 2 * (f x - infVal f) / c)) := by congr 1; ring
  have hamgm := sqrt_mul_le_half_add hL₀ (by positivity : 0 ≤ L₁ ^ 2 * (f x - infVal f) / c)
  have hrew1 : L₁ * (L₁ * (f x - infVal f) / c + Real.sqrt (L₀ * (f x - infVal f) / c)) =
      L₁ ^ 2 * (f x - infVal f) / c + L₁ * Real.sqrt (L₀ * (f x - infVal f) / c) := by ring
  have hrew2 : 3 / 2 * (L₁ ^ 2 * (f x - infVal f) / c) =
      3 * L₁ ^ 2 / (2 * c) * (f x - infVal f) := by ring
  linarith

/-- Every $(L_0, L_1)$-smooth objective is $(H_0, H_1)$-smooth with constants
$H_0 = 3 L_0 / 2$ and $H_1 = 3 L_1^2 / (2 (2 \log 2 - 1))$. -/
theorem IsL0L1Objective.isH0H1Objective {L₀ L₁ : ℝ} {f : H → ℝ}
    (hf : IsL0L1Objective L₀ L₁ f) :
    IsH0H1Objective (3 * L₀ / 2) (3 * L₁ ^ 2 / (2 * (2 * Real.log 2 - 1))) f := by
  have hc : 0 < 2 * Real.log 2 - 1 := two_mul_log_two_sub_one_pos
  have hL₀ : 0 < L₀ := hf.L₀_pos
  rw [isH0H1Objective_iff]
  refine ⟨by positivity, by positivity, hf.bddBelow, hf.contDiff, fun x ↦ ?_⟩
  rw [lossCurvatureScale_apply]
  have hhess := hf.norm_fderiv_gradient_le x
  rw [gradCurvatureScale_apply] at hhess
  linarith [gradCurvatureScale_le_lossBound hf x]

/-- Complete four-part summary of admissible curvature scale properties for $f$:
`0`-admissibility of the constant scale under classical smoothness, `L₁`-admissibility of
`gradCurvatureScale` under $(L_0, L_1)$-smoothness, zero-or-`√H₁`-admissible dichotomy of
`lossCurvatureScale` under $(H_0, H_1)$-smoothness, and pointwise scale dominance plus
$(L_0, L_1) \implies (H_0, H_1)$ class inclusion. -/
theorem prop_admissible (f : H → ℝ) :
    (∀ L : ℝ, IsSmoothObjective L f → IsAdmissibleCurvatureScale 0 f (fun _ ↦ L)) ∧
      (∀ L₀ L₁ : ℝ, IsL0L1Objective L₀ L₁ f →
        IsAdmissibleCurvatureScale L₁ f (gradCurvatureScale L₀ L₁ f)) ∧
      (∀ H₀ H₁ : ℝ, IsH0H1Objective H₀ H₁ f →
        (((∀ x : H, lossCurvatureScale H₀ H₁ f x = 0) ∧ ∀ x y : H, f x = f y) ∨
          ((∀ x : H, 0 < lossCurvatureScale H₀ H₁ f x) ∧
            IsAdmissibleCurvatureScale (Real.sqrt H₁) f (lossCurvatureScale H₀ H₁ f)))) ∧
      (∀ L₀ L₁ : ℝ, IsL0L1Objective L₀ L₁ f →
        (∀ x : H,
          L₀ + L₁ * ‖gradient f x‖ ≤
            3 / 2 * L₀ + 3 * L₁ ^ 2 / (2 * (2 * Real.log 2 - 1)) * (f x - infVal f)) ∧
          IsH0H1Objective (3 * L₀ / 2) (3 * L₁ ^ 2 / (2 * (2 * Real.log 2 - 1))) f) :=
  ⟨fun _ hf ↦ prop_admissible_smooth hf,
    fun _ _ hf ↦ prop_admissible_gradScale hf,
    fun _ _ hf ↦ prop_admissible_lossScale hf,
    fun _ _ hf ↦ ⟨gradCurvatureScale_le_lossBound hf, hf.isH0H1Objective⟩⟩

end ScaleInclusion

/-! ### Per-step loss-scale upper bound and descent chain -/

section LossScaleDescent

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Along CS-SAM run with `lossCurvatureScale H₀ H₁ f` on a nonconstant $(H_0, H_1)$-smooth
objective with $\rho \ge 0$, $\gamma > 0$, and $\chi(\rho, \gamma) > 0$, the curvature scale at
every iterate $x_t$ is bounded above by $H_0 + H_1 (f(x_0) - f_\star)$. -/
theorem lossCurvatureScale_csSamIter_le_init {H₀ H₁ : ℝ} {f : H → ℝ}
    (hf : IsH0H1Objective H₀ H₁ f) (hnc : ∃ x y : H, f x ≠ f y) {ρ γ : ℝ}
    (hρ : 0 ≤ ρ) (hγ : 0 < γ) (hχ : 0 < csSamChi ρ γ) (x₀ : H) (t : ℕ) :
    lossCurvatureScale H₀ H₁ f (csSamIter f (lossCurvatureScale H₀ H₁ f) ρ γ x₀ t) ≤
      H₀ + H₁ * (f x₀ - infVal f) := by
  have hM := isAdmissibleCurvatureScale_lossCurvatureScale_of_nonconstant hf hnc
  have hant := antitone_csSamIter_sub_infVal hM hρ hγ hχ x₀ (Nat.zero_le t)
  dsimp only at hant
  rw [csSamIter_zero] at hant
  rw [lossCurvatureScale_apply]
  exact add_le_add_right (mul_le_mul_of_nonneg_left hant hf.H₁_nonneg) H₀

/-- Two-stage per-step optimality gap descent chain for CS-SAM run with
`lossCurvatureScale H₀ H₁ f` on a nonconstant $(H_0, H_1)$-smooth objective: first bounding the
decrease via $H_0 + H_1 (f(x_t) - f_\star)$, then uniformly via $H_0 + H_1 (f(x_0) - f_\star)$. -/
theorem descent_lossScale {H₀ H₁ : ℝ} {f : H → ℝ}
    (hf : IsH0H1Objective H₀ H₁ f) (hnc : ∃ x y : H, f x ≠ f y) {ρ γ : ℝ}
    (hρ : 0 ≤ ρ) (hγ : 0 < γ) (hχ : 0 < csSamChi ρ γ) (x₀ : H) (t : ℕ) :
    f (csSamIter f (lossCurvatureScale H₀ H₁ f) ρ γ x₀ (t + 1)) - infVal f ≤
        (f (csSamIter f (lossCurvatureScale H₀ H₁ f) ρ γ x₀ t) - infVal f) -
          γ * Real.exp (-ρ) * csSamChi ρ γ *
            (‖gradient f (csSamIter f (lossCurvatureScale H₀ H₁ f) ρ γ x₀ t)‖ ^ 2 /
              (H₀ + H₁ *
                (f (csSamIter f (lossCurvatureScale H₀ H₁ f) ρ γ x₀ t) - infVal f))) ∧
      (f (csSamIter f (lossCurvatureScale H₀ H₁ f) ρ γ x₀ t) - infVal f) -
          γ * Real.exp (-ρ) * csSamChi ρ γ *
            (‖gradient f (csSamIter f (lossCurvatureScale H₀ H₁ f) ρ γ x₀ t)‖ ^ 2 /
              (H₀ + H₁ *
                (f (csSamIter f (lossCurvatureScale H₀ H₁ f) ρ γ x₀ t) - infVal f))) ≤
        (f (csSamIter f (lossCurvatureScale H₀ H₁ f) ρ γ x₀ t) - infVal f) -
          γ * Real.exp (-ρ) * csSamChi ρ γ *
            (‖gradient f (csSamIter f (lossCurvatureScale H₀ H₁ f) ρ γ x₀ t)‖ ^ 2 /
              (H₀ + H₁ * (f x₀ - infVal f))) := by
  let M := lossCurvatureScale H₀ H₁ f
  let xt := csSamIter f M ρ γ x₀ t
  have hM := isAdmissibleCurvatureScale_lossCurvatureScale_of_nonconstant hf hnc
  refine ⟨?_, ?_⟩
  · have hd := (lem_descent hM hρ hγ hχ x₀ t).1.trans (lem_descent hM hρ hγ hχ x₀ t).2
    change f (csSamIter f M ρ γ x₀ (t + 1)) - infVal f ≤
      (f xt - infVal f) - γ * Real.exp (-ρ) * csSamChi ρ γ *
        (‖gradient f xt‖ ^ 2 / (H₀ + H₁ * (f xt - infVal f)))
    rw [← lossCurvatureScale_apply H₀ H₁ f xt]; linarith
  · have hMt_pos : 0 < H₀ + H₁ * (f xt - infVal f) := by
      simpa only [lossCurvatureScale_apply] using lossCurvatureScale_pos_of_nonconstant hf hnc xt
    have hMt_le : H₀ + H₁ * (f xt - infVal f) ≤ H₀ + H₁ * (f x₀ - infVal f) := by
      simpa only [lossCurvatureScale_apply] using
        lossCurvatureScale_csSamIter_le_init hf hnc hρ hγ hχ x₀ t
    have hdiv := div_le_div_of_nonneg_left (sq_nonneg ‖gradient f xt‖) hMt_pos hMt_le
    have hcoef : 0 ≤ γ * Real.exp (-ρ) * csSamChi ρ γ :=
      mul_nonneg (mul_nonneg hγ.le (Real.exp_nonneg (-ρ))) hχ.le
    linarith [mul_le_mul_of_nonneg_left hdiv hcoef]

private lemma descent_lossScale_init {H₀ H₁ : ℝ} {f : H → ℝ}
    (hf : IsH0H1Objective H₀ H₁ f) (hnc : ∃ x y : H, f x ≠ f y) {ρ γ : ℝ}
    (hρ : 0 ≤ ρ) (hγ : 0 < γ) (hχ : 0 < csSamChi ρ γ) (x₀ : H) (t : ℕ) :
    f (csSamIter f (lossCurvatureScale H₀ H₁ f) ρ γ x₀ (t + 1)) - infVal f ≤
      (f (csSamIter f (lossCurvatureScale H₀ H₁ f) ρ γ x₀ t) - infVal f) -
        γ * Real.exp (-ρ) * csSamChi ρ γ *
          (‖gradient f (csSamIter f (lossCurvatureScale H₀ H₁ f) ρ γ x₀ t)‖ ^ 2 /
            (H₀ + H₁ * (f x₀ - infVal f))) :=
  (descent_lossScale hf hnc hρ hγ hχ x₀ t).1.trans (descent_lossScale hf hnc hρ hγ hχ x₀ t).2

end LossScaleDescent

/-! ### CS-SAM convergence rates under the `(H₀, H₁)` curvature scale -/

section LossScaleRates

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Nonconvex $\mathcal{O}(1 / T)$ convergence rate for CS-SAM run with `lossCurvatureScale` on a
nonconstant $(H_0, H_1)$-smooth objective: for every $T \ge 1$,
$\min_{0 \le t < T} \|\nabla f(x_t)\|^2 \le
\frac{e^\rho (H_0 + H_1 (f(x_0) - f_\star)) (f(x_0) - f_\star)}{\gamma \chi(\rho, \gamma) T}$. -/
theorem thm_H_rates_nonconvex {H₀ H₁ : ℝ} {f : H → ℝ}
    (hf : IsH0H1Objective H₀ H₁ f) (hnc : ∃ x y : H, f x ≠ f y) {ρ γ : ℝ}
    (hρ : 0 ≤ ρ) (hγ : 0 < γ) (hχ : 0 < csSamChi ρ γ) (x₀ : H) {T : ℕ} (hT : 1 ≤ T) :
    (Finset.range T).inf' (Finset.nonempty_range_iff.mpr (Nat.one_le_iff_ne_zero.mp hT))
        (fun t ↦ ‖gradient f (csSamIter f (lossCurvatureScale H₀ H₁ f) ρ γ x₀ t)‖ ^ 2) ≤
      Real.exp ρ * (H₀ + H₁ * (f x₀ - infVal f)) * (f x₀ - infVal f) /
        (γ * csSamChi ρ γ * (T : ℝ)) := by
  let M := lossCurvatureScale H₀ H₁ f
  let x := csSamIter f M ρ γ x₀
  set M₀ := H₀ + H₁ * (f x₀ - infVal f)
  have hM₀_pos : 0 < M₀ := by
    simpa only [M₀, lossCurvatureScale_apply] using lossCurvatureScale_pos_of_nonconstant hf hnc x₀
  set c := γ * Real.exp (-ρ) * csSamChi ρ γ / M₀
  have hc_pos : 0 < c := div_pos (mul_pos (mul_pos hγ (Real.exp_pos (-ρ))) hχ) hM₀_pos
  have hstep : ∀ t : ℕ, c * ‖gradient f (x t)‖ ^ 2 ≤ f (x t) - f (x (t + 1)) := fun t ↦ by
    have hd := descent_lossScale_init hf hnc hρ hγ hχ x₀ t
    have hrew : γ * Real.exp (-ρ) * csSamChi ρ γ * (‖gradient f (x t)‖ ^ 2 / M₀) =
        c * ‖gradient f (x t)‖ ^ 2 := by dsimp only [c]; ring
    linarith
  have hsum_le : c * ∑ t ∈ Finset.range T, ‖gradient f (x t)‖ ^ 2 ≤ f x₀ - infVal f := by
    calc c * ∑ t ∈ Finset.range T, ‖gradient f (x t)‖ ^ 2
        = ∑ t ∈ Finset.range T, c * ‖gradient f (x t)‖ ^ 2 := Finset.mul_sum _ _ _
      _ ≤ ∑ t ∈ Finset.range T, (f (x t) - f (x (t + 1))) := Finset.sum_le_sum fun t _ ↦ hstep t
      _ = f (x 0) - f (x T) := Finset.sum_range_sub' (fun t ↦ f (x t)) T
      _ ≤ f x₀ - infVal f := by
          dsimp only [x]; rw [csSamIter_zero]; linarith [infVal_le hf.bddBelow (x T)]
  let hne := Finset.nonempty_range_iff.mpr (Nat.one_le_iff_ne_zero.mp hT)
  set m := (Finset.range T).inf' hne (fun t ↦ ‖gradient f (x t)‖ ^ 2)
  have hm_sum : (T : ℝ) * m ≤ ∑ t ∈ Finset.range T, ‖gradient f (x t)‖ ^ 2 := by
    calc (T : ℝ) * m = ∑ _t ∈ Finset.range T, m := by simp
      _ ≤ ∑ t ∈ Finset.range T, ‖gradient f (x t)‖ ^ 2 :=
          Finset.sum_le_sum fun t ht ↦ Finset.inf'_le _ ht
  have hcm : c * ((T : ℝ) * m) ≤ f x₀ - infVal f :=
    (mul_le_mul_of_nonneg_left hm_sum hc_pos.le).trans hsum_le
  have hden_pos : 0 < γ * csSamChi ρ γ * (T : ℝ) := mul_pos (mul_pos hγ hχ) (Nat.cast_pos.mpr hT)
  refine (le_div_iff₀' hden_pos).mpr ?_
  have hmul := mul_le_mul_of_nonneg_left hcm (mul_pos (Real.exp_pos ρ) hM₀_pos).le
  have hlhs : Real.exp ρ * M₀ * (c * ((T : ℝ) * m)) = (γ * csSamChi ρ γ * (T : ℝ)) * m := by
    dsimp only [c]
    have hexp : Real.exp ρ * Real.exp (-ρ) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc Real.exp ρ * M₀ * (γ * Real.exp (-ρ) * csSamChi ρ γ / M₀ * ((T : ℝ) * m))
        = (Real.exp ρ * Real.exp (-ρ)) * (M₀ * (γ * csSamChi ρ γ / M₀)) * ((T : ℝ) * m) := by ring
      _ = (γ * csSamChi ρ γ * (T : ℝ)) * m := by
          rw [hexp, one_mul, mul_div_cancel₀ _ hM₀_pos.ne']; ring
  linarith

/-- Existential best-iterate formulation of the nonconvex CS-SAM rate under
`lossCurvatureScale`: for every $T \ge 1$, some iterate $t < T$ satisfies the
$\mathcal{O}(1 / T)$ squared gradient norm bound. -/
theorem exists_lt_norm_gradient_sq_le_of_lossScale {H₀ H₁ : ℝ} {f : H → ℝ}
    (hf : IsH0H1Objective H₀ H₁ f) (hnc : ∃ x y : H, f x ≠ f y) {ρ γ : ℝ}
    (hρ : 0 ≤ ρ) (hγ : 0 < γ) (hχ : 0 < csSamChi ρ γ) (x₀ : H) {T : ℕ} (hT : 1 ≤ T) :
    ∃ t < T,
      ‖gradient f (csSamIter f (lossCurvatureScale H₀ H₁ f) ρ γ x₀ t)‖ ^ 2 ≤
        Real.exp ρ * (H₀ + H₁ * (f x₀ - infVal f)) * (f x₀ - infVal f) /
          (γ * csSamChi ρ γ * (T : ℝ)) := by
  let hne := Finset.nonempty_range_iff.mpr (Nat.one_le_iff_ne_zero.mp hT)
  obtain ⟨t, ht, hmin⟩ := Finset.exists_mem_eq_inf' hne
    (fun t ↦ ‖gradient f (csSamIter f (lossCurvatureScale H₀ H₁ f) ρ γ x₀ t)‖ ^ 2)
  exact ⟨t, Finset.mem_range.mp ht, hmin ▸ thm_H_rates_nonconvex hf hnc hρ hγ hχ x₀ hT⟩

/-- Convex $\mathcal{O}(1 / T)$ last-iterate convergence rate for CS-SAM run with
`lossCurvatureScale` on a nonconstant convex $(H_0, H_1)$-smooth objective attaining its global
minimum at $x_\star$, under $\rho \ge 0$, $\gamma > 0$, $\chi(\rho, \gamma) > 0$, and
$c_0(\rho, \gamma) \ge 0$. -/
theorem thm_H_rates_convex {H₀ H₁ : ℝ} {f : H → ℝ}
    (hf : IsH0H1Objective H₀ H₁ f) (hnc : ∃ x y : H, f x ≠ f y)
    (hconv : ConvexOn ℝ Set.univ f) {xStar : H} (hmin : IsMinOn f Set.univ xStar)
    {ρ γ : ℝ} (hρ : 0 ≤ ρ) (hγ : 0 < γ) (hχ : 0 < csSamChi ρ γ) (hc₀ : 0 ≤ csSamC0 ρ γ)
    (x₀ : H) {T : ℕ} (hT : 1 ≤ T) :
    f (csSamIter f (lossCurvatureScale H₀ H₁ f) ρ γ x₀ T) - infVal f ≤
      Real.exp ρ * (H₀ + H₁ * (f x₀ - infVal f)) * ‖x₀ - xStar‖ ^ 2 /
        (γ * csSamChi ρ γ * (T : ℝ)) := by
  let M := lossCurvatureScale H₀ H₁ f
  let x := csSamIter f M ρ γ x₀
  have hM := isAdmissibleCurvatureScale_lossCurvatureScale_of_nonconstant hf hnc
  have hant := antitone_csSamIter_sub_infVal hM hρ hγ hχ x₀
  rcases eq_or_ne x₀ xStar with rfl | hx₀
  · have h0 := hant (Nat.zero_le T)
    dsimp only at h0
    rw [csSamIter_zero, ← infVal_eq_of_isMinOn hmin, sub_self] at h0
    simpa [x] using h0
  · have hnorm_pos : 0 < ‖x₀ - xStar‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx₀)
    set M₀ := H₀ + H₁ * (f x₀ - infVal f)
    have hM₀_pos : 0 < M₀ := by
      simpa only [M₀, lossCurvatureScale_apply] using
        lossCurvatureScale_pos_of_nonconstant hf hnc x₀
    have hf_diff : Differentiable ℝ f := hf.contDiff.differentiable (by norm_num)
    set β := γ * Real.exp (-ρ) * csSamChi ρ γ / (M₀ * ‖x₀ - xStar‖ ^ 2)
    have hβ_pos : 0 < β :=
      div_pos (mul_pos (mul_pos hγ (Real.exp_pos (-ρ))) hχ)
        (mul_pos hM₀_pos (sq_pos_of_pos hnorm_pos))
    have hrec : ∀ t : ℕ,
        f (x (t + 1)) - infVal f ≤ (f (x t) - infVal f) - β * (f (x t) - infVal f) ^ 2 :=
      fun t ↦ by
        have hfej := norm_csSamIter_sub_le hconv hmin hM hρ hγ hc₀ x₀ t
        have hcx := add_inner_gradient_le_of_convexOn hconv (hf_diff (x t)) xStar
        have hneg : ⟪gradient f (x t), xStar - x t⟫_ℝ = -⟪gradient f (x t), x t - xStar⟫_ℝ := by
          rw [← inner_neg_right, neg_sub]
        have hgap_le : f (x t) - infVal f ≤ ‖gradient f (x t)‖ * ‖x₀ - xStar‖ :=
          (show f (x t) - infVal f ≤ ⟪gradient f (x t), x t - xStar⟫_ℝ by
            linarith [infVal_eq_of_isMinOn hmin]).trans
            ((real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hfej (norm_nonneg _)))
        have hsq : (f (x t) - infVal f) ^ 2 ≤ ‖gradient f (x t)‖ ^ 2 * ‖x₀ - xStar‖ ^ 2 :=
          (pow_le_pow_left₀ (sub_infVal_nonneg hf.bddBelow (x t)) hgap_le 2).trans_eq
            (mul_pow _ _ 2)
        have hdiv : (f (x t) - infVal f) ^ 2 / ‖x₀ - xStar‖ ^ 2 ≤ ‖gradient f (x t)‖ ^ 2 :=
          (div_le_iff₀ (sq_pos_of_pos hnorm_pos)).mpr hsq
        have hmul := mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right hdiv hM₀_pos.le)
          (mul_nonneg (mul_nonneg hγ.le (Real.exp_nonneg (-ρ))) hχ.le)
        have hβ_eq : β * (f (x t) - infVal f) ^ 2 =
            γ * Real.exp (-ρ) * csSamChi ρ γ *
              (((f (x t) - infVal f) ^ 2 / ‖x₀ - xStar‖ ^ 2) / M₀) := by
          dsimp only [β]; field_simp [hM₀_pos.ne', hnorm_pos.ne']
        linarith [descent_lossScale_init hf hnc hρ hγ hχ x₀ t]
    refine (lem_recursion hant hrec hβ_pos hT).trans_eq ?_
    have hT_pos : 0 < (T : ℝ) := Nat.cast_pos.mpr hT
    dsimp only [β]; rw [Real.exp_neg]
    field_simp [hγ.ne', hχ.ne', (Real.exp_pos ρ).ne', hM₀_pos.ne', hnorm_pos.ne', hT_pos.ne']

/-- Under $(H_0, H_1)$-smoothness and the $\mu$-Polyak–Łojasiewicz condition on a nonconstant
objective $f$, at any non-optimal initial point $f(x_0) > f_\star$ the loss-scale PL factor
$1 - \frac{2 \mu \gamma e^{-\rho} \chi(\rho, \gamma)}{H_0 + H_1 (f(x_0) - f_\star)}$ lies in
$[0, 1)$. -/
theorem lossScale_pl_contraction_bounds {H₀ H₁ : ℝ} {f : H → ℝ}
    (hf : IsH0H1Objective H₀ H₁ f) (hnc : ∃ x y : H, f x ≠ f y)
    {μ : ℝ} (hPL : IsPLObjective μ f)
    {ρ γ : ℝ} (hρ : 0 ≤ ρ) (hγ : 0 < γ) (hχ : 0 < csSamChi ρ γ)
    {x₀ : H} (hx₀ : infVal f < f x₀) :
    0 ≤ 1 - 2 * μ * γ * Real.exp (-ρ) * csSamChi ρ γ / (H₀ + H₁ * (f x₀ - infVal f)) ∧
      1 - 2 * μ * γ * Real.exp (-ρ) * csSamChi ρ γ / (H₀ + H₁ * (f x₀ - infVal f)) < 1 := by
  obtain ⟨hμ, hpl⟩ := isPLObjective_iff.mp hPL
  set M₀ := H₀ + H₁ * (f x₀ - infVal f)
  have hM₀_pos : 0 < M₀ := by
    simpa only [M₀, lossCurvatureScale_apply] using
      lossCurvatureScale_pos_of_nonconstant hf hnc x₀
  have hfrac_pos : 0 < 2 * μ * γ * Real.exp (-ρ) * csSamChi ρ γ / M₀ :=
    div_pos (mul_pos (mul_pos (mul_pos (mul_pos two_pos hμ) hγ) (Real.exp_pos (-ρ))) hχ) hM₀_pos
  refine ⟨?_, by linarith⟩
  have hd0 := descent_lossScale_init hf hnc hρ hγ hχ x₀ 0
  rw [csSamIter_zero] at hd0
  have hdiv : 2 * μ * (f x₀ - infVal f) / M₀ ≤ ‖gradient f x₀‖ ^ 2 / M₀ :=
    div_le_div_of_nonneg_right (hpl x₀).2 hM₀_pos.le
  have hmul := mul_le_mul_of_nonneg_left hdiv
    (mul_nonneg (mul_nonneg hγ.le (Real.exp_nonneg (-ρ))) hχ.le)
  have hnn := sub_infVal_nonneg hf.bddBelow
    (csSamIter f (lossCurvatureScale H₀ H₁ f) ρ γ x₀ 1)
  have hprod_nn :
      0 ≤ (1 - 2 * μ * γ * Real.exp (-ρ) * csSamChi ρ γ / M₀) * (f x₀ - infVal f) := by
    have hq_eq : (f x₀ - infVal f) -
        γ * Real.exp (-ρ) * csSamChi ρ γ * (2 * μ * (f x₀ - infVal f) / M₀) =
        (1 - 2 * μ * γ * Real.exp (-ρ) * csSamChi ρ γ / M₀) * (f x₀ - infVal f) := by ring
    linarith
  exact nonneg_of_mul_nonneg_left hprod_nn (sub_pos.mpr hx₀)

/-- Linear convergence rate for CS-SAM run with `lossCurvatureScale` on a nonconstant
$(H_0, H_1)$-smooth objective satisfying the $\mu$-Polyak–Łojasiewicz condition, for all $T \ge 0$.
-/
theorem thm_H_rates_pl {H₀ H₁ : ℝ} {f : H → ℝ}
    (hf : IsH0H1Objective H₀ H₁ f) (hnc : ∃ x y : H, f x ≠ f y)
    {μ : ℝ} (hPL : IsPLObjective μ f)
    {ρ γ : ℝ} (hρ : 0 ≤ ρ) (hγ : 0 < γ) (hχ : 0 < csSamChi ρ γ)
    (x₀ : H) (T : ℕ) :
    f (csSamIter f (lossCurvatureScale H₀ H₁ f) ρ γ x₀ T) - infVal f ≤
      (1 - 2 * μ * γ * Real.exp (-ρ) * csSamChi ρ γ /
        (H₀ + H₁ * (f x₀ - infVal f))) ^ T *
        (f x₀ - infVal f) := by
  let M := lossCurvatureScale H₀ H₁ f
  let x := csSamIter f M ρ γ x₀
  set M₀ := H₀ + H₁ * (f x₀ - infVal f)
  set q := 1 - 2 * μ * γ * Real.exp (-ρ) * csSamChi ρ γ / M₀
  have hM := isAdmissibleCurvatureScale_lossCurvatureScale_of_nonconstant hf hnc
  have hant := antitone_csSamIter_sub_infVal hM hρ hγ hχ x₀
  rcases eq_or_lt_of_le (sub_infVal_nonneg hf.bddBelow x₀) with hzero | hpos
  · have h0 := hant (Nat.zero_le T)
    dsimp only at h0
    rw [csSamIter_zero, ← hzero] at h0
    rw [← hzero, mul_zero]
    exact h0
  · obtain ⟨_, hpl⟩ := isPLObjective_iff.mp hPL
    have hM₀_pos : 0 < M₀ := by
      simpa only [M₀, lossCurvatureScale_apply] using
        lossCurvatureScale_pos_of_nonconstant hf hnc x₀
    have hstep : ∀ t : ℕ, f (x (t + 1)) - infVal f ≤ q * (f (x t) - infVal f) := fun t ↦ by
      have hd := descent_lossScale_init hf hnc hρ hγ hχ x₀ t
      have hdiv : 2 * μ * (f (x t) - infVal f) / M₀ ≤ ‖gradient f (x t)‖ ^ 2 / M₀ :=
        div_le_div_of_nonneg_right (hpl (x t)).2 hM₀_pos.le
      have hmul := mul_le_mul_of_nonneg_left hdiv
        (mul_nonneg (mul_nonneg hγ.le (Real.exp_nonneg (-ρ))) hχ.le)
      have hq_eq : (f (x t) - infVal f) -
          γ * Real.exp (-ρ) * csSamChi ρ γ * (2 * μ * (f (x t) - infVal f) / M₀) =
          q * (f (x t) - infVal f) := by dsimp only [q]; ring
      linarith
    have hq_nonneg : 0 ≤ q :=
      (lossScale_pl_contraction_bounds hf hnc hPL hρ hγ hχ (sub_pos.mp hpos)).1
    induction T with
    | zero => simp
    | succ t ih =>
      rw [pow_succ', mul_assoc]
      exact (hstep t).trans (mul_le_mul_of_nonneg_left ih hq_nonneg)

/-- Bundled nonconvex, convex, and Polyak–Łojasiewicz convergence rates for CS-SAM run with
`lossCurvatureScale H₀ H₁ f` on a nonconstant $(H_0, H_1)$-smooth objective for $T \ge 1$. -/
theorem thm_H_rates {H₀ H₁ : ℝ} {f : H → ℝ}
    (hf : IsH0H1Objective H₀ H₁ f) (hnc : ∃ x y : H, f x ≠ f y) {ρ γ : ℝ}
    (hρ : 0 ≤ ρ) (hγ : 0 < γ) (hχ : 0 < csSamChi ρ γ) (x₀ : H) {T : ℕ} (hT : 1 ≤ T) :
    ((Finset.range T).inf' (Finset.nonempty_range_iff.mpr (Nat.one_le_iff_ne_zero.mp hT))
        (fun t ↦ ‖gradient f (csSamIter f (lossCurvatureScale H₀ H₁ f) ρ γ x₀ t)‖ ^ 2) ≤
      Real.exp ρ * (H₀ + H₁ * (f x₀ - infVal f)) * (f x₀ - infVal f) /
        (γ * csSamChi ρ γ * (T : ℝ))) ∧
      (ConvexOn ℝ Set.univ f → ∀ xStar : H, IsMinOn f Set.univ xStar → 0 ≤ csSamC0 ρ γ →
        f (csSamIter f (lossCurvatureScale H₀ H₁ f) ρ γ x₀ T) - infVal f ≤
          Real.exp ρ * (H₀ + H₁ * (f x₀ - infVal f)) * ‖x₀ - xStar‖ ^ 2 /
            (γ * csSamChi ρ γ * (T : ℝ))) ∧
      (∀ μ : ℝ, IsPLObjective μ f →
        f (csSamIter f (lossCurvatureScale H₀ H₁ f) ρ γ x₀ T) - infVal f ≤
          (1 - 2 * μ * γ * Real.exp (-ρ) * csSamChi ρ γ /
            (H₀ + H₁ * (f x₀ - infVal f))) ^ T *
            (f x₀ - infVal f)) :=
  ⟨thm_H_rates_nonconvex hf hnc hρ hγ hχ x₀ hT,
    fun hconv _ hmin hc₀ ↦ thm_H_rates_convex hf hnc hconv hmin hρ hγ hχ hc₀ x₀ hT,
    fun _ hPL ↦ thm_H_rates_pl hf hnc hPL hρ hγ hχ x₀ T⟩

end LossScaleRates

/-! ### CS-GD recovery at `ρ = 0` and algorithmic distinction between `M_L` and `M_H` -/

section CsGdAndStepDistinction

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- At zero perturbation $\rho = 0$, a single CS-SAM step with `lossCurvatureScale H₀ H₁ f`
reduces to gradient descent with the loss-dependent step
$\gamma / (H_0 + H_1 (f(x) - f_\star))$. -/
theorem csSamStep_lossScale_zero_rho (H₀ H₁ : ℝ) (f : H → ℝ) (γ : ℝ) (x : H) :
    csSamStep f (lossCurvatureScale H₀ H₁ f) 0 γ x =
      x - (γ / (H₀ + H₁ * (f x - infVal f))) • gradient f x := by
  rw [csSamStep_zero_rho, csGdStep_apply, lossCurvatureScale_apply]

/-- Specialization of the loss-scale convergence rates at $\rho = 0$: `csGdIter` with loss-scaled
step size $\gamma / (H_0 + H_1 (f(x_t) - f_\star))$ achieves nonconvex, convex, and PL rates with
factor $1 + 2\gamma - e^\gamma$. -/
theorem csGd_H_rates {H₀ H₁ : ℝ} {f : H → ℝ}
    (hf : IsH0H1Objective H₀ H₁ f) (hnc : ∃ x y : H, f x ≠ f y) {γ : ℝ}
    (hγ : 0 < γ) (hχ0 : 0 < 1 + 2 * γ - Real.exp γ) (x₀ : H) {T : ℕ} (hT : 1 ≤ T) :
    ((Finset.range T).inf' (Finset.nonempty_range_iff.mpr (Nat.one_le_iff_ne_zero.mp hT))
        (fun t ↦ ‖gradient f (csGdIter f (lossCurvatureScale H₀ H₁ f) γ x₀ t)‖ ^ 2) ≤
      (H₀ + H₁ * (f x₀ - infVal f)) * (f x₀ - infVal f) /
        ((1 + 2 * γ - Real.exp γ) * (T : ℝ))) ∧
      (ConvexOn ℝ Set.univ f → ∀ xStar : H, IsMinOn f Set.univ xStar →
        γ ≤ 2 * (2 * Real.log 2 - 1) →
        f (csGdIter f (lossCurvatureScale H₀ H₁ f) γ x₀ T) - infVal f ≤
          (H₀ + H₁ * (f x₀ - infVal f)) * ‖x₀ - xStar‖ ^ 2 /
            ((1 + 2 * γ - Real.exp γ) * (T : ℝ))) ∧
      (∀ μ : ℝ, IsPLObjective μ f →
        f (csGdIter f (lossCurvatureScale H₀ H₁ f) γ x₀ T) - infVal f ≤
          (1 - 2 * μ * (1 + 2 * γ - Real.exp γ) /
            (H₀ + H₁ * (f x₀ - infVal f))) ^ T *
            (f x₀ - infVal f)) := by
  have hχ : 0 < csSamChi 0 γ := by
    have hm : 0 < γ * csSamChi 0 γ := by rwa [mul_csSamChi_zero_rho]
    exact pos_of_mul_pos_right hm hγ.le
  obtain ⟨hnc_rate, hcvx_rate, hpl_rate⟩ := thm_H_rates hf hnc le_rfl hγ hχ x₀ hT
  refine ⟨?_, fun hconv xStar hmin hγ_le ↦ ?_, fun μ hPL ↦ ?_⟩
  · simpa only [csSamIter_zero_rho, Real.exp_zero, one_mul, mul_csSamChi_zero_rho] using hnc_rate
  · have hc₀ : 0 ≤ csSamC0 0 γ := by
      rw [csSamC0_zero_rho, sub_nonneg]
      exact (div_le_one (mul_pos two_pos two_mul_log_two_sub_one_pos)).mpr hγ_le
    simpa only [csSamIter_zero_rho, Real.exp_zero, one_mul, mul_csSamChi_zero_rho] using
      hcvx_rate hconv xStar hmin hc₀
  · have hrew : 2 * μ * γ * Real.exp (-0) * csSamChi 0 γ =
        2 * μ * (1 + 2 * γ - Real.exp γ) := by
      rw [neg_zero, Real.exp_zero, mul_one, mul_assoc, mul_csSamChi_zero_rho]
    simpa only [csSamIter_zero_rho, hrew] using hpl_rate μ hPL

private lemma log_two_le_two_mul_two_log_two_sub_one :
    Real.log 2 ≤ 2 * (2 * Real.log 2 - 1) := by
  have hexp2 : Real.exp 2 < (2 : ℝ) ^ 3 := by
    have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [hsq]; nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
  have hlog := Real.log_lt_log (Real.exp_pos 2) hexp2
  rw [Real.log_exp, Real.log_pow] at hlog
  push_cast at hlog
  linarith

/-- At $\rho = 0$ and $\gamma = \log 2$, loss-scaled gradient descent `csGdIter` with step size
$\log 2 / (H_0 + H_1 (f(x_t) - f_\star))$ satisfies $\chi(0, \log 2) > 0$, $c_0(0, \log 2) \ge 0$,
and $1 / (\log 2 \cdot \chi(0, \log 2)) = 1 / (2 \log 2 - 1)$, achieving all three convergence
rates with constant $1 / (2 \log 2 - 1)$. -/
theorem csGd_H_rates_log_two {H₀ H₁ : ℝ} {f : H → ℝ}
    (hf : IsH0H1Objective H₀ H₁ f) (hnc : ∃ x y : H, f x ≠ f y)
    (x₀ : H) {T : ℕ} (hT : 1 ≤ T) :
    1 / (Real.log 2 * csSamChi 0 (Real.log 2)) = 1 / (2 * Real.log 2 - 1) ∧
      ((Finset.range T).inf' (Finset.nonempty_range_iff.mpr (Nat.one_le_iff_ne_zero.mp hT))
          (fun t ↦
            ‖gradient f (csGdIter f (lossCurvatureScale H₀ H₁ f) (Real.log 2) x₀ t)‖ ^ 2) ≤
        (H₀ + H₁ * (f x₀ - infVal f)) * (f x₀ - infVal f) /
          ((2 * Real.log 2 - 1) * (T : ℝ))) ∧
      (ConvexOn ℝ Set.univ f → ∀ xStar : H, IsMinOn f Set.univ xStar →
        f (csGdIter f (lossCurvatureScale H₀ H₁ f) (Real.log 2) x₀ T) - infVal f ≤
          (H₀ + H₁ * (f x₀ - infVal f)) * ‖x₀ - xStar‖ ^ 2 /
            ((2 * Real.log 2 - 1) * (T : ℝ))) ∧
      (∀ μ : ℝ, IsPLObjective μ f →
        f (csGdIter f (lossCurvatureScale H₀ H₁ f) (Real.log 2) x₀ T) - infVal f ≤
          (1 - 2 * μ * (2 * Real.log 2 - 1) /
            (H₀ + H₁ * (f x₀ - infVal f))) ^ T *
            (f x₀ - infVal f)) := by
  have hγ : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hid : 1 + 2 * Real.log 2 - Real.exp (Real.log 2) = 2 * Real.log 2 - 1 := by
    rw [Real.exp_log two_pos]; ring
  have hχ0 : 0 < 1 + 2 * Real.log 2 - Real.exp (Real.log 2) :=
    hid.symm ▸ two_mul_log_two_sub_one_pos
  obtain ⟨hnc_r, hcvx_r, hpl_r⟩ := csGd_H_rates hf hnc hγ hχ0 x₀ hT
  refine ⟨by rw [mul_csSamChi_zero_rho, hid], hid ▸ hnc_r, fun hconv xStar hmin ↦ ?_,
    fun μ hPL ↦ hid ▸ hpl_r μ hPL⟩
  exact hid ▸ hcvx_r hconv xStar hmin log_two_le_two_mul_two_log_two_sub_one

/-- `quarticObj` ($f(x) = x^4 / 4$) satisfies $(H_0, H_1)$-smoothness directly with
$(H_0, H_1) = (3, 3)$, since $3 x^2 \le 3 + 3 (x^4 / 4)$ everywhere on $\mathbb{R}$. -/
theorem isH0H1Objective_quarticObj : IsH0H1Objective 3 3 quarticObj := by
  have hL := isL0L1Objective_quarticObj
  rw [isH0H1Objective_iff]
  refine ⟨by norm_num, by norm_num, hL.bddBelow, hL.contDiff, fun x ↦ ?_⟩
  have hderiv1 : deriv quarticObj = fun y : ℝ ↦ y ^ 3 :=
    funext fun y ↦ by rw [← gradient_eq_deriv', gradient_quarticObj]
  have hderiv2 : deriv (fun y : ℝ ↦ y ^ 3) x = 3 * x ^ 2 := by
    simp [(hasDerivAt_pow 3 x).deriv]
  rw [norm_fderiv_gradient_real hL.contDiff x, hderiv1, hderiv2, lossCurvatureScale_apply,
    infVal_quarticObj, quarticObj_apply, abs_of_nonneg (by positivity : 0 ≤ 3 * x ^ 2)]
  nlinarith [sq_nonneg (x ^ 2 - 2)]

/-- Algorithmic distinction between gradient-scale and loss-scale CS-SAM: although `quarticObj`
satisfies `IsL0L1Objective 4 1 quarticObj` and hence both the induced
`IsH0H1Objective (3 * 4 / 2) (3 * 1 ^ 2 / (2 * (2 * Real.log 2 - 1))) quarticObj` and direct
`IsH0H1Objective 3 3 quarticObj`, at the admissible parameters $\rho = 1 / 8$ and $\gamma = 1 / 8$
and state $x = 1$, running CS-SAM with `gradCurvatureScale 4 1 quarticObj` produces strictly
different perturbed points and outer iterates from running CS-SAM with either loss curvature scale.
-/
theorem csSamStep_gradScale_ne_lossScale_quarticObj :
    IsL0L1Objective 4 1 quarticObj ∧
      IsH0H1Objective (3 * 4 / 2) (3 * 1 ^ 2 / (2 * (2 * Real.log 2 - 1))) quarticObj ∧
      IsH0H1Objective 3 3 quarticObj ∧
      csSamPerturb quarticObj (gradCurvatureScale 4 1 quarticObj) (1 / 8) 1 ≠
        csSamPerturb quarticObj
          (lossCurvatureScale (3 * 4 / 2) (3 * 1 ^ 2 / (2 * (2 * Real.log 2 - 1))) quarticObj)
          (1 / 8) 1 ∧
      csSamStep quarticObj (gradCurvatureScale 4 1 quarticObj) (1 / 8) (1 / 8) 1 ≠
        csSamStep quarticObj
          (lossCurvatureScale (3 * 4 / 2) (3 * 1 ^ 2 / (2 * (2 * Real.log 2 - 1))) quarticObj)
          (1 / 8) (1 / 8) 1 ∧
      csSamPerturb quarticObj (gradCurvatureScale 4 1 quarticObj) (1 / 8) 1 ≠
        csSamPerturb quarticObj (lossCurvatureScale 3 3 quarticObj) (1 / 8) 1 ∧
      csSamStep quarticObj (gradCurvatureScale 4 1 quarticObj) (1 / 8) (1 / 8) 1 ≠
        csSamStep quarticObj (lossCurvatureScale 3 3 quarticObj) (1 / 8) (1 / 8) 1 := by
  have hL := isL0L1Objective_quarticObj
  set H₁i := 3 * (1 : ℝ) ^ 2 / (2 * (2 * Real.log 2 - 1))
  have hH₁i_pos : 0 < H₁i := div_pos (by norm_num) (mul_pos two_pos two_mul_log_two_sub_one_pos)
  have hyL : csSamPerturb quarticObj (gradCurvatureScale 4 1 quarticObj) (1 / 8) 1 = 41 / 40 := by
    rw [csSamPerturb_apply, gradCurvatureScale_apply, gradient_quarticObj, Real.norm_eq_abs]
    norm_num
  have hxL : csSamStep quarticObj (gradCurvatureScale 4 1 quarticObj) (1 / 8) (1 / 8) 1 =
      2530447 / 2599368 := by
    rw [csSamStep_apply, hyL, gradCurvatureScale_apply, gradient_quarticObj, Real.norm_eq_abs]
    norm_num
  set yi := csSamPerturb quarticObj (lossCurvatureScale (3 * 4 / 2) H₁i quarticObj) (1 / 8) 1
  have hMi1_gt : 6 < lossCurvatureScale (3 * 4 / 2) H₁i quarticObj 1 := by
    rw [lossCurvatureScale_apply, quarticObj_apply, infVal_quarticObj]; linarith
  have hyi_bounds : 1 < yi ∧ yi < 49 / 48 := by
    have hyi_eq : yi = 1 + (1 / 8 : ℝ) / lossCurvatureScale (3 * 4 / 2) H₁i quarticObj 1 := by
      dsimp only [yi]; rw [csSamPerturb_apply, gradient_quarticObj]; norm_num
    rw [hyi_eq]
    exact ⟨by linarith [div_pos (by norm_num : (0 : ℝ) < 1 / 8) (by linarith : 0 <
        lossCurvatureScale (3 * 4 / 2) H₁i quarticObj 1)],
      by linarith [div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 1 / 8) (by norm_num) hMi1_gt]⟩
  have hyi_pos : 0 < yi := by linarith [hyi_bounds.1]
  have hxi_gt : 39 / 40 <
      csSamStep quarticObj (lossCurvatureScale (3 * 4 / 2) H₁i quarticObj) (1 / 8) (1 / 8) 1 := by
    rw [csSamStep_apply]
    change 39 / 40 < 1 - ((1 / 8 : ℝ) / lossCurvatureScale (3 * 4 / 2) H₁i quarticObj yi) •
      gradient quarticObj yi
    rw [gradient_quarticObj, smul_eq_mul]
    have hMyi_gt : 6 < lossCurvatureScale (3 * 4 / 2) H₁i quarticObj yi := by
      rw [lossCurvatureScale_apply, quarticObj_apply, infVal_quarticObj]
      nlinarith [pow_pos hyi_pos 4]
    have hyi3_pos : 0 < yi ^ 3 := pow_pos hyi_pos 3
    have hyi3_lt : yi ^ 3 < (49 / 48 : ℝ) ^ 3 :=
      pow_lt_pow_left₀ hyi_bounds.2 hyi_pos.le (by decide)
    have hstep_lt : ((1 / 8 : ℝ) / lossCurvatureScale (3 * 4 / 2) H₁i quarticObj yi) * yi ^ 3 <
        1 / 40 := by
      calc ((1 / 8 : ℝ) / lossCurvatureScale (3 * 4 / 2) H₁i quarticObj yi) * yi ^ 3
          < ((1 / 8 : ℝ) / 6) * yi ^ 3 :=
            mul_lt_mul_of_pos_right (div_lt_div_of_pos_left (by norm_num) (by norm_num) hMyi_gt)
              hyi3_pos
        _ < ((1 / 8 : ℝ) / 6) * (49 / 48) ^ 3 := mul_lt_mul_of_pos_left hyi3_lt (by norm_num)
        _ < 1 / 40 := by norm_num
    linarith
  have hy33 : csSamPerturb quarticObj (lossCurvatureScale 3 3 quarticObj) (1 / 8) 1 = 31 / 30 := by
    rw [csSamPerturb_apply, lossCurvatureScale_apply, quarticObj_apply, infVal_quarticObj,
      gradient_quarticObj]; norm_num
  have hx33 : csSamStep quarticObj (lossCurvatureScale 3 3 quarticObj) (1 / 8) (1 / 8) 1 ≠
      2530447 / 2599368 := by
    rw [csSamStep_apply, hy33, lossCurvatureScale_apply, quarticObj_apply, infVal_quarticObj,
      gradient_quarticObj]; norm_num
  refine ⟨hL, hL.isH0H1Objective, isH0H1Objective_quarticObj, ?_, ?_, ?_, ?_⟩
  · rw [hyL]; linarith [hyi_bounds.2]
  · rw [hxL]; linarith
  · rw [hyL, hy33]; norm_num
  · rw [hxL]; exact hx33.symm

end CsGdAndStepDistinction

end Papers.arxiv_2610_29192
