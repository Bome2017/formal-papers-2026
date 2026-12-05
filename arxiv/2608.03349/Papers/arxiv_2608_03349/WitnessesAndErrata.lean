module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Enrico Bertolazzi, Alberto De Marchi,
   Davide Stocco, "Dynamic Proximal Point Method for Unconstrained Minimization",
   arXiv:2608.03349, https://arxiv.org/abs/2608.03349v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_03349.OuterMethod

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Matrix.PosDef

/-!
# Concrete Intended-Domain Witnesses and Algorithm 2 Source Discrepancy Counterexamples

This module provides concrete intended-domain witnesses and compiling $C^2$ counterexamples for
Enrico Bertolazzi, Alberto De Marchi, and Davide Stocco, "Dynamic Proximal Point Method for
Unconstrained Minimization" (`arXiv:2608.03349v1`), verified under standard Lean axioms:

1. **Nonconvex indefinite Hessian adaptive descent witness**
   (`nonconvex_indefinite_adaptive_descent_witness`): on the $C^\infty$ nonconvex objective
   $f(x_0, x_1) = x_0^4 - 2 x_0^2 + x_0 x_1 + x_1^2$ at $x_0 = (1/2, 0)$ with $\varepsilon_{\min} =
   10^{-12}$ and $c_x = 2$, the objective Hessian is indefinite (`¬ PosDef`), yet adaptive
   diagonal scaling yields weights `![3, 1]`, strict diagonal dominance, a positive definite
   inner Hessian, a strict Newton descent direction, and unit-step Armijo and objective decrease.
2. **Three-dimensional outer method witness** (`outerStep_fin3_witness`,
   `outerRun_fin3_witness`): on the `Fin 3` quadratic objective
   $f(x_0, x_1, x_2) = x_0^2 + x_1^2 + x_2^2 + \frac{1}{2} x_0 x_1$ from $(1, 1, 1)$ with
   `table1OuterParams`, `outerStep` (and `outerRun`) converges in one outer step to the exact
   proximal minimizer with strictly decreased objective value.
3. **Algorithm 2 $C^2$ errata counterexamples** (`alg2_c2_false_rejection_counterexample`,
   `alg2_c2_false_ascent_acceptance_counterexample`, `alg2_c2_quadratic_ascent_counterexample`):
   on genuine $C^\infty$ objectives $f(x_0, x_1) = \frac{1}{2}(x_0^2 + x_1^2)$,
   $f(x_0, x_1) = x_0^3 + 4 x_0 + x_1^2$, and $f(x_0, x_1) = -x_0^2 + x_1^2$, the literal
   line-search pseudocode signs in Algorithm 2 (`alg:algo-inner`) both falsely reject a strict
   Armijo-satisfying SPD Newton step and falsely accept a strict ascent step along which the
   proximal merit strictly increases (and Armijo fails) for every step length $s > 0$ (and for
   every $s \in (0, 2)$ on the indefinite quadratic).

## Main declarations

- `Papers.arxiv_2608_03349.nonconvex_indefinite_adaptive_descent_witness`
- `Papers.arxiv_2608_03349.outerStep_fin3_witness`
- `Papers.arxiv_2608_03349.outerRun_fin3_witness`
- `Papers.arxiv_2608_03349.alg2_c2_false_rejection_counterexample`
- `Papers.arxiv_2608_03349.alg2_c2_false_ascent_acceptance_counterexample`
- `Papers.arxiv_2608_03349.alg2_c2_quadratic_ascent_counterexample`

## Source correspondence

- `arxiv_v1.tex`:
  - Sections 2 and 3 (`eq:adaptive-diagonal-scaling`, `eq:strict-diagonal-dominance`,
    `eq:descent-property`, `eq:armijo`): `nonconvex_indefinite_adaptive_descent_witness`.
  - Algorithm 1 (`alg:algo-base`) and Table 1 (`tab:values`): `outerStep_fin3_witness`,
    `outerRun_fin3_witness`.
  - Algorithm 2 (`alg:algo-inner`, lines 396–400): `alg2_c2_false_rejection_counterexample`,
    `alg2_c2_false_ascent_acceptance_counterexample`, `alg2_c2_quadratic_ascent_counterexample`.

## Formalization Notes

- `arxiv_v1.tex` (`arXiv:2608.03349v1`), Algorithm 2
  (`alg:algo-inner`), lines 396–400:
  - `alg2_c2_false_rejection_counterexample`: on the strictly convex quadratic objective
    $f(x_0, x_1) = \frac{1}{2}(x_0^2 + x_1^2)$ at $z_0 = (1, 1)$ (`xBar = 0`, `w = 1`, `cx = 1`),
    the Newton step satisfies `⟪F, dz⟫_ℝ < 0` and unit-step Armijo decrease, yet triggers
    `alg2FallbackTrigger` and fails `alg2QuadCheck`.
  - `alg2_c2_false_ascent_acceptance_counterexample`: on the $C^\infty$ cubic objective
    $f(x_0, x_1) = x_0^3 + 4 x_0 + x_1^2$ at $z_0 = (-1, 0)$ (`xBar = 0`, `w = 1`, `cx = 1`), the
    Newton step is strict ascent (`0 < ⟪F, dz⟫_ℝ`), strictly increases the proximal merit and
    violates `satisfiesArmijo ... 1e-4 s` for all `s > 0`, yet passes `alg2QuadCheck` and avoids
    `alg2FallbackTrigger`.
  - `alg2_c2_quadratic_ascent_counterexample`: on the indefinite quadratic objective
    $f(x_0, x_1) = -x_0^2 + x_1^2$ at $z_0 = (1, 0)$ (`xBar = 0`, `w = 1`, `cx = 1`), the Newton
    step is strict ascent (`0 < ⟪F, dz⟫_ℝ`) and strictly increases the proximal merit for all
    `s ∈ (0, 2)` (including all backtracking steps `s ∈ (0, 1]`), yet passes `alg2QuadCheck`
    and avoids `alg2FallbackTrigger`.
-/

@[expose] public section

open Matrix
open scoped BigOperators ContDiff Gradient InnerProductSpace

namespace Papers.arxiv_2608_03349

/-! ### 1. Nonconvex indefinite Hessian adaptive descent witness -/

section NonconvexWitness

private lemma nonconvex_indefinite_adaptive_descent_core
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) (x0 : EuclideanSpace ℝ (Fin 2)) (epsMin cx : ℝ)
    (hf : f = fun x ↦ x.ofLp 0 ^ 4 - 2 * x.ofLp 0 ^ 2 + x.ofLp 0 * x.ofLp 1 + x.ofLp 1 ^ 2)
    (hx0 : x0 = WithLp.toLp 2 ![1 / 2, 0])
    (hepsMin : epsMin = (1e-12 : ℝ)) (hcx : cx = (2 : ℝ)) :
    let H := Optimization.hessianMatrix f x0
    let w := adaptiveWeight H epsMin
    let F := innerResidual f x0 w cx x0
    let dz := newtonStep (innerHessian f w cx x0) F
    ContDiff ℝ ⊤ f ∧
      H = Matrix.of ![![(-1 : ℝ), 1], ![1, 2]] ∧
      ¬ H.PosDef ∧
      w = ![3, 1] ∧
      StrictDiagDomCond H w cx ∧
      (innerHessian f w cx x0).PosDef ∧
      F ≠ 0 ∧
      ⟪F, dz⟫_ℝ < 0 ∧
      ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ satisfiesArmijo (proximalMerit f x0 w cx) F x0 dz 1e-4 s ∧
        f (x0 + s • dz) < f x0 := by
  dsimp only
  let p0 : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0
  let p1 : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1
  have hf_cd : ContDiff ℝ ⊤ f := by
    rw [hf]
    exact ((((p0.contDiff (n := (⊤ : WithTop ℕ∞))).pow 4).sub
      (contDiff_const.mul ((p0.contDiff (n := (⊤ : WithTop ℕ∞))).pow 2))).add
      ((p0.contDiff (n := (⊤ : WithTop ℕ∞))).mul
        (p1.contDiff (n := (⊤ : WithTop ℕ∞))))).add
      ((p1.contDiff (n := (⊤ : WithTop ℕ∞))).pow 2)
  have hf_fderiv : ∀ x : EuclideanSpace ℝ (Fin 2),
      HasFDerivAt f ((4 * x.ofLp 0 ^ 3 - 4 * x.ofLp 0 + x.ofLp 1) • p0 +
        (x.ofLp 0 + 2 * x.ofLp 1) • p1) x := by
    intro x
    rw [hf]
    have h04 := (p0.hasFDerivAt (x := x)).pow 4
    have h02 := ((p0.hasFDerivAt (x := x)).pow 2).const_mul (2 : ℝ)
    have h01 := (p0.hasFDerivAt (x := x)).mul (p1.hasFDerivAt (x := x))
    have h12 := (p1.hasFDerivAt (x := x)).pow 2
    refine (((h04.fun_sub h02).fun_add h01).fun_add h12).congr_fderiv ?_
    ext v
    simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, p0, p1, EuclideanSpace.coe_proj,
      nsmul_eq_mul, Nat.cast_ofNat, Nat.add_one_sub_one]
    ring
  have hf_grad : gradient f x0 = WithLp.toLp 2 ![-(3 / 2 : ℝ), 1 / 2] := by
    refine (hasGradientAt_iff_hasFDerivAt.mpr ((hf_fderiv x0).congr_fderiv ?_)).gradient
    ext v
    rw [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, dotProduct, Fin.sum_univ_two]
    simp [hx0, p0, p1]
    ring
  have hhess : Optimization.hessianMatrix f x0 = Matrix.of ![![(-1 : ℝ), 1], ![1, 2]] := by
    let g0 : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ 4 * y.ofLp 0 ^ 3 - 4 * y.ofLp 0 + y.ofLp 1
    let g1 : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ y.ofLp 0 + 2 * y.ofLp 1
    have hfun : fderiv ℝ f = fun y ↦ g0 y • p0 + g1 y • p1 := by
      ext y v
      rw [(hf_fderiv y).fderiv]
    have hg0 : HasFDerivAt g0 (((-1 : ℝ) • p0) + p1) x0 := by
      have h3 : HasFDerivAt (fun y ↦ 4 * p0 y ^ 3) ((3 : ℝ) • p0) x0 := by
        have hp := ((p0.hasFDerivAt (x := x0)).pow 3).const_mul (4 : ℝ)
        refine hp.congr_fderiv ?_
        ext v
        simp [hx0, p0]
        norm_num
        ring
      have h1 : HasFDerivAt (fun y ↦ 4 * p0 y) ((4 : ℝ) • p0) x0 :=
        (p0.hasFDerivAt (x := x0)).const_mul (4 : ℝ)
      have h2 : HasFDerivAt (fun y ↦ p1 y) p1 x0 := p1.hasFDerivAt (x := x0)
      refine ((h3.fun_sub h1).fun_add h2).congr_fderiv ?_
      ext v
      simp [p0, p1]
      ring
    have hg1 : HasFDerivAt g1 (p0 + (2 : ℝ) • p1) x0 := by
      have h1 : HasFDerivAt (fun y ↦ p0 y) p0 x0 := p0.hasFDerivAt (x := x0)
      have h2 : HasFDerivAt (fun y ↦ 2 * p1 y) ((2 : ℝ) • p1) x0 :=
        (p1.hasFDerivAt (x := x0)).const_mul (2 : ℝ)
      exact (h1.fun_add h2).congr_fderiv (by ext v; simp [p0, p1])
    have hsnd : HasFDerivAt (fderiv ℝ f)
        (((((-1 : ℝ) • p0) + p1).smulRight p0) + ((p0 + (2 : ℝ) • p1).smulRight p1)) x0 := by
      rw [hfun]
      exact (hg0.smul_const p0).fun_add (hg1.smul_const p1)
    ext j k
    rw [Optimization.hessianMatrix_apply, hsnd.fderiv]
    fin_cases j <;> fin_cases k <;> simp [p0, p1]
  have hnot_pd : ¬ (Optimization.hessianMatrix f x0).PosDef := by
    intro hpd
    have h00 : 0 < Optimization.hessianMatrix f x0 0 0 := hpd.diag_pos
    rw [hhess] at h00
    norm_num at h00
  have hw : adaptiveWeight (Optimization.hessianMatrix f x0) epsMin = ![3, 1] := by
    ext i
    rw [adaptiveWeight_apply, rowAbsSum_apply, diagEntry_apply, hhess, hepsMin]
    fin_cases i <;> simp [Fin.sum_univ_two] <;> norm_num
  have hdom : StrictDiagDomCond (Optimization.hessianMatrix f x0)
      (adaptiveWeight (Optimization.hessianMatrix f x0) epsMin) cx :=
    adaptive_strictDiagDom_of_one_lt _ (by norm_num [hepsMin]) (by norm_num [hcx])
  have hJ_pd : (innerHessian f (adaptiveWeight (Optimization.hessianMatrix f x0) epsMin)
      cx x0).PosDef :=
    innerHessian_posDef ((hf_cd.of_le le_top).contDiffAt) hdom
  have hF_eq : innerResidual f x0 (adaptiveWeight (Optimization.hessianMatrix f x0) epsMin)
      cx x0 = WithLp.toLp 2 ![-(3 / 2 : ℝ), 1 / 2] := by
    rw [innerResidual_eq ((hf_fderiv x0).differentiableAt), hf_grad]
    simp
  have hF_ne : innerResidual f x0 (adaptiveWeight (Optimization.hessianMatrix f x0) epsMin)
      cx x0 ≠ 0 := by
    intro h0
    have h0' := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h0
    rw [hF_eq] at h0'
    norm_num at h0'
  have hdesc : ⟪innerResidual f x0 (adaptiveWeight (Optimization.hessianMatrix f x0) epsMin)
      cx x0, newtonStep (innerHessian f (adaptiveWeight (Optimization.hessianMatrix f x0) epsMin)
      cx x0) (innerResidual f x0 (adaptiveWeight (Optimization.hessianMatrix f x0) epsMin)
      cx x0)⟫_ℝ < 0 :=
    inner_newtonStep_neg_of_posDef hJ_pd hF_ne
  let d0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![13 / 38, -(4 / 19)]
  have hJ_mul : innerHessian f (adaptiveWeight (Optimization.hessianMatrix f x0) epsMin) cx x0 *ᵥ
      d0.ofLp = -(innerResidual f x0 (adaptiveWeight (Optimization.hessianMatrix f x0) epsMin)
      cx x0).ofLp := by
    rw [innerHessian_apply, regHessian_def, hF_eq, hw, hhess, hcx]
    ext i
    fin_cases i <;>
      simp [d0, diagWeightMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
      norm_num
  have hdz_eq : newtonStep (innerHessian f (adaptiveWeight (Optimization.hessianMatrix f x0) epsMin)
      cx x0) (innerResidual f x0 (adaptiveWeight (Optimization.hessianMatrix f x0) epsMin)
      cx x0) = d0 :=
    newtonStep_eq_of_mulVec hJ_pd.isUnit hJ_mul
  have hinner_val : ⟪innerResidual f x0 (adaptiveWeight (Optimization.hessianMatrix f x0) epsMin)
      cx x0, d0⟫_ℝ = -(47 / 76 : ℝ) := by
    rw [hF_eq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two]
    simp [d0]
    norm_num
  have hx0_d0 : x0 + (1 : ℝ) • d0 = WithLp.toLp 2 ![16 / 19, -(4 / 19)] := by
    ext i
    fin_cases i <;> simp [hx0, d0]; norm_num
  have harm : satisfiesArmijo (proximalMerit f x0
      (adaptiveWeight (Optimization.hessianMatrix f x0) epsMin) cx)
      (innerResidual f x0 (adaptiveWeight (Optimization.hessianMatrix f x0) epsMin) cx x0)
      x0 d0 1e-4 1 := by
    rw [satisfiesArmijo_iff, hinner_val, proximalMerit_anchor, proximalMerit_apply,
      weightedNormSq_apply, Fin.sum_univ_two, hw, hx0_d0, hf, hx0, hcx]
    simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hobj_lt : f (x0 + (1 : ℝ) • d0) < f x0 := by
    rw [hx0_d0, hf, hx0]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  refine ⟨hf_cd, hhess, hnot_pd, hw, hdom, hJ_pd, hF_ne, hdesc, 1, zero_lt_one, le_rfl, ?_, ?_⟩
  · simpa only [hdz_eq] using harm
  · simpa only [hdz_eq] using hobj_lt

/-- Intended-domain witness on the $C^\infty$ nonconvex objective
$f(x_0, x_1) = x_0^4 - 2 x_0^2 + x_0 x_1 + x_1^2$ at $x_0 = (1/2, 0)$ with
$\varepsilon_{\min} = 10^{-12}$ and $c_x = 2$: the Hessian at $x_0$ is symmetric and indefinite
(`¬ PosDef`), adaptive diagonal scaling yields `![3, 1]` and restores strict diagonal dominance and
positive definiteness of the inner Hessian, and the Newton step satisfies strict descent as well as
unit-step Armijo decrease and strict objective decrease. -/
theorem nonconvex_indefinite_adaptive_descent_witness :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
      x.ofLp 0 ^ 4 - 2 * x.ofLp 0 ^ 2 + x.ofLp 0 * x.ofLp 1 + x.ofLp 1 ^ 2
    let x0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 0]
    let epsMin : ℝ := (1e-12 : ℝ)
    let cx : ℝ := (2 : ℝ)
    let H := Optimization.hessianMatrix f x0
    let w := adaptiveWeight H epsMin
    let F := innerResidual f x0 w cx x0
    let dz := newtonStep (innerHessian f w cx x0) F
    ContDiff ℝ ⊤ f ∧
      H = Matrix.of ![![(-1 : ℝ), 1], ![1, 2]] ∧
      ¬ H.PosDef ∧
      w = ![3, 1] ∧
      StrictDiagDomCond H w cx ∧
      (innerHessian f w cx x0).PosDef ∧
      F ≠ 0 ∧
      ⟪F, dz⟫_ℝ < 0 ∧
      ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ satisfiesArmijo (proximalMerit f x0 w cx) F x0 dz 1e-4 s ∧
        f (x0 + s • dz) < f x0 :=
  nonconvex_indefinite_adaptive_descent_core _ _ _ _ rfl rfl rfl rfl

end NonconvexWitness

/-! ### 2. Three-dimensional outer method witness -/

section Fin3OuterWitness

private lemma outerStep_fin3_aux
    (f : EuclideanSpace ℝ (Fin 3) → ℝ) (x0 xStar : EuclideanSpace ℝ (Fin 3))
    (hf : f = fun x ↦ x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 + x.ofLp 2 ^ 2 +
      (1 / 2 : ℝ) * x.ofLp 0 * x.ofLp 1)
    (hx0 : x0 = WithLp.toLp 2 ![1, 1, 1])
    (hxStar : xStar = WithLp.toLp 2
      ![(1e-18 : ℝ) / (5 + (1e-18 : ℝ)),
        (1e-18 : ℝ) / (5 + (1e-18 : ℝ)),
        ((1e-18 : ℝ) * (1e-12 : ℝ)) / (2 + (1e-18 : ℝ) * (1e-12 : ℝ))]) :
    (outerStep f table1OuterParams (initOuterState f table1OuterParams x0)).status = .converged ∧
      (outerStep f table1OuterParams (initOuterState f table1OuterParams x0)).x = xStar ∧
      outerStationarityTest f xStar table1OuterParams.tauOuter ∧
      f xStar < f x0 := by
  let c : ℝ := (1e-18 : ℝ)
  let e : ℝ := (1e-12 : ℝ)
  let w : Fin 3 → ℝ := ![1 / 2, 1 / 2, e]
  let p0 : StrongDual ℝ (EuclideanSpace ℝ (Fin 3)) := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0
  let p1 : StrongDual ℝ (EuclideanSpace ℝ (Fin 3)) := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1
  let p2 : StrongDual ℝ (EuclideanSpace ℝ (Fin 3)) := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2
  have hf_fderiv : ∀ x : EuclideanSpace ℝ (Fin 3),
      HasFDerivAt f ((2 * x.ofLp 0 + (1 / 2 : ℝ) * x.ofLp 1) • p0 +
        ((1 / 2 : ℝ) * x.ofLp 0 + 2 * x.ofLp 1) • p1 + (2 * x.ofLp 2) • p2) x := by
    intro x
    rw [hf]
    have h0 := (p0.hasFDerivAt (x := x)).pow 2
    have h1 := (p1.hasFDerivAt (x := x)).pow 2
    have h2 := (p2.hasFDerivAt (x := x)).pow 2
    have h01 := ((p0.hasFDerivAt (x := x)).const_mul (1 / 2 : ℝ)).mul (p1.hasFDerivAt (x := x))
    refine (((h0.fun_add h1).fun_add h2).fun_add h01).congr_fderiv ?_
    ext v
    simp [p0, p1, p2]
    ring
  have hf_cd : ContDiff ℝ ⊤ f := by
    rw [hf]
    exact ((((p0.contDiff (n := (⊤ : WithTop ℕ∞))).pow 2).add
      ((p1.contDiff (n := (⊤ : WithTop ℕ∞))).pow 2)).add
      ((p2.contDiff (n := (⊤ : WithTop ℕ∞))).pow 2)).add
      ((contDiff_const.mul (p0.contDiff (n := (⊤ : WithTop ℕ∞)))).mul
        (p1.contDiff (n := (⊤ : WithTop ℕ∞))))
  have hf_grad : ∀ x : EuclideanSpace ℝ (Fin 3),
      gradient f x = WithLp.toLp 2 ![2 * x.ofLp 0 + (1 / 2 : ℝ) * x.ofLp 1,
        (1 / 2 : ℝ) * x.ofLp 0 + 2 * x.ofLp 1, 2 * x.ofLp 2] := by
    intro x
    refine (hasGradientAt_iff_hasFDerivAt.mpr ((hf_fderiv x).congr_fderiv ?_)).gradient
    ext v
    rw [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, dotProduct, Fin.sum_univ_three]
    simp [p0, p1, p2]
    ring
  have hf_hess : ∀ x : EuclideanSpace ℝ (Fin 3),
      Optimization.hessianMatrix f x =
        Matrix.of ![![(2 : ℝ), 1 / 2, 0], ![1 / 2, 2, 0], ![0, 0, 2]] := by
    intro x
    let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] StrongDual ℝ (EuclideanSpace ℝ (Fin 3)) :=
      ((2 : ℝ) • p0 + (1 / 2 : ℝ) • p1).smulRight p0 +
        ((1 / 2 : ℝ) • p0 + (2 : ℝ) • p1).smulRight p1 + ((2 : ℝ) • p2).smulRight p2
    have hfun : fderiv ℝ f = L := by
      ext y v
      rw [(hf_fderiv y).fderiv]
      simp [L, p0, p1, p2]
    have hL : HasFDerivAt (fderiv ℝ f) L x := hfun ▸ L.hasFDerivAt
    ext j k
    rw [Optimization.hessianMatrix_apply, hL.fderiv]
    fin_cases j <;> fin_cases k <;> simp [L, p0, p1, p2]
  have hepsMin : table1OuterParams.epsMin = e := rfl
  have hcxInit : table1OuterParams.cxInit = c := rfl
  have htauOuter : table1OuterParams.tauOuter = (1e-10 : ℝ) := rfl
  have hinner_eq : table1OuterParams.inner = table1InnerParams := rfl
  have hw0 : adaptiveWeight (Optimization.hessianMatrix f x0) table1OuterParams.epsMin = w := by
    ext i
    rw [adaptiveWeight_apply, rowAbsSum_apply, diagEntry_apply, hf_hess x0, hepsMin]
    fin_cases i <;> simp [Fin.sum_univ_three, w, e] <;> norm_num
  have hF0 : innerResidual f x0 w c x0 = WithLp.toLp 2 ![5 / 2, 5 / 2, 2] := by
    rw [innerResidual_eq ((hf_fderiv x0).differentiableAt), hf_grad x0]
    ext i
    fin_cases i <;> simp [hx0, w, diagWeightMatrix_def] <;> norm_num
  have hFStar : innerResidual f x0 w c xStar = 0 := by
    rw [innerResidual_eq ((hf_fderiv xStar).differentiableAt), hf_grad xStar]
    ext i
    simp only [PiLp.add_apply, PiLp.smul_apply, diagWeightMatrix_def, Matrix.mulVec_diagonal]
    fin_cases i <;> simp [hxStar, hx0, w, c, e] <;> field_simp <;> ring
  have hJ0_dom : StrictDiagDomCond (Optimization.hessianMatrix f x0) w c := by
    rw [strictDiagDomCond_iff]
    intro i
    rw [hf_hess x0, Matrix.offDiagRowSum_def]
    fin_cases i <;> simp [Fin.sum_univ_three, w, c, e] <;> norm_num
  have hJ0_pd : (innerHessian f w c x0).PosDef :=
    innerHessian_posDef ((hf_cd.of_le le_top).contDiffAt) hJ0_dom
  have hF0_ne : innerResidual f x0 w c x0 ≠ 0 := fun h0 ↦ by
    have h0' := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v.ofLp 0) h0
    rw [hF0] at h0'
    norm_num at h0'
  have hd_eq : xStar - x0 = WithLp.toLp 2
      ![-(5 / (5 + c)), -(5 / (5 + c)), -(2 / (2 + c * e))] := by
    ext i
    fin_cases i <;> simp [hxStar, hx0, c, e] <;> field_simp <;> ring
  have hJ0_mul : (innerHessian f w c x0) *ᵥ (x0 - xStar).ofLp = ![5 / 2, 5 / 2, 2] := by
    rw [innerHessian_apply, regHessian_def, hf_hess x0]
    ext i
    fin_cases i <;>
      simp [hx0, hxStar, w, c, e, diagWeightMatrix_def, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three] <;>
      field_simp <;> ring
  have hd0 : selectSearchDirection table1InnerParams.epsGrad (innerHessian f w c x0)
      (innerResidual f x0 w c x0) = xStar - x0 := by
    rw [selectSearchDirection_eq_newtonStep_of_posDef _ hJ0_pd hF0_ne]
    refine newtonStep_eq_of_mulVec hJ0_pd.isUnit ?_
    rw [← neg_sub x0 xStar, WithLp.ofLp_neg, Matrix.mulVec_neg, hJ0_mul, hF0, WithLp.ofLp_toLp]
  have hinner_d0 : ⟪innerResidual f x0 w c x0,
      selectSearchDirection table1InnerParams.epsGrad (innerHessian f w c x0)
        (innerResidual f x0 w c x0)⟫_ℝ = -(25 / (5 + c) + 4 / (2 + c * e)) := by
    rw [hd0, hd_eq, hF0, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Fin.sum_univ_three]
    simp
    ring
  have hM0 : proximalMerit f x0 w c x0 = 7 / 2 := by
    rw [proximalMerit_anchor, hf, hx0]
    norm_num
  have hMStar : proximalMerit f x0 w c xStar < 1 := by
    rw [proximalMerit_apply, weightedNormSq_apply, Fin.sum_univ_three, hf, hxStar, hx0]
    simp only [w, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    norm_num [c, e]
  have htauInner : table1InnerParams.tauInner = (1e-12 : ℝ) := rfl
  have htauScaled : table1InnerParams.tauScaled = (1e-16 : ℝ) := rfl
  have hc1 : table1InnerParams.c1 = (1e-4 : ℝ) := rfl
  have hsMin : table1InnerParams.sMin = (1e-20 : ℝ) := rfl
  have hjMax : table1InnerParams.jMax = 199 + 1 := rfl
  have hnMax : table1InnerParams.nMax = 19 + 1 := rfl
  have h19 : (19 : ℕ) = 18 + 1 := rfl
  have htauSmall : table1InnerParams.tauSmall = (1e-12 : ℝ) := rfl
  have hnStag : table1InnerParams.nStagnation = 3 := rfl
  have hnSmall : table1InnerParams.nSmall = 3 := rfl
  have hnot1 : ¬ innerUnscaledConverged (innerResidual f x0 w c x0)
      table1InnerParams.tauInner := by
    rw [innerUnscaledConverged_iff, hF0, l1VecNorm_apply, Fin.sum_univ_three, htauInner]
    norm_num
  have hJ0_x0 : (innerHessian f w c x0) *ᵥ x0.ofLp =
      ![5 / 2 + c / 2, 5 / 2 + c / 2, 2 + c * e] := by
    rw [innerHessian_apply, regHessian_def, hf_hess x0]
    ext i
    fin_cases i <;>
      simp [hx0, w, diagWeightMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring
  have hnot2 : ¬ innerScaledConverged (innerHessian f w c x0) x0
      (innerResidual f x0 w c x0) table1InnerParams.tauScaled := by
    rw [innerScaledConverged_iff, hF0, Fin.sum_univ_three, convScale_apply, convScale_apply,
      convScale_apply, hJ0_x0, htauScaled]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, c, e]
    norm_num
  have harm0 : satisfiesArmijo (proximalMerit f x0 w c) (innerResidual f x0 w c x0) x0
      (selectSearchDirection table1InnerParams.epsGrad (innerHessian f w c x0)
        (innerResidual f x0 w c x0)) table1InnerParams.c1 1 := by
    rw [satisfiesArmijo_iff, hinner_d0, one_smul, hd0, add_sub_cancel, hM0, hc1]
    have hbound : (1 : ℝ) ≤ 7 / 2 + (1e-4 : ℝ) * 1 * -(25 / (5 + c) + 4 / (2 + c * e)) := by
      norm_num [c, e]
    exact hMStar.le.trans hbound
  have hls0 : backtrackLineSearch (proximalMerit f x0 w c) (innerResidual f x0 w c x0) x0
      (selectSearchDirection table1InnerParams.epsGrad (innerHessian f w c x0)
        (innerResidual f x0 w c x0))
      table1InnerParams.c1 table1InnerParams.beta table1InnerParams.sMin
      table1InnerParams.jMax = some 1 := by
    classical
    rw [backtrackLineSearch_def, hjMax, backtrackLineSearchAux_succ]
    have hsmin : ¬ (1 : ℝ) < table1InnerParams.sMin := by rw [hsMin]; norm_num
    rw [ite_eq_right hsmin, ite_eq_left harm0]
  have hdesc0 : ⟪innerResidual f x0 w c x0, selectSearchDirection table1InnerParams.epsGrad
      (innerHessian f w c x0) (innerResidual f x0 w c x0)⟫_ℝ < 0 := by
    rw [hinner_d0]
    norm_num [c, e]
  have hstep_eq : x0 + (1 : ℝ) • selectSearchDirection table1InnerParams.epsGrad
      (innerHessian f w c x0) (innerResidual f x0 w c x0) = xStar := by
    rw [one_smul, hd0, add_sub_cancel]
  have hprod : isProductiveStep (innerResidual f x0 w c xStar)
      (innerResidual f x0 w c x0) table1InnerParams.gamma := by
    rw [isProductiveStep_iff, hFStar, unscaledResidual_def, l1VecNorm_zero]
    exact mul_nonneg table1InnerParams_wellFormed.gamma_pos.le (unscaledResidual_nonneg _)
  have hnot_small : ¬ isSmallStep x0 ((1 : ℝ) • selectSearchDirection table1InnerParams.epsGrad
      (innerHessian f w c x0) (innerResidual f x0 w c x0)) table1InnerParams.tauSmall := by
    rw [isSmallStep_iff, one_smul, hd0, hd_eq, htauSmall]
    have hnorm_x0 : linftyVecNorm x0 = 1 := by simp [linftyVecNorm_def, hx0, Fin.univ_succ]
    have hnorm_d : linftyVecNorm (WithLp.toLp 2
        ![-(5 / (5 + c)), -(5 / (5 + c)), -(2 / (2 + c * e))]) =
        2 / (2 + c * e) := by
      simp only [linftyVecNorm_def, Fin.univ_succ, Nat.zero_lt_succ, ↓reduceDIte]
      norm_num [c, e]
    rw [hnorm_x0, hnorm_d]
    norm_num [c, e]
  have hconv1 : innerUnscaledConverged (innerResidual f x0 w c xStar)
      table1InnerParams.tauInner := by
    rw [hFStar]
    exact innerUnscaledConverged_zero (by decide) table1InnerParams_wellFormed.tauInner_pos
  have hn_stag : ¬ table1InnerParams.nStagnation ≤ 0 := by rw [hnStag]; decide
  have hn_small : ¬ table1InnerParams.nSmall ≤ 0 := by rw [hnSmall]; decide
  have hinner_res : innerSolve f x0 w c table1InnerParams x0 =
      ⟨xStar, .unscaledConverged, 1⟩ := by
    rw [innerSolve_def, hnMax, innerSolveAux_succ,
      innerSolveStep_of_lineSearch f x0 w c table1InnerParams _ x0 0 0 0
        hnot1 hnot2 hdesc0 hls0 (hstep_eq ▸ hprod) hnot_small hn_stag hn_small,
      hstep_eq, h19, innerSolveAux_succ,
      innerSolveStep_of_unscaledConverged f x0 w c table1InnerParams _ xStar 1 0 0 hconv1]
  have hstat_star : outerStationarityTest f xStar table1OuterParams.tauOuter := by
    rw [outerStationarityTest_iff, hf_grad xStar, l1VecNorm_apply, Fin.sum_univ_three, htauOuter]
    simp only [hxStar, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two]
    norm_num [c, e]
  have hst1_status :
      (outerStep f table1OuterParams (initOuterState f table1OuterParams x0)).status =
        .converged := by
    classical
    rw [outerStep_def, ite_eq_right (not_not.mpr (initOuterState_status f table1OuterParams x0))]
    dsimp only
    simp only [initOuterState_xBar, initOuterState_w, hw0, initOuterState_cx, hcxInit,
      initOuterState_x, hinner_eq, hinner_res]
    have hacc : (⟨xStar, .unscaledConverged, 1⟩ : InnerResult 3).status.isAccepted = true := rfl
    rw [ite_eq_right (not_not.mpr (by simpa using hacc))]
    dsimp only
    rw [ite_eq_left ⟨hstat_star, Or.inl trivial⟩]
  have hst1_x :
      (outerStep f table1OuterParams (initOuterState f table1OuterParams x0)).x = xStar := by
    classical
    rw [outerStep_def, ite_eq_right (not_not.mpr (initOuterState_status f table1OuterParams x0))]
    dsimp only
    simp only [initOuterState_xBar, initOuterState_w, hw0, initOuterState_cx, hcxInit,
      initOuterState_x, hinner_eq, hinner_res]
    have hacc : (⟨xStar, .unscaledConverged, 1⟩ : InnerResult 3).status.isAccepted = true := rfl
    rw [ite_eq_right (not_not.mpr (by simpa using hacc))]
  have hobj_lt : f xStar < f x0 := by
    rw [hf, hxStar, hx0]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    norm_num [c, e]
  exact ⟨hst1_status, hst1_x, hstat_star, hobj_lt⟩

private lemma outerStep_fin3_core
    (f : EuclideanSpace ℝ (Fin 3) → ℝ) (x0 : EuclideanSpace ℝ (Fin 3))
    (hf : f = fun x ↦ x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 + x.ofLp 2 ^ 2 +
      (1 / 2 : ℝ) * x.ofLp 0 * x.ofLp 1)
    (hx0 : x0 = WithLp.toLp 2 ![1, 1, 1]) :
    let st1 := outerStep f table1OuterParams (initOuterState f table1OuterParams x0)
    st1.status = .converged ∧ f st1.x < f x0 := by
  dsimp only
  obtain ⟨hst, hx, _, hlt⟩ := outerStep_fin3_aux f x0 _ hf hx0 rfl
  exact ⟨hst, hx ▸ hlt⟩

private lemma outerRun_fin3_core
    (f : EuclideanSpace ℝ (Fin 3) → ℝ) (x0 xStar : EuclideanSpace ℝ (Fin 3))
    (hf : f = fun x ↦ x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 + x.ofLp 2 ^ 2 +
      (1 / 2 : ℝ) * x.ofLp 0 * x.ofLp 1)
    (hx0 : x0 = WithLp.toLp 2 ![1, 1, 1])
    (hxStar : xStar = WithLp.toLp 2
      ![(1e-18 : ℝ) / (5 + (1e-18 : ℝ)),
        (1e-18 : ℝ) / (5 + (1e-18 : ℝ)),
        ((1e-18 : ℝ) * (1e-12 : ℝ)) / (2 + (1e-18 : ℝ) * (1e-12 : ℝ))]) :
    let res := outerRun f table1OuterParams x0
    res.status = .converged ∧ res.x = xStar ∧
      outerStationarityTest f res.x table1OuterParams.tauOuter ∧ f res.x < f x0 := by
  dsimp only
  obtain ⟨hst, hx, hstat, hlt⟩ := outerStep_fin3_aux f x0 xStar hf hx0 hxStar
  have hellMax : table1OuterParams.ellMax = 999 + 1 := rfl
  have hrun_eq : outerRun f table1OuterParams x0 =
      outerStep f table1OuterParams (initOuterState f table1OuterParams x0) := by
    rw [outerRun_def, hellMax, outerRunAux_succ]
    exact outerRunAux_of_ne_running f table1OuterParams 999 (by simp [hst])
  rw [hrun_eq, hx]
  exact ⟨hst, rfl, hstat, hlt⟩

/-- Concrete `Fin 3` single-step outer witness on $f(x_0, x_1, x_2) = x_0^2 + x_1^2 + x_2^2 +
\frac{1}{2} x_0 x_1$ from $x_0 = (1, 1, 1)$ with `table1OuterParams`: `outerStep` terminates with
status `.converged` and strictly decreases the objective `f st1.x < f x0`. -/
theorem outerStep_fin3_witness :
    let f : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦
      x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 + x.ofLp 2 ^ 2 + (1 / 2 : ℝ) * x.ofLp 0 * x.ofLp 1
    let x0 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 1, 1]
    let st1 := outerStep f table1OuterParams (initOuterState f table1OuterParams x0)
    st1.status = .converged ∧ f st1.x < f x0 :=
  outerStep_fin3_core _ _ rfl rfl

/-- Concrete `Fin 3` outer-run witness on $f(x_0, x_1, x_2) = x_0^2 + x_1^2 + x_2^2 +
\frac{1}{2} x_0 x_1$ from $x_0 = (1, 1, 1)$ with `table1OuterParams`: `outerRun` terminates in
one step with status `.converged` at the exact proximal minimizer `xStar`, satisfies
`outerStationarityTest`, and strictly decreases the objective. -/
theorem outerRun_fin3_witness :
    let f : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦
      x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 + x.ofLp 2 ^ 2 + (1 / 2 : ℝ) * x.ofLp 0 * x.ofLp 1
    let x0 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 1, 1]
    let c : ℝ := (1e-18 : ℝ)
    let e : ℝ := (1e-12 : ℝ)
    let xStar : EuclideanSpace ℝ (Fin 3) :=
      WithLp.toLp 2 ![c / (5 + c), c / (5 + c), (c * e) / (2 + c * e)]
    let res := outerRun f table1OuterParams x0
    res.status = .converged ∧ res.x = xStar ∧
      outerStationarityTest f res.x table1OuterParams.tauOuter ∧ f res.x < f x0 :=
  outerRun_fin3_core _ _ _ rfl rfl rfl

end Fin3OuterWitness

/-! ### 3. Algorithm 2 $C^2$ errata counterexamples -/

section Alg2ErrataCounterexamples

private lemma alg2_c2_false_rejection_core
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) (z0 xBar : EuclideanSpace ℝ (Fin 2))
    (w : Fin 2 → ℝ) (cx : ℝ)
    (hf : f = fun x ↦ (1 / 2 : ℝ) * (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2))
    (hz0 : z0 = WithLp.toLp 2 ![1, 1]) (hxBar : xBar = 0)
    (hw : w = fun _ ↦ 1) (hcx : cx = 1) :
    let J := innerHessian f w cx z0
    let F := innerResidual f xBar w cx z0
    let dz := newtonStep J F
    ContDiff ℝ ⊤ f ∧
      J.PosDef ∧
      F ≠ 0 ∧
      ⟪F, dz⟫_ℝ < 0 ∧
      satisfiesArmijo (proximalMerit f xBar w cx) F z0 dz 1e-4 1 ∧
      alg2FallbackTrigger F dz ∧
      ¬ alg2QuadCheck J dz := by
  dsimp only
  let p0 : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0
  let p1 : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1
  have hf_cd : ContDiff ℝ ⊤ f := by
    rw [hf]
    exact contDiff_const.mul (((p0.contDiff (n := (⊤ : WithTop ℕ∞))).pow 2).add
      ((p1.contDiff (n := (⊤ : WithTop ℕ∞))).pow 2))
  have hf_fderiv : ∀ x : EuclideanSpace ℝ (Fin 2),
      HasFDerivAt f (x.ofLp 0 • p0 + x.ofLp 1 • p1) x := by
    intro x
    rw [hf]
    have h0 := (p0.hasFDerivAt (x := x)).pow 2
    have h1 := (p1.hasFDerivAt (x := x)).pow 2
    refine ((h0.fun_add h1).const_mul (1 / 2 : ℝ)).congr_fderiv ?_
    ext v
    simp [p0, p1]
    ring
  have hf_grad : gradient f z0 = z0 := by
    refine (hasGradientAt_iff_hasFDerivAt.mpr ((hf_fderiv z0).congr_fderiv ?_)).gradient
    ext v
    rw [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, dotProduct, Fin.sum_univ_two]
    simp [hz0, p0, p1]
  have hf_hess : Optimization.hessianMatrix f z0 = Matrix.of ![![(1 : ℝ), 0], ![0, 1]] := by
    let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) :=
      p0.smulRight p0 + p1.smulRight p1
    have hfun : fderiv ℝ f = L := by
      ext y v
      rw [(hf_fderiv y).fderiv]
      simp [L, p0, p1]
    have hL : HasFDerivAt (fderiv ℝ f) L z0 := hfun ▸ L.hasFDerivAt
    ext j k
    rw [Optimization.hessianMatrix_apply, hL.fderiv]
    fin_cases j <;> fin_cases k <;> simp [L, p0, p1]
  have hdom : StrictDiagDomCond (Optimization.hessianMatrix f z0) w cx := by
    rw [strictDiagDomCond_iff]
    intro i
    rw [hf_hess, Matrix.offDiagRowSum_def]
    fin_cases i <;> simp [Fin.sum_univ_two, hw, hcx]
  have hJ_pd : (innerHessian f w cx z0).PosDef :=
    innerHessian_posDef ((hf_cd.of_le le_top).contDiffAt) hdom
  have hF_eq : innerResidual f xBar w cx z0 = WithLp.toLp 2 ![2, 2] := by
    rw [innerResidual_eq ((hf_fderiv z0).differentiableAt), hf_grad]
    ext i
    fin_cases i <;> simp [hz0, hxBar, hw, hcx, diagWeightMatrix_def] <;> norm_num
  have hF_ne : innerResidual f xBar w cx z0 ≠ 0 := fun h0 ↦ by
    have h0' := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h0
    rw [hF_eq] at h0'
    norm_num at h0'
  have hJ_mul : innerHessian f w cx z0 *ᵥ z0.ofLp = (innerResidual f xBar w cx z0).ofLp := by
    rw [innerHessian_apply, regHessian_def, hf_hess, hF_eq]
    ext i
    fin_cases i <;>
      simp [hz0, hw, hcx, diagWeightMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
      norm_num
  have hdz_eq : newtonStep (innerHessian f w cx z0) (innerResidual f xBar w cx z0) = -z0 :=
    newtonStep_eq_of_mulVec hJ_pd.isUnit (by rw [WithLp.ofLp_neg, Matrix.mulVec_neg, hJ_mul])
  have hdesc : ⟪innerResidual f xBar w cx z0,
      newtonStep (innerHessian f w cx z0) (innerResidual f xBar w cx z0)⟫_ℝ < 0 :=
    inner_newtonStep_neg_of_posDef hJ_pd hF_ne
  have hinner_val : ⟪innerResidual f xBar w cx z0,
      newtonStep (innerHessian f w cx z0) (innerResidual f xBar w cx z0)⟫_ℝ = -4 := by
    rw [hdz_eq, hF_eq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Fin.sum_univ_two]
    simp [hz0]
    norm_num
  have harm : satisfiesArmijo (proximalMerit f xBar w cx)
      (innerResidual f xBar w cx z0) z0
      (newtonStep (innerHessian f w cx z0) (innerResidual f xBar w cx z0)) 1e-4 1 := by
    rw [satisfiesArmijo_iff, hinner_val, one_smul, hdz_eq, add_neg_cancel, ← hxBar,
      proximalMerit_anchor, proximalMerit_apply, weightedNormSq_apply, Fin.sum_univ_two,
      hf, hz0, hxBar, hw, hcx]
    simp
    norm_num
  exact ⟨hf_cd, hJ_pd, hF_ne, hdesc, harm,
    alg2FallbackTrigger_of_newtonStep_posDef hJ_pd hF_ne,
    not_alg2QuadCheck_of_posDef hJ_pd _⟩

/-- Compiling $C^\infty$ counterexample to the sign errors in the inner loop:
on $f(x_0, x_1) = \frac{1}{2}(x_0^2 + x_1^2)$ at $z_0 = (1, 1)$ with `xBar = 0`, `w = 1`, `cx = 1`,
the inner Hessian is SPD, the Newton step is strict descent and satisfies unit-step Armijo
decrease, yet triggers `alg2FallbackTrigger` and fails `alg2QuadCheck`. -/
theorem alg2_c2_false_rejection_counterexample :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
      (1 / 2 : ℝ) * (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2)
    let z0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let xBar : EuclideanSpace ℝ (Fin 2) := 0
    let w : Fin 2 → ℝ := fun _ ↦ 1
    let cx : ℝ := 1
    let J := innerHessian f w cx z0
    let F := innerResidual f xBar w cx z0
    let dz := newtonStep J F
    ContDiff ℝ ⊤ f ∧
      J.PosDef ∧
      F ≠ 0 ∧
      ⟪F, dz⟫_ℝ < 0 ∧
      satisfiesArmijo (proximalMerit f xBar w cx) F z0 dz 1e-4 1 ∧
      alg2FallbackTrigger F dz ∧
      ¬ alg2QuadCheck J dz :=
  alg2_c2_false_rejection_core _ _ _ _ _ rfl rfl rfl rfl rfl

private lemma alg2_c2_false_ascent_acceptance_core
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) (z0 xBar : EuclideanSpace ℝ (Fin 2))
    (w : Fin 2 → ℝ) (cx : ℝ)
    (hf : f = fun x ↦ x.ofLp 0 ^ 3 + 4 * x.ofLp 0 + x.ofLp 1 ^ 2)
    (hz0 : z0 = WithLp.toLp 2 ![-1, 0]) (hxBar : xBar = 0)
    (hw : w = fun _ ↦ 1) (hcx : cx = 1) :
    let J := innerHessian f w cx z0
    let F := innerResidual f xBar w cx z0
    let dz := newtonStep J F
    ContDiff ℝ ⊤ f ∧
      IsUnit J ∧
      F ≠ 0 ∧
      0 < ⟪F, dz⟫_ℝ ∧
      (∀ s : ℝ, 0 < s →
        proximalMerit f xBar w cx z0 < proximalMerit f xBar w cx (z0 + s • dz)) ∧
      (∀ s : ℝ, 0 < s → ¬ satisfiesArmijo (proximalMerit f xBar w cx) F z0 dz 1e-4 s) ∧
      alg2QuadCheck J dz ∧
      ¬ alg2FallbackTrigger F dz := by
  dsimp only
  let p0 : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0
  let p1 : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1
  have hf_cd : ContDiff ℝ ⊤ f := by
    rw [hf]
    exact (((p0.contDiff (n := (⊤ : WithTop ℕ∞))).pow 3).add
      (contDiff_const.mul (p0.contDiff (n := (⊤ : WithTop ℕ∞))))).add
      ((p1.contDiff (n := (⊤ : WithTop ℕ∞))).pow 2)
  have hf_fderiv : ∀ x : EuclideanSpace ℝ (Fin 2),
      HasFDerivAt f ((3 * x.ofLp 0 ^ 2 + 4) • p0 + (2 * x.ofLp 1) • p1) x := by
    intro x
    rw [hf]
    have h03 := (p0.hasFDerivAt (x := x)).pow 3
    have h01 := (p0.hasFDerivAt (x := x)).const_mul (4 : ℝ)
    have h12 := (p1.hasFDerivAt (x := x)).pow 2
    refine ((h03.fun_add h01).fun_add h12).congr_fderiv ?_
    ext v
    simp only [add_apply, smul_apply, smul_eq_mul, p0, p1, EuclideanSpace.coe_proj,
      nsmul_eq_mul, Nat.cast_ofNat, Nat.add_one_sub_one]
    ring
  have hf_grad : gradient f z0 = WithLp.toLp 2 ![7, 0] := by
    refine (hasGradientAt_iff_hasFDerivAt.mpr ((hf_fderiv z0).congr_fderiv ?_)).gradient
    ext v
    rw [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, dotProduct, Fin.sum_univ_two]
    simp [hz0, p0, p1]
    ring
  have hf_hess : Optimization.hessianMatrix f z0 = Matrix.of ![![(-6 : ℝ), 0], ![0, 2]] := by
    let g0 : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ 3 * y.ofLp 0 ^ 2 + 4
    let g1 : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ 2 * y.ofLp 1
    have hfun : fderiv ℝ f = fun y ↦ g0 y • p0 + g1 y • p1 := by
      ext y v
      rw [(hf_fderiv y).fderiv]
    have hg0 : HasFDerivAt g0 ((-6 : ℝ) • p0) z0 := by
      have h03 := ((p0.hasFDerivAt (x := z0)).pow 2).const_mul (3 : ℝ)
      refine (h03.add_const (4 : ℝ)).congr_fderiv ?_
      ext v
      simp [hz0, p0]
      ring
    have hg1 : HasFDerivAt g1 ((2 : ℝ) • p1) z0 := (p1.hasFDerivAt (x := z0)).const_mul (2 : ℝ)
    have hsnd : HasFDerivAt (fderiv ℝ f)
        ((((-6 : ℝ) • p0).smulRight p0) + (((2 : ℝ) • p1).smulRight p1)) z0 := by
      rw [hfun]
      exact (hg0.smul_const p0).fun_add (hg1.smul_const p1)
    ext j k
    rw [Optimization.hessianMatrix_apply, hsnd.fderiv]
    fin_cases j <;> fin_cases k <;> simp [p0, p1]
  have hJ_diag : innerHessian f w cx z0 = Matrix.diagonal ![-5, 3] := by
    rw [innerHessian_apply, regHessian_def, hf_hess]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hw, hcx, diagWeightMatrix_def] <;> norm_num
  have hJ_unit : IsUnit (innerHessian f w cx z0) := by
    rw [hJ_diag, Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal, isUnit_iff_ne_zero,
      Fin.prod_univ_two]
    norm_num
  have hF_eq : innerResidual f xBar w cx z0 = WithLp.toLp 2 ![6, 0] := by
    rw [innerResidual_eq ((hf_fderiv z0).differentiableAt), hf_grad]
    ext i
    fin_cases i <;> simp [hz0, hxBar, hw, hcx, diagWeightMatrix_def]; norm_num
  have hF_ne : innerResidual f xBar w cx z0 ≠ 0 := fun h0 ↦ by
    have h0' := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h0
    rw [hF_eq] at h0'
    norm_num at h0'
  let d0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![6 / 5, 0]
  have hJ_mul : innerHessian f w cx z0 *ᵥ d0.ofLp = -(innerResidual f xBar w cx z0).ofLp := by
    rw [hJ_diag, hF_eq]
    ext i
    fin_cases i <;> simp [d0, Matrix.mulVec_diagonal]; norm_num
  have hdz_eq : newtonStep (innerHessian f w cx z0) (innerResidual f xBar w cx z0) = d0 :=
    newtonStep_eq_of_mulVec hJ_unit hJ_mul
  have hinner_val : ⟪innerResidual f xBar w cx z0,
      newtonStep (innerHessian f w cx z0) (innerResidual f xBar w cx z0)⟫_ℝ = 36 / 5 := by
    rw [hdz_eq, hF_eq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Fin.sum_univ_two]
    simp [d0]
    norm_num
  have hasc : 0 < ⟪innerResidual f xBar w cx z0,
      newtonStep (innerHessian f w cx z0) (innerResidual f xBar w cx z0)⟫_ℝ := by
    rw [hinner_val]
    norm_num
  have hdiff_id : ∀ s : ℝ,
      proximalMerit f xBar w cx
          (z0 + s • newtonStep (innerHessian f w cx z0) (innerResidual f xBar w cx z0)) -
        proximalMerit f xBar w cx z0 =
        (6 / 5 * s) * ((6 / 5 * s - 5 / 4) ^ 2 + 71 / 16) := by
    intro s
    rw [hdz_eq, proximalMerit_apply, proximalMerit_apply, weightedNormSq_apply,
      weightedNormSq_apply, Fin.sum_univ_two, Fin.sum_univ_two, hf, hz0, hxBar, hw, hcx]
    simp only [sub_zero, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_toLp,
      Matrix.cons_val_zero, Matrix.cons_val_one, d0]
    ring
  have hinc : ∀ s : ℝ, 0 < s →
      proximalMerit f xBar w cx z0 <
        proximalMerit f xBar w cx
          (z0 + s • newtonStep (innerHessian f w cx z0) (innerResidual f xBar w cx z0)) := by
    intro s hs0
    have hpoly : 0 < (6 / 5 * s) * ((6 / 5 * s - 5 / 4) ^ 2 + 71 / 16) := by
      nlinarith [sq_nonneg (6 / 5 * s - 5 / 4)]
    linarith [hdiff_id s]
  have hno_armijo : ∀ s : ℝ, 0 < s →
      ¬ satisfiesArmijo (proximalMerit f xBar w cx) (innerResidual f xBar w cx z0) z0
        (newtonStep (innerHessian f w cx z0) (innerResidual f xBar w cx z0)) 1e-4 s := by
    intro s hs0 harm
    rw [satisfiesArmijo_iff, hinner_val] at harm
    have hpoly : 0 < (6 / 5 * s) * ((6 / 5 * s - 5 / 4) ^ 2 + 71 / 16) -
        (1e-4 : ℝ) * s * (36 / 5) := by
      have hrew : (6 / 5 * s) * ((6 / 5 * s - 5 / 4) ^ 2 + 71 / 16) -
          (1e-4 : ℝ) * s * (36 / 5) =
          (6 / 5 * s) * ((6 / 5 * s - 5 / 4) ^ 2 + (71 / 16 - 6 * (1e-4 : ℝ))) := by ring
      rw [hrew]
      nlinarith [sq_nonneg (6 / 5 * s - 5 / 4)]
    linarith [hdiff_id s]
  exact ⟨hf_cd, hJ_unit, hF_ne, hasc, hinc, hno_armijo,
    (alg2QuadCheck_newtonStep_iff _ hJ_unit).mpr hasc,
    not_alg2FallbackTrigger_of_ascent hasc⟩

/-- Compiling $C^\infty$ counterexample to the sign errors in the inner loop:
on the $C^\infty$ cubic $f(x_0, x_1) = x_0^3 + 4 x_0 + x_1^2$ at $z_0 = (-1, 0)$ with `xBar = 0`,
`w = 1`, `cx = 1`, the regularized inner Hessian is invertible and indefinite, the Newton step is
a strict ascent direction (`0 < ⟪F, dz⟫_ℝ`) along which the proximal merit strictly increases and
the Armijo condition fails for every positive step length `s > 0`, yet passes `alg2QuadCheck` and
fails to trigger `alg2FallbackTrigger`. -/
theorem alg2_c2_false_ascent_acceptance_counterexample :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x.ofLp 0 ^ 3 + 4 * x.ofLp 0 + x.ofLp 1 ^ 2
    let z0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 0]
    let xBar : EuclideanSpace ℝ (Fin 2) := 0
    let w : Fin 2 → ℝ := fun _ ↦ 1
    let cx : ℝ := 1
    let J := innerHessian f w cx z0
    let F := innerResidual f xBar w cx z0
    let dz := newtonStep J F
    ContDiff ℝ ⊤ f ∧
      IsUnit J ∧
      F ≠ 0 ∧
      0 < ⟪F, dz⟫_ℝ ∧
      (∀ s : ℝ, 0 < s →
        proximalMerit f xBar w cx z0 < proximalMerit f xBar w cx (z0 + s • dz)) ∧
      (∀ s : ℝ, 0 < s → ¬ satisfiesArmijo (proximalMerit f xBar w cx) F z0 dz 1e-4 s) ∧
      alg2QuadCheck J dz ∧
      ¬ alg2FallbackTrigger F dz :=
  alg2_c2_false_ascent_acceptance_core _ _ _ _ _ rfl rfl rfl rfl rfl

private lemma alg2_c2_quadratic_ascent_core
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) (z0 xBar : EuclideanSpace ℝ (Fin 2))
    (w : Fin 2 → ℝ) (cx : ℝ)
    (hf : f = fun x ↦ -(x.ofLp 0 ^ 2) + x.ofLp 1 ^ 2)
    (hz0 : z0 = WithLp.toLp 2 ![1, 0]) (hxBar : xBar = 0)
    (hw : w = fun _ ↦ 1) (hcx : cx = 1) :
    let J := innerHessian f w cx z0
    let F := innerResidual f xBar w cx z0
    let dz := newtonStep J F
    ContDiff ℝ ⊤ f ∧
      IsUnit J ∧
      F ≠ 0 ∧
      0 < ⟪F, dz⟫_ℝ ∧
      (∀ s : ℝ, 0 < s → s < 2 →
        proximalMerit f xBar w cx z0 < proximalMerit f xBar w cx (z0 + s • dz)) ∧
      alg2QuadCheck J dz ∧
      ¬ alg2FallbackTrigger F dz := by
  dsimp only
  let p0 : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0
  let p1 : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1
  have hf_cd : ContDiff ℝ ⊤ f := by
    rw [hf]
    exact (((p0.contDiff (n := (⊤ : WithTop ℕ∞))).pow 2).neg).add
      ((p1.contDiff (n := (⊤ : WithTop ℕ∞))).pow 2)
  have hf_fderiv : ∀ x : EuclideanSpace ℝ (Fin 2),
      HasFDerivAt f ((-2 * x.ofLp 0) • p0 + (2 * x.ofLp 1) • p1) x := by
    intro x
    rw [hf]
    have h0 := ((p0.hasFDerivAt (x := x)).pow 2).neg
    have h1 := (p1.hasFDerivAt (x := x)).pow 2
    refine (h0.fun_add h1).congr_fderiv ?_
    ext v
    simp [p0, p1]
  have hf_grad : gradient f z0 = WithLp.toLp 2 ![-2, 0] := by
    refine (hasGradientAt_iff_hasFDerivAt.mpr ((hf_fderiv z0).congr_fderiv ?_)).gradient
    ext v
    rw [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, dotProduct, Fin.sum_univ_two]
    simp [hz0, p0, p1]
    ring
  have hf_hess : Optimization.hessianMatrix f z0 = Matrix.of ![![(-2 : ℝ), 0], ![0, 2]] := by
    let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) :=
      ((-2 : ℝ) • p0).smulRight p0 + ((2 : ℝ) • p1).smulRight p1
    have hfun : fderiv ℝ f = L := by
      ext y v
      rw [(hf_fderiv y).fderiv]
      simp [L, p0, p1]
    have hL : HasFDerivAt (fderiv ℝ f) L z0 := hfun ▸ L.hasFDerivAt
    ext j k
    rw [Optimization.hessianMatrix_apply, hL.fderiv]
    fin_cases j <;> fin_cases k <;> simp [L, p0, p1]
  have hJ_diag : innerHessian f w cx z0 = Matrix.diagonal ![-1, 3] := by
    rw [innerHessian_apply, regHessian_def, hf_hess]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hw, hcx, diagWeightMatrix_def] <;> norm_num
  have hJ_unit : IsUnit (innerHessian f w cx z0) := by
    rw [hJ_diag, Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal, isUnit_iff_ne_zero,
      Fin.prod_univ_two]
    norm_num
  have hF_eq : innerResidual f xBar w cx z0 = WithLp.toLp 2 ![-1, 0] := by
    rw [innerResidual_eq ((hf_fderiv z0).differentiableAt), hf_grad]
    ext i
    fin_cases i <;> simp [hz0, hxBar, hw, hcx, diagWeightMatrix_def]; norm_num
  have hF_ne : innerResidual f xBar w cx z0 ≠ 0 := fun h0 ↦ by
    have h0' := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h0
    rw [hF_eq] at h0'
    norm_num at h0'
  have hJ_mul : innerHessian f w cx z0 *ᵥ (-z0).ofLp = -(innerResidual f xBar w cx z0).ofLp := by
    rw [hJ_diag, hF_eq]
    ext i
    fin_cases i <;> simp [hz0, Matrix.mulVec_diagonal]
  have hdz_eq : newtonStep (innerHessian f w cx z0) (innerResidual f xBar w cx z0) = -z0 :=
    newtonStep_eq_of_mulVec hJ_unit hJ_mul
  have hasc : 0 < ⟪innerResidual f xBar w cx z0,
      newtonStep (innerHessian f w cx z0) (innerResidual f xBar w cx z0)⟫_ℝ := by
    rw [hdz_eq, hF_eq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Fin.sum_univ_two]
    simp [hz0]
  have hinc : ∀ s : ℝ, 0 < s → s < 2 →
      proximalMerit f xBar w cx z0 <
        proximalMerit f xBar w cx
          (z0 + s • newtonStep (innerHessian f w cx z0) (innerResidual f xBar w cx z0)) := by
    intro s hs0 hs2
    rw [hdz_eq, proximalMerit_apply, proximalMerit_apply, weightedNormSq_apply,
      weightedNormSq_apply, Fin.sum_univ_two, Fin.sum_univ_two, hf, hz0, hxBar, hw, hcx]
    simp only [sub_zero, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul,
      WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hdiff : -((1 : ℝ) + s * -1) ^ 2 + (0 + s * -0) ^ 2 +
        (1 / 2) * (1 * (1 + s * -1) ^ 2 + 1 * (0 + s * -0) ^ 2) -
        (-((1 : ℝ) ^ 2) + 0 ^ 2 + (1 / 2) * (1 * 1 ^ 2 + 1 * 0 ^ 2)) = s * (2 - s) / 2 := by
      ring
    have hpos : 0 < s * (2 - s) / 2 := by nlinarith
    linarith
  exact ⟨hf_cd, hJ_unit, hF_ne, hasc, hinc,
    (alg2QuadCheck_newtonStep_iff _ hJ_unit).mpr hasc,
    not_alg2FallbackTrigger_of_ascent hasc⟩

/-- Compiling $C^\infty$ quadratic counterexample to the sign errors in the inner loop:
on the indefinite quadratic $f(x_0, x_1) = -x_0^2 + x_1^2$ at $z_0 = (1, 0)$ with `xBar = 0`,
`w = 1`, `cx = 1`, the regularized inner Hessian is invertible and indefinite, the Newton step is
a strict ascent direction (`0 < ⟪F, dz⟫_ℝ`) along which the proximal merit strictly increases for
every trial step length `0 < s < 2` (including every line-search step `0 < s ≤ 1`), yet passes
`alg2QuadCheck` and fails to trigger `alg2FallbackTrigger`. -/
theorem alg2_c2_quadratic_ascent_counterexample :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ -(x.ofLp 0 ^ 2) + x.ofLp 1 ^ 2
    let z0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let J := innerHessian f (fun _ ↦ 1) 1 z0
    let F := innerResidual f 0 (fun _ ↦ 1) 1 z0
    let dz := newtonStep J F
    ContDiff ℝ ⊤ f ∧
      IsUnit J ∧
      F ≠ 0 ∧
      0 < ⟪F, dz⟫_ℝ ∧
      (∀ s : ℝ, 0 < s → s < 2 →
        proximalMerit f 0 (fun _ ↦ 1) 1 z0 < proximalMerit f 0 (fun _ ↦ 1) 1 (z0 + s • dz)) ∧
      alg2QuadCheck J dz ∧
      ¬ alg2FallbackTrigger F dz :=
  alg2_c2_quadratic_ascent_core _ _ 0 (fun _ ↦ 1) 1 rfl rfl rfl rfl rfl

end Alg2ErrataCounterexamples

end Papers.arxiv_2608_03349
