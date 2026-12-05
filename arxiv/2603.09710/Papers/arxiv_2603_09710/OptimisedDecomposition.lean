module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Kania, Grzegorz Lewicki,
   "($\lambda^+$)-injective Banach spaces", arXiv:2603.09710 (staged 2026-03-10),
   https://arxiv.org/abs/2603.09710. Original paper copyright (c) 2026 Tomasz Kania, Grzegorz
   Lewicki, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.BanachLocalTheory.Injective.Basic
public import PaperLib.Analysis.BanachLocalTheory.Injective.LinftyUnitInterval
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import TauCeti.Analysis.Normed.Module.BanachMazur

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-!
# An Optimised Quantitative Decomposition: Proof of Theorem B

This module formalizes Section 5 (`sec:optimised`), Theorem B, and Corollary `cor:linfty-ellinfty`
of Tomasz Kania and Grzegorz Lewicki, *($\lambda^+$)-injective Banach spaces* (`arXiv:2603.09710`).

Given isometrically square Banach spaces $X, Y$ over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$
each linearly isometric to a $1$-complemented subspace of the other, we construct the explicit
one-parameter family of continuous linear isomorphisms
$W_a = U_a \circ S \circ T_a \colon X \xrightarrow{\sim} Y$ ($a > 0$), prove
$\|W_a\|, \|W_a^{-1}\| \le K(a)$ with $K(a)^2 = g(a) := 2a + 9 + 12/a + 4/a^2$, verify that $g$
attains its unique positive global minimum $9 + 6\sqrt{3}$ at $a = 1 + \sqrt{3}$, and deduce
Theorem B and $d_{\mathrm{BM}}(L_\infty[0, 1], \ell_\infty) \le 9 + 6\sqrt{3} < (3 + \sqrt{2})^2$.
All declarations are proved under standard Lean axioms.

## Main declarations

- `optMu`, `optNu`, `optB`, `optBound`, `optG`, `hasDerivAt_optG`, `optG_deriv_num_eq_zero_iff`,
  `optG_one_add_sqrt_three`, `nine_add_six_sqrt_three_le_optG`: parameter family and optimality.
- `decompT`, `decompS`, `decompU`, `decompW`, `decompW_apply`, `decompW_symm_apply`,
  `norm_decompW_le`, `norm_decompW_symm_le`, `norm_decompW_mul_symm_le`: explicit isomorphism
  factorization and norm estimates.
- `exists_equiv_norm_mul_symm_le_optG`, `theorem_B`: parameterized decomposition and Theorem B.
- `cor_LInfty_unitInterval_lp_infty`, `cor_LInfty_Icc_lp_infty`,
  `nine_add_six_sqrt_three_lt_korpalski_plebanek`, `theorem_B_witness_LInfty_lp_infty_real`:
  Corollary `cor:linfty-ellinfty`, numerical comparisons, and intended-domain non-vacuity witness.

## Source correspondence (`main.tex`, lines 168–194, 516–702)

- Lines 539–544, 666–673: `optMu`, `optNu`, `optB`, `optBound`, `optG`, `mul_optNu`,
  `optB_mul_optMu_add_two`, `two_mul_optNu_add_sqrt`, `optBound_sq`, `optG_one_add_sqrt_three`,
  `hasDerivAt_optG`, `optG_deriv_num_eq_zero_iff`, `nine_add_six_sqrt_three_le_optG`.
- Lines 545–664: `decompT`, `decompS`, `decompU`, `decompW`, `decompW_apply`, `decompW_symm_apply`,
  `norm_decompW_le`, `norm_decompW_symm_le`, `norm_decompW_mul_symm_le`.
- `theoremB`, `thm:optimised`, Remark (lines 178–186, 520–529, 697–702):
  `exists_equiv_norm_mul_symm_le_optG`, `theorem_B`.
- `corollarystar`, `cor:linfty-ellinfty` (lines 188–194, 675–695):
  `cor_LInfty_unitInterval_lp_infty`, `cor_LInfty_Icc_lp_infty`, `korpalski_plebanek_bound_eq`,
  `nine_add_six_sqrt_three_lt_korpalski_plebanek`, `nine_add_six_sqrt_three_lt`,
  `nine_add_six_sqrt_three_gt`, `theorem_B_witness_LInfty_lp_infty_real`.

## Formalization Notes

None.
-/

public section
open scoped ENNReal
universe u v

namespace Papers.arxiv_2603_09710

section ParameterFamily

/-- The scaling parameter $\mu(a) := 1 / a$ in the optimised decomposition. -/
noncomputable def optMu (a : ℝ) : ℝ := 1 / a
/-- The scaling parameter $\nu(a) := \sqrt{2a + 1} / a$ in the optimised decomposition. -/
noncomputable def optNu (a : ℝ) : ℝ := Real.sqrt (2 * a + 1) / a
/-- The scaling parameter $b(a) := a / \sqrt{2a + 1}$ in the optimised decomposition. -/
noncomputable def optB (a : ℝ) : ℝ := a / Real.sqrt (2 * a + 1)
/-- The operator-norm bound $K(a) := \frac{a + 2}{a}\sqrt{2a + 1}$ for both $W_a$ and $W_a^{-1}$. -/
noncomputable def optBound (a : ℝ) : ℝ := (a + 2) / a * Real.sqrt (2 * a + 1)
/-- The quadratic distortion bound $g(a) := 2a + 9 + 12 / a + 4 / a^2 = K(a)^2$. -/
noncomputable def optG (a : ℝ) : ℝ := 2 * a + 9 + 12 / a + 4 / a ^ 2
/-- Defining formula for `optMu`. -/
theorem optMu_def (a : ℝ) : optMu a = 1 / a := (rfl)
/-- Defining formula for `optNu`. -/
theorem optNu_def (a : ℝ) : optNu a = Real.sqrt (2 * a + 1) / a := (rfl)
/-- Defining formula for `optB`. -/
theorem optB_def (a : ℝ) : optB a = a / Real.sqrt (2 * a + 1) := (rfl)
/-- Defining formula for `optBound`. -/
theorem optBound_def (a : ℝ) : optBound a = (a + 2) / a * Real.sqrt (2 * a + 1) := (rfl)
/-- Defining formula for `optG`. -/
theorem optG_def (a : ℝ) : optG a = 2 * a + 9 + 12 / a + 4 / a ^ 2 := (rfl)
/-- Positivity of `optMu a` for `0 < a`. -/
theorem optMu_pos {a : ℝ} (ha : 0 < a) : 0 < optMu a := by rw [optMu_def]; positivity
/-- Positivity of `optNu a` for `0 < a`. -/
theorem optNu_pos {a : ℝ} (ha : 0 < a) : 0 < optNu a := by rw [optNu_def]; positivity
/-- Positivity of `optB a` for `0 < a`. -/
theorem optB_pos {a : ℝ} (ha : 0 < a) : 0 < optB a := by rw [optB_def]; positivity
/-- Positivity of `optBound a` for `0 < a`. -/
theorem optBound_pos {a : ℝ} (ha : 0 < a) : 0 < optBound a := by rw [optBound_def]; positivity
/-- Reciprocal identity $b(a) = \nu(a)^{-1}$. -/
theorem optB_eq_inv_optNu (a : ℝ) : optB a = (optNu a)⁻¹ := by rw [optB_def, optNu_def, inv_div]
/-- Parameter identity $a \nu(a) = \sqrt{2a + 1}$ for `0 < a`. -/
theorem mul_optNu {a : ℝ} (ha : 0 < a) : a * optNu a = Real.sqrt (2 * a + 1) := by
  rw [optNu_def, mul_div_cancel₀ _ ha.ne']
/-- Parameter identity $b(a)(\mu(a) + 2) = \sqrt{2a + 1}$ for `0 < a`. -/
theorem optB_mul_optMu_add_two {a : ℝ} (ha : 0 < a) :
    optB a * (optMu a + 2) = Real.sqrt (2 * a + 1) := by
  calc optB a * (optMu a + 2) = (a * (1 / a + 2)) / Real.sqrt (2 * a + 1) := by
        rw [optB_def, optMu_def, div_mul_eq_mul_div]
    _ = (2 * a + 1) / Real.sqrt (2 * a + 1) := by congr 1; field_simp [ha.ne']; ring
    _ = Real.sqrt (2 * a + 1) := by
        rw [div_eq_iff (Real.sqrt_pos.2 (by linarith)).ne', Real.mul_self_sqrt (by linarith)]
/-- Parameter identity $2\nu(a) + \sqrt{2a + 1} = K(a)$ for `0 < a`. -/
theorem two_mul_optNu_add_sqrt {a : ℝ} (ha : 0 < a) :
    2 * optNu a + Real.sqrt (2 * a + 1) = optBound a := by
  rw [optNu_def, optBound_def]; field_simp [ha.ne']; ring
/-- Squaring identity $K(a)^2 = g(a)$ for `0 < a`. -/
theorem optBound_sq {a : ℝ} (ha : 0 < a) : (optBound a) ^ 2 = optG a := by
  rw [optBound_def, optG_def, mul_pow, Real.sq_sqrt (by linarith)]; field_simp [ha.ne']; ring
/-- Value of $g$ at the minimizer $a = 1 + \sqrt{3}$: $g(1 + \sqrt{3}) = 9 + 6\sqrt{3}$. -/
theorem optG_one_add_sqrt_three : optG (1 + Real.sqrt 3) = 9 + 6 * Real.sqrt 3 := by
  have hpos : (0 : ℝ) < 1 + Real.sqrt 3 := by positivity
  rw [optG_def]; field_simp [hpos.ne']; nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]

/-- Derivative of $g$: $g'(a) = 2(a^3 - 6a - 4)/a^3$ for every $a \ne 0$. -/
theorem hasDerivAt_optG {a : ℝ} (ha : a ≠ 0) :
    HasDerivAt optG (2 * (a ^ 3 - 6 * a - 4) / a ^ 3) a := by
  have h1 : HasDerivAt (fun x : ℝ ↦ 2 * x + 9) 2 a := by
    simpa using ((hasDerivAt_id a).const_mul (2 : ℝ)).add_const (9 : ℝ)
  have h2 : HasDerivAt (fun x : ℝ ↦ 12 / x) (-12 / a ^ 2) a := by
    convert (hasDerivAt_inv ha).const_mul (12 : ℝ) using 1 <;> [ext x; skip] <;>
      [rw [div_eq_mul_inv]; ring]
  have h3 : HasDerivAt (fun x : ℝ ↦ 4 / x ^ 2) (-8 / a ^ 3) a := by
    have hpow : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * a) a := by simpa using hasDerivAt_pow 2 a
    convert (hpow.fun_inv (pow_ne_zero 2 ha)).const_mul (4 : ℝ) using 1
    · ext x; rw [div_eq_mul_inv]
    · field_simp [ha]; ring
  have hsum : HasDerivAt optG (2 + (-12 / a ^ 2) + (-8 / a ^ 3)) a :=
    (funext fun x ↦ (optG_def x).symm) ▸ (h1.fun_add h2).fun_add h3
  convert hsum using 1; field_simp [ha]; ring

/-- The unique positive root of the numerator $a^3 - 6a - 4$ of $g'(a)$ is $a = 1 + \sqrt{3}$. -/
theorem optG_deriv_num_eq_zero_iff {a : ℝ} (ha : 0 < a) :
    a ^ 3 - 6 * a - 4 = 0 ↔ a = 1 + Real.sqrt 3 := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  constructor
  · intro h
    have hfac : (a + 2) * ((a - 1) ^ 2 - 3) = 0 := by linarith
    have hquad : (a - 1) ^ 2 = 3 := by rcases mul_eq_zero.1 hfac with h1 | h2 <;> linarith
    have hdiff : (a - 1 - Real.sqrt 3) * (a - 1 + Real.sqrt 3) = 0 := by nlinarith [hsq, hquad]
    rcases mul_eq_zero.1 hdiff with h1 | h2
    · linarith
    · nlinarith [hsq, Real.sqrt_pos.2 (show (0 : ℝ) < 3 by norm_num)]
  · rintro rfl; nlinarith [hsq]

/-- Global optimality of $a = 1 + \sqrt{3}$ on $(0, \infty)$: $9 + 6\sqrt{3} \le g(a)$. -/
theorem nine_add_six_sqrt_three_le_optG {a : ℝ} (ha : 0 < a) :
    9 + 6 * Real.sqrt 3 ≤ optG a := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hcoef : 0 < 2 * a + (4 - 2 * Real.sqrt 3) := by nlinarith [hsq, Real.sqrt_nonneg 3]
  have hdiff : optG a - (9 + 6 * Real.sqrt 3) =
      (2 * a + (4 - 2 * Real.sqrt 3)) * (a - (1 + Real.sqrt 3)) ^ 2 / a ^ 2 := by
    rw [optG_def]; field_simp [ha.ne']; nlinarith [hsq]
  have hnonneg : 0 ≤ optG a - (9 + 6 * Real.sqrt 3) := by rw [hdiff]; positivity
  linarith

end ParameterFamily

section ExplicitDecomposition

/-- For any continuous linear retraction `P : E →L[𝕜] M`, `x - P x` lies in `ker P`. -/
theorem sub_retraction_mem_ker {𝕜 : Type u} [NontriviallyNormedField 𝕜] {E : Type v}
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] {M : Submodule 𝕜 E}
    (P : E →L[𝕜] M) (hP : ∀ x : M, P x = x) (x : E) :
    x - (P x : E) ∈ LinearMap.ker P.toLinearMap := by
  change P (x - (P x : E)) = 0; rw [map_sub, hP (P x), sub_self]

private theorem norm_ofReal_smul_of_nonneg {𝕜 : Type u} [RCLike 𝕜] {E : Type v}
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] {r : ℝ} (hr : 0 ≤ r) (v : E) :
    ‖RCLike.ofReal (K := 𝕜) r • v‖ = r * ‖v‖ := by
  rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg hr]
private theorem ofReal_smul_ofReal_smul {𝕜 : Type u} [RCLike 𝕜] {E : Type v}
    [AddCommMonoid E] [Module 𝕜 E] (r s : ℝ) (v : E) :
    RCLike.ofReal (K := 𝕜) r • (RCLike.ofReal (K := 𝕜) s • v) =
      RCLike.ofReal (K := 𝕜) (r * s) • v := by rw [smul_smul, RCLike.ofReal_mul]
private theorem norm_retraction_apply_le {𝕜 : Type u} [NontriviallyNormedField 𝕜] {E : Type v}
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] {M : Submodule 𝕜 E}
    (P : E →L[𝕜] M) (hP_norm : ‖P‖ ≤ 1) (x : E) : ‖P x‖ ≤ ‖x‖ :=
  (P.le_opNorm x).trans ((mul_le_mul_of_nonneg_right hP_norm (norm_nonneg x)).trans_eq (one_mul _))
private theorem norm_sub_retraction_le {𝕜 : Type u} [NontriviallyNormedField 𝕜] {E : Type v}
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] {M : Submodule 𝕜 E}
    (P : E →L[𝕜] M) (hP_norm : ‖P‖ ≤ 1) (x : E) : ‖x - (P x : E)‖ ≤ 2 * ‖x‖ :=
  (norm_sub_le x (P x : E)).trans <|
    (add_le_add le_rfl (norm_retraction_apply_le P hP_norm x)).trans_eq (two_mul _).symm
private noncomputable def scaleProdCLM {𝕜 : Type u} [RCLike 𝕜] (A B : Type v)
    [SeminormedAddCommGroup A] [NormedSpace 𝕜 A] [SeminormedAddCommGroup B] [NormedSpace 𝕜 B]
    (r s : ℝ) : (A × B) →L[𝕜] (A × B) :=
  ((RCLike.ofReal (K := 𝕜) r • ContinuousLinearMap.fst 𝕜 A B)).prod
    (RCLike.ofReal (K := 𝕜) s • ContinuousLinearMap.snd 𝕜 A B)
private noncomputable def compKerCLM {𝕜 : Type u} [NontriviallyNormedField 𝕜] {E : Type v}
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] {M : Submodule 𝕜 E}
    (P : E →L[𝕜] M) (hP : ∀ x : M, P x = x) : E →L[𝕜] LinearMap.ker P.toLinearMap :=
  (ContinuousLinearMap.id 𝕜 E - M.subtypeL.comp P).codRestrict (LinearMap.ker P.toLinearMap)
    (sub_retraction_mem_ker P hP)

variable {𝕜 : Type u} [RCLike 𝕜] {X Y : Type v}
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- The first factor $T_a \colon X \xrightarrow{\sim} (Y \oplus_\infty Y) \oplus_\infty \ker P$:
$T_a(x) = (\nu \psi_1(\eta^{-1} P x),\; \mu \psi_2(\eta^{-1} P x),\; x - P x)$. -/
noncomputable def decompT {X' : Submodule 𝕜 X} (P : X →L[𝕜] X') (hP : ∀ x : X', P x = x)
    (η : Y ≃ₗᵢ[𝕜] X') (ψ : Y ≃ₗᵢ[𝕜] Y × Y) {a : ℝ} (ha : 0 < a) :
    X ≃L[𝕜] ((Y × Y) × LinearMap.ker P.toLinearMap) :=
  ContinuousLinearEquiv.equivOfInverse
    (((scaleProdCLM Y Y (optNu a) (optMu a)).comp (ψ.toLinearIsometry.toContinuousLinearMap.comp
      (η.symm.toLinearIsometry.toContinuousLinearMap.comp P))).prod (compKerCLM P hP))
    (((X'.subtypeL.comp (η.toLinearIsometry.toContinuousLinearMap.comp
      (ψ.symm.toLinearIsometry.toContinuousLinearMap.comp (scaleProdCLM Y Y (optNu a)⁻¹ a)))).comp
      (ContinuousLinearMap.fst 𝕜 (Y × Y) _)) +
      (LinearMap.ker P.toLinearMap).subtypeL.comp (ContinuousLinearMap.snd 𝕜 (Y × Y) _))
    (fun x ↦ by
      change (η (ψ.symm (RCLike.ofReal (K := 𝕜) (optNu a)⁻¹ •
        (RCLike.ofReal (K := 𝕜) (optNu a) • (ψ (η.symm (P x))).1), RCLike.ofReal (K := 𝕜) a •
        (RCLike.ofReal (K := 𝕜) (optMu a) • (ψ (η.symm (P x))).2))) : X) + (x - (P x : X)) = x
      rw [ofReal_smul_ofReal_smul, inv_mul_cancel₀ (optNu_pos ha).ne', RCLike.ofReal_one, one_smul,
        ofReal_smul_ofReal_smul, optMu_def, mul_one_div_cancel ha.ne', RCLike.ofReal_one, one_smul,
        Prod.mk.eta, ψ.symm_apply_apply, η.apply_symm_apply, add_sub_cancel])
    (fun ⟨⟨y₁, y₂⟩, ⟨e, he⟩⟩ ↦ by
      set v : X' := η (ψ.symm (RCLike.ofReal (K := 𝕜) (optNu a)⁻¹ • y₁,
        RCLike.ofReal (K := 𝕜) a • y₂))
      have hPv : P ((v : X) + e) = v := by rw [map_add, hP v, show P e = 0 from he, add_zero]
      have hη : ψ (η.symm (P ((v : X) + e))) =
          (RCLike.ofReal (K := 𝕜) (optNu a)⁻¹ • y₁, RCLike.ofReal (K := 𝕜) a • y₂) := by
        rw [hPv]; simp [v]
      ext : 1
      · ext : 1
        · change RCLike.ofReal (K := 𝕜) (optNu a) • (ψ (η.symm (P ((v : X) + e)))).1 = y₁
          rw [hη, ofReal_smul_ofReal_smul, mul_inv_cancel₀ (optNu_pos ha).ne', RCLike.ofReal_one,
            one_smul]
        · change RCLike.ofReal (K := 𝕜) (optMu a) • (ψ (η.symm (P ((v : X) + e)))).2 = y₂
          rw [hη, ofReal_smul_ofReal_smul, optMu_def, one_div_mul_cancel ha.ne', RCLike.ofReal_one,
            one_smul]
      · apply Subtype.ext; change ((v : X) + e) - (P ((v : X) + e) : X) = e
        rw [hPv, add_sub_cancel_left])

@[simp]
theorem decompT_apply {X' : Submodule 𝕜 X} (P : X →L[𝕜] X') (hP : ∀ x : X', P x = x)
    (η : Y ≃ₗᵢ[𝕜] X') (ψ : Y ≃ₗᵢ[𝕜] Y × Y) {a : ℝ} (ha : 0 < a) (x : X) :
    decompT P hP η ψ ha x = ((RCLike.ofReal (K := 𝕜) (optNu a) • (ψ (η.symm (P x))).1,
      RCLike.ofReal (K := 𝕜) (optMu a) • (ψ (η.symm (P x))).2),
      ⟨x - (P x : X), sub_retraction_mem_ker P hP x⟩) := (rfl)

@[simp]
theorem decompT_symm_apply {X' : Submodule 𝕜 X} (P : X →L[𝕜] X') (hP : ∀ x : X', P x = x)
    (η : Y ≃ₗᵢ[𝕜] X') (ψ : Y ≃ₗᵢ[𝕜] Y × Y) {a : ℝ} (ha : 0 < a)
    (p : (Y × Y) × LinearMap.ker P.toLinearMap) :
    (decompT P hP η ψ ha).symm p = (η (ψ.symm (RCLike.ofReal (K := 𝕜) (optNu a)⁻¹ • p.1.1,
      RCLike.ofReal (K := 𝕜) a • p.1.2)) : X) + (p.2 : X) := (rfl)

/-- The middle swap operator $S \colon (Y \oplus_\infty Y) \oplus_\infty \ker P \xrightarrow{\sim}
(X \oplus_\infty X) \oplus_\infty \ker R$:
$S(y_1, y_2, e) = (\theta^{-1} R y_1,\; \eta y_2 + e,\; y_1 - R y_1)$. -/
noncomputable def decompS {X' : Submodule 𝕜 X} {Y' : Submodule 𝕜 Y}
    (P : X →L[𝕜] X') (hP : ∀ x : X', P x = x) (R : Y →L[𝕜] Y') (hR : ∀ y : Y', R y = y)
    (θ : X ≃ₗᵢ[𝕜] Y') (η : Y ≃ₗᵢ[𝕜] X') :
    ((Y × Y) × LinearMap.ker P.toLinearMap) ≃L[𝕜] ((X × X) × LinearMap.ker R.toLinearMap) :=
  let y₁L := (ContinuousLinearMap.fst 𝕜 Y Y).comp (ContinuousLinearMap.fst 𝕜 (Y × Y) _)
  let y₂L := (ContinuousLinearMap.snd 𝕜 Y Y).comp (ContinuousLinearMap.fst 𝕜 (Y × Y) _)
  let eL := (LinearMap.ker P.toLinearMap).subtypeL.comp (ContinuousLinearMap.snd 𝕜 (Y × Y) _)
  let x₁L := (ContinuousLinearMap.fst 𝕜 X X).comp (ContinuousLinearMap.fst 𝕜 (X × X) _)
  let x₂L := (ContinuousLinearMap.snd 𝕜 X X).comp (ContinuousLinearMap.fst 𝕜 (X × X) _)
  let fL := (LinearMap.ker R.toLinearMap).subtypeL.comp (ContinuousLinearMap.snd 𝕜 (X × X) _)
  ContinuousLinearEquiv.equivOfInverse
    ((((θ.symm.toLinearIsometry.toContinuousLinearMap.comp R).comp y₁L).prod
      ((X'.subtypeL.comp (η.toLinearIsometry.toContinuousLinearMap.comp y₂L)) + eL)).prod
      ((compKerCLM R hR).comp y₁L))
    ((((Y'.subtypeL.comp (θ.toLinearIsometry.toContinuousLinearMap.comp x₁L)) + fL).prod
      ((η.symm.toLinearIsometry.toContinuousLinearMap.comp P).comp x₂L)).prod
      ((compKerCLM P hP).comp x₂L))
    (fun ⟨⟨y₁, y₂⟩, ⟨e, he⟩⟩ ↦ by
      have hPsum : P ((η y₂ : X) + e) = η y₂ := by
        rw [map_add, hP (η y₂), show P e = 0 from he, add_zero]
      ext : 1
      · ext : 1
        · change (θ (θ.symm (R y₁)) : Y) + (y₁ - (R y₁ : Y)) = y₁
          rw [θ.apply_symm_apply, add_sub_cancel]
        · change η.symm (P ((η y₂ : X) + e)) = y₂; rw [hPsum, η.symm_apply_apply]
      · apply Subtype.ext; change ((η y₂ : X) + e) - (P ((η y₂ : X) + e) : X) = e
        rw [hPsum, add_sub_cancel_left])
    (fun ⟨⟨x₁, x₂⟩, ⟨f, hf⟩⟩ ↦ by
      have hRsum : R ((θ x₁ : Y) + f) = θ x₁ := by
        rw [map_add, hR (θ x₁), show R f = 0 from hf, add_zero]
      ext : 1
      · ext : 1
        · change θ.symm (R ((θ x₁ : Y) + f)) = x₁; rw [hRsum, θ.symm_apply_apply]
        · change (η (η.symm (P x₂)) : X) + (x₂ - (P x₂ : X)) = x₂
          rw [η.apply_symm_apply, add_sub_cancel]
      · apply Subtype.ext; change ((θ x₁ : Y) + f) - (R ((θ x₁ : Y) + f) : Y) = f
        rw [hRsum, add_sub_cancel_left])

@[simp]
theorem decompS_apply {X' : Submodule 𝕜 X} {Y' : Submodule 𝕜 Y}
    (P : X →L[𝕜] X') (hP : ∀ x : X', P x = x) (R : Y →L[𝕜] Y') (hR : ∀ y : Y', R y = y)
    (θ : X ≃ₗᵢ[𝕜] Y') (η : Y ≃ₗᵢ[𝕜] X') (p : (Y × Y) × LinearMap.ker P.toLinearMap) :
    decompS P hP R hR θ η p = ((θ.symm (R p.1.1), (η p.1.2 : X) + (p.2 : X)),
      ⟨p.1.1 - (R p.1.1 : Y), sub_retraction_mem_ker R hR p.1.1⟩) := (rfl)

@[simp]
theorem decompS_symm_apply {X' : Submodule 𝕜 X} {Y' : Submodule 𝕜 Y}
    (P : X →L[𝕜] X') (hP : ∀ x : X', P x = x) (R : Y →L[𝕜] Y') (hR : ∀ y : Y', R y = y)
    (θ : X ≃ₗᵢ[𝕜] Y') (η : Y ≃ₗᵢ[𝕜] X') (q : (X × X) × LinearMap.ker R.toLinearMap) :
    (decompS P hP R hR θ η).symm q = (((θ q.1.1 : Y) + (q.2 : Y), η.symm (P q.1.2)),
      ⟨q.1.2 - (P q.1.2 : X), sub_retraction_mem_ker P hP q.1.2⟩) := (rfl)

/-- The third factor $U_a \colon (X \oplus_\infty X) \oplus_\infty \ker R \xrightarrow{\sim} Y$:
$U_a(x_1, x_2, f) = \theta \varphi^{-1}(a x_1,\; b x_2) + f$. -/
noncomputable def decompU {Y' : Submodule 𝕜 Y} (R : Y →L[𝕜] Y') (hR : ∀ y : Y', R y = y)
    (θ : X ≃ₗᵢ[𝕜] Y') (φ : X ≃ₗᵢ[𝕜] X × X) {a : ℝ} (ha : 0 < a) :
    ((X × X) × LinearMap.ker R.toLinearMap) ≃L[𝕜] Y :=
  ContinuousLinearEquiv.equivOfInverse
    (((Y'.subtypeL.comp (θ.toLinearIsometry.toContinuousLinearMap.comp
      (φ.symm.toLinearIsometry.toContinuousLinearMap.comp (scaleProdCLM X X a (optB a))))).comp
      (ContinuousLinearMap.fst 𝕜 (X × X) _)) +
      (LinearMap.ker R.toLinearMap).subtypeL.comp (ContinuousLinearMap.snd 𝕜 (X × X) _))
    (((scaleProdCLM X X (optMu a) (optNu a)).comp (φ.toLinearIsometry.toContinuousLinearMap.comp
      (θ.symm.toLinearIsometry.toContinuousLinearMap.comp R))).prod (compKerCLM R hR))
    (fun ⟨⟨x₁, x₂⟩, ⟨f, hf⟩⟩ ↦ by
      set w : Y' := θ (φ.symm (RCLike.ofReal (K := 𝕜) a • x₁,
        RCLike.ofReal (K := 𝕜) (optB a) • x₂))
      have hRw : R ((w : Y) + f) = w := by rw [map_add, hR w, show R f = 0 from hf, add_zero]
      have hθ : φ (θ.symm (R ((w : Y) + f))) =
          (RCLike.ofReal (K := 𝕜) a • x₁, RCLike.ofReal (K := 𝕜) (optB a) • x₂) := by
        rw [hRw]; simp [w]
      ext : 1
      · ext : 1
        · change RCLike.ofReal (K := 𝕜) (optMu a) • (φ (θ.symm (R ((w : Y) + f)))).1 = x₁
          rw [hθ, ofReal_smul_ofReal_smul, optMu_def, one_div_mul_cancel ha.ne', RCLike.ofReal_one,
            one_smul]
        · change RCLike.ofReal (K := 𝕜) (optNu a) • (φ (θ.symm (R ((w : Y) + f)))).2 = x₂
          rw [hθ, ofReal_smul_ofReal_smul, optB_eq_inv_optNu, mul_inv_cancel₀ (optNu_pos ha).ne',
            RCLike.ofReal_one, one_smul]
      · apply Subtype.ext; change ((w : Y) + f) - (R ((w : Y) + f) : Y) = f
        rw [hRw, add_sub_cancel_left])
    (fun y ↦ by
      change (θ (φ.symm (RCLike.ofReal (K := 𝕜) a •
        (RCLike.ofReal (K := 𝕜) (optMu a) • (φ (θ.symm (R y))).1),
        RCLike.ofReal (K := 𝕜) (optB a) •
        (RCLike.ofReal (K := 𝕜) (optNu a) • (φ (θ.symm (R y))).2))) : Y) + (y - (R y : Y)) = y
      rw [ofReal_smul_ofReal_smul, optMu_def, mul_one_div_cancel ha.ne', RCLike.ofReal_one,
        one_smul, ofReal_smul_ofReal_smul, optB_eq_inv_optNu, inv_mul_cancel₀ (optNu_pos ha).ne',
        RCLike.ofReal_one, one_smul, Prod.mk.eta, φ.symm_apply_apply, θ.apply_symm_apply,
        add_sub_cancel])

@[simp]
theorem decompU_apply {Y' : Submodule 𝕜 Y} (R : Y →L[𝕜] Y') (hR : ∀ y : Y', R y = y)
    (θ : X ≃ₗᵢ[𝕜] Y') (φ : X ≃ₗᵢ[𝕜] X × X) {a : ℝ} (ha : 0 < a)
    (q : (X × X) × LinearMap.ker R.toLinearMap) :
    decompU R hR θ φ ha q = (θ (φ.symm (RCLike.ofReal (K := 𝕜) a • q.1.1,
      RCLike.ofReal (K := 𝕜) (optB a) • q.1.2)) : Y) + (q.2 : Y) := (rfl)

@[simp]
theorem decompU_symm_apply {Y' : Submodule 𝕜 Y} (R : Y →L[𝕜] Y') (hR : ∀ y : Y', R y = y)
    (θ : X ≃ₗᵢ[𝕜] Y') (φ : X ≃ₗᵢ[𝕜] X × X) {a : ℝ} (ha : 0 < a) (y : Y) :
    (decompU R hR θ φ ha).symm y = ((RCLike.ofReal (K := 𝕜) (optMu a) • (φ (θ.symm (R y))).1,
      RCLike.ofReal (K := 𝕜) (optNu a) • (φ (θ.symm (R y))).2),
      ⟨y - (R y : Y), sub_retraction_mem_ker R hR y⟩) := (rfl)

/-- The explicit one-parameter continuous linear isomorphism
$W_a := U_a \circ S \circ T_a \colon X \xrightarrow{\sim} Y$ induced by $1$-complemented isometric
copies and isometric squareness decompositions. -/
noncomputable def decompW {X' : Submodule 𝕜 X} {Y' : Submodule 𝕜 Y}
    (P : X →L[𝕜] X') (hP : ∀ x : X', P x = x) (R : Y →L[𝕜] Y') (hR : ∀ y : Y', R y = y)
    (θ : X ≃ₗᵢ[𝕜] Y') (η : Y ≃ₗᵢ[𝕜] X') (φ : X ≃ₗᵢ[𝕜] X × X) (ψ : Y ≃ₗᵢ[𝕜] Y × Y)
    {a : ℝ} (ha : 0 < a) : X ≃L[𝕜] Y :=
  (decompT P hP η ψ ha).trans ((decompS P hP R hR θ η).trans (decompU R hR θ φ ha))

/-- Defining factorization $W_a = U_a \circ S \circ T_a$. -/
theorem decompW_def {X' : Submodule 𝕜 X} {Y' : Submodule 𝕜 Y}
    (P : X →L[𝕜] X') (hP : ∀ x : X', P x = x) (R : Y →L[𝕜] Y') (hR : ∀ y : Y', R y = y)
    (θ : X ≃ₗᵢ[𝕜] Y') (η : Y ≃ₗᵢ[𝕜] X') (φ : X ≃ₗᵢ[𝕜] X × X) (ψ : Y ≃ₗᵢ[𝕜] Y × Y)
    {a : ℝ} (ha : 0 < a) : decompW P hP R hR θ η φ ψ ha =
      (decompT P hP η ψ ha).trans ((decompS P hP R hR θ η).trans (decompU R hR θ φ ha)) := (rfl)

/-- Explicit coordinate expansion of $W_a x$. -/
theorem decompW_apply {X' : Submodule 𝕜 X} {Y' : Submodule 𝕜 Y}
    (P : X →L[𝕜] X') (hP : ∀ x : X', P x = x) (R : Y →L[𝕜] Y') (hR : ∀ y : Y', R y = y)
    (θ : X ≃ₗᵢ[𝕜] Y') (η : Y ≃ₗᵢ[𝕜] X') (φ : X ≃ₗᵢ[𝕜] X × X) (ψ : Y ≃ₗᵢ[𝕜] Y × Y)
    {a : ℝ} (ha : 0 < a) (x : X) :
    decompW P hP R hR θ η φ ψ ha x = (θ (φ.symm
      (RCLike.ofReal (K := 𝕜) (a * optNu a) • θ.symm (R (ψ (η.symm (P x))).1),
        RCLike.ofReal (K := 𝕜) (optB a) •
          (RCLike.ofReal (K := 𝕜) (optMu a) • (η (ψ (η.symm (P x))).2 : X) + (x - (P x : X))))) :
        Y) + RCLike.ofReal (K := 𝕜) (optNu a) •
        ((ψ (η.symm (P x))).1 - (R (ψ (η.symm (P x))).1 : Y)) := by
  simp only [decompW, ContinuousLinearEquiv.trans_apply, decompT_apply, decompS_apply,
    decompU_apply, map_smul, ofReal_smul_ofReal_smul, Submodule.coe_smul_of_tower, smul_sub]

/-- Explicit coordinate expansion of $W_a^{-1} y$. -/
theorem decompW_symm_apply {X' : Submodule 𝕜 X} {Y' : Submodule 𝕜 Y}
    (P : X →L[𝕜] X') (hP : ∀ x : X', P x = x) (R : Y →L[𝕜] Y') (hR : ∀ y : Y', R y = y)
    (θ : X ≃ₗᵢ[𝕜] Y') (η : Y ≃ₗᵢ[𝕜] X') (φ : X ≃ₗᵢ[𝕜] X × X) (ψ : Y ≃ₗᵢ[𝕜] Y × Y)
    {a : ℝ} (ha : 0 < a) (y : Y) :
    (decompW P hP R hR θ η φ ψ ha).symm y = (η (ψ.symm
      (RCLike.ofReal (K := 𝕜) (optNu a)⁻¹ •
          (RCLike.ofReal (K := 𝕜) (optMu a) • (θ (φ (θ.symm (R y))).1 : Y) + (y - (R y : Y))),
        RCLike.ofReal (K := 𝕜) (a * optNu a) • η.symm (P (φ (θ.symm (R y))).2))) : X) +
      RCLike.ofReal (K := 𝕜) (optNu a) •
        ((φ (θ.symm (R y))).2 - (P (φ (θ.symm (R y))).2 : X)) := by
  simp only [decompW, ContinuousLinearEquiv.symm_trans_apply, decompU_symm_apply,
    decompS_symm_apply, decompT_symm_apply, map_smul, ofReal_smul_ofReal_smul,
    Submodule.coe_smul_of_tower, smul_sub]

/-- Forward operator-norm bound $\|W_a\| \le K(a) = 2\nu(a) + \sqrt{2a + 1}$. -/
theorem norm_decompW_le {X' : Submodule 𝕜 X} {Y' : Submodule 𝕜 Y}
    (P : X →L[𝕜] X') (hP : ∀ x : X', P x = x) (hP_norm : ‖P‖ ≤ 1)
    (R : Y →L[𝕜] Y') (hR : ∀ y : Y', R y = y) (hR_norm : ‖R‖ ≤ 1)
    (θ : X ≃ₗᵢ[𝕜] Y') (η : Y ≃ₗᵢ[𝕜] X') (φ : X ≃ₗᵢ[𝕜] X × X) (ψ : Y ≃ₗᵢ[𝕜] Y × Y)
    {a : ℝ} (ha : 0 < a) :
    ‖((decompW P hP R hR θ η φ ψ ha : X ≃L[𝕜] Y) : X →L[𝕜] Y)‖ ≤ optBound a := by
  refine ContinuousLinearMap.opNorm_le_bound _ (optBound_pos ha).le fun x ↦ ?_
  change ‖decompW P hP R hR θ η φ ψ ha x‖ ≤ optBound a * ‖x‖; rw [decompW_apply]
  set u : Y := η.symm (P x)
  have hu : ‖u‖ ≤ ‖x‖ := by simpa [u] using norm_retraction_apply_le P hP_norm x
  have hψ1 : ‖(ψ u).1‖ ≤ ‖x‖ := (norm_fst_le (ψ u)).trans ((ψ.norm_map u).trans_le hu)
  have hψ2 : ‖(ψ u).2‖ ≤ ‖x‖ := (norm_snd_le (ψ u)).trans ((ψ.norm_map u).trans_le hu)
  set c₁ : X := RCLike.ofReal (K := 𝕜) (a * optNu a) • θ.symm (R (ψ u).1)
  set c₂ : X := RCLike.ofReal (K := 𝕜) (optB a) •
    (RCLike.ofReal (K := 𝕜) (optMu a) • (η (ψ u).2 : X) + (x - (P x : X)))
  have h1 : ‖c₁‖ ≤ Real.sqrt (2 * a + 1) * ‖x‖ := by
    rw [norm_ofReal_smul_of_nonneg (mul_nonneg ha.le (optNu_pos ha).le), mul_optNu ha,
      θ.symm.norm_map]
    exact mul_le_mul_of_nonneg_left ((norm_retraction_apply_le R hR_norm _).trans hψ1)
      (Real.sqrt_nonneg _)
  have h2 : ‖c₂‖ ≤ Real.sqrt (2 * a + 1) * ‖x‖ := by
    dsimp only [c₂]; rw [norm_ofReal_smul_of_nonneg (optB_pos ha).le]
    have ha1 : ‖RCLike.ofReal (K := 𝕜) (optMu a) • (η (ψ u).2 : X)‖ ≤ optMu a * ‖x‖ := by
      rw [norm_ofReal_smul_of_nonneg (optMu_pos ha).le]
      exact mul_le_mul_of_nonneg_left ((η.norm_map (ψ u).2).trans_le hψ2) (optMu_pos ha).le
    have hsum : ‖RCLike.ofReal (K := 𝕜) (optMu a) • (η (ψ u).2 : X) + (x - (P x : X))‖ ≤
        (optMu a + 2) * ‖x‖ := by
      linarith [norm_add_le (RCLike.ofReal (K := 𝕜) (optMu a) • (η (ψ u).2 : X)) (x - (P x : X)),
        norm_sub_retraction_le P hP_norm x]
    calc optB a * ‖_‖ ≤ optB a * ((optMu a + 2) * ‖x‖) :=
          mul_le_mul_of_nonneg_left hsum (optB_pos ha).le
      _ = Real.sqrt (2 * a + 1) * ‖x‖ := by rw [← mul_assoc, optB_mul_optMu_add_two ha]
  have hterm1 : ‖(θ (φ.symm (c₁, c₂)) : Y)‖ ≤ Real.sqrt (2 * a + 1) * ‖x‖ := by
    change ‖θ (φ.symm (c₁, c₂))‖ ≤ _; rw [θ.norm_map, φ.symm.norm_map, Prod.norm_def]
    exact max_le h1 h2
  have hterm2 : ‖RCLike.ofReal (K := 𝕜) (optNu a) • ((ψ u).1 - (R (ψ u).1 : Y))‖ ≤
      2 * optNu a * ‖x‖ := by
    rw [norm_ofReal_smul_of_nonneg (optNu_pos ha).le]
    nlinarith [(norm_sub_retraction_le R hR_norm (ψ u).1).trans
      (mul_le_mul_of_nonneg_left hψ1 zero_le_two), optNu_pos ha]
  calc ‖(θ (φ.symm (c₁, c₂)) : Y) + _‖ ≤ ‖(θ (φ.symm (c₁, c₂)) : Y)‖ + ‖_‖ := norm_add_le _ _
    _ ≤ Real.sqrt (2 * a + 1) * ‖x‖ + 2 * optNu a * ‖x‖ := add_le_add hterm1 hterm2
    _ = optBound a * ‖x‖ := by rw [← two_mul_optNu_add_sqrt ha]; ring

private noncomputable def prodSwapₗᵢ {𝕜 : Type u} [Semiring 𝕜] (A : Type v)
    [SeminormedAddCommGroup A] [Module 𝕜 A] : (A × A) ≃ₗᵢ[𝕜] (A × A) where
  toLinearEquiv := LinearEquiv.prodComm 𝕜 A A
  norm_map' p := by simp [Prod.norm_def, max_comm]

/-- Inverse operator-norm bound $\|W_a^{-1}\| \le K(a) = 2\nu(a) + \sqrt{2a + 1}$. -/
theorem norm_decompW_symm_le {X' : Submodule 𝕜 X} {Y' : Submodule 𝕜 Y}
    (P : X →L[𝕜] X') (hP : ∀ x : X', P x = x) (hP_norm : ‖P‖ ≤ 1)
    (R : Y →L[𝕜] Y') (hR : ∀ y : Y', R y = y) (hR_norm : ‖R‖ ≤ 1)
    (θ : X ≃ₗᵢ[𝕜] Y') (η : Y ≃ₗᵢ[𝕜] X') (φ : X ≃ₗᵢ[𝕜] X × X) (ψ : Y ≃ₗᵢ[𝕜] Y × Y)
    {a : ℝ} (ha : 0 < a) :
    ‖(((decompW P hP R hR θ η φ ψ ha).symm : Y ≃L[𝕜] X) : Y →L[𝕜] X)‖ ≤ optBound a := by
  have h := norm_decompW_le R hR hR_norm P hP hP_norm η θ
    (ψ.trans (prodSwapₗᵢ Y)) (φ.trans (prodSwapₗᵢ X)) ha
  have heq : ((decompW P hP R hR θ η φ ψ ha).symm : Y →L[𝕜] X) =
      (decompW R hR P hP η θ (ψ.trans (prodSwapₗᵢ Y)) (φ.trans (prodSwapₗᵢ X)) ha : Y →L[𝕜] X) := by
    ext y; change (decompW P hP R hR θ η φ ψ ha).symm y = decompW R hR P hP η θ _ _ ha y
    rw [decompW_symm_apply, decompW_apply, ← optB_eq_inv_optNu]; rfl
  rwa [heq]

/-- Distortion bound $\|W_a\| \cdot \|W_a^{-1}\| \le g(a)$ for the explicit isomorphism $W_a$. -/
theorem norm_decompW_mul_symm_le {X' : Submodule 𝕜 X} {Y' : Submodule 𝕜 Y}
    (P : X →L[𝕜] X') (hP : ∀ x : X', P x = x) (hP_norm : ‖P‖ ≤ 1)
    (R : Y →L[𝕜] Y') (hR : ∀ y : Y', R y = y) (hR_norm : ‖R‖ ≤ 1)
    (θ : X ≃ₗᵢ[𝕜] Y') (η : Y ≃ₗᵢ[𝕜] X') (φ : X ≃ₗᵢ[𝕜] X × X) (ψ : Y ≃ₗᵢ[𝕜] Y × Y)
    {a : ℝ} (ha : 0 < a) :
    ‖((decompW P hP R hR θ η φ ψ ha : X ≃L[𝕜] Y) : X →L[𝕜] Y)‖ *
      ‖(((decompW P hP R hR θ η φ ψ ha).symm : Y ≃L[𝕜] X) : Y →L[𝕜] X)‖ ≤ optG a := by
  have hW := norm_decompW_le P hP hP_norm R hR hR_norm θ η φ ψ ha
  have hWi := norm_decompW_symm_le P hP hP_norm R hR hR_norm θ η φ ψ ha
  calc _ ≤ optBound a * optBound a := mul_le_mul hW hWi (norm_nonneg _) (optBound_pos ha).le
    _ = (optBound a) ^ 2 := (sq _).symm
    _ = optG a := optBound_sq ha

end ExplicitDecomposition

section TheoremB

/-- For normed spaces $X, Y$ over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$ such that each is
linearly isometric to a $1$-complemented subspace of the other and both are isometrically square,
for every $a > 0$ there exists a continuous linear isomorphism $W \colon X \xrightarrow{\sim} Y$
with $\|W\| \cdot \|W^{-1}\| \le g(a)$. -/
theorem exists_equiv_norm_mul_symm_le_optG {𝕜 : Type u} [RCLike 𝕜] {X Y : Type v}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (hX' : ∃ X' : Submodule 𝕜 X, X'.IsContractiveComplemented ∧ Nonempty (Y ≃ₗᵢ[𝕜] X'))
    (hY' : ∃ Y' : Submodule 𝕜 Y, Y'.IsContractiveComplemented ∧ Nonempty (X ≃ₗᵢ[𝕜] Y'))
    (hXsq : NormedSpace.IsIsometricallySquare 𝕜 X)
    (hYsq : NormedSpace.IsIsometricallySquare 𝕜 Y) (a : ℝ) (ha : 0 < a) :
    ∃ W : X ≃L[𝕜] Y, ‖(W : X →L[𝕜] Y)‖ * ‖(W.symm : Y →L[𝕜] X)‖ ≤ optG a := by
  obtain ⟨X', hX'comp, ⟨η⟩⟩ := hX'
  obtain ⟨P, hP, hP_norm⟩ := Submodule.isContractiveComplemented_iff.1 hX'comp
  obtain ⟨Y', hY'comp, ⟨θ⟩⟩ := hY'
  obtain ⟨R, hR, hR_norm⟩ := Submodule.isContractiveComplemented_iff.1 hY'comp
  obtain ⟨φ⟩ := NormedSpace.isIsometricallySquare_iff_prod.1 hXsq
  obtain ⟨ψ⟩ := NormedSpace.isIsometricallySquare_iff_prod.1 hYsq
  exact ⟨decompW P hP R hR θ η φ ψ ha,
    norm_decompW_mul_symm_le P hP hP_norm R hR hR_norm θ η φ ψ ha⟩

/-- If $X$ and $Y$ are normed (in particular, Banach) spaces over
$\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$ such that each is linearly isometric to a
$1$-complemented subspace of the other and both are isometrically square, then $X$ and $Y$ are
isomorphic with Banach–Mazur distance $d_{\mathrm{BM}}(X, Y) \le 9 + 6\sqrt{3}$. -/
theorem theorem_B {𝕜 : Type u} [RCLike 𝕜] {X Y : Type v}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (hX' : ∃ X' : Submodule 𝕜 X, X'.IsContractiveComplemented ∧ Nonempty (Y ≃ₗᵢ[𝕜] X'))
    (hY' : ∃ Y' : Submodule 𝕜 Y, Y'.IsContractiveComplemented ∧ Nonempty (X ≃ₗᵢ[𝕜] Y'))
    (hXsq : NormedSpace.IsIsometricallySquare 𝕜 X)
    (hYsq : NormedSpace.IsIsometricallySquare 𝕜 Y) :
    Nonempty (X ≃L[𝕜] Y) ∧ TauCeti.banachMazurDist 𝕜 X Y ≤ 9 + 6 * Real.sqrt 3 := by
  obtain ⟨W, hW⟩ :=
    exists_equiv_norm_mul_symm_le_optG hX' hY' hXsq hYsq (1 + Real.sqrt 3) (by positivity)
  exact ⟨⟨W⟩, (TauCeti.banachMazurDist_le W).trans (hW.trans_eq optG_one_add_sqrt_three)⟩

end TheoremB

section CorollaryLinftyEllinfty

/-- Over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$, $L_\infty([0, 1], \mathbb{K})$ (modeled on
`unitInterval`) and $\ell_\infty(\mathbb{N}, \mathbb{K})$ are isomorphic with Banach–Mazur distance
$d_{\mathrm{BM}}(L_\infty([0, 1]), \ell_\infty) \le 9 + 6\sqrt{3}$. -/
theorem cor_LInfty_unitInterval_lp_infty (𝕜 : Type u) [RCLike 𝕜] :
    Nonempty (MeasureTheory.Lp 𝕜 ∞ (MeasureTheory.volume : MeasureTheory.Measure unitInterval)
        ≃L[𝕜] lp (fun _ : ℕ ↦ 𝕜) ∞) ∧
      TauCeti.banachMazurDist 𝕜
        (MeasureTheory.Lp 𝕜 ∞ (MeasureTheory.volume : MeasureTheory.Measure unitInterval))
        (lp (fun _ : ℕ ↦ 𝕜) ∞) ≤ 9 + 6 * Real.sqrt 3 := by
  obtain ⟨M₁, hM₁, ⟨e₁⟩⟩ :=
    MeasureTheory.Lp.exists_oneComplemented_LInfty_unitInterval_equiv_lp_infty 𝕜
  obtain ⟨M₂, hM₂, ⟨e₂⟩⟩ :=
    MeasureTheory.Lp.exists_oneComplemented_lp_infty_equiv_LInfty_unitInterval 𝕜
  exact theorem_B ⟨M₁, hM₁, ⟨e₁.symm⟩⟩ ⟨M₂, hM₂, ⟨e₂.symm⟩⟩
    (MeasureTheory.Lp.isIsometricallySquare_LInfty_unitInterval 𝕜)
    (NormedSpace.isIsometricallySquare_lp_infty_nat 𝕜)

/-- Over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$,
$L_\infty(\mathrm{volume}|_{[0, 1]}, \mathbb{K})$ and $\ell_\infty(\mathbb{N}, \mathbb{K})$ are
isomorphic with Banach–Mazur distance
$d_{\mathrm{BM}}(L_\infty([0, 1]), \ell_\infty) \le 9 + 6\sqrt{3}$. -/
theorem cor_LInfty_Icc_lp_infty (𝕜 : Type u) [RCLike 𝕜] :
    Nonempty (MeasureTheory.Lp 𝕜 ∞
        ((MeasureTheory.volume : MeasureTheory.Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))
        ≃L[𝕜] lp (fun _ : ℕ ↦ 𝕜) ∞) ∧
      TauCeti.banachMazurDist 𝕜
        (MeasureTheory.Lp 𝕜 ∞
          ((MeasureTheory.volume : MeasureTheory.Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)))
        (lp (fun _ : ℕ ↦ 𝕜) ∞) ≤ 9 + 6 * Real.sqrt 3 := by
  obtain ⟨M₁, hM₁, ⟨e₁⟩⟩ := MeasureTheory.Lp.exists_oneComplemented_LInfty_Icc_equiv_lp_infty 𝕜
  obtain ⟨M₂, hM₂, ⟨e₂⟩⟩ := MeasureTheory.Lp.exists_oneComplemented_lp_infty_equiv_LInfty_Icc 𝕜
  exact theorem_B ⟨M₁, hM₁, ⟨e₁.symm⟩⟩ ⟨M₂, hM₂, ⟨e₂.symm⟩⟩
    (MeasureTheory.Lp.isIsometricallySquare_LInfty_Icc 𝕜)
    (NormedSpace.isIsometricallySquare_lp_infty_nat 𝕜)

/-- Expansion of the Korpalski–Plebanek bound $(3 + \sqrt{2})^2 = 11 + 6\sqrt{2}$. -/
theorem korpalski_plebanek_bound_eq : (3 + Real.sqrt 2) ^ 2 = 11 + 6 * Real.sqrt 2 := by
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
/-- Strict improvement over the Korpalski–Plebanek bound:
$9 + 6\sqrt{3} < (3 + \sqrt{2})^2 = 11 + 6\sqrt{2}$. -/
theorem nine_add_six_sqrt_three_lt_korpalski_plebanek :
    9 + 6 * Real.sqrt 3 < (3 + Real.sqrt 2) ^ 2 := by
  rw [korpalski_plebanek_bound_eq]
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have h4 : (4 : ℝ) < 3 * Real.sqrt 2 := by nlinarith [h2, hs2]
  have hstep : 3 * Real.sqrt 3 < 1 + 3 * Real.sqrt 2 := by
    nlinarith [h2, h3, hs2, Real.sqrt_nonneg 3, h4]
  linarith
/-- Decimal upper bound $9 + 6\sqrt{3} < 19.4$. -/
theorem nine_add_six_sqrt_three_lt : 9 + 6 * Real.sqrt 3 < 19.4 := by
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]
/-- Decimal lower bound $19.39 < 9 + 6\sqrt{3}$. -/
theorem nine_add_six_sqrt_three_gt : 19.39 < 9 + 6 * Real.sqrt 3 := by
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]

/-- Intended-domain non-vacuity witness for `theorem_B`: the nontrivial, infinite-dimensional real
Banach spaces $L_\infty([0, 1], \mathbb{R})$ and $\ell_\infty(\mathbb{N}, \mathbb{R})$ jointly
satisfy completeness and all four hypotheses of `theorem_B`, with nontrivial Banach–Mazur distance
$1 \le d_{\mathrm{BM}}(L_\infty([0, 1]), \ell_\infty) \le 9 + 6\sqrt{3}$. -/
theorem theorem_B_witness_LInfty_lp_infty_real :
    let X := MeasureTheory.Lp ℝ ∞ (MeasureTheory.volume : MeasureTheory.Measure unitInterval)
    let Y := lp (fun _ : ℕ ↦ ℝ) ∞
    CompleteSpace X ∧ CompleteSpace Y ∧
      Nontrivial X ∧ Nontrivial Y ∧ ¬ FiniteDimensional ℝ X ∧ ¬ FiniteDimensional ℝ Y ∧
      (∃ X' : Submodule ℝ X, X'.IsContractiveComplemented ∧ Nonempty (Y ≃ₗᵢ[ℝ] X')) ∧
      (∃ Y' : Submodule ℝ Y, Y'.IsContractiveComplemented ∧ Nonempty (X ≃ₗᵢ[ℝ] Y')) ∧
      NormedSpace.IsIsometricallySquare ℝ X ∧ NormedSpace.IsIsometricallySquare ℝ Y ∧
      Nonempty (X ≃L[ℝ] Y) ∧ 1 ≤ TauCeti.banachMazurDist ℝ X Y ∧
      TauCeti.banachMazurDist ℝ X Y ≤ 9 + 6 * Real.sqrt 3 := by
  dsimp only
  set X := MeasureTheory.Lp ℝ ∞ (MeasureTheory.volume : MeasureTheory.Measure unitInterval)
  set Y := lp (fun _ : ℕ ↦ ℝ) ∞
  have hY_inf : ¬ FiniteDimensional ℝ Y := fun _ ↦ by
    let e : ℕ → Y := fun n ↦ lp.single (p := ∞) (E := fun _ : ℕ ↦ ℝ) n (1 : ℝ)
    let eval : ℕ → Y →+ ℝ := fun i ↦ { toFun := (· i), map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    have hli : LinearIndependent ℝ e := linearIndependent_iff'.2 fun s g hg i hi ↦ by
      have h0 : eval i (∑ j ∈ s, g j • e j) = 0 := by rw [hg, map_zero]
      have hterm : ∀ j ∈ s, eval i (g j • e j) = if i = j then g j else 0 := fun j _ ↦ by
        change g j * (e j : ℕ → ℝ) i = if i = j then g j else 0
        dsimp only [e]; rw [lp.single_apply, Pi.single_apply]; split_ifs <;> ring
      rw [map_sum, Finset.sum_congr rfl hterm, Finset.sum_ite_eq] at h0; simpa [hi] using h0
    exact Infinite.not_finite (α := ℕ) hli.finite
  have hX_inf : ¬ FiniteDimensional ℝ X := fun _ ↦
    hY_inf (FiniteDimensional.of_injective
      (MeasureTheory.Lp.lpInftyToLInftyUnitInterval ℝ).toLinearMap
      (MeasureTheory.Lp.lpInftyToLInftyUnitInterval ℝ).injective)
  have hY_nt : Nontrivial Y := ⟨lp.single ∞ 0 1, 0, fun h ↦ by
    simpa [lp.single_apply] using congrArg (fun f : Y ↦ f 0) h⟩
  have hX_nt : Nontrivial X :=
    (MeasureTheory.Lp.lpInftyToLInftyUnitInterval ℝ).injective.nontrivial
  obtain ⟨M₁, hM₁, ⟨e₁⟩⟩ :=
    MeasureTheory.Lp.exists_oneComplemented_LInfty_unitInterval_equiv_lp_infty ℝ
  obtain ⟨M₂, hM₂, ⟨e₂⟩⟩ :=
    MeasureTheory.Lp.exists_oneComplemented_lp_infty_equiv_LInfty_unitInterval ℝ
  have hB := theorem_B ⟨M₁, hM₁, ⟨e₁.symm⟩⟩ ⟨M₂, hM₂, ⟨e₂.symm⟩⟩
    (MeasureTheory.Lp.isIsometricallySquare_LInfty_unitInterval ℝ)
    (NormedSpace.isIsometricallySquare_lp_infty_nat (𝕜 := ℝ) ℝ)
  exact ⟨inferInstance, inferInstance, hX_nt, hY_nt, hX_inf, hY_inf, ⟨M₁, hM₁, ⟨e₁.symm⟩⟩,
    ⟨M₂, hM₂, ⟨e₂.symm⟩⟩, MeasureTheory.Lp.isIsometricallySquare_LInfty_unitInterval ℝ,
    NormedSpace.isIsometricallySquare_lp_infty_nat (𝕜 := ℝ) ℝ, hB.1,
    TauCeti.one_le_banachMazurDist hB.1, hB.2⟩

end CorollaryLinftyEllinfty

end Papers.arxiv_2603_09710
