module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxim N. Demchenko, "Asymptotic properties
   of solutions to the characteristic problem for the ultrahyperbolic equation",
   arXiv:2605.05839, https://arxiv.org/abs/2605.05839. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_05839.LittlewoodPaleyCone

import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2605_05839.CharProblemUniqueness

/-!
# Smoothness, Ultrahyperbolic PDE, and Solution Identification Outside $\{x_0 + y_0 = 0\}$

This module establishes the spatial smoothness, termwise differentiation, ultrahyperbolic PDE
$(\Delta_x - \Delta_y) u = 0$, identification `u = v` via $x_0 = t + s$, $y_0 = t - s$, and
uniqueness of continuous representatives on $\{x_0 + y_0 \ne 0\}$ for `arXiv:2605.05839`.

## Main declarations

- `Papers.arxiv_2605_05839.uSmooth`: Littlewood-Paley series representative $u(x, y)$ of the
  characteristic ultrahyperbolic solution outside $\{x_0 + y_0 = 0\}$.
- `Papers.arxiv_2605_05839.contDiffOn_dyadicConeSeries`,
  `Papers.arxiv_2605_05839.contDiffOn_uSmooth`: $C^\infty$-smoothness of the series and
  $u$ on `(charHyperplane d n)ᶜ`.
- `Papers.arxiv_2605_05839.eqOn_multiPartialDeriv_uSmooth`: termwise differentiation formula
  $\partial^\beta u(x, y) = \sum_j (2\pi)^{-(N+2)} 2^{Nj} I^\beta_j(x, y)$.
- `Papers.arxiv_2605_05839.ultrahyperbolic_uSmooth_eq_zero`: classical ultrahyperbolic
  equation $(\Delta_x - \Delta_y) u = 0$ on `(charHyperplane d n)ᶜ`.
- `Papers.arxiv_2605_05839.uSmooth_eq_charProblemSol`,
  `Papers.arxiv_2605_05839.eq_uSmooth_of_continuousOn`: slice-wise a.e. identification
  $u(x, y) = v(t, s, \overline{x}, \overline{y})$ and uniqueness on
  `(charHyperplane d n)ᶜ`.

## Source correspondence

- `char-asymp-engout.tex` (`arXiv:2605.05839`):
  - Section 2 (`\label{uv}`, Theorem 1 smoothness claim,
    lines 146–184, 239–243).
  - Section 4 (`\label{u-xy}`, lines 403–453) and Section 7 (lines 1189–1195).

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2605_05839

open Complex Filter Function InnerProductSpace MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal FourierTransform LineDeriv NNReal
  RealInnerProductSpace SchwartzMap Topology

/-! ### 1. Smooth Representative `uSmooth` and Derivative of `dyadicConeIntegral` -/

/-- Smooth Littlewood-Paley series representative $u(x, y)$ of the characteristic ultrahyperbolic
solution outside the characteristic hyperplane $\{x_0 + y_0 = 0\}$. -/
def uSmooth {d n : ℕ} (v₀ : InitSpace d n → ℂ) (χTil : ℝ → ℝ) (z : Spacetime d n) : ℂ :=
  dyadicConeSeries v₀ χTil 0 z

theorem uSmooth_def {d n : ℕ} (v₀ : InitSpace d n → ℂ) (χTil : ℝ → ℝ) (z : Spacetime d n) :
    uSmooth v₀ χTil z = dyadicConeSeries v₀ χTil 0 z := by rfl

theorem isOpen_compl_charHyperplane (d n : ℕ) : IsOpen (charHyperplane d n)ᶜ := by
  have heq : (charHyperplane d n)ᶜ = {z : Spacetime d n | upsilon0 z ≠ 0} := by
    ext z; simp [mem_charHyperplane_iff, upsilon0_def]
  rw [heq]
  exact isOpen_ne.preimage contDiff_upsilon0.continuous

private lemma symbolPoly_add_single_castAdd {d n : ℕ}
    (β : MultiIndex ((d + 1) + (n + 1))) (a : Fin (d + 1)) (ξ : SpaceX d) (η : SpaceY n) :
    symbolPoly (β + Pi.single (Fin.castAdd (n + 1) a) 1) ξ η =
      (Complex.I * (ξ a : ℂ)) * symbolPoly β ξ η := by
  let γ : MultiIndex ((d + 1) + (n + 1)) := β + Pi.single (Fin.castAdd (n + 1) a) 1
  change symbolPoly γ ξ η = (Complex.I * (ξ a : ℂ)) * symbolPoly β ξ η
  have hγ_self : γ (Fin.castAdd (n + 1) a) = β (Fin.castAdd (n + 1) a) + 1 := by simp [γ]
  have hγ_ne : ∀ k, k ≠ Fin.castAdd (n + 1) a → γ k = β k := fun k hk ↦ by simp [γ, hk]
  simp only [symbolPoly_def]
  have h1 : ∏ a' : Fin (d + 1), (Complex.I * (ξ a' : ℂ)) ^ γ (Fin.castAdd (n + 1) a') =
      (Complex.I * (ξ a : ℂ)) *
        ∏ a' : Fin (d + 1), (Complex.I * (ξ a' : ℂ)) ^ β (Fin.castAdd (n + 1) a') := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a)]
    have hself : (Complex.I * (ξ a : ℂ)) ^ γ (Fin.castAdd (n + 1) a) =
        (Complex.I * (ξ a : ℂ)) *
          (Complex.I * (ξ a : ℂ)) ^ β (Fin.castAdd (n + 1) a) := by
      rw [hγ_self, pow_succ']
    have hrest : ∏ x ∈ Finset.univ.erase a,
          (Complex.I * (ξ x : ℂ)) ^ γ (Fin.castAdd (n + 1) x) =
        ∏ x ∈ Finset.univ.erase a,
          (Complex.I * (ξ x : ℂ)) ^ β (Fin.castAdd (n + 1) x) := by
      refine Finset.prod_congr rfl fun x hx ↦ ?_
      have hne : Fin.castAdd (n + 1) x ≠ Fin.castAdd (n + 1) a := fun h ↦
        (Finset.mem_erase.mp hx).1 (Fin.castAdd_inj.mp h)
      rw [hγ_ne _ hne]
    rw [hself, hrest, mul_assoc]
  have h2 : ∏ b : Fin (n + 1), (-Complex.I * (η b : ℂ)) ^ γ (Fin.natAdd (d + 1) b) =
      ∏ b : Fin (n + 1), (-Complex.I * (η b : ℂ)) ^ β (Fin.natAdd (d + 1) b) := by
    refine Finset.prod_congr rfl fun b _ ↦ ?_
    have hne : Fin.natAdd (d + 1) b ≠ Fin.castAdd (n + 1) a := fun h ↦ by
      have := congrArg Fin.val h; simp at this; omega
    rw [hγ_ne _ hne]
  rw [h1, h2, mul_assoc]

private lemma symbolPoly_add_single_natAdd {d n : ℕ}
    (β : MultiIndex ((d + 1) + (n + 1))) (b : Fin (n + 1)) (ξ : SpaceX d) (η : SpaceY n) :
    symbolPoly (β + Pi.single (Fin.natAdd (d + 1) b) 1) ξ η =
      (-Complex.I * (η b : ℂ)) * symbolPoly β ξ η := by
  let γ : MultiIndex ((d + 1) + (n + 1)) := β + Pi.single (Fin.natAdd (d + 1) b) 1
  change symbolPoly γ ξ η = (-Complex.I * (η b : ℂ)) * symbolPoly β ξ η
  have hγ_self : γ (Fin.natAdd (d + 1) b) = β (Fin.natAdd (d + 1) b) + 1 := by simp [γ]
  have hγ_ne : ∀ k, k ≠ Fin.natAdd (d + 1) b → γ k = β k := fun k hk ↦ by simp [γ, hk]
  simp only [symbolPoly_def]
  have h1 : ∏ a : Fin (d + 1), (Complex.I * (ξ a : ℂ)) ^ γ (Fin.castAdd (n + 1) a) =
      ∏ a : Fin (d + 1), (Complex.I * (ξ a : ℂ)) ^ β (Fin.castAdd (n + 1) a) := by
    refine Finset.prod_congr rfl fun a _ ↦ ?_
    have hne : Fin.castAdd (n + 1) a ≠ Fin.natAdd (d + 1) b := fun h ↦ by
      have := congrArg Fin.val h; simp at this; omega
    rw [hγ_ne _ hne]
  have h2 : ∏ b' : Fin (n + 1), (-Complex.I * (η b' : ℂ)) ^ γ (Fin.natAdd (d + 1) b') =
      (-Complex.I * (η b : ℂ)) *
        ∏ b' : Fin (n + 1), (-Complex.I * (η b' : ℂ)) ^ β (Fin.natAdd (d + 1) b') := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ b),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ b)]
    have hself : (-Complex.I * (η b : ℂ)) ^ γ (Fin.natAdd (d + 1) b) =
        (-Complex.I * (η b : ℂ)) *
          (-Complex.I * (η b : ℂ)) ^ β (Fin.natAdd (d + 1) b) := by
      rw [hγ_self, pow_succ']
    have hrest : ∏ x ∈ Finset.univ.erase b,
          (-Complex.I * (η x : ℂ)) ^ γ (Fin.natAdd (d + 1) x) =
        ∏ x ∈ Finset.univ.erase b,
          (-Complex.I * (η x : ℂ)) ^ β (Fin.natAdd (d + 1) x) := by
      refine Finset.prod_congr rfl fun x hx ↦ ?_
      have hne : Fin.natAdd (d + 1) x ≠ Fin.natAdd (d + 1) b := fun h ↦
        (Finset.mem_erase.mp hx).1 (Fin.ext (by have := congrArg Fin.val h; simp at this; omega))
      rw [hγ_ne _ hne]
    rw [hself, hrest, mul_assoc]
  rw [h1, h2]; ring

private lemma dyadicAmp_add_single_castAdd {d n : ℕ} (v₀ : InitSpace d n → ℂ) (χTil : ℝ → ℝ)
    (β : MultiIndex ((d + 1) + (n + 1))) (a : Fin (d + 1)) (j : ℤ) (w : Spacetime d n) :
    dyadicAmp v₀ χTil (β + Pi.single (Fin.castAdd (n + 1) a) 1) j w =
      (Complex.I * (((2 : ℝ) ^ j * fstX w a : ℝ) : ℂ)) * dyadicAmp v₀ χTil β j w := by
  simp only [dyadicAmp_def, coneAmpDeriv_def, fstX_smul, sndY_smul,
    symbolPoly_add_single_castAdd, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul]
  ring

private lemma dyadicAmp_add_single_natAdd {d n : ℕ} (v₀ : InitSpace d n → ℂ) (χTil : ℝ → ℝ)
    (β : MultiIndex ((d + 1) + (n + 1))) (b : Fin (n + 1)) (j : ℤ) (w : Spacetime d n) :
    dyadicAmp v₀ χTil (β + Pi.single (Fin.natAdd (d + 1) b) 1) j w =
      (-Complex.I * (((2 : ℝ) ^ j * sndY w b : ℝ) : ℂ)) * dyadicAmp v₀ χTil β j w := by
  simp only [dyadicAmp_def, coneAmpDeriv_def, fstX_smul, sndY_smul,
    symbolPoly_add_single_natAdd, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul]
  ring

private lemma norm_euclideanSpace_proj_le_one {m : ℕ} (i : Fin m) :
    ‖(EuclideanSpace.proj i : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  rw [one_mul, EuclideanSpace.coe_proj, Real.norm_eq_abs]
  exact PiLp.norm_apply_le v i

private lemma coneMeasure_integrable_norm_dyadicAmp {d n : ℕ} (v₀ : 𝓢(InitSpace d n, ℂ))
    {χTil : ℝ → ℝ} (hχ : IsDyadicCutoff χTil) (β : MultiIndex ((d + 1) + (n + 1))) (j : ℤ) :
    Integrable (fun w : Spacetime d n ↦ ‖dyadicAmp v₀ χTil β j w‖) (coneMeasure d n) := by
  have h1 := (integrable_dyadicAmp_mul_exp v₀ hχ β j 0).norm
  refine h1.congr (Eventually.of_forall fun w ↦ ?_)
  simp

private lemma hasFDerivAt_dyadicConeIntegrand {d n : ℕ} (v₀ : 𝓢(InitSpace d n, ℂ))
    (χTil : ℝ → ℝ) (β : MultiIndex ((d + 1) + (n + 1))) (j : ℤ) (w z : Spacetime d n) :
    HasFDerivAt
      (fun x : Spacetime d n ↦ dyadicAmp v₀ χTil β j w *
        Complex.exp (Complex.I *
          (((2 : ℝ) ^ j * (⟪fstX x, fstX w⟫_ℝ - ⟪sndY x, sndY w⟫_ℝ) : ℝ) : ℂ)))
      (∑ i : Fin ((d + 1) + (n + 1)),
        (EuclideanSpace.proj (𝕜 := ℝ) i).smulRight
          (dyadicAmp v₀ χTil (β + Pi.single i 1) j w *
            Complex.exp (Complex.I *
              (((2 : ℝ) ^ j * (⟪fstX z, fstX w⟫_ℝ - ⟪sndY z, sndY w⟫_ℝ) : ℝ) : ℂ))))
      z := by
  let φw : Spacetime d n →L[ℝ] ℝ := (2 : ℝ) ^ j •
    ((innerSL ℝ (fstX w)).comp (fstXCLM d n) - (innerSL ℝ (sndY w)).comp (sndYCLM d n))
  have hφw_eq : ∀ x : Spacetime d n,
      φw x = (2 : ℝ) ^ j * (⟪fstX x, fstX w⟫_ℝ - ⟪sndY x, sndY w⟫_ℝ) := fun x ↦ by
    simp [φw, real_inner_comm]
  have hexp_der : HasFDerivAt
      (fun x : Spacetime d n ↦ Complex.exp (Complex.I * ((φw x : ℝ) : ℂ)))
      (Complex.exp (Complex.I * ((φw z : ℝ) : ℂ)) •
        (Complex.I • (Complex.ofRealCLM.comp φw))) z :=
    ((Complex.ofRealCLM.comp φw).hasFDerivAt.const_smul Complex.I).cexp
  have hF_eq : (fun x : Spacetime d n ↦ dyadicAmp v₀ χTil β j w *
        Complex.exp (Complex.I *
          (((2 : ℝ) ^ j * (⟪fstX x, fstX w⟫_ℝ - ⟪sndY x, sndY w⟫_ℝ) : ℝ) : ℂ))) =
      fun x ↦ dyadicAmp v₀ χTil β j w • Complex.exp (Complex.I * ((φw x : ℝ) : ℂ)) := by
    ext x; simp [hφw_eq x, smul_eq_mul]
  rw [hF_eq]
  refine (hexp_der.const_smul (dyadicAmp v₀ χTil β j w)).congr_fderiv ?_
  ext v
  have hv_sum : v = ∑ i : Fin ((d + 1) + (n + 1)),
      (v i : ℝ) • EuclideanSpace.single i (1 : ℝ) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  have hL : (dyadicAmp v₀ χTil β j w •
        (Complex.exp (Complex.I * ((φw z : ℝ) : ℂ)) •
          (Complex.I • (Complex.ofRealCLM.comp φw)))) v =
      ∑ i : Fin ((d + 1) + (n + 1)), (v i : ℂ) *
        (dyadicAmp v₀ χTil β j w * Complex.exp (Complex.I * ((φw z : ℝ) : ℂ)) *
          Complex.I * (φw (EuclideanSpace.single i (1 : ℝ)) : ℂ)) := by
    have hφv : φw v = ∑ i : Fin ((d + 1) + (n + 1)),
        v i * φw (EuclideanSpace.single i (1 : ℝ)) := by
      conv_lhs => rw [hv_sum]
      simp [map_sum, map_smul, smul_eq_mul]
    simp only [smul_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
      Complex.ofRealCLM_apply, smul_eq_mul, hφv, Complex.ofReal_sum,
      Complex.ofReal_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hR : (∑ i : Fin ((d + 1) + (n + 1)),
        (EuclideanSpace.proj (𝕜 := ℝ) i).smulRight
          (dyadicAmp v₀ χTil (β + Pi.single i 1) j w *
            Complex.exp (Complex.I *
              (((2 : ℝ) ^ j * (⟪fstX z, fstX w⟫_ℝ - ⟪sndY z, sndY w⟫_ℝ) : ℝ) : ℂ)))) v =
      ∑ i : Fin ((d + 1) + (n + 1)), (v i : ℂ) *
        (dyadicAmp v₀ χTil (β + Pi.single i 1) j w *
          Complex.exp (Complex.I * ((φw z : ℝ) : ℂ))) := by
    simp only [sum_apply, ContinuousLinearMap.smulRight_apply,
      EuclideanSpace.coe_proj, hφw_eq z, Complex.real_smul]
  rw [hL, hR]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  refine Fin.addCases (motive := fun k ↦ (v k : ℂ) *
      (dyadicAmp v₀ χTil β j w * Complex.exp (Complex.I * ((φw z : ℝ) : ℂ)) *
        Complex.I * (φw (EuclideanSpace.single k (1 : ℝ)) : ℂ)) =
      (v k : ℂ) * (dyadicAmp v₀ χTil (β + Pi.single k 1) j w *
        Complex.exp (Complex.I * ((φw z : ℝ) : ℂ))))
    (fun a ↦ ?_) (fun b ↦ ?_) i
  · have hφe : φw (EuclideanSpace.single (Fin.castAdd (n + 1) a) (1 : ℝ)) =
        (2 : ℝ) ^ j * fstX w a := by
      have hfe : fstX (EuclideanSpace.single (Fin.castAdd (n + 1) a) (1 : ℝ)) =
          EuclideanSpace.single a (1 : ℝ) := by
        ext a'; simp [fstX_def, PiLp.single_apply, Fin.ext_iff]
      have hse : sndY (EuclideanSpace.single (Fin.castAdd (n + 1) a) (1 : ℝ)) = 0 := by
        ext b'
        simp only [sndY_def, PiLp.toLp_apply, PiLp.zero_apply, PiLp.single_apply]
        split_ifs with h
        · exact absurd (congrArg Fin.val h) (by simp; omega)
        · rfl
      simp [φw, hfe, hse, EuclideanSpace.inner_single_right, fstX_def]
    rw [hφe, dyadicAmp_add_single_castAdd]
    ring
  · have hφe : φw (EuclideanSpace.single (Fin.natAdd (d + 1) b) (1 : ℝ)) =
        -((2 : ℝ) ^ j * sndY w b) := by
      have hfe : fstX (EuclideanSpace.single (Fin.natAdd (d + 1) b) (1 : ℝ)) = 0 := by
        ext a'
        simp only [fstX_def, PiLp.toLp_apply, PiLp.zero_apply, PiLp.single_apply]
        split_ifs with h
        · exact absurd (congrArg Fin.val h) (by simp; omega)
        · rfl
      have hse : sndY (EuclideanSpace.single (Fin.natAdd (d + 1) b) (1 : ℝ)) =
          EuclideanSpace.single b (1 : ℝ) := by
        ext b'; simp [sndY_def, PiLp.single_apply, Fin.ext_iff]
      simp [φw, hfe, hse, EuclideanSpace.inner_single_right, sndY_def]
    rw [hφe, dyadicAmp_add_single_natAdd]
    push_cast; ring

/-- Fréchet differentiability of `dyadicConeIntegral v₀ χTil β j` on `Spacetime d n`, with
derivative expressed explicitly in terms of `dyadicConeIntegral v₀ χTil (β + Pi.single i 1) j`. -/
theorem hasFDerivAt_dyadicConeIntegral {d n : ℕ} (v₀ : 𝓢(InitSpace d n, ℂ)) {χTil : ℝ → ℝ}
    (hχ : IsDyadicCutoff χTil) (β : MultiIndex ((d + 1) + (n + 1))) (j : ℤ)
    (z₀ : Spacetime d n) :
    HasFDerivAt (dyadicConeIntegral v₀ χTil β j)
      (∑ i : Fin ((d + 1) + (n + 1)),
        (EuclideanSpace.proj (𝕜 := ℝ) i).smulRight
          (dyadicConeIntegral v₀ χTil (β + Pi.single i 1) j z₀)) z₀ := by
  let F : Spacetime d n → Spacetime d n → ℂ := fun z w ↦
    dyadicAmp v₀ χTil β j w *
      Complex.exp (Complex.I *
        (((2 : ℝ) ^ j * (⟪fstX z, fstX w⟫_ℝ - ⟪sndY z, sndY w⟫_ℝ) : ℝ) : ℂ))
  let F' : Spacetime d n → Spacetime d n → Spacetime d n →L[ℝ] ℂ := fun z w ↦
    ∑ i : Fin ((d + 1) + (n + 1)),
      (EuclideanSpace.proj (𝕜 := ℝ) i).smulRight
        (dyadicAmp v₀ χTil (β + Pi.single i 1) j w *
          Complex.exp (Complex.I *
            (((2 : ℝ) ^ j * (⟪fstX z, fstX w⟫_ℝ - ⟪sndY z, sndY w⟫_ℝ) : ℝ) : ℂ)))
  let bound : Spacetime d n → ℝ := fun w ↦
    ∑ i : Fin ((d + 1) + (n + 1)), ‖dyadicAmp v₀ χTil (β + Pi.single i 1) j w‖
  have hF_meas : ∀ᶠ z in 𝓝 z₀, AEStronglyMeasurable (F z) (coneMeasure d n) :=
    Eventually.of_forall fun z ↦ (integrable_dyadicAmp_mul_exp v₀ hχ β j z).aestronglyMeasurable
  have hF_int : Integrable (F z₀) (coneMeasure d n) :=
    integrable_dyadicAmp_mul_exp v₀ hχ β j z₀
  have hF'_term_int : ∀ z : Spacetime d n, ∀ i : Fin ((d + 1) + (n + 1)),
      Integrable (fun w : Spacetime d n ↦
        (EuclideanSpace.proj (𝕜 := ℝ) i).smulRight
          (dyadicAmp v₀ χTil (β + Pi.single i 1) j w *
            Complex.exp (Complex.I *
              (((2 : ℝ) ^ j * (⟪fstX z, fstX w⟫_ℝ - ⟪sndY z, sndY w⟫_ℝ) : ℝ) : ℂ))))
        (coneMeasure d n) := fun z i ↦ by
    let L := ContinuousLinearMap.smulRightL ℝ (Spacetime d n) ℂ
      (EuclideanSpace.proj (𝕜 := ℝ) i : StrongDual ℝ (Spacetime d n))
    exact L.integrable_comp (integrable_dyadicAmp_mul_exp v₀ hχ (β + Pi.single i 1) j z)
  have hF'_meas : AEStronglyMeasurable (F' z₀) (coneMeasure d n) :=
    (integrable_finsetSum Finset.univ fun i _ ↦ hF'_term_int z₀ i).aestronglyMeasurable
  have h_bound : ∀ᵐ w ∂(coneMeasure d n), ∀ z ∈ (univ : Set (Spacetime d n)),
      ‖F' z w‖ ≤ bound w := by
    refine Eventually.of_forall fun w z _ ↦ ?_
    dsimp only [F', bound]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [ContinuousLinearMap.norm_smulRight_apply, norm_mul, Complex.norm_exp_I_mul_ofReal,
      mul_one]
    exact mul_le_of_le_one_left (norm_nonneg _) (norm_euclideanSpace_proj_le_one i)
  have h_bound_int : Integrable bound (coneMeasure d n) :=
    integrable_finsetSum Finset.univ fun i _ ↦
      coneMeasure_integrable_norm_dyadicAmp v₀ hχ (β + Pi.single i 1) j
  have h_diff : ∀ᵐ w ∂(coneMeasure d n), ∀ z ∈ (univ : Set (Spacetime d n)),
      HasFDerivAt (F · w) (F' z w) z :=
    Eventually.of_forall fun w z _ ↦ hasFDerivAt_dyadicConeIntegrand v₀ χTil β j w z
  have hmain := hasFDerivAt_integral_of_dominated_of_fderiv_le (F := F) (F' := F')
    univ_mem hF_meas hF_int hF'_meas h_bound h_bound_int h_diff
  have hint_eq : ∫ w, F' z₀ w ∂(coneMeasure d n) =
      ∑ i : Fin ((d + 1) + (n + 1)), (EuclideanSpace.proj (𝕜 := ℝ) i).smulRight
        (dyadicConeIntegral v₀ χTil (β + Pi.single i 1) j z₀) := by
    dsimp only [F']
    rw [integral_finsetSum Finset.univ fun i _ ↦ hF'_term_int z₀ i]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    let L := ContinuousLinearMap.smulRightL ℝ (Spacetime d n) ℂ
      (EuclideanSpace.proj (𝕜 := ℝ) i : StrongDual ℝ (Spacetime d n))
    exact (L.integral_comp_comm
      (integrable_dyadicAmp_mul_exp v₀ hχ (β + Pi.single i 1) j z₀)).trans
      (congrArg L (dyadicConeIntegral_def v₀ χTil (β + Pi.single i 1) j z₀).symm)
  exact (hmain.congr_fderiv hint_eq).congr_of_eventuallyEq
    (Eventually.of_forall fun z ↦ dyadicConeIntegral_def v₀ χTil β j z)

/-! ### 2. Termwise Differentiation, $C^\infty$ Smoothness, and Ultrahyperbolic PDE -/

/-- Termwise Fréchet differentiability of `dyadicConeSeries v₀ χTil β` on `(charHyperplane d n)ᶜ`,
giving `fderiv ℝ (dyadicConeSeries v₀ χTil β) z₀` in terms of `β + Pi.single i 1`. -/
theorem hasFDerivAt_dyadicConeSeries {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    (v₀ : 𝓢(InitSpace d n, ℂ)) {χTil : ℝ → ℝ} (hχ : IsDyadicCutoff χTil)
    (β : MultiIndex ((d + 1) + (n + 1))) {z₀ : Spacetime d n}
    (hz₀ : z₀ ∈ (charHyperplane d n)ᶜ) :
    HasFDerivAt (dyadicConeSeries v₀ χTil β)
      (∑ i : Fin ((d + 1) + (n + 1)),
        (EuclideanSpace.proj (𝕜 := ℝ) i).smulRight
          (dyadicConeSeries v₀ χTil (β + Pi.single i 1) z₀)) z₀ := by
  obtain ⟨R, hR_pos, hR_ball⟩ := Metric.isOpen_iff.mp (isOpen_compl_charHyperplane d n) z₀ hz₀
  let r : ℝ := R / 2
  have hr_pos : 0 < r := half_pos hR_pos
  have hcb_sub : closedBall z₀ r ⊆ (charHyperplane d n)ᶜ :=
    (closedBall_subset_ball (half_lt_self hR_pos)).trans hR_ball
  have hbd_each : ∀ i : Fin ((d + 1) + (n + 1)),
      ∃ wi : ℤ → ℝ, Summable wi ∧ (∀ j, 0 ≤ wi j) ∧ ∀ z ∈ closedBall z₀ r, ∀ j : ℤ,
        ‖((2 * Real.pi : ℂ) ^ (-(d + n + 2 : ℤ))) *
            ((2 : ℝ) ^ (((d + n : ℕ) : ℤ) * j) : ℂ) *
            dyadicConeIntegral v₀ χTil (β + Pi.single i 1) j z‖ ≤ wi j := fun i ↦
    dyadicConeIntegral_series_uniform_bound_on_compact hd hn v₀ hχ (β + Pi.single i 1)
      (isCompact_closedBall z₀ r) hcb_sub
  choose wi hwi_sum hwi_nn hwi_bd using hbd_each
  obtain ⟨w₀, hw₀_sum, _, hw₀_bd⟩ := dyadicConeIntegral_series_uniform_bound_on_compact hd hn v₀ hχ
    β (isCompact_closedBall z₀ r) hcb_sub
  let u : ℤ → ℝ := fun j ↦ ∑ i : Fin ((d + 1) + (n + 1)), wi i j
  have hu_sum : Summable u := summable_sum fun i _ ↦ hwi_sum i
  let c₀ : ℂ := (2 * Real.pi : ℂ) ^ (-(d + n + 2 : ℤ))
  let f : ℤ → Spacetime d n → ℂ := fun j z ↦
    (c₀ * ((2 : ℝ) ^ (((d + n : ℕ) : ℤ) * j) : ℂ)) * dyadicConeIntegral v₀ χTil β j z
  let f' : ℤ → Spacetime d n → Spacetime d n →L[ℝ] ℂ := fun j z ↦
    ∑ i : Fin ((d + 1) + (n + 1)),
      (EuclideanSpace.proj (𝕜 := ℝ) i).smulRight
        ((c₀ * ((2 : ℝ) ^ (((d + n : ℕ) : ℤ) * j) : ℂ)) *
          dyadicConeIntegral v₀ χTil (β + Pi.single i 1) j z)
  have hf_diff : ∀ (j : ℤ) (z : Spacetime d n), z ∈ ball z₀ r →
      HasFDerivAt (f j) (f' j z) z := fun j z _ ↦ by
    have hder := (hasFDerivAt_dyadicConeIntegral v₀ hχ β j z).const_smul
      (c₀ * ((2 : ℝ) ^ (((d + n : ℕ) : ℤ) * j) : ℂ))
    refine hder.congr_fderiv ?_
    ext v
    simp only [f', smul_apply, sum_apply,
      ContinuousLinearMap.smulRight_apply, EuclideanSpace.coe_proj, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Complex.real_smul]; ring
  have hf'_bd : ∀ (j : ℤ) (z : Spacetime d n), z ∈ ball z₀ r → ‖f' j z‖ ≤ u j := fun j z hz ↦ by
    dsimp only [f', u]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [ContinuousLinearMap.norm_smulRight_apply]
    have hi_le : ‖(c₀ * ((2 : ℝ) ^ (((d + n : ℕ) : ℤ) * j) : ℂ)) *
        dyadicConeIntegral v₀ χTil (β + Pi.single i 1) j z‖ ≤ wi i j :=
      hwi_bd i z (ball_subset_closedBall hz) j
    exact (mul_le_mul (norm_euclideanSpace_proj_le_one i) hi_le (norm_nonneg _) zero_le_one).trans
      (by rw [one_mul])
  have hf0_sum : Summable (fun j : ℤ ↦ f j z₀) :=
    Summable.of_norm_bounded hw₀_sum fun j ↦ hw₀_bd z₀ (mem_closedBall_self hr_pos.le) j
  have htsum := hasFDerivAt_tsum_of_isPreconnected hu_sum isOpen_ball
    (convex_ball z₀ r).isPreconnected hf_diff hf'_bd (mem_ball_self hr_pos) hf0_sum
    (mem_ball_self hr_pos)
  have htsum_f : (fun y : Spacetime d n ↦ ∑' j : ℤ, f j y) = dyadicConeSeries v₀ χTil β :=
    funext fun y ↦ (dyadicConeSeries_def v₀ χTil β y).symm
  have htsum_f' : ∑' j : ℤ, f' j z₀ =
      ∑ i : Fin ((d + 1) + (n + 1)), (EuclideanSpace.proj (𝕜 := ℝ) i).smulRight
        (dyadicConeSeries v₀ χTil (β + Pi.single i 1) z₀) := by
    have hterm_sum : ∀ i : Fin ((d + 1) + (n + 1)),
        Summable (fun j : ℤ ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).smulRight
          ((c₀ * ((2 : ℝ) ^ (((d + n : ℕ) : ℤ) * j) : ℂ)) *
            dyadicConeIntegral v₀ χTil (β + Pi.single i 1) j z₀)) := fun i ↦ by
      let L := ContinuousLinearMap.smulRightL ℝ (Spacetime d n) ℂ
        (EuclideanSpace.proj (𝕜 := ℝ) i : StrongDual ℝ (Spacetime d n))
      refine L.summable ?_
      exact Summable.of_norm_bounded (hwi_sum i) fun j ↦
        hwi_bd i z₀ (mem_closedBall_self hr_pos.le) j
    dsimp only [f']
    rw [Summable.tsum_finsetSum (fun i _ ↦ hterm_sum i)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    let L := ContinuousLinearMap.smulRightL ℝ (Spacetime d n) ℂ
      (EuclideanSpace.proj (𝕜 := ℝ) i : StrongDual ℝ (Spacetime d n))
    have hs : Summable (fun j : ℤ ↦ (c₀ * ((2 : ℝ) ^ (((d + n : ℕ) : ℤ) * j) : ℂ)) *
        dyadicConeIntegral v₀ χTil (β + Pi.single i 1) j z₀) :=
      Summable.of_norm_bounded (hwi_sum i) fun j ↦
        hwi_bd i z₀ (mem_closedBall_self hr_pos.le) j
    change ∑' j : ℤ, L ((c₀ * ((2 : ℝ) ^ (((d + n : ℕ) : ℤ) * j) : ℂ)) *
        dyadicConeIntegral v₀ χTil (β + Pi.single i 1) j z₀) =
      L (dyadicConeSeries v₀ χTil (β + Pi.single i 1) z₀)
    rw [← L.map_tsum hs, dyadicConeSeries_def]
  rwa [htsum_f, htsum_f'] at htsum

private lemma differentiableOn_dyadicConeSeries {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    (v₀ : 𝓢(InitSpace d n, ℂ)) {χTil : ℝ → ℝ} (hχ : IsDyadicCutoff χTil)
    (β : MultiIndex ((d + 1) + (n + 1))) :
    DifferentiableOn ℝ (dyadicConeSeries v₀ χTil β) (charHyperplane d n)ᶜ := fun _ hz ↦
  (hasFDerivAt_dyadicConeSeries hd hn v₀ hχ β hz).differentiableAt.differentiableWithinAt

/-- $C^\infty$-smoothness of `dyadicConeSeries v₀ χTil β` on `(charHyperplane d n)ᶜ` for every
multi-index `β`. -/
theorem contDiffOn_dyadicConeSeries {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    (v₀ : 𝓢(InitSpace d n, ℂ)) {χTil : ℝ → ℝ} (hχ : IsDyadicCutoff χTil)
    (β : MultiIndex ((d + 1) + (n + 1))) :
    ContDiffOn ℝ ∞ (dyadicConeSeries v₀ χTil β) (charHyperplane d n)ᶜ := by
  rw [contDiffOn_infty]
  intro k
  induction k generalizing β with
  | zero =>
    exact contDiffOn_zero.mpr (differentiableOn_dyadicConeSeries hd hn v₀ hχ β).continuousOn
  | succ k ih =>
    rw [Nat.cast_add, Nat.cast_one,
      contDiffOn_succ_iff_fderiv_of_isOpen (isOpen_compl_charHyperplane d n)]
    refine ⟨differentiableOn_dyadicConeSeries hd hn v₀ hχ β, fun h ↦ by simp at h, ?_⟩
    have heq : EqOn (fderiv ℝ (dyadicConeSeries v₀ χTil β))
        (fun z ↦ ∑ i : Fin ((d + 1) + (n + 1)),
          (ContinuousLinearMap.smulRightL ℝ (Spacetime d n) ℂ
            (EuclideanSpace.proj (𝕜 := ℝ) i : StrongDual ℝ (Spacetime d n)))
            (dyadicConeSeries v₀ χTil (β + Pi.single i 1) z)) (charHyperplane d n)ᶜ := by
      intro z hz
      rw [(hasFDerivAt_dyadicConeSeries hd hn v₀ hχ β hz).fderiv]
      rfl
    refine (ContDiffOn.sum fun i _ ↦ ?_).congr heq
    let L := ContinuousLinearMap.smulRightL ℝ (Spacetime d n) ℂ
      (EuclideanSpace.proj (𝕜 := ℝ) i : StrongDual ℝ (Spacetime d n))
    exact L.contDiff.comp_contDiffOn (ih (β + Pi.single i 1))

/-- $C^\infty$-smoothness of `uSmooth v₀ χTil` outside `{x_0 + y_0 = 0}` (Theorem 1 of
`arXiv:2605.05839`). -/
theorem contDiffOn_uSmooth {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) (v₀ : 𝓢(InitSpace d n, ℂ))
    {χTil : ℝ → ℝ} (hχ : IsDyadicCutoff χTil) :
    ContDiffOn ℝ ∞ (uSmooth v₀ χTil) (charHyperplane d n)ᶜ :=
  contDiffOn_dyadicConeSeries hd hn v₀ hχ 0

private lemma eqOn_coordPartial_of_eqOn {d n : ℕ} {f g : Spacetime d n → ℂ}
    (i : Fin ((d + 1) + (n + 1))) (hfg : EqOn f g (charHyperplane d n)ᶜ) :
    EqOn (coordPartial i f) (coordPartial i g) (charHyperplane d n)ᶜ := fun z hz ↦ by
  have hU := isOpen_compl_charHyperplane d n
  rw [coordPartial_def, coordPartial_def, ← fderivWithin_of_isOpen hU hz,
    ← fderivWithin_of_isOpen hU hz, fderivWithin_congr' hfg hz]

private lemma eqOn_coordPartial_dyadicConeSeries {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    (v₀ : 𝓢(InitSpace d n, ℂ)) {χTil : ℝ → ℝ} (hχ : IsDyadicCutoff χTil)
    (β : MultiIndex ((d + 1) + (n + 1))) (i : Fin ((d + 1) + (n + 1))) :
    EqOn (coordPartial i (dyadicConeSeries v₀ χTil β))
      (dyadicConeSeries v₀ χTil (β + Pi.single i 1)) (charHyperplane d n)ᶜ := fun z hz ↦ by
  rw [coordPartial_def, (hasFDerivAt_dyadicConeSeries hd hn v₀ hχ β hz).fderiv]
  simp only [sum_apply, ContinuousLinearMap.smulRight_apply, EuclideanSpace.coe_proj,
    PiLp.single_apply, ite_smul, one_smul, zero_smul]
  simp [eq_comm]

private lemma eqOn_iterate_coordPartial_dyadicConeSeries {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    (v₀ : 𝓢(InitSpace d n, ℂ)) {χTil : ℝ → ℝ} (hχ : IsDyadicCutoff χTil)
    (i : Fin ((d + 1) + (n + 1))) (c : ℕ) (β : MultiIndex ((d + 1) + (n + 1)))
    {g : Spacetime d n → ℂ}
    (hg : EqOn g (dyadicConeSeries v₀ χTil β) (charHyperplane d n)ᶜ) :
    EqOn ((coordPartial i)^[c] g) (dyadicConeSeries v₀ χTil (β + Pi.single i c))
      (charHyperplane d n)ᶜ := by
  induction c with
  | zero => simpa using hg
  | succ c ih =>
    intro z hz
    rw [Function.iterate_succ_apply']
    have h1 := eqOn_coordPartial_of_eqOn i ih hz
    have h2 := eqOn_coordPartial_dyadicConeSeries hd hn v₀ hχ (β + Pi.single i c) i hz
    have hidx : (β + Pi.single i c) + Pi.single i 1 = β + Pi.single i (c + 1) := by
      ext k; by_cases hk : k = i <;> simp [hk, add_assoc]
    rw [h1, h2, hidx]

/-- Termwise differentiation of `uSmooth v₀ χTil` on `(charHyperplane d n)ᶜ`:
`multiPartialDeriv β (uSmooth v₀ χTil) z = dyadicConeSeries v₀ χTil β z`. -/
theorem eqOn_multiPartialDeriv_uSmooth {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    (v₀ : 𝓢(InitSpace d n, ℂ)) {χTil : ℝ → ℝ} (hχ : IsDyadicCutoff χTil)
    (β : MultiIndex ((d + 1) + (n + 1))) :
    EqOn (multiPartialDeriv β (uSmooth v₀ χTil))
      (dyadicConeSeries v₀ χTil β) (charHyperplane d n)ᶜ := by
  let m : ℕ := (d + 1) + (n + 1)
  have hfold : ∀ (r : ℕ) (emb : Fin r → Fin m) (γ : MultiIndex m),
      (∀ a b, emb a = emb b → a = b) →
      EqOn
        (Fin.foldr r (fun i g ↦ (coordPartial (emb i))^[β (emb i)] g)
          (dyadicConeSeries v₀ χTil γ))
        (dyadicConeSeries v₀ χTil
          (γ + fun idx ↦ if ∃ i : Fin r, emb i = idx then β idx else 0))
        (charHyperplane d n)ᶜ := by
    intro r
    induction r with
    | zero =>
      intro emb γ _ z _
      have h0 : γ + (fun idx ↦ if ∃ i : Fin 0, emb i = idx then β idx else 0) = γ := by
        ext idx; simp
      rw [Fin.foldr_zero, h0]
    | succ r ih =>
      intro emb γ hemb
      simp only [Fin.foldr_succ]
      have hemb' : ∀ a b : Fin r, emb a.succ = emb b.succ → a = b :=
        fun a b h ↦ Fin.succ_injective _ (hemb a.succ b.succ h)
      have hih := ih (fun x ↦ emb x.succ) γ hemb'
      have hnot : ¬ ∃ i : Fin r, emb i.succ = emb 0 := by
        rintro ⟨i, hi⟩
        exact Fin.succ_ne_zero i (hemb i.succ 0 hi)
      have heq : (γ + fun idx ↦ if ∃ i : Fin r, emb i.succ = idx then β idx else 0) +
            Pi.single (emb 0) (β (emb 0)) =
          γ + fun idx ↦ if ∃ i : Fin (r + 1), emb i = idx then β idx else 0 := by
        ext idx
        by_cases h0 : idx = emb 0
        · subst h0; simp [hnot]
        · have hiff : (∃ i : Fin (r + 1), emb i = idx) ↔ ∃ i : Fin r, emb i.succ = idx := by
            constructor
            · rintro ⟨i, hi⟩
              refine Fin.cases (fun h ↦ absurd h.symm h0) (fun j h ↦ ⟨j, h⟩) i hi
            · rintro ⟨j, hj⟩; exact ⟨j.succ, hj⟩
          simp [h0, hiff]
      rw [← heq]
      exact eqOn_iterate_coordPartial_dyadicConeSeries hd hn v₀ hχ (emb 0) (β (emb 0)) _ hih
  have hfull := hfold m id 0 fun _ _ h ↦ h
  have hβ : ((0 : MultiIndex m) +
      fun idx : Fin m ↦ if ∃ i : Fin m, id i = idx then β idx else 0) = β := by
    ext idx; simp
  have hu : dyadicConeSeries (d := d) (n := n) v₀ χTil 0 = uSmooth v₀ χTil :=
    funext fun z ↦ (uSmooth_def v₀ χTil z).symm
  rw [hβ, hu] at hfull
  simpa [multiPartialDeriv_def] using hfull

private lemma summable_dyadicConeSeries_at {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    (v₀ : 𝓢(InitSpace d n, ℂ)) {χTil : ℝ → ℝ} (hχ : IsDyadicCutoff χTil)
    (β : MultiIndex ((d + 1) + (n + 1))) {z : Spacetime d n} (hz : z ∈ (charHyperplane d n)ᶜ) :
    Summable (fun j : ℤ ↦ ((2 * Real.pi : ℂ) ^ (-(d + n + 2 : ℤ))) *
      ((2 : ℝ) ^ (((d + n : ℕ) : ℤ) * j) : ℂ) * dyadicConeIntegral v₀ χTil β j z) := by
  obtain ⟨w, hw_sum, _, hw_bd⟩ := dyadicConeIntegral_series_uniform_bound_on_compact hd hn v₀ hχ β
    (isCompact_singleton (x := z)) (singleton_subset_iff.mpr hz)
  exact Summable.of_norm_bounded hw_sum fun j ↦ hw_bd z rfl j

private lemma symbolPoly_laplacian_diff_eq {d n : ℕ} (ξ : SpaceX d) (η : SpaceY n) :
    (∑ a : Fin (d + 1), symbolPoly (Pi.single (Fin.castAdd (n + 1) a) 2) ξ η) -
      (∑ b : Fin (n + 1), symbolPoly (Pi.single (Fin.natAdd (d + 1) b) 2) ξ η) =
      -((upsilon (mkXY ξ η) : ℝ) : ℂ) := by
  have hx : ∀ a : Fin (d + 1),
      symbolPoly (Pi.single (Fin.castAdd (n + 1) a) 2) ξ η = -(ξ a : ℂ) ^ 2 := fun a ↦ by
    have hidx : (Pi.single (Fin.castAdd (n + 1) a) 2 : MultiIndex ((d + 1) + (n + 1))) =
        (0 + Pi.single (Fin.castAdd (n + 1) a) 1) + Pi.single (Fin.castAdd (n + 1) a) 1 := by
      ext k; by_cases hk : k = Fin.castAdd (n + 1) a <;> simp [hk]
    rw [hidx, symbolPoly_add_single_castAdd, symbolPoly_add_single_castAdd, symbolPoly_zero]
    calc (Complex.I * (ξ a : ℂ)) * ((Complex.I * (ξ a : ℂ)) * 1)
        = (Complex.I ^ 2) * (ξ a : ℂ) ^ 2 := by ring
      _ = -(ξ a : ℂ) ^ 2 := by rw [Complex.I_sq]; ring
  have hy : ∀ b : Fin (n + 1),
      symbolPoly (Pi.single (Fin.natAdd (d + 1) b) 2) ξ η = -(η b : ℂ) ^ 2 := fun b ↦ by
    have hidx : (Pi.single (Fin.natAdd (d + 1) b) 2 : MultiIndex ((d + 1) + (n + 1))) =
        (0 + Pi.single (Fin.natAdd (d + 1) b) 1) + Pi.single (Fin.natAdd (d + 1) b) 1 := by
      ext k; by_cases hk : k = Fin.natAdd (d + 1) b <;> simp [hk]
    rw [hidx, symbolPoly_add_single_natAdd, symbolPoly_add_single_natAdd, symbolPoly_zero]
    calc (-Complex.I * (η b : ℂ)) * ((-Complex.I * (η b : ℂ)) * 1)
        = (Complex.I ^ 2) * (η b : ℂ) ^ 2 := by ring
      _ = -(η b : ℂ) ^ 2 := by rw [Complex.I_sq]; ring
  simp_rw [hx, hy, Finset.sum_neg_distrib]
  have hnormX : (∑ a : Fin (d + 1), (ξ a : ℂ) ^ 2) = (‖ξ‖ ^ 2 : ℂ) := by
    have h : ∑ a : Fin (d + 1), ξ a ^ 2 = ‖ξ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
    exact_mod_cast h
  have hnormY : (∑ b : Fin (n + 1), (η b : ℂ) ^ 2) = (‖η‖ ^ 2 : ℂ) := by
    have h : ∑ b : Fin (n + 1), η b ^ 2 = ‖η‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
    exact_mod_cast h
  rw [hnormX, hnormY, upsilon_mkXY]
  push_cast; ring

/-- Classical ultrahyperbolic PDE $(\Delta_x - \Delta_y) u = 0$ on `(charHyperplane d n)ᶜ`. -/
theorem ultrahyperbolic_uSmooth_eq_zero {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    (v₀ : 𝓢(InitSpace d n, ℂ)) {χTil : ℝ → ℝ} (hχ : IsDyadicCutoff χTil)
    {z : Spacetime d n} (hz : z ∈ (charHyperplane d n)ᶜ) :
    (∑ a : Fin (d + 1), (coordPartial (Fin.castAdd (n + 1) a))^[2] (uSmooth v₀ χTil) z) -
      (∑ b : Fin (n + 1), (coordPartial (Fin.natAdd (d + 1) b))^[2] (uSmooth v₀ χTil) z) = 0 := by
  have hstep : ∀ i : Fin ((d + 1) + (n + 1)),
      (coordPartial i)^[2] (uSmooth v₀ χTil) z =
        dyadicConeSeries v₀ χTil (Pi.single i 2) z := fun i ↦ by
    have h0 := eqOn_iterate_coordPartial_dyadicConeSeries hd hn v₀ hχ i 2 0
      (fun w _ ↦ uSmooth_def v₀ χTil w) hz
    simpa using h0
  simp_rw [hstep, dyadicConeSeries_def]
  have hsX : ∀ a : Fin (d + 1), Summable (fun j : ℤ ↦ ((2 * Real.pi : ℂ) ^ (-(d + n + 2 : ℤ))) *
      ((2 : ℝ) ^ (((d + n : ℕ) : ℤ) * j) : ℂ) *
      dyadicConeIntegral v₀ χTil (Pi.single (Fin.castAdd (n + 1) a) 2) j z) := fun a ↦
    summable_dyadicConeSeries_at hd hn v₀ hχ _ hz
  have hsY : ∀ b : Fin (n + 1), Summable (fun j : ℤ ↦ ((2 * Real.pi : ℂ) ^ (-(d + n + 2 : ℤ))) *
      ((2 : ℝ) ^ (((d + n : ℕ) : ℤ) * j) : ℂ) *
      dyadicConeIntegral v₀ χTil (Pi.single (Fin.natAdd (d + 1) b) 2) j z) := fun b ↦
    summable_dyadicConeSeries_at hd hn v₀ hχ _ hz
  rw [← Summable.tsum_finsetSum (fun a _ ↦ hsX a), ← Summable.tsum_finsetSum (fun b _ ↦ hsY b),
    ← (summable_sum fun a _ ↦ hsX a).tsum_sub (summable_sum fun b _ ↦ hsY b)]
  suffices hzero_all : ∀ j : ℤ,
      ((∑ a : Fin (d + 1), ((2 * Real.pi : ℂ) ^ (-(d + n + 2 : ℤ))) *
          ((2 : ℝ) ^ (((d + n : ℕ) : ℤ) * j) : ℂ) *
          dyadicConeIntegral v₀ χTil (Pi.single (Fin.castAdd (n + 1) a) 2) j z) -
        ∑ b : Fin (n + 1), ((2 * Real.pi : ℂ) ^ (-(d + n + 2 : ℤ))) *
          ((2 : ℝ) ^ (((d + n : ℕ) : ℤ) * j) : ℂ) *
          dyadicConeIntegral v₀ χTil (Pi.single (Fin.natAdd (d + 1) b) 2) j z) = 0 by
    rw [funext hzero_all, tsum_zero]
  intro j
  simp_rw [← Finset.mul_sum, ← mul_sub]
  suffices hzero : (∑ a : Fin (d + 1),
        dyadicConeIntegral v₀ χTil (Pi.single (Fin.castAdd (n + 1) a) 2) j z) -
      (∑ b : Fin (n + 1),
        dyadicConeIntegral v₀ χTil (Pi.single (Fin.natAdd (d + 1) b) 2) j z) = 0 by
    rw [hzero, mul_zero]
  simp_rw [dyadicConeIntegral_def]
  rw [← integral_finsetSum Finset.univ fun a _ ↦ integrable_dyadicAmp_mul_exp v₀ hχ _ j z,
    ← integral_finsetSum Finset.univ fun b _ ↦ integrable_dyadicAmp_mul_exp v₀ hχ _ j z,
    ← integral_sub
      (integrable_finsetSum Finset.univ fun a _ ↦ integrable_dyadicAmp_mul_exp v₀ hχ _ j z)
      (integrable_finsetSum Finset.univ fun b _ ↦ integrable_dyadicAmp_mul_exp v₀ hχ _ j z)]
  refine integral_eq_zero_of_ae ?_
  rw [Filter.EventuallyEq, ae_iff]
  refine measure_mono_null (fun w hw ↦ ?_) (coneMeasure_compl_coneC_eq_zero d n)
  intro hwC
  apply hw
  have hups : upsilon (mkXY (fstX (((2 : ℝ) ^ j) • w)) (sndY (((2 : ℝ) ^ j) • w))) = 0 := by
    rw [mkXY_fstX_sndY, upsilon_def, fstX_smul, sndY_smul, norm_smul, norm_smul, mul_pow, mul_pow,
      ← mul_sub, ← upsilon_def, (mem_coneC_iff.mp hwC).2, mul_zero]
  dsimp only [Pi.zero_apply]
  simp_rw [← Finset.sum_mul, ← sub_mul, dyadicAmp_def, coneAmpDeriv_def,
    ← Finset.mul_sum, ← mul_sub, ← Finset.sum_mul, ← sub_mul]
  rw [symbolPoly_laplacian_diff_eq, hups]
  simp

/-! ### 3. Identification `u = v` via `(x, y) ↔ (t, s, \bar x, \bar y)` and Uniqueness -/

private theorem distMultiPartialDeriv_zero {m : ℕ} (T : 𝓢'(EuclideanSpace ℝ (Fin m), ℂ)) :
    distMultiPartialDeriv (0 : MultiIndex m) T = T := by
  have h : ∀ (r : ℕ) (emb : Fin r → Fin m),
      Fin.foldr r (fun i S ↦
        (LineDeriv.lineDerivOp (EuclideanSpace.single (emb i) (1 : ℝ)))^[
          (0 : MultiIndex m) (emb i)] S) T = T := by
    intro r
    induction r with
    | zero => intro _; rfl
    | succ r ih =>
      intro emb
      simp only [Fin.foldr_succ, Pi.zero_apply, Function.iterate_zero, id_eq]
      exact ih (fun x ↦ emb x.succ)
  simpa [distMultiPartialDeriv_def] using h m id

private lemma continuous_charToSpacetime_mkChar (d n : ℕ) :
    Continuous (fun q : ℝ × InitSpace d n ↦ charToSpacetime (mkChar q.1 q.2)) := by
  have heq : (fun q : ℝ × InitSpace d n ↦ charToSpacetime (mkChar q.1 q.2)) =
      fun q ↦ (charToSpacetimeCLE d n) (mkCharLIE d n
        ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (InitSpace d n)).symm q)) :=
    funext fun q ↦ by simp only [charToSpacetimeCLE_apply, mkCharLIE_apply]; rfl
  rw [heq]
  exact (charToSpacetimeCLE d n).continuous.comp ((mkCharLIE d n).continuous.comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (InitSpace d n)).symm.continuous)

private theorem continuousOn_char_uSmooth_slice {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    (v₀ : 𝓢(InitSpace d n, ℂ)) {χTil : ℝ → ℝ} (hχ : IsDyadicCutoff χTil) :
    ContinuousOn
      (fun q : ℝ × InitSpace d n ↦ uSmooth v₀ χTil (charToSpacetime (mkChar q.1 q.2)))
      ({t : ℝ | t ≠ 0} ×ˢ univ) := by
  refine (contDiffOn_uSmooth hd hn v₀ hχ).continuousOn.comp
    (continuous_charToSpacetime_mkChar d n).continuousOn ?_
  intro ⟨t, w⟩ ⟨ht, _⟩
  have hups : upsilon0 (charToSpacetime (mkChar t w)) = 2 * t := by
    simp only [upsilon0_def, charToSpacetime_def, fstX_mkXY, sndY_mkXY, headCoord_consCoords,
      charT_mkChar]
    ring
  rw [mem_compl_iff, mem_charHyperplane_iff, ← upsilon0_def, hups]
  exact mul_ne_zero two_ne_zero ht

private theorem charToSpacetime_mkChar_mem_compl_iff {d n : ℕ} (t : ℝ) (w : InitSpace d n) :
    charToSpacetime (mkChar t w) ∈ (charHyperplane d n)ᶜ ↔ t ≠ 0 := by
  have hups : upsilon0 (charToSpacetime (mkChar t w)) = 2 * t := by
    simp only [upsilon0_def, charToSpacetime_def, fstX_mkXY, sndY_mkXY, headCoord_consCoords,
      charT_mkChar]
    ring
  rw [mem_compl_iff, mem_charHyperplane_iff, ← upsilon0_def, hups]
  exact ⟨fun h ht ↦ h (by simp [ht]), mul_ne_zero two_ne_zero⟩

/-- Slice-wise a.e. identification $u(x, y) = v(t, s, \overline{x}, \overline{y})$
between `uSmooth v₀ χTil` and any continuous $L^2(\mathbb{R}^{N+1})$-valued solution `v` of
the characteristic problem (1.1)–(1.2) with Schwartz initial data `v₀`. -/
theorem uSmooth_eq_charProblemSol {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    (v₀ : 𝓢(InitSpace d n, ℂ)) {χTil : ℝ → ℝ} (hχ : IsDyadicCutoff χTil)
    {v : ℝ → Lp ℂ 2 (volume : Measure (InitSpace d n))} (hv : IsCharProblemSolution (v₀.toLp 2) v) :
    ∀ t : ℝ, t ≠ 0 → ∀ᵐ w : InitSpace d n ∂volume,
      uSmooth v₀ χTil (charToSpacetime (mkChar t w)) = v t w := by
  have hv_sol := eq_charProblemSol_of_isCharProblemSolution hv
  have hcont_uv : ContinuousOn
      (fun q : ℝ × InitSpace d n ↦ uSmooth v₀ χTil (charToSpacetime (mkChar q.1 q.2)))
      ({t : ℝ | t ≠ 0} ×ˢ univ) := continuousOn_char_uSmooth_slice hd hn v₀ hχ
  have h_pair : ∀ (φ₁ : ℝ → ℝ), ContDiff ℝ ∞ φ₁ → HasCompactSupport φ₁ →
      tsupport φ₁ ⊆ {t : ℝ | t ≠ 0} →
      ∀ (φ₂ : InitSpace d n → ℝ), ContDiff ℝ ∞ φ₂ → HasCompactSupport φ₂ →
      ∫ t : ℝ, (φ₁ t : ℂ) * ∫ w : InitSpace d n,
          (φ₂ w : ℂ) * uSmooth v₀ χTil (charToSpacetime (mkChar t w)) =
        ∫ t : ℝ, (φ₁ t : ℂ) * ∫ w : InitSpace d n, (φ₂ w : ℂ) * v t w := by
    intro φ₁ hφ₁_sm hφ₁_cpt hφ₁_supp φ₂ hφ₂_sm hφ₂_cpt
    let splitChar : CharSpacetime d n ≃L[ℝ] ℝ × InitSpace d n :=
      (mkCharLIE d n).symm.toContinuousLinearEquiv.trans
        (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (InitSpace d n))
    let toSplit : Spacetime d n ≃L[ℝ] ℝ × InitSpace d n :=
      (charToSpacetimeCLE d n).symm.trans splitChar
    have htoSplit : ∀ z : Spacetime d n,
        toSplit z = (charT (spacetimeToChar z), charSlice (spacetimeToChar z)) := fun z ↦ by
      simp [toSplit, splitChar]
    let g : Spacetime d n → ℝ := fun z ↦ φ₁ (toSplit z).1 * φ₂ (toSplit z).2
    have hg_sm : ContDiff ℝ ∞ g :=
      (hφ₁_sm.comp ((ContinuousLinearMap.fst ℝ ℝ (InitSpace d n)).comp
          (toSplit : Spacetime d n →L[ℝ] ℝ × InitSpace d n) |>.contDiff)).mul
        (hφ₂_sm.comp ((ContinuousLinearMap.snd ℝ ℝ (InitSpace d n)).comp
          (toSplit : Spacetime d n →L[ℝ] ℝ × InitSpace d n) |>.contDiff))
    have hg_cpt : HasCompactSupport g := by
      have hsub : Function.support g ⊆ toSplit ⁻¹' (tsupport φ₁ ×ˢ tsupport φ₂) := fun z hz ↦ by
        simp only [g, Function.mem_support, mul_ne_zero_iff] at hz
        exact ⟨subset_tsupport _ hz.1, subset_tsupport _ hz.2⟩
      have hK_cpt : IsCompact (toSplit ⁻¹' (tsupport φ₁ ×ˢ tsupport φ₂)) :=
        toSplit.toHomeomorph.isCompact_preimage.mpr (hφ₁_cpt.isCompact.prod hφ₂_cpt.isCompact)
      exact HasCompactSupport.of_support_subset_isCompact hK_cpt hsub
    have hg_supp : tsupport g ⊆ (charHyperplane d n)ᶜ := by
      have hclosed : IsClosed (toSplit ⁻¹' (tsupport φ₁ ×ˢ univ)) :=
        ((isClosed_tsupport φ₁).prod isClosed_univ).preimage toSplit.continuous
      refine (closure_minimal (fun z hz ↦ ?_) hclosed).trans fun z hz ↦ ?_
      · simp only [g, Function.mem_support, mul_ne_zero_iff] at hz
        exact ⟨subset_tsupport _ hz.1, trivial⟩
      · have ht : (toSplit z).1 ≠ 0 := hφ₁_supp hz.1
        have hz_eq : z = charToSpacetime (mkChar (toSplit z).1 (toSplit z).2) := by
          rw [htoSplit z, mkChar_charT_charSlice, charToSpacetime_spacetimeToChar]
        rw [hz_eq]
        exact (charToSpacetime_mkChar_mem_compl_iff _ _).mpr ht
    let ψ : 𝓓((⊤ : Opens (Spacetime d n)), ℝ) := ⟨g, hg_sm, hg_cpt, subset_univ _⟩
    have hid := distMultiPartialDeriv_charSolTemperedDist_eq_integral hd hn v₀ hχ 0 ψ hg_supp
    rw [distMultiPartialDeriv_zero, charSolTemperedDist_apply, ← hv_sol] at hid
    simp_rw [toSchwartzComplexCLM_apply] at hid
    have hcont_gu : Continuous (fun z : Spacetime d n ↦ (ψ z : ℂ) * uSmooth v₀ χTil z) := by
      rw [continuous_iff_continuousAt]
      intro z
      by_cases hz : z ∈ (charHyperplane d n)ᶜ
      · exact ((Complex.continuous_ofReal.comp ψ.continuous).continuousAt).mul
          (((contDiffOn_uSmooth hd hn v₀ hχ).continuousOn z hz).continuousAt
            ((isOpen_compl_charHyperplane d n).mem_nhds hz))
      · refine (continuousAt_const : ContinuousAt (fun _ : Spacetime d n ↦ (0 : ℂ)) z).congr ?_
        have hopen : IsOpen (tsupport (ψ : Spacetime d n → ℝ))ᶜ :=
          (isClosed_tsupport _).isOpen_compl
        filter_upwards [hopen.mem_nhds fun hm ↦ hz (hg_supp hm)] with y hy
        simp [image_eq_zero_of_notMem_tsupport hy]
    have hint_gu : Integrable (fun z : Spacetime d n ↦ (ψ z : ℂ) * uSmooth v₀ χTil z) volume :=
      hcont_gu.integrable_of_hasCompactSupport
        ((ψ.hasCompactSupport.comp_left Complex.ofReal_zero).mul_right)
    let eP : (ℝ × InitSpace d n) ≃ₜ CharSpacetime d n :=
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (InitSpace d n)).symm.toHomeomorph.trans
        (mkCharLIE d n).toHomeomorph
    have heP : (eP : ℝ × InitSpace d n → CharSpacetime d n) = fun p ↦ mkChar p.1 p.2 :=
      funext fun p ↦ by simp [eP]
    have hmp_eP : MeasurePreserving eP (volume.prod volume) volume := by
      rw [← Measure.volume_eq_prod]
      exact heP ▸ measurePreserving_mkChar d n
    have hint_char : Integrable (fun p : ℝ × InitSpace d n ↦
        (ψ (charToSpacetime (mkChar p.1 p.2)) : ℂ) *
          uSmooth v₀ χTil (charToSpacetime (mkChar p.1 p.2))) (volume.prod volume) := by
      have h1 := integrable_charToSpacetime_comp_iff.mpr hint_gu
      have hcomp := (hmp_eP.integrable_comp_emb eP.measurableEmbedding).mpr h1
      simpa [heP, Function.comp_def] using hcomp
    have hrhs : ∫ z : Spacetime d n, (ψ z : ℂ) * dyadicConeSeries v₀ χTil 0 z =
        2 * ∫ t : ℝ, ∫ w : InitSpace d n,
          (ψ (charToSpacetime (mkChar t w)) : ℂ) *
            uSmooth v₀ χTil (charToSpacetime (mkChar t w)) := by
      change ∫ z : Spacetime d n, (ψ z : ℂ) * uSmooth v₀ χTil z = _
      rw [integral_spacetime_eq_two_mul_char, Complex.real_smul,
        ← hmp_eP.integral_comp eP.measurableEmbedding]
      simp_rw [heP]
      rw [integral_prod _ hint_char]
      norm_num
    rw [hrhs] at hid
    have h2eq : (∫ t : ℝ, ∫ w : InitSpace d n,
          (ψ (charToSpacetime (mkChar t w)) : ℂ) * v t w) =
        ∫ t : ℝ, ∫ w : InitSpace d n,
          (ψ (charToSpacetime (mkChar t w)) : ℂ) *
            uSmooth v₀ χTil (charToSpacetime (mkChar t w)) :=
      mul_left_cancel₀ two_ne_zero hid
    have hψ_tw : ∀ (t : ℝ) (w : InitSpace d n),
        (ψ (charToSpacetime (mkChar t w)) : ℂ) = (φ₁ t : ℂ) * (φ₂ w : ℂ) := fun t w ↦ by
      change (g (charToSpacetime (mkChar t w)) : ℂ) = _
      have hsp : toSplit (charToSpacetime (mkChar t w)) = (t, w) := by
        rw [htoSplit]; simp
      dsimp only [g]; rw [hsp]; push_cast; rfl
    calc ∫ t : ℝ, (φ₁ t : ℂ) * ∫ w : InitSpace d n,
            (φ₂ w : ℂ) * uSmooth v₀ χTil (charToSpacetime (mkChar t w))
        = ∫ t : ℝ, ∫ w : InitSpace d n, (φ₁ t : ℂ) *
            ((φ₂ w : ℂ) * uSmooth v₀ χTil (charToSpacetime (mkChar t w))) := by
          refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
          dsimp only; rw [← integral_const_mul]
      _ = ∫ t : ℝ, ∫ w : InitSpace d n, (ψ (charToSpacetime (mkChar t w)) : ℂ) *
            uSmooth v₀ χTil (charToSpacetime (mkChar t w)) := by
          refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
          refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
          dsimp only; rw [hψ_tw t w, mul_assoc]
      _ = ∫ t : ℝ, ∫ w : InitSpace d n, (ψ (charToSpacetime (mkChar t w)) : ℂ) * v t w :=
          h2eq.symm
      _ = ∫ t : ℝ, ∫ w : InitSpace d n, (φ₁ t : ℂ) * ((φ₂ w : ℂ) * v t w) := by
          refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
          refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
          dsimp only; rw [hψ_tw t w, mul_assoc]
      _ = ∫ t : ℝ, (φ₁ t : ℂ) * ∫ w : InitSpace d n, (φ₂ w : ℂ) * v t w := by
          refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
          dsimp only; rw [← integral_const_mul]
  have h_slice_pair : ∀ (t : ℝ), t ≠ 0 → ∀ (φ₂ : InitSpace d n → ℝ),
      ContDiff ℝ ∞ φ₂ → HasCompactSupport φ₂ →
      ∫ w : InitSpace d n, φ₂ w • uSmooth v₀ χTil (charToSpacetime (mkChar t w)) =
        ∫ w : InitSpace d n, φ₂ w • v t w := by
    intro t ht φ₂ hφ₂_sm hφ₂_cpt
    let H₁ : ℝ → ℂ := fun s ↦
      ∫ w : InitSpace d n, (φ₂ w : ℂ) * uSmooth v₀ χTil (charToSpacetime (mkChar s w))
    let H₂ : ℝ → ℂ := fun s ↦ ∫ w : InitSpace d n, (φ₂ w : ℂ) * v s w
    have hφ₂_mem : MemLp (fun w : InitSpace d n ↦ (φ₂ w : ℂ)) 2 volume := by
      have haesm : AEStronglyMeasurable (fun w : InitSpace d n ↦ (φ₂ w : ℂ)) volume :=
        (Complex.continuous_ofReal.comp hφ₂_sm.continuous).aestronglyMeasurable
      rw [memLp_two_iff_integrable_sq_norm haesm]
      exact ((continuous_pow 2).comp
          (continuous_norm.comp (Complex.continuous_ofReal.comp hφ₂_sm.continuous)))
        |>.integrable_of_hasCompactSupport
          (((hφ₂_cpt.comp_left Complex.ofReal_zero).norm).comp_left
            (by norm_num : (0 : ℝ) ^ 2 = 0))
    let φ₂Lp : Lp ℂ 2 (volume : Measure (InitSpace d n)) :=
      hφ₂_mem.toLp (fun w ↦ (φ₂ w : ℂ))
    have hH₂_eq : H₂ = fun s ↦ ⟪φ₂Lp, v s⟫_ℂ := by
      ext s; dsimp [H₂, φ₂Lp]; rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hφ₂_mem.coeFn_toLp] with w hw
      have hw' : φ₂Lp w = (φ₂ w : ℂ) := hw
      rw [hw', RCLike.inner_apply, Complex.conj_ofReal, mul_comm]
    have hH₂_cont : Continuous H₂ := by
      rw [hH₂_eq]
      exact continuous_const.inner hv.continuous_sol
    have hH₁_cont : ContinuousOn H₁ {s : ℝ | s ≠ 0} := by
      intro s₀ (hs₀ : s₀ ≠ 0)
      refine ContinuousAt.continuousWithinAt ?_
      let r : ℝ := |s₀| / 2
      have hr_pos : 0 < r := half_pos (abs_pos.mpr hs₀)
      let K : Set (ℝ × InitSpace d n) := closedBall s₀ r ×ˢ tsupport φ₂
      have hK_cpt : IsCompact K := (isCompact_closedBall s₀ r).prod hφ₂_cpt.isCompact
      have hball_ne : ∀ s ∈ closedBall s₀ r, s ≠ 0 := fun s hs hs0 ↦ by
        have hdist : |s - s₀| ≤ |s₀| / 2 := by simpa [Real.dist_eq, r] using mem_closedBall.mp hs
        rw [hs0, zero_sub, abs_neg] at hdist
        linarith [abs_pos.mpr hs₀]
      have hK_sub : K ⊆ {s : ℝ | s ≠ 0} ×ˢ univ := fun ⟨s, w⟩ ⟨hs, _⟩ ↦ ⟨hball_ne s hs, trivial⟩
      obtain ⟨M, hM⟩ := hK_cpt.exists_bound_of_continuousOn (hcont_uv.mono hK_sub)
      let M' : ℝ := max 0 M
      have hdom : Integrable (fun w : InitSpace d n ↦ ‖(φ₂ w : ℂ)‖ * M') volume :=
        ((Complex.continuous_ofReal.comp hφ₂_sm.continuous).norm.integrable_of_hasCompactSupport
          (hφ₂_cpt.comp_left Complex.ofReal_zero).norm).mul_const M'
      refine continuousAt_of_dominated (bound := fun w ↦ ‖(φ₂ w : ℂ)‖ * M') ?_ ?_ hdom ?_
      · filter_upwards [closedBall_mem_nhds s₀ hr_pos] with s hs
        have hcont_s : Continuous
            (fun w : InitSpace d n ↦ uSmooth v₀ χTil (charToSpacetime (mkChar s w))) :=
          hcont_uv.comp_continuous (continuous_const.prodMk continuous_id)
            fun w ↦ ⟨hball_ne s hs, trivial⟩
        exact ((Complex.continuous_ofReal.comp hφ₂_sm.continuous).mul hcont_s).aestronglyMeasurable
      · filter_upwards [closedBall_mem_nhds s₀ hr_pos] with s hs
        refine Eventually.of_forall fun w ↦ ?_
        by_cases hw : w ∈ tsupport φ₂
        · rw [norm_mul]
          have hbd : ‖uSmooth v₀ χTil (charToSpacetime (mkChar s w))‖ ≤ M' :=
            (hM (s, w) ⟨hs, hw⟩).trans (le_max_right _ _)
          exact mul_le_mul_of_nonneg_left hbd (norm_nonneg _)
        · simp [image_eq_zero_of_notMem_tsupport hw]
      · refine Eventually.of_forall fun w ↦ ContinuousAt.mul continuousAt_const ?_
        have hcomp_s : ContinuousAt (fun s : ℝ ↦ (s, w)) s₀ :=
          continuousAt_id.prodMk continuousAt_const
        have huv_at : ContinuousAt
            (fun q : ℝ × InitSpace d n ↦ uSmooth v₀ χTil (charToSpacetime (mkChar q.1 q.2)))
            (s₀, w) :=
          (hcont_uv (s₀, w) ⟨hs₀, trivial⟩).continuousAt
            ((isOpen_ne.prod isOpen_univ).mem_nhds ⟨hs₀, trivial⟩)
        exact ContinuousAt.comp (f := fun s : ℝ ↦ (s, w)) huv_at hcomp_s
    have hloc : LocallyIntegrableOn (fun s : ℝ ↦ H₁ s - H₂ s) {s : ℝ | s ≠ 0} volume :=
      (hH₁_cont.sub hH₂_cont.continuousOn).locallyIntegrableOn isOpen_ne.measurableSet
    have hae_zero : ∀ᵐ s ∂volume, s ∈ {s : ℝ | s ≠ 0} → H₁ s - H₂ s = 0 := by
      refine isOpen_ne.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc
        fun φ₁ hφ₁ hφ₁_cpt hφ₁_supp ↦ ?_
      have heq_sub : ∫ s : ℝ, φ₁ s • (H₁ s - H₂ s) =
          (∫ s : ℝ, (φ₁ s : ℂ) * H₁ s) - ∫ s : ℝ, (φ₁ s : ℂ) * H₂ s := by
        have hint1 : Integrable (fun s : ℝ ↦ (φ₁ s : ℂ) * H₁ s) volume := by
          have hsub : tsupport φ₁ ⊆ {s : ℝ | s ≠ 0} := hφ₁_supp
          have hc : ContinuousOn (fun s : ℝ ↦ (φ₁ s : ℂ) * H₁ s) {s : ℝ | s ≠ 0} :=
            (Complex.continuous_ofReal.comp hφ₁.continuous).continuousOn.mul hH₁_cont
          have hcont : Continuous (fun s : ℝ ↦ (φ₁ s : ℂ) * H₁ s) := by
            rw [continuous_iff_continuousAt]
            intro s
            by_cases hs : s ∈ {s : ℝ | s ≠ 0}
            · exact (hc s hs).continuousAt (isOpen_ne.mem_nhds hs)
            · refine (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ (0 : ℂ)) s).congr ?_
              filter_upwards [(isClosed_tsupport φ₁).isOpen_compl.mem_nhds
                fun hm ↦ hs (hsub hm)] with y hy
              simp [image_eq_zero_of_notMem_tsupport hy]
          exact hcont.integrable_of_hasCompactSupport
            ((hφ₁_cpt.comp_left Complex.ofReal_zero).mul_right)
        have hint2 : Integrable (fun s : ℝ ↦ (φ₁ s : ℂ) * H₂ s) volume :=
          ((Complex.continuous_ofReal.comp hφ₁.continuous).mul hH₂_cont)
            |>.integrable_of_hasCompactSupport ((hφ₁_cpt.comp_left Complex.ofReal_zero).mul_right)
        simp_rw [Complex.real_smul, mul_sub]
        exact integral_sub hint1 hint2
      rw [heq_sub, sub_eq_zero]
      exact h_pair φ₁ hφ₁ hφ₁_cpt hφ₁_supp φ₂ hφ₂_sm hφ₂_cpt
    have hall : H₁ t - H₂ t = 0 := by
      by_contra hne
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousOn_iff.mp (hH₁_cont.sub hH₂_cont.continuousOn) t
        ht (‖H₁ t - H₂ t‖ / 2) (half_pos (norm_pos_iff.mpr hne))
      obtain ⟨η, hη_pos, hη_sub⟩ := Metric.isOpen_iff.mp isOpen_ne t ht
      have hpos_m : 0 < volume (ball t (min δ η)) :=
        Metric.measure_ball_pos volume t (lt_min hδ_pos hη_pos)
      have hnull : volume (ball t (min δ η)) = 0 := by
        refine measure_mono_null (fun s hs ↦ ?_) (ae_iff.mp hae_zero)
        intro hs_imp
        have hs_mem : s ∈ {r : ℝ | r ≠ 0} := hη_sub (ball_subset_ball (min_le_right _ _) hs)
        have hlt := hδ s hs_mem ((mem_ball.mp hs).trans_le (min_le_left _ _))
        have hzero : H₁ s - H₂ s = 0 := hs_imp hs_mem
        dsimp only [Pi.sub_apply] at hlt
        rw [hzero, dist_zero_left] at hlt
        linarith [norm_pos_iff.mpr hne]
      exact hpos_m.ne' hnull
    have hsmul1 : (fun w : InitSpace d n ↦ φ₂ w • uSmooth v₀ χTil (charToSpacetime (mkChar t w))) =
        fun w ↦ (φ₂ w : ℂ) * uSmooth v₀ χTil (charToSpacetime (mkChar t w)) := by
      ext w; exact Complex.real_smul
    have hsmul2 : (fun w : InitSpace d n ↦ φ₂ w • v t w) = fun w ↦ (φ₂ w : ℂ) * v t w := by
      ext w; exact Complex.real_smul
    rw [hsmul1, hsmul2]
    exact sub_eq_zero.mp hall
  intro t ht
  have hu_loc : LocallyIntegrable
      (fun w : InitSpace d n ↦ uSmooth v₀ χTil (charToSpacetime (mkChar t w))) volume := by
    have hcont_t : Continuous
        (fun w : InitSpace d n ↦ uSmooth v₀ χTil (charToSpacetime (mkChar t w))) :=
      hcont_uv.comp_continuous (continuous_const.prodMk continuous_id) fun w ↦ ⟨ht, trivial⟩
    exact hcont_t.locallyIntegrable
  have hv_loc : LocallyIntegrable (fun w : InitSpace d n ↦ v t w) volume :=
    (Lp.memLp (v t)).locallyIntegrable one_le_two
  exact ae_eq_of_integral_contDiff_smul_eq hu_loc hv_loc (h_slice_pair t ht)

/-- Uniqueness of continuous representatives of `v` outside the characteristic hyperplane: any
function `u'` continuous on `(charHyperplane d n)ᶜ` satisfying
`u'(x, y) = v(t, s, \bar x, \bar y)` slice-wise a.e. for all `t ≠ 0` coincides pointwise with
`uSmooth v₀ χTil` on `(charHyperplane d n)ᶜ`. -/
theorem eq_uSmooth_of_continuousOn {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    (v₀ : 𝓢(InitSpace d n, ℂ)) {χTil : ℝ → ℝ} (hχ : IsDyadicCutoff χTil)
    {v : ℝ → Lp ℂ 2 (volume : Measure (InitSpace d n))} (hv : IsCharProblemSolution (v₀.toLp 2) v)
    {u' : Spacetime d n → ℂ} (hu'_cont : ContinuousOn u' (charHyperplane d n)ᶜ)
    (hu'_eq : ∀ t : ℝ, t ≠ 0 → ∀ᵐ w : InitSpace d n ∂volume,
      u' (charToSpacetime (mkChar t w)) = v t w) :
    EqOn u' (uSmooth v₀ χTil) (charHyperplane d n)ᶜ := by
  intro z hz
  let q := spacetimeToChar z
  let t : ℝ := charT q
  let w₀ : InitSpace d n := charSlice q
  have hzw : z = charToSpacetime (mkChar t w₀) := by
    simp [t, w₀, q]
  have ht : t ≠ 0 := by
    rw [← charToSpacetime_mkChar_mem_compl_iff (d := d) (n := n) t w₀, ← hzw]
    exact hz
  have hae : ∀ᵐ w : InitSpace d n ∂volume,
      u' (charToSpacetime (mkChar t w)) = uSmooth v₀ χTil (charToSpacetime (mkChar t w)) := by
    filter_upwards [hu'_eq t ht, uSmooth_eq_charProblemSol hd hn v₀ hχ hv t ht] with w hw1 hw2
    rw [hw1, hw2]
  have hcont1 : Continuous (fun w : InitSpace d n ↦ u' (charToSpacetime (mkChar t w))) := by
    have hmap : Continuous (fun w : InitSpace d n ↦ charToSpacetime (mkChar t w)) :=
      (continuous_charToSpacetime_mkChar d n).comp (continuous_const.prodMk continuous_id)
    exact hu'_cont.comp_continuous hmap fun w ↦ (charToSpacetime_mkChar_mem_compl_iff t w).mpr ht
  have hcont2 : Continuous
      (fun w : InitSpace d n ↦ uSmooth v₀ χTil (charToSpacetime (mkChar t w))) :=
    (continuousOn_char_uSmooth_slice hd hn v₀ hχ).comp_continuous
      (continuous_const.prodMk continuous_id) fun w ↦ ⟨ht, trivial⟩
  by_contra hne
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuous_iff.mp (hcont1.sub hcont2) w₀
    (‖u' (charToSpacetime (mkChar t w₀)) - uSmooth v₀ χTil (charToSpacetime (mkChar t w₀))‖ / 2)
    (half_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hzw ▸ hne))))
  have hpos_m : 0 < volume (ball w₀ δ) := Metric.measure_ball_pos volume w₀ hδ_pos
  have hnull : volume (ball w₀ δ) = 0 := by
    refine measure_mono_null (fun w hw ↦ ?_) (ae_iff.mp hae)
    intro heq
    have hlt := hδ w (mem_ball.mp hw)
    have hsub0 : u' (charToSpacetime (mkChar t w)) -
        uSmooth v₀ χTil (charToSpacetime (mkChar t w)) = 0 := sub_eq_zero.mpr heq
    dsimp only [Pi.sub_apply] at hlt
    rw [hsub0, dist_zero_left] at hlt
    linarith [norm_pos_iff.mpr (sub_ne_zero.mpr (hzw ▸ hne))]
  exact hpos_m.ne' hnull

end Papers.arxiv_2605_05839

end
