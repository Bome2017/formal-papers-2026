module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeyu Liu, Fabrice Deluzet, Chang Yang, "An
   Asymptotic-Preserving Micro--Macro Scheme for Plasma Simulations in Quasi-Neutral and
   Low-Mach-Number Regimes with Kinetic Upgrades", arXiv:2608.07197,
   https://arxiv.org/abs/2608.07197. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_07197.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Reformulated Poisson Equation and Quasi-Neutral Limit in 3D

Formalization of Section 2.4.1 (`prop2.2`, `\eqref{eq:init_cond}`,
`\eqref{eq:poisson_reformulated}`, `\eqref{eq:wave_ne}`, `\eqref{eq:Poisson:deviation}`) of
`arXiv:2608.07197`, including uniform
ellipticity / coercivity for strictly positive electron density `n_e ≥ n_* > 0`, under standard
Lean axioms.

## Main declarations

- `microMacro3D_implies_wave_and_reformulatedPoisson`
- `reformulatedPoisson3D_iff_poisson_of_compat`
- `quasineutral_limit_elliptic`
- `quasineutral_operator_coercive`, `quasineutral_operator_integral_coercive`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_07197

open MeasureTheory Real
open scoped Matrix ContDiff

section QuasiNeutralReformulation

private lemma hasDerivAt_mk_left {d : ℕ} (τ : ℝ) (y : Fin d → ℝ) :
    HasDerivAt (fun s : ℝ ↦ (s, y)) ((1 : ℝ), (0 : Fin d → ℝ)) τ :=
  (hasDerivAt_id τ).prodMk (hasDerivAt_const τ y)

private lemma hasFDerivAt_mk_right {d : ℕ} (τ : ℝ) (y : Fin d → ℝ) :
    HasFDerivAt (fun z : Fin d → ℝ ↦ (τ, z))
      ((0 : (Fin d → ℝ) →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ (Fin d → ℝ))) y :=
  (hasFDerivAt_const τ y).prodMk (hasFDerivAt_id y)

private lemma diffAt_time {d : ℕ} {F : ℝ → (Fin d → ℝ) → ℝ}
    (hF : Differentiable ℝ (Function.uncurry F)) (t : ℝ) (x : Fin d → ℝ) :
    DifferentiableAt ℝ (fun τ ↦ F τ x) t := by
  have hc := (hF (t, x)).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_mk_left t x)
  change HasDerivAt (fun τ ↦ F τ x) _ t at hc; exact hc.differentiableAt

private lemma diffAt_space {d : ℕ} {F : ℝ → (Fin d → ℝ) → ℝ}
    (hF : Differentiable ℝ (Function.uncurry F)) (t : ℝ) (x : Fin d → ℝ) :
    DifferentiableAt ℝ (fun y ↦ F t y) x := by
  have hc := (hF (t, x)).hasFDerivAt.comp x (hasFDerivAt_mk_right t x)
  change HasFDerivAt (fun y ↦ F t y) _ x at hc; exact hc.differentiableAt

private lemma deriv_uncurry_eq {d : ℕ} {F : ℝ → (Fin d → ℝ) → ℝ}
    (hF : Differentiable ℝ (Function.uncurry F)) (τ : ℝ) (y : Fin d → ℝ) :
    deriv (fun s ↦ F s y) τ = fderiv ℝ (Function.uncurry F) (τ, y) (1, 0) := by
  have hc := (hF (τ, y)).hasFDerivAt.comp_hasDerivAt τ (hasDerivAt_mk_left τ y)
  change HasDerivAt (fun s ↦ F s y) _ τ at hc; exact hc.deriv

private lemma spatialPartial_uncurry_eq {d : ℕ} {F : ℝ → (Fin d → ℝ) → ℝ}
    (hF : Differentiable ℝ (Function.uncurry F)) (τ : ℝ) (y : Fin d → ℝ) (j : Fin d) :
    spatialPartial F τ y j = fderiv ℝ (Function.uncurry F) (τ, y) (0, Pi.single j 1) := by
  have hc := (hF (τ, y)).hasFDerivAt.comp y (hasFDerivAt_mk_right τ y)
  change HasFDerivAt (fun z ↦ F τ z) _ y at hc; simp [spatialPartial_apply, hc.fderiv]

private lemma contDiff_uncurry_dt {d n : ℕ} {m : WithTop ℕ∞} {F : ℝ → (Fin d → ℝ) → ℝ}
    (hF : ContDiff ℝ m (Function.uncurry F)) (hm : (n + 1 : WithTop ℕ∞) ≤ m := by norm_num) :
    ContDiff ℝ n (Function.uncurry (fun τ y ↦ deriv (fun s ↦ F s y) τ)) := by
  convert (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : Fin d → ℝ))).contDiff.comp
    (hF.fderiv_right hm) using 1
  ext ⟨τ, y⟩; exact deriv_uncurry_eq ((hF.of_le hm).differentiable (by norm_num)) τ y

private lemma contDiff_uncurry_dx {d n : ℕ} {m : WithTop ℕ∞} {F : ℝ → (Fin d → ℝ) → ℝ}
    (hF : ContDiff ℝ m (Function.uncurry F)) (j : Fin d)
    (hm : (n + 1 : WithTop ℕ∞) ≤ m := by norm_num) :
    ContDiff ℝ n (Function.uncurry (fun τ y ↦ spatialPartial F τ y j)) := by
  convert (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (Pi.single j 1 : Fin d → ℝ))).contDiff.comp
    (hF.fderiv_right hm) using 1
  ext ⟨τ, y⟩; exact spatialPartial_uncurry_eq ((hF.of_le hm).differentiable (by norm_num)) τ y j

private lemma deriv_spatialPartial_comm {d : ℕ} {F : ℝ → (Fin d → ℝ) → ℝ}
    (hF : ContDiff ℝ 2 (Function.uncurry F)) (t : ℝ) (x : Fin d → ℝ) (j : Fin d) :
    deriv (fun τ ↦ spatialPartial F τ x j) t =
      spatialPartial (fun τ y ↦ deriv (fun s ↦ F s y) τ) t x j := by
  have h1 := hF.differentiable (by norm_num)
  have h2 :=
    (hF.fderiv_right (by norm_num : (1 + 1 : WithTop ℕ∞) ≤ 2)).differentiable (by norm_num)
  have hd_lhs : HasDerivAt (fun τ ↦ spatialPartial F τ x j)
      (fderiv ℝ (fderiv ℝ (Function.uncurry F)) (t, x) (1, 0) (0, Pi.single j 1)) t := by
    rw [show (fun τ ↦ spatialPartial F τ x j) = _ from
      funext fun τ ↦ spatialPartial_uncurry_eq h1 τ x j]
    exact (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (Pi.single j 1 : Fin d → ℝ))).hasFDerivAt
      |>.comp_hasDerivAt t ((h2 (t, x)).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_mk_left t x))
  have hfd_rhs : HasFDerivAt (fun y ↦ deriv (fun s ↦ F s y) t)
      (((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : Fin d → ℝ))).comp
        (fderiv ℝ (fderiv ℝ (Function.uncurry F)) (t, x))).comp
        ((0 : (Fin d → ℝ) →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ (Fin d → ℝ)))) x := by
    rw [show (fun y ↦ deriv (fun s ↦ F s y) t) = _ from funext fun y ↦ deriv_uncurry_eq h1 t y]
    exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : Fin d → ℝ))).hasFDerivAt.comp x
      ((h2 (t, x)).hasFDerivAt.comp x (hasFDerivAt_mk_right t x))
  rw [hd_lhs.deriv, spatialPartial_apply, hfd_rhs.fderiv]
  simpa using (hF.contDiffAt.isSymmSndFDerivAt (by norm_num)).eq (1, 0) (0, Pi.single j 1)

private lemma deriv_spatialDiv_comm {d : ℕ} {U : ℝ → (Fin d → ℝ) → Fin d → ℝ}
    (hU : ∀ j : Fin d, ContDiff ℝ 2 (Function.uncurry (fun τ y ↦ U τ y j)))
    (t : ℝ) (x : Fin d → ℝ) :
    deriv (fun τ ↦ spatialDiv U τ x) t =
      spatialDiv (fun τ y j ↦ deriv (fun s ↦ U s y j) τ) t x := by
  simp only [spatialDiv_apply]
  rw [deriv_fun_sum fun j _ ↦ diffAt_time
    ((contDiff_uncurry_dx (n := 1) (hU j) j).differentiable (by norm_num)) t x]
  exact Finset.sum_congr rfl fun j _ ↦ deriv_spatialPartial_comm (hU j) t x j

private lemma diffAt_spatialLaplacian {d : ℕ} {phi : ℝ → (Fin d → ℝ) → ℝ}
    (hphi : ContDiff ℝ 3 (Function.uncurry phi)) (t : ℝ) (x : Fin d → ℝ) :
    DifferentiableAt ℝ (fun r ↦ spatialLaplacian phi r x) t := by
  have h1 : ∀ j : Fin d, ContDiff ℝ 2 (Function.uncurry (fun r y ↦ spatialPartial phi r y j)) :=
    fun j ↦ by simpa using contDiff_uncurry_dx (n := 2) hphi j
  simp only [spatialLaplacian_apply, spatialDiv_apply, spatialGrad_apply]
  exact DifferentiableAt.fun_sum fun j _ ↦ diffAt_time
    ((contDiff_uncurry_dx (n := 1) (h1 j) j).differentiable (by norm_num)) t x

private lemma deriv_spatialLaplacian_comm {d : ℕ} {phi : ℝ → (Fin d → ℝ) → ℝ}
    (hphi : ContDiff ℝ 3 (Function.uncurry phi)) (t : ℝ) (x : Fin d → ℝ) :
    deriv (fun τ ↦ spatialLaplacian phi τ x) t =
      spatialLaplacian (fun τ y ↦ deriv (fun s ↦ phi s y) τ) t x := by
  have h1 : ∀ j : Fin d, ContDiff ℝ 2 (Function.uncurry (fun τ y ↦ spatialGrad phi τ y j)) :=
    fun j ↦ by
      simpa only [spatialGrad_apply] using (by simpa using contDiff_uncurry_dx (n := 2) hphi j :
        ContDiff ℝ 2 (Function.uncurry (fun τ y ↦ spatialPartial phi τ y j)))
  simp only [spatialLaplacian_apply]; rw [deriv_spatialDiv_comm h1 t x]
  simp only [spatialDiv_apply, spatialGrad_apply]
  exact Finset.sum_congr rfl fun j _ ↦ congrArg (fun F ↦ spatialPartial F t x j)
    (funext fun τ ↦ funext fun y ↦ deriv_spatialPartial_comm (hphi.of_le (by norm_num)) τ y j)

private lemma deriv2_spatialLaplacian_comm {d : ℕ} {phi : ℝ → (Fin d → ℝ) → ℝ}
    (hphi : ContDiff ℝ 4 (Function.uncurry phi)) (t : ℝ) (x : Fin d → ℝ) :
    deriv (deriv (fun τ ↦ spatialLaplacian phi τ x)) t =
      spatialLaplacian (fun τ y ↦ deriv (deriv (fun s ↦ phi s y)) τ) t x := by
  rw [show deriv (fun τ ↦ spatialLaplacian phi τ x) =
      fun τ ↦ spatialLaplacian (fun s y ↦ deriv (fun r ↦ phi r y) s) τ x from
    funext fun τ ↦ deriv_spatialLaplacian_comm (hphi.of_le (by norm_num)) τ x]
  exact deriv_spatialLaplacian_comm (by simpa using contDiff_uncurry_dt (n := 3) hphi) t x

private lemma wave_of_cont_mom {M eta OmegaE T0 : ℝ} {nE phi : ℝ → (Fin 3 → ℝ) → ℝ}
    {uE B : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ} {gE : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ}
    (hCont : ∀ t x, deriv (fun τ ↦ nE τ x) t + spatialDiv (fun τ y j ↦ nE τ y * uE τ y j) t x = 0)
    (hMom : ∀ t x i, M ^ 2 * (deriv (fun τ ↦ nE τ x * uE τ x i) t +
        tensorDiv (fun τ y a b ↦ nE τ y * uE τ y a * uE τ y b) t x i) +
      T0 * spatialPartial nE t x i - eta * nE t x * spatialPartial phi t x i +
      OmegaE * M ^ 2 * nE t x * crossProduct (uE t x) (B t x) i =
      -(tensorDiv (fun τ y a b ↦ ∫ v : Fin 3 → ℝ, v a * v b * gE τ y v) t x i))
    (hnC2 : ContDiff ℝ 2 (Function.uncurry nE))
    (hFluxC2 : ∀ j : Fin 3, ContDiff ℝ 2 (Function.uncurry (fun τ y ↦ nE τ y * uE τ y j)))
    (hMomDiv : ∀ t x j,
      DifferentiableAt ℝ
        (fun y ↦ tensorDiv (fun τ z a b ↦ nE τ z * uE τ z a * uE τ z b) t y j) x ∧
      DifferentiableAt ℝ (fun y ↦ spatialPartial nE t y j) x ∧
      DifferentiableAt ℝ (fun y ↦ eta * nE t y * spatialPartial phi t y j) x ∧
      DifferentiableAt ℝ (fun y ↦ nE t y * crossProduct (uE t y) (B t y) j) x ∧
      DifferentiableAt ℝ
        (fun y ↦ tensorDiv (fun τ z a b ↦ ∫ v : Fin 3 → ℝ, v a * v b * gE τ z v) t y j) x)
    (t : ℝ) (x : Fin 3 → ℝ) :
    M ^ 2 * deriv (deriv (fun τ ↦ nE τ x)) t +
      spatialDiv (fun τ y j ↦ eta * nE τ y * spatialPartial phi τ y j) t x =
      M ^ 2 * doubleTensorDiv (fun τ y a b ↦ nE τ y * uE τ y a * uE τ y b) t x +
      T0 * spatialLaplacian nE t x +
      OmegaE * M ^ 2 * spatialDiv (fun τ y j ↦ nE τ y * crossProduct (uE τ y) (B τ y) j) t x +
      doubleTensorDiv (fun τ y a b ↦ ∫ v : Fin 3 → ℝ, v a * v b * gE τ y v) t x := by
  have hdt_n := diffAt_time ((contDiff_uncurry_dt (n := 1) hnC2).differentiable (by norm_num)) t x
  have hdt_f : DifferentiableAt ℝ (fun τ ↦ spatialDiv (fun s y j ↦ nE s y * uE s y j) τ x) t := by
    simp only [spatialDiv_apply]; exact DifferentiableAt.fun_sum fun j _ ↦
      diffAt_time ((contDiff_uncurry_dx (n := 1) (hFluxC2 j) j).differentiable (by norm_num)) t x
  have hdt_cont : deriv (fun τ ↦ deriv (fun s ↦ nE s x) τ +
      spatialDiv (fun s y j ↦ nE s y * uE s y j) τ x) t = 0 := by
    rw [show (fun τ ↦ deriv (fun s ↦ nE s x) τ +
        spatialDiv (fun s y j ↦ nE s y * uE s y j) τ x) = 0 from funext fun τ ↦ hCont τ x]; simp
  rw [deriv_fun_add hdt_n hdt_f, deriv_spatialDiv_comm hFluxC2 t x] at hdt_cont
  have hdiv_mom : (∑ j : Fin 3,
      (M ^ 2 * spatialPartial (fun τ y ↦ deriv (fun s ↦ nE s y * uE s y j) τ) t x j +
       M ^ 2 * spatialPartial
         (fun τ y ↦ tensorDiv (fun s z a b ↦ nE s z * uE s z a * uE s z b) τ y j) t x j +
       T0 * spatialPartial (fun τ y ↦ spatialPartial nE τ y j) t x j -
       spatialPartial (fun τ y ↦ eta * nE τ y * spatialPartial phi τ y j) t x j +
       OmegaE * M ^ 2 * spatialPartial
         (fun τ y ↦ nE τ y * crossProduct (uE τ y) (B τ y) j) t x j +
       spatialPartial (fun τ y ↦ tensorDiv
         (fun s z a b ↦ ∫ v : Fin 3 → ℝ, v a * v b * gE s z v) τ y j) t x j)) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    let mFn := fun y ↦ M ^ 2 * deriv (fun s ↦ nE s y * uE s y j) t +
      M ^ 2 * tensorDiv (fun s z a b ↦ nE s z * uE s z a * uE s z b) t y j +
      T0 * spatialPartial nE t y j - eta * nE t y * spatialPartial phi t y j +
      OmegaE * M ^ 2 * (nE t y * crossProduct (uE t y) (B t y) j) +
      tensorDiv (fun s z a b ↦ ∫ v : Fin 3 → ℝ, v a * v b * gE s z v) t y j
    have hz : fderiv ℝ mFn x (Pi.single j 1) = 0 := by
      rw [show mFn = fun _ ↦ 0 from funext fun y ↦ by linear_combination hMom t y j]; simp
    have hdt_dx := diffAt_space
      ((contDiff_uncurry_dt (n := 1) (hFluxC2 j)).differentiable (by norm_num)) t x
    have hf : HasFDerivAt mFn _ x := (((((hdt_dx.hasFDerivAt.const_mul (M ^ 2)).fun_add
      ((hMomDiv t x j).1.hasFDerivAt.const_mul (M ^ 2))).fun_add
      ((hMomDiv t x j).2.1.hasFDerivAt.const_mul T0)).fun_sub
      (hMomDiv t x j).2.2.1.hasFDerivAt).fun_add
      ((hMomDiv t x j).2.2.2.1.hasFDerivAt.const_mul (OmegaE * M ^ 2))).fun_add
      (hMomDiv t x j).2.2.2.2.hasFDerivAt
    rw [hf.fderiv] at hz
    simpa only [spatialPartial_apply, _root_.add_apply, _root_.sub_apply,
      _root_.smul_apply, smul_eq_mul] using hz
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← spatialDiv_apply,
    ← doubleTensorDiv_apply, show (∑ j : Fin 3, spatialPartial
      (fun τ y ↦ spatialPartial nE τ y j) t x j) = spatialLaplacian nE t x by
        simp only [spatialLaplacian_apply, spatialDiv_apply, spatialGrad_apply]] at hdiv_mom
  linear_combination M ^ 2 * hdt_cont - hdiv_mom

/-- Wave equation `\eqref{eq:wave_ne}` for `n_e` and reformulated Poisson equation
`\eqref{eq:poisson_reformulated}` derived from the 3D micro--macro system under stationary ions
(Proposition `prop2.2`, lines 464--478). -/
theorem microMacro3D_implies_wave_and_reformulatedPoisson {M lam eta OmegaE kappa T0 : ℝ}
    {nE phi nuEE nI : ℝ → (Fin 3 → ℝ) → ℝ} {uE B : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ}
    {gE : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ}
    (hMM : SolvesMicroMacro3D M lam eta OmegaE kappa T0 nE uE gE phi B nuEE nI)
    (hIon : ∀ t x, nI t x = nI 0 x) (hnC2 : ContDiff ℝ 2 (Function.uncurry nE))
    (hFluxC2 : ∀ j : Fin 3, ContDiff ℝ 2 (Function.uncurry (fun τ y ↦ nE τ y * uE τ y j)))
    (hphiC4 : ContDiff ℝ 4 (Function.uncurry phi))
    (hMomDiv : ∀ t x j,
      DifferentiableAt ℝ
        (fun y ↦ tensorDiv (fun τ z a b ↦ nE τ z * uE τ z a * uE τ z b) t y j) x ∧
      DifferentiableAt ℝ (fun y ↦ spatialPartial nE t y j) x ∧
      DifferentiableAt ℝ (fun y ↦ eta * nE t y * spatialPartial phi t y j) x ∧
      DifferentiableAt ℝ (fun y ↦ nE t y * crossProduct (uE t y) (B t y) j) x ∧
      DifferentiableAt ℝ
        (fun y ↦ tensorDiv (fun τ z a b ↦ ∫ v : Fin 3 → ℝ, v a * v b * gE τ z v) t y j) x) :
    (∀ t x, M ^ 2 * deriv (deriv (fun τ ↦ nE τ x)) t +
        spatialDiv (fun τ y j ↦ eta * nE τ y * spatialPartial phi τ y j) t x =
        M ^ 2 * doubleTensorDiv (fun τ y a b ↦ nE τ y * uE τ y a * uE τ y b) t x +
        T0 * spatialLaplacian nE t x +
        OmegaE * M ^ 2 * spatialDiv (fun τ y j ↦ nE τ y * crossProduct (uE τ y) (B τ y) j) t x +
        doubleTensorDiv (fun τ y a b ↦ ∫ v : Fin 3 → ℝ, v a * v b * gE τ y v) t x) ∧
    ReformulatedPoisson3D M lam eta OmegaE T0 nE uE gE phi B := by
  obtain ⟨hCont, hMom, _, hPois⟩ := (solvesMicroMacro3D_iff _ _ _ _ _ _ _ _ _ _ _ _ _).mp hMM
  have hwave := wave_of_cont_mom hCont hMom hnC2 hFluxC2 hMomDiv
  rw [reformulatedPoisson3D_iff]; refine ⟨hwave, fun t x ↦ ?_⟩
  have hdt2_pois : deriv (deriv (fun τ ↦ (-(lam ^ 2 * eta)) * spatialLaplacian phi τ x)) t =
      deriv (deriv (fun τ ↦ nI 0 x + (-1) * nE τ x)) t := by
    rw [show (fun τ ↦ (-(lam ^ 2 * eta)) * spatialLaplacian phi τ x) =
        fun τ ↦ nI 0 x + (-1) * nE τ x from funext fun τ ↦ by
      have hp := hPois τ x; rw [hIon τ x] at hp; linear_combination hp]
  rw [show deriv (fun τ ↦ (-(lam ^ 2 * eta)) * spatialLaplacian phi τ x) =
        fun τ ↦ (-(lam ^ 2 * eta)) * deriv (fun s ↦ spatialLaplacian phi s x) τ from
      funext fun _ ↦ deriv_const_mul_field _,
    deriv_const_mul_field, deriv2_spatialLaplacian_comm hphiC4 t x,
    show deriv (fun τ ↦ nI 0 x + (-1) * nE τ x) = fun τ ↦ (-1) * deriv (fun s ↦ nE s x) τ from
      funext fun _ ↦ by rw [deriv_const_add, deriv_const_mul_field],
    deriv_const_mul_field] at hdt2_pois
  linear_combination M ^ 2 * hdt2_pois - hwave t x

/-- Equivalence between the reformulated Poisson equation `\eqref{eq:poisson_reformulated}` and
the standard Poisson equation under initial compatibility `\eqref{eq:init_cond}` and stationary
ions (Proposition `prop2.2`, lines 443--490). -/
theorem reformulatedPoisson3D_iff_poisson_of_compat {M lam eta OmegaE T0 : ℝ} (hM : M ≠ 0)
    {nE phi nI : ℝ → (Fin 3 → ℝ) → ℝ} {uE B : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ}
    {gE : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ}
    (hCont : ∀ t x, deriv (fun τ ↦ nE τ x) t + spatialDiv (fun τ y j ↦ nE τ y * uE τ y j) t x = 0)
    (hMom : ∀ t x i, M ^ 2 * (deriv (fun τ ↦ nE τ x * uE τ x i) t +
        tensorDiv (fun τ y a b ↦ nE τ y * uE τ y a * uE τ y b) t x i) +
      T0 * spatialPartial nE t x i - eta * nE t x * spatialPartial phi t x i +
      OmegaE * M ^ 2 * nE t x * crossProduct (uE t x) (B t x) i =
      -(tensorDiv (fun τ y a b ↦ ∫ v : Fin 3 → ℝ, v a * v b * gE τ y v) t x i))
    (hIon : ∀ t x, nI t x = nI 0 x) (hCompat : InitialPoissonCompat3D lam eta nI nE phi uE)
    (hnC2 : ContDiff ℝ 2 (Function.uncurry nE))
    (hFluxC2 : ∀ j : Fin 3, ContDiff ℝ 2 (Function.uncurry (fun τ y ↦ nE τ y * uE τ y j)))
    (hphiC4 : ContDiff ℝ 4 (Function.uncurry phi))
    (hMomDiv : ∀ t x j,
      DifferentiableAt ℝ
        (fun y ↦ tensorDiv (fun τ z a b ↦ nE τ z * uE τ z a * uE τ z b) t y j) x ∧
      DifferentiableAt ℝ (fun y ↦ spatialPartial nE t y j) x ∧
      DifferentiableAt ℝ (fun y ↦ eta * nE t y * spatialPartial phi t y j) x ∧
      DifferentiableAt ℝ (fun y ↦ nE t y * crossProduct (uE t y) (B t y) j) x ∧
      DifferentiableAt ℝ
        (fun y ↦ tensorDiv (fun τ z a b ↦ ∫ v : Fin 3 → ℝ, v a * v b * gE τ z v) t y j) x) :
    ReformulatedPoisson3D M lam eta OmegaE T0 nE uE gE phi B ↔
      ∀ t x, -(lam ^ 2 * eta * spatialLaplacian phi t x) = nI t x - nE t x := by
  let D := poissonDeviation3D lam eta nI nE phi
  have hCompat' := (initialPoissonCompat3D_iff lam eta nI nE phi uE).mp hCompat
  have hlap_d := diffAt_spatialLaplacian (hphiC4.of_le (by norm_num))
  have hn_d := diffAt_time (hnC2.differentiable (by norm_num))
  have hlap_dt_d : ∀ τ x,
      DifferentiableAt ℝ (fun s ↦ deriv (fun r ↦ spatialLaplacian phi r x) s) τ := fun τ x ↦ by
    rw [show (fun s ↦ deriv (fun r ↦ spatialLaplacian phi r x) s) =
        fun s ↦ spatialLaplacian (fun r y ↦ deriv (fun q ↦ phi q y) r) s x from
      funext fun s ↦ deriv_spatialLaplacian_comm (hphiC4.of_le (by norm_num)) s x]
    exact diffAt_spatialLaplacian (by simpa using contDiff_uncurry_dt (n := 3) hphiC4) τ x
  have hn_dt_d := diffAt_time ((contDiff_uncurry_dt (n := 1) hnC2).differentiable (by norm_num))
  have hD_eq : ∀ x, (fun r ↦ D r x) =
      fun r ↦ (lam ^ 2 * eta) * spatialLaplacian phi r x + nI 0 x + (-1) * nE r x :=
    fun x ↦ funext fun r ↦ by simp only [D, poissonDeviation3D_apply, hIon r x]; ring
  have hD1 : ∀ s x, deriv (fun r ↦ D r x) s = (lam ^ 2 * eta) *
      deriv (fun r ↦ spatialLaplacian phi r x) s + (-1) * deriv (fun r ↦ nE r x) s := fun s x ↦ by
    rw [hD_eq x, deriv_fun_add (((hlap_d s x).const_mul _).add_const _) ((hn_d s x).const_mul _),
      deriv_add_const, deriv_const_mul_field, deriv_const_mul_field]
  have hD2 : ∀ t x, M ^ 2 * deriv (deriv (fun τ ↦ D τ x)) t =
      (spatialDiv (fun τ y j ↦ eta * nE τ y * spatialPartial phi τ y j) t x +
        M ^ 2 * lam ^ 2 * eta *
          spatialLaplacian (fun τ y ↦ deriv (deriv (fun s ↦ phi s y)) τ) t x) -
      (M ^ 2 * doubleTensorDiv (fun τ y a b ↦ nE τ y * uE τ y a * uE τ y b) t x +
        T0 * spatialLaplacian nE t x +
        OmegaE * M ^ 2 * spatialDiv (fun τ y j ↦ nE τ y * crossProduct (uE τ y) (B τ y) j) t x +
        doubleTensorDiv (fun τ y a b ↦ ∫ v : Fin 3 → ℝ, v a * v b * gE τ y v) t x) := fun t x ↦ by
    rw [show deriv (fun τ ↦ D τ x) = _ from funext fun τ ↦ hD1 τ x,
      deriv_fun_add ((hlap_dt_d t x).const_mul _) ((hn_dt_d t x).const_mul _),
      deriv_const_mul_field, deriv_const_mul_field, deriv2_spatialLaplacian_comm hphiC4 t x]
    linear_combination -(wave_of_cont_mom hCont hMom hnC2 hFluxC2 hMomDiv t x)
  rw [reformulatedPoisson3D_iff]; refine ⟨fun hRef t x ↦ ?_, fun hPois t x ↦ ?_⟩
  · have hdt2_z : ∀ τ, deriv (deriv (fun s ↦ D s x)) τ = 0 := fun τ ↦
      (mul_eq_zero.mp (by linear_combination hD2 τ x - hRef τ x)).resolve_left (pow_ne_zero 2 hM)
    have hdt1_d : Differentiable ℝ (fun τ ↦ deriv (fun s ↦ D s x) τ) := fun τ ↦ by
      rw [show (fun s ↦ deriv (fun r ↦ D r x) s) = _ from funext fun s ↦ hD1 s x]
      exact ((hlap_dt_d τ x).const_mul _).add ((hn_dt_d τ x).const_mul _)
    have hdt1_0 : deriv (fun s ↦ D s x) 0 = 0 := by
      rw [hD1 0 x, deriv_spatialLaplacian_comm (hphiC4.of_le (by norm_num)) 0 x]
      linear_combination -(hCompat'.2 x) - hCont 0 x
    have hD_d : Differentiable ℝ (fun s ↦ D s x) := fun s ↦ by
      rw [hD_eq x]; exact (((hlap_d s x).const_mul _).add_const _).add ((hn_d s x).const_mul _)
    have hD0 : D t x = 0 := by
      rw [is_const_of_deriv_eq_zero hD_d
          (fun s ↦ by rw [is_const_of_deriv_eq_zero hdt1_d hdt2_z s 0, hdt1_0]) t 0]
      dsimp only [D]; rw [poissonDeviation3D_apply]; linear_combination -(hCompat'.1 x)
    dsimp only [D] at hD0; simp only [poissonDeviation3D_apply] at hD0; linear_combination -hD0
  · have hDz : (fun τ ↦ D τ x) = fun _ ↦ 0 := funext fun τ ↦ by
      dsimp only [D]; simp only [poissonDeviation3D_apply]; linear_combination -(hPois τ x)
    have h1 := hD2 t x; rw [hDz, deriv_const' (0 : ℝ), deriv_const] at h1; linear_combination h1

/-- Quasi-neutral elliptic limit (`λ = 0`) of the micro--macro system (Proposition `prop2.2`,
lines 454--459). -/
theorem quasineutral_limit_elliptic {M eta OmegaE kappa T0 : ℝ}
    {nE phi nuEE nI : ℝ → (Fin 3 → ℝ) → ℝ} {uE B : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ}
    {gE : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ}
    (hMM : SolvesMicroMacro3D M 0 eta OmegaE kappa T0 nE uE gE phi B nuEE nI)
    (hIon : ∀ t x, nI t x = nI 0 x) (hnC2 : ContDiff ℝ 2 (Function.uncurry nE))
    (hFluxC2 : ∀ j : Fin 3, ContDiff ℝ 2 (Function.uncurry (fun τ y ↦ nE τ y * uE τ y j)))
    (hphiC4 : ContDiff ℝ 4 (Function.uncurry phi))
    (hMomDiv : ∀ t x j,
      DifferentiableAt ℝ
        (fun y ↦ tensorDiv (fun τ z a b ↦ nE τ z * uE τ z a * uE τ z b) t y j) x ∧
      DifferentiableAt ℝ (fun y ↦ spatialPartial nE t y j) x ∧
      DifferentiableAt ℝ (fun y ↦ eta * nE t y * spatialPartial phi t y j) x ∧
      DifferentiableAt ℝ (fun y ↦ nE t y * crossProduct (uE t y) (B t y) j) x ∧
      DifferentiableAt ℝ
        (fun y ↦ tensorDiv (fun τ z a b ↦ ∫ v : Fin 3 → ℝ, v a * v b * gE τ z v) t y j) x) :
    QuasiNeutralElliptic3D M eta OmegaE T0 nE uE gE phi B ∧ ∀ t x, nE t x = nI t x := by
  rw [quasiNeutralElliptic3D_iff]
  refine ⟨(microMacro3D_implies_wave_and_reformulatedPoisson hMM hIon hnC2 hFluxC2 hphiC4
      hMomDiv).2, fun t x ↦ ?_⟩
  have hp := ((solvesMicroMacro3D_iff _ _ _ _ _ _ _ _ _ _ _ _ _).mp hMM).2.2.2 t x; simp at hp
  linarith

/-- Pointwise ellipticity / coercivity of the quasi-neutral principal operator
`-∇_x · (η n_e ∇_x φ)` when `0 < nStar ≤ n_e` and `0 < η` (Proposition `prop2.2`, lines 491--492).
-/
theorem quasineutral_operator_coercive {eta : ℝ} (nStar : ℝ) (hnStar : 0 < nStar)
    {nE : ℝ → (Fin 3 → ℝ) → ℝ} {t : ℝ} {x : Fin 3 → ℝ} (heta : 0 < eta)
    (hns : nStar ≤ nE t x) (v : Fin 3 → ℝ) :
    0 < eta * nStar ∧
      eta * nStar * ∑ j : Fin 3, (v j) ^ 2 ≤ ∑ j : Fin 3, (eta * nE t x) * (v j) ^ 2 := by
  refine ⟨mul_pos heta hnStar, ?_⟩
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun _ _ ↦
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hns heta.le) (sq_nonneg _)

/-- Integrated coercivity of the quasi-neutral quadratic form on a measurable domain `Ω` when
`0 < nStar ≤ n_e`. -/
theorem quasineutral_operator_integral_coercive {eta : ℝ} (nStar : ℝ) (hnStar : 0 < nStar)
    {nE : ℝ → (Fin 3 → ℝ) → ℝ} {t : ℝ} {Ω : Set (Fin 3 → ℝ)} (hΩ : MeasurableSet Ω)
    (heta : 0 < eta) (hc : ∀ x ∈ Ω, nStar ≤ nE t x) {v : (Fin 3 → ℝ) → Fin 3 → ℝ}
    (hint1 : IntegrableOn (fun x ↦ ∑ j : Fin 3, (v x j) ^ 2) Ω volume)
    (hint2 : IntegrableOn (fun x ↦ ∑ j : Fin 3, (eta * nE t x) * (v x j) ^ 2) Ω volume) :
    0 < eta * nStar ∧
      eta * nStar * ∫ x in Ω, ∑ j : Fin 3, (v x j) ^ 2 ≤
        ∫ x in Ω, ∑ j : Fin 3, (eta * nE t x) * (v x j) ^ 2 := by
  refine ⟨mul_pos heta hnStar, ?_⟩
  rw [← integral_const_mul]
  exact MeasureTheory.setIntegral_mono_on (hint1.const_mul _) hint2 hΩ
    fun x hx ↦ (quasineutral_operator_coercive nStar hnStar heta (hc x hx) (v x)).2

end QuasiNeutralReformulation

end Papers.arxiv_2608_07197
