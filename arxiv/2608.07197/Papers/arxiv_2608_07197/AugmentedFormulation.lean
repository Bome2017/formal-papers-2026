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

public import Papers.arxiv_2608_07197.HilbertLowMachLimit
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Order.Filter.AtTopBot.Basic

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Augmented 1D-1V Micro--Macro Formulation and Asymptotics

Formalization of Proposition `prop2.4` (`\eqref{eq:aug:wave}`--`\eqref{eq:L0_grad_def}` and
Appendix `prop2.4pf`, `\eqref{eq:aug:wave:0}`--`\eqref{eq:aug:5:0}`) of `arXiv:2608.07197`
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). See
`Papers/arxiv_2608_07197/AugmentedUniqueness.lean` for uniform-in-`λ` Dirichlet non-degeneracy.

## Main declarations

- **Equivalence for `M ≠ 0, κ ≠ 0`** (`prop2.4` Item 1):
  `augmentedAuxL1D`, `solvesAugmentedMicroMacro1D_implies_microMacro1D`,
  `solvesMicroMacro1D_implies_augmentedMicroMacro1D`,
  `solvesMicroMacro1D_iff_exists_augmentedMicroMacro1D`.
- **Low-Mach Hilbert asymptotics and `∂_x L_0`** (`prop2.4` Item 2):
  `prop2_4_augmented_hilbert_asymptotics`, `prop2_4_augmented_hilbert_hasSum`,
  `augmented_limit_wave_compat_iff`.
- **Joint `(M, λ) → (0, 0)` limit** (`prop2.4` Item 3):
  `solvesAugmentedMicroMacro1D_limit_M_zero`, `eq_aug3_0_literal_sign_counterexample`,
  `solvesAugmentedLimit1D_lam_zero_iff`, `solvesAugmentedLimit1D_lam_ne_zero_iff`.

## Formalization Notes

- See `README.md#formalization-notes` for `\eqref{eq:aug:3:0}` (`paper-arxiv.tex:2197`),
  disproved by `eq_aug3_0_literal_sign_counterexample` and repaired in `SolvesAugmentedLimit1D`.
-/

public section

namespace Papers.arxiv_2608_07197

open KineticTransport MeasureTheory Filter Asymptotics Real Topology
open scoped ContDiff Interval NNReal

section CalculusHelpers

private lemma diff_of_c2 {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) : Differentiable ℝ f :=
  hf.differentiable (by norm_num)

private lemma contDiff_one_deriv {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) : ContDiff ℝ 1 (deriv f) := by
  have h2 : (2 : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 := by norm_num
  rw [h2, contDiff_succ_iff_deriv] at hf; exact hf.2.2

private lemma diff_deriv_of_c2 {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) : Differentiable ℝ (deriv f) :=
  (contDiff_one_deriv hf).differentiable (by norm_num)

private lemma cont_deriv_of_c1 {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) : Continuous (deriv f) := by
  have h1 : (1 : WithTop ℕ∞) = (0 : WithTop ℕ∞) + 1 := by norm_num
  rw [h1, contDiff_succ_iff_deriv] at hf; exact hf.2.2.continuous

private lemma cont_deriv_of_c2 {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) : Continuous (deriv f) :=
  (contDiff_one_deriv hf).continuous

private lemma cont_deriv2_of_c2 {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    Continuous (deriv (deriv f)) :=
  cont_deriv_of_c1 (contDiff_one_deriv hf)

private lemma hasDerivAt_mk_left1D (τ y : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (s, y)) ((1 : ℝ), (0 : ℝ)) τ :=
  (hasDerivAt_id τ).prodMk (hasDerivAt_const τ y)

private lemma hasDerivAt_mk_right1D (τ y : ℝ) :
    HasDerivAt (fun z : ℝ ↦ (τ, z)) ((0 : ℝ), (1 : ℝ)) y :=
  (hasDerivAt_const y τ).prodMk (hasDerivAt_id y)

private lemma deriv_time_uncurry {F : ℝ → ℝ → ℝ} (hF : Differentiable ℝ (Function.uncurry F))
    (τ y : ℝ) : deriv (fun s ↦ F s y) τ = fderiv ℝ (Function.uncurry F) (τ, y) (1, 0) := by
  have hc := (hF (τ, y)).hasFDerivAt.comp_hasDerivAt τ (hasDerivAt_mk_left1D τ y)
  change HasDerivAt (fun s ↦ F s y) _ τ at hc; exact hc.deriv

private lemma deriv_space_uncurry {F : ℝ → ℝ → ℝ} (hF : Differentiable ℝ (Function.uncurry F))
    (τ y : ℝ) : deriv (fun z ↦ F τ z) y = fderiv ℝ (Function.uncurry F) (τ, y) (0, 1) := by
  have hc := (hF (τ, y)).hasFDerivAt.comp_hasDerivAt y (hasDerivAt_mk_right1D τ y)
  change HasDerivAt (fun z ↦ F τ z) _ y at hc; exact hc.deriv

private lemma diff_time_deriv_uncurry {F : ℝ → ℝ → ℝ}
    (hF : ContDiff ℝ 2 (Function.uncurry F)) (x : ℝ) :
    Differentiable ℝ (fun τ ↦ deriv (fun s ↦ F s x) τ) := by
  have h1 := hF.differentiable (by norm_num)
  have h2 :=
    (hF.fderiv_right (by norm_num : (1 + 1 : WithTop ℕ∞) ≤ 2)).differentiable (by norm_num)
  rw [show (fun τ ↦ deriv (fun s ↦ F s x) τ) =
      fun τ ↦ fderiv ℝ (Function.uncurry F) (τ, x) (1, 0) from
    funext fun τ ↦ deriv_time_uncurry h1 τ x]
  intro τ
  exact ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).differentiableAt.comp _
    ((h2 (τ, x)).comp τ (hasDerivAt_mk_left1D τ x).differentiableAt))

private lemma diff_time_deriv_space_uncurry {F : ℝ → ℝ → ℝ}
    (hF : ContDiff ℝ 2 (Function.uncurry F)) (x : ℝ) :
    Differentiable ℝ (fun τ ↦ deriv (fun y ↦ F τ y) x) := by
  have h1 := hF.differentiable (by norm_num)
  have h2 :=
    (hF.fderiv_right (by norm_num : (1 + 1 : WithTop ℕ∞) ≤ 2)).differentiable (by norm_num)
  rw [show (fun τ ↦ deriv (fun y ↦ F τ y) x) =
      fun τ ↦ fderiv ℝ (Function.uncurry F) (τ, x) (0, 1) from
    funext fun τ ↦ deriv_space_uncurry h1 τ x]
  intro τ
  exact ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).differentiableAt.comp _
    ((h2 (τ, x)).comp τ (hasDerivAt_mk_left1D τ x).differentiableAt))

private lemma deriv_deriv_uncurry_comm {F : ℝ → ℝ → ℝ}
    (hF : ContDiff ℝ 2 (Function.uncurry F)) (t x : ℝ) :
    deriv (fun τ ↦ deriv (fun y ↦ F τ y) x) t =
      deriv (fun y ↦ deriv (fun τ ↦ F τ y) t) x := by
  have h1 := hF.differentiable (by norm_num)
  have h2 :=
    (hF.fderiv_right (by norm_num : (1 + 1 : WithTop ℕ∞) ≤ 2)).differentiable (by norm_num)
  have hLHS : HasDerivAt (fun τ ↦ deriv (fun y ↦ F τ y) x)
      (fderiv ℝ (fderiv ℝ (Function.uncurry F)) (t, x) (1, 0) (0, 1)) t := by
    rw [show (fun τ ↦ deriv (fun y ↦ F τ y) x) =
        fun τ ↦ fderiv ℝ (Function.uncurry F) (τ, x) (0, 1) from
      funext fun τ ↦ deriv_space_uncurry h1 τ x]
    exact (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp_hasDerivAt t
      ((h2 (t, x)).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_mk_left1D t x))
  have hRHS : HasDerivAt (fun y ↦ deriv (fun τ ↦ F τ y) t)
      (fderiv ℝ (fderiv ℝ (Function.uncurry F)) (t, x) (0, 1) (1, 0)) x := by
    rw [show (fun y ↦ deriv (fun τ ↦ F τ y) t) =
        fun y ↦ fderiv ℝ (Function.uncurry F) (t, y) (1, 0) from
      funext fun y ↦ deriv_time_uncurry h1 t y]
    exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp_hasDerivAt x
      ((h2 (t, x)).hasFDerivAt.comp_hasDerivAt x (hasDerivAt_mk_right1D t x))
  rw [hLHS.deriv, hRHS.deriv]
  exact (hF.contDiffAt.isSymmSndFDerivAt (by norm_num)).eq (1, 0) (0, 1)

private lemma contDiff_slice_space {F : ℝ → ℝ → ℝ} {m : WithTop ℕ∞}
    (hF : ContDiff ℝ m (Function.uncurry F)) (t : ℝ) : ContDiff ℝ m (F t) :=
  hF.comp (contDiff_const.prodMk contDiff_id)

private lemma integrable_pow_mul_deriv_maxwellian1D_param {M T0 : ℝ} (hT0 : 0 < T0)
    {nE uE : ℝ → ℝ} {x : ℝ} (hnE : DifferentiableAt ℝ nE x) (huE : DifferentiableAt ℝ uE x)
    (k : ℕ) :
    Integrable
      (fun w : ℝ ↦ w ^ k * deriv (fun y : ℝ ↦ maxwellian1D (nE y) (M * uE y) T0 w) x)
      volume := by
  have hc : HasDerivAt (fun y : ℝ ↦ M * uE y) (M * deriv uE x) x := huE.hasDerivAt.const_mul M
  have h0 : Integrable (fun w : ℝ ↦
      deriv nE x * (w ^ k * maxwellian1D 1 (M * uE x) T0 w)) volume :=
    (integrable_pow_mul_maxwellian1D 1 (M * uE x) hT0 k).const_mul (deriv nE x)
  have h1 : Integrable (fun w : ℝ ↦ ((M * deriv uE x) / T0) *
      (w ^ (k + 1) * maxwellian1D (nE x) (M * uE x) T0 w -
        (M * uE x) * (w ^ k * maxwellian1D (nE x) (M * uE x) T0 w))) volume :=
    ((Integrable.sub (integrable_pow_mul_maxwellian1D (nE x) (M * uE x) hT0 (k + 1))
      ((integrable_pow_mul_maxwellian1D (nE x) (M * uE x) hT0 k).const_mul (M * uE x))).congr
      (Eventually.of_forall fun _ ↦ rfl)).const_mul ((M * deriv uE x) / T0)
  refine (h0.fun_add h1).congr (Eventually.of_forall fun w ↦ ?_)
  dsimp only
  rw [(hasDerivAt_maxwellian1D_param hnE.hasDerivAt hc hT0.ne' w).deriv, maxwellian1D_apply]
  ring

private lemma maxwellianProjPerp1D_flux_split {M T0 : ℝ} (hT0 : 0 < T0)
    {nE uE : ℝ → ℝ} {gE : ℝ → ℝ → ℝ} {x : ℝ}
    (hnE : DifferentiableAt ℝ nE x) (huE : DifferentiableAt ℝ uE x)
    (hgx1 : Integrable (fun w : ℝ ↦ w * deriv (fun y ↦ gE y w) x) volume)
    (hgx2 : Integrable (fun w : ℝ ↦ w ^ 2 * deriv (fun y ↦ gE y w) x) volume) (v : ℝ) :
    maxwellianProjPerp1D (nE x) (M * uE x) T0
        (fun w ↦ w * (deriv (fun y ↦ gE y w) x +
          deriv (fun y ↦ maxwellian1D (nE y) (M * uE y) T0 w) x)) v =
      maxwellianProjPerp1D (nE x) (M * uE x) T0 (fun w ↦ w * deriv (fun y ↦ gE y w) x) v +
        maxwellianProjPerp1D (nE x) (M * uE x) T0
          (fun w ↦ w * deriv (fun y ↦ maxwellian1D (nE y) (M * uE y) T0 w) x) v := by
  let φ : ℝ → ℝ := fun w ↦ w * deriv (fun y ↦ gE y w) x
  let ψ : ℝ → ℝ := fun w ↦ w * deriv (fun y ↦ maxwellian1D (nE y) (M * uE y) T0 w) x
  have hm1 : Integrable ψ volume :=
    (integrable_pow_mul_deriv_maxwellian1D_param (M := M) hT0 hnE huE 1).congr
      (Eventually.of_forall fun w ↦ by dsimp only [ψ]; rw [pow_one])
  have hm2 : Integrable (fun w ↦ w * ψ w) volume :=
    (integrable_pow_mul_deriv_maxwellian1D_param (M := M) hT0 hnE huE 2).congr
      (Eventually.of_forall fun w ↦ by dsimp only [ψ]; ring)
  have hφc : Integrable (fun w ↦ (w - M * uE x) * φ w) volume :=
    (hgx2.sub (hgx1.const_mul (M * uE x))).congr
      (Eventually.of_forall fun w ↦ by dsimp only [Pi.sub_apply, φ]; ring)
  have hψc : Integrable (fun w ↦ (w - M * uE x) * ψ w) volume :=
    (hm2.sub (hm1.const_mul (M * uE x))).congr
      (Eventually.of_forall fun w ↦ by dsimp only [Pi.sub_apply, ψ]; ring)
  have hsum : (fun w ↦ w * (deriv (fun y ↦ gE y w) x +
      deriv (fun y ↦ maxwellian1D (nE y) (M * uE y) T0 w) x)) = fun w ↦ φ w + ψ w :=
    funext fun w ↦ by dsimp only [φ, ψ]; ring
  rw [hsum]
  exact maxwellianProjPerp1D_add (nE x) (M * uE x) T0 hgx1 hm1 hφc hψc v

end CalculusHelpers

/-! ### 1. Exact Equivalence for Fixed `M ≠ 0` (`prop2.4` Item 1) -/

section AugmentedEquivalence

/-- Constructive auxiliary potential `L(t, x)` recovering `\eqref{eq:aug:3}` from a solution of
the original 1D-1V micro--macro system by spatial integration from `0` to `x`. -/
noncomputable def augmentedAuxL1D (M eta T0 : ℝ) (nE phi : ℝ → ℝ → ℝ)
    (gE : ℝ → ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..x,
    (T0 * deriv (nE t) y - eta * nE t y * deriv (phi t) y +
      deriv (fun z ↦ ∫ v : ℝ, v ^ 2 * gE t z v) y) / M ^ 2

theorem augmentedAuxL1D_def (M eta T0 : ℝ) (nE phi : ℝ → ℝ → ℝ) (gE : ℝ → ℝ → ℝ → ℝ) (t : ℝ) :
    augmentedAuxL1D M eta T0 nE phi gE t = fun x ↦
      ∫ y in (0 : ℝ)..x,
        (T0 * deriv (nE t) y - eta * nE t y * deriv (phi t) y +
          deriv (fun z ↦ ∫ v : ℝ, v ^ 2 * gE t z v) y) / M ^ 2 :=
  funext fun _ ↦ by rw [augmentedAuxL1D]

@[simp, grind =]
theorem augmentedAuxL1D_apply (M eta T0 : ℝ) (nE phi : ℝ → ℝ → ℝ)
    (gE : ℝ → ℝ → ℝ → ℝ) (t x : ℝ) :
    augmentedAuxL1D M eta T0 nE phi gE t x =
      ∫ y in (0 : ℝ)..x,
        (T0 * deriv (nE t) y - eta * nE t y * deriv (phi t) y +
          deriv (fun z ↦ ∫ v : ℝ, v ^ 2 * gE t z v) y) / M ^ 2 := by
  rw [augmentedAuxL1D]

private lemma hasDerivAt_augmentedAuxL1D (M eta T0 : ℝ) {nE phi : ℝ → ℝ → ℝ}
    {gE : ℝ → ℝ → ℝ → ℝ} {t : ℝ} (hn : Continuous (nE t)) (hdn : Continuous (deriv (nE t)))
    (hdphi : Continuous (deriv (phi t)))
    (hdpress : Continuous (fun y ↦ deriv (fun z ↦ ∫ v : ℝ, v ^ 2 * gE t z v) y)) (x : ℝ) :
    HasDerivAt (augmentedAuxL1D M eta T0 nE phi gE t)
      ((T0 * deriv (nE t) x - eta * nE t x * deriv (phi t) x +
        deriv (fun z ↦ ∫ v : ℝ, v ^ 2 * gE t z v) x) / M ^ 2) x := by
  let f : ℝ → ℝ := fun y ↦
    (T0 * deriv (nE t) y - eta * nE t y * deriv (phi t) y +
      deriv (fun z ↦ ∫ v : ℝ, v ^ 2 * gE t z v) y) / M ^ 2
  have hfCont : Continuous f :=
    (((continuous_const.mul hdn).sub ((continuous_const.mul hn).mul hdphi)).add hdpress).div_const
      (M ^ 2)
  rw [augmentedAuxL1D_def]
  exact intervalIntegral.integral_hasDerivAt_right (hfCont.intervalIntegrable 0 x)
    (hfCont.stronglyMeasurableAtFilter volume (nhds x)) hfCont.continuousAt

/-- Forward direction of Proposition 2.4 (`prop2.4` Item 1): for `M ≠ 0` and `κ ≠ 0`, any
`C^2` solution of `SolvesAugmentedMicroMacro1D` satisfies `SolvesMicroMacro1D`. -/
theorem solvesAugmentedMicroMacro1D_implies_microMacro1D {M lam eta kappa T0 : ℝ}
    (hM : M ≠ 0) (hkap : kappa ≠ 0) (hT0 : 0 < T0)
    {nE uE L phi : ℝ → ℝ → ℝ} {gE : ℝ → ℝ → ℝ → ℝ} {nuEE : ℝ → ℝ → ℝ} {nI : ℝ → ℝ}
    (hnC2 : ContDiff ℝ 2 (Function.uncurry nE))
    (huC2 : ContDiff ℝ 2 (Function.uncurry uE))
    (hLC2 : ∀ t, ContDiff ℝ 2 (L t))
    (hgx1 : ∀ t x, Integrable (fun w : ℝ ↦ w * deriv (fun y ↦ gE t y w) x) volume)
    (hgx2 : ∀ t x, Integrable (fun w : ℝ ↦ w ^ 2 * deriv (fun y ↦ gE t y w) x) volume)
    (hAug : SolvesAugmentedMicroMacro1D M lam eta kappa T0 nE uE L phi gE nuEE nI) :
    SolvesMicroMacro1D M lam eta kappa T0 nE uE phi gE nuEE nI := by
  rw [solvesAugmentedMicroMacro1D_iff] at hAug
  rcases hAug with ⟨hWave, hMom, hLbal, hMicro, hPois, hCompat⟩
  have hnuC2 : ContDiff ℝ 2 (Function.uncurry (fun τ y ↦ nE τ y * uE τ y)) := hnC2.mul huC2
  have hn_d := diff_time_deriv_uncurry hnC2
  have hnu_x_d := diff_time_deriv_space_uncurry hnuC2
  have hFlux_c2 : ∀ t, ContDiff ℝ 2 (fun y ↦ nE t y * uE t y ^ 2) := fun t ↦
    (contDiff_slice_space hnC2 t).mul ((contDiff_slice_space huC2 t).pow 2)
  have hCont : ∀ t x, deriv (fun τ ↦ nE τ x) t + deriv (fun y ↦ nE t y * uE t y) x = 0 := by
    intro t x
    let C : ℝ → ℝ := fun τ ↦ deriv (fun s ↦ nE s x) τ + deriv (fun y ↦ nE τ y * uE τ y) x
    have hCDiff : Differentiable ℝ C := fun τ ↦ (hn_d x τ).add (hnu_x_d x τ)
    have hCDeriv : ∀ τ, deriv C τ = 0 := fun τ ↦ by
      have hm2_fun : (fun y ↦ deriv (fun s ↦ nE s y * uE s y) τ) =
          fun y ↦ -(deriv (fun z ↦ nE τ z * uE τ z ^ 2 + L τ z) y) := funext fun y ↦ by
        have hdadd := (diff_of_c2 (hFlux_c2 τ) y).hasDerivAt.fun_add
          (diff_of_c2 (hLC2 τ) y).hasDerivAt
        linarith [hMom τ y, hdadd.deriv]
      have hcomm := deriv_deriv_uncurry_comm hnuC2 τ x
      rw [show deriv C τ = deriv (deriv (fun s ↦ nE s x)) τ +
          deriv (fun s ↦ deriv (fun y ↦ nE s y * uE s y) x) τ from
        deriv_fun_add (hn_d x τ) (hnu_x_d x τ), hcomm, hm2_fun,
        show (fun y ↦ -(deriv (fun z ↦ nE τ z * uE τ z ^ 2 + L τ z) y)) =
          -(fun y ↦ deriv (fun z ↦ nE τ z * uE τ z ^ 2 + L τ z) y) from rfl, deriv.neg]
      linarith [hWave τ x]
    have hCeq : C t = C 0 := is_const_of_deriv_eq_zero hCDiff hCDeriv t 0
    dsimp only [C] at hCeq
    linarith [hCompat x]
  rw [solvesMicroMacro1D_iff]
  refine ⟨hCont, fun t x ↦ ?_, fun t x v ↦ ?_, hPois⟩
  · have hmx := hMom t x; have hLx := hLbal t x
    linear_combination M ^ 2 * hmx - hLx
  · have hnDiff := diff_of_c2 (contDiff_slice_space hnC2 t) x
    have huDiff := diff_of_c2 (contDiff_slice_space huC2 t) x
    have hsplit := maxwellianProjPerp1D_flux_split (M := M) hT0 hnDiff huDiff
      (hgx1 t x) (hgx2 t x) v
    have hmx := congrArg (kappa * ·) (hMicro t x v)
    have hmk : kappa * (M / kappa) = M := by field_simp [hkap]
    rw [hsplit]; linear_combination hmx - nuEE t x * gE t x v * hmk

/-- Constructive converse of Proposition 2.4 (`prop2.4` Item 1): for `M ≠ 0` and `κ ≠ 0`, any
solution of `SolvesMicroMacro1D` with `C^2` `(n_e, u_e)` and continuous spatial derivatives of
`φ` and `⟨v^2 g_e⟩` satisfies `SolvesAugmentedMicroMacro1D` with `L = augmentedAuxL1D ...`. -/
theorem solvesMicroMacro1D_implies_augmentedMicroMacro1D {M lam eta kappa T0 : ℝ}
    (hM : M ≠ 0) (hkap : kappa ≠ 0) (hT0 : 0 < T0)
    {nE uE phi : ℝ → ℝ → ℝ} {gE : ℝ → ℝ → ℝ → ℝ} {nuEE : ℝ → ℝ → ℝ} {nI : ℝ → ℝ}
    (hnC2 : ContDiff ℝ 2 (Function.uncurry nE))
    (huC2 : ContDiff ℝ 2 (Function.uncurry uE))
    (hdphiCont : ∀ t, Continuous (deriv (phi t)))
    (hdpressCont : ∀ t, Continuous (fun y ↦ deriv (fun z ↦ ∫ v : ℝ, v ^ 2 * gE t z v) y))
    (hgx1 : ∀ t x, Integrable (fun w : ℝ ↦ w * deriv (fun y ↦ gE t y w) x) volume)
    (hgx2 : ∀ t x, Integrable (fun w : ℝ ↦ w ^ 2 * deriv (fun y ↦ gE t y w) x) volume)
    (hMM : SolvesMicroMacro1D M lam eta kappa T0 nE uE phi gE nuEE nI) :
    SolvesAugmentedMicroMacro1D M lam eta kappa T0 nE uE
      (augmentedAuxL1D M eta T0 nE phi gE) phi gE nuEE nI := by
  rw [solvesMicroMacro1D_iff] at hMM
  rcases hMM with ⟨hCont, hMom, hMicro, hPois⟩
  let L : ℝ → ℝ → ℝ := augmentedAuxL1D M eta T0 nE phi gE
  have hnuC2 : ContDiff ℝ 2 (Function.uncurry (fun τ y ↦ nE τ y * uE τ y)) := hnC2.mul huC2
  have hFlux_c2 : ∀ t, ContDiff ℝ 2 (fun y ↦ nE t y * uE t y ^ 2) := fun t ↦
    (contDiff_slice_space hnC2 t).mul ((contDiff_slice_space huC2 t).pow 2)
  have hL_deriv : ∀ t y, HasDerivAt (L t)
      ((T0 * deriv (nE t) y - eta * nE t y * deriv (phi t) y +
        deriv (fun z ↦ ∫ v : ℝ, v ^ 2 * gE t z v) y) / M ^ 2) y := fun t y ↦
    hasDerivAt_augmentedAuxL1D M eta T0 (contDiff_slice_space hnC2 t).continuous
      (cont_deriv_of_c2 (contDiff_slice_space hnC2 t)) (hdphiCont t) (hdpressCont t) y
  have hL_bal : ∀ t y, M ^ 2 * deriv (L t) y =
      T0 * deriv (nE t) y - eta * nE t y * deriv (phi t) y +
        deriv (fun z ↦ ∫ v : ℝ, v ^ 2 * gE t z v) y := fun t y ↦ by
    rw [(hL_deriv t y).deriv]; field_simp [hM]
  have hMom2 : ∀ t y, deriv (fun τ ↦ nE τ y * uE τ y) t +
      deriv (fun z ↦ nE t z * uE t z ^ 2) y + deriv (L t) y = 0 := fun t y ↦ by
    apply mul_left_cancel₀ (pow_ne_zero 2 hM)
    linear_combination hMom t y + hL_bal t y
  rw [solvesAugmentedMicroMacro1D_iff]
  refine ⟨fun t x ↦ ?_, hMom2, hL_bal, fun t x v ↦ ?_, hPois, fun x ↦ by linarith [hCont 0 x]⟩
  · have hSum : ∀ y, deriv (fun z ↦ nE t z * uE t z ^ 2 + L t z) y =
        -(deriv (fun τ ↦ nE τ y * uE τ y) t) := fun y ↦ by
      have hd := (diff_of_c2 (hFlux_c2 t) y).hasDerivAt.fun_add (hL_deriv t y)
      rw [hd.deriv]; linarith [hMom2 t y, (hL_deriv t y).deriv]
    rw [show deriv (fun z ↦ nE t z * uE t z ^ 2 + L t z) =
        -(fun y ↦ deriv (fun τ ↦ nE τ y * uE τ y) t) from funext hSum, deriv.neg,
      ← deriv_deriv_uncurry_comm hnuC2 t x]
    have hc_eq : (fun τ ↦ deriv (fun y ↦ nE τ y * uE τ y) x) =
        -(fun τ ↦ deriv (fun s ↦ nE s x) τ) := funext fun τ ↦ by
      change deriv (fun y ↦ nE τ y * uE τ y) x = -(deriv (fun s ↦ nE s x) τ)
      linarith [hCont τ x]
    rw [hc_eq, deriv.neg]; ring
  · have hnDiff := diff_of_c2 (contDiff_slice_space hnC2 t) x
    have huDiff := diff_of_c2 (contDiff_slice_space huC2 t) x
    have hsplit := maxwellianProjPerp1D_flux_split (M := M) hT0 hnDiff huDiff
      (hgx1 t x) (hgx2 t x) v
    have hmx := congrArg (· / kappa) (hMicro t x v)
    rw [hsplit] at hmx
    have hMk : M * kappa * deriv (fun τ ↦ gE τ x v) t / kappa =
        M * deriv (fun τ ↦ gE τ x v) t := by field_simp [hkap]
    have hkp1 : kappa * maxwellianProjPerp1D (nE t x) (M * uE t x) T0
          (fun w ↦ w * deriv (fun y ↦ gE t y w) x) v / kappa =
        maxwellianProjPerp1D (nE t x) (M * uE t x) T0
          (fun w ↦ w * deriv (fun y ↦ gE t y w) x) v := by field_simp [hkap]
    have hkp2 : kappa * maxwellianProjPerp1D (nE t x) (M * uE t x) T0
          (fun w ↦ w * deriv (fun y ↦ maxwellian1D (nE t y) (M * uE t y) T0 w) x) v / kappa =
        maxwellianProjPerp1D (nE t x) (M * uE t x) T0
          (fun w ↦ w * deriv (fun y ↦ maxwellian1D (nE t y) (M * uE t y) T0 w) x) v := by
      field_simp [hkap]
    have hke : kappa * eta * deriv (phi t) x * deriv (gE t x) v / kappa =
        eta * deriv (phi t) x * deriv (gE t x) v := by field_simp [hkap]
    have hm1 : -(M * nuEE t x * gE t x v) / kappa = -((M / kappa) * nuEE t x * gE t x v) := by
      ring
    linear_combination hmx - hMk - hkp1 - hkp2 - hke + hm1

/-- Exact bidirectional equivalence (Proposition `prop2.4` Item 1) between `SolvesMicroMacro1D` and
the existence of a `C^2` auxiliary potential `L` solving `SolvesAugmentedMicroMacro1D` for
`M ≠ 0` and `κ ≠ 0`. -/
theorem solvesMicroMacro1D_iff_exists_augmentedMicroMacro1D {M lam eta kappa T0 : ℝ}
    (hM : M ≠ 0) (hkap : kappa ≠ 0) (hT0 : 0 < T0)
    {nE uE phi : ℝ → ℝ → ℝ} {gE : ℝ → ℝ → ℝ → ℝ} {nuEE : ℝ → ℝ → ℝ} {nI : ℝ → ℝ}
    (hnC2 : ContDiff ℝ 2 (Function.uncurry nE))
    (huC2 : ContDiff ℝ 2 (Function.uncurry uE))
    (hphiC2 : ∀ t, ContDiff ℝ 2 (phi t))
    (hpressC2 : ∀ t, ContDiff ℝ 2 (fun y ↦ ∫ v : ℝ, v ^ 2 * gE t y v))
    (hgx1 : ∀ t x, Integrable (fun w : ℝ ↦ w * deriv (fun y ↦ gE t y w) x) volume)
    (hgx2 : ∀ t x, Integrable (fun w : ℝ ↦ w ^ 2 * deriv (fun y ↦ gE t y w) x) volume) :
    SolvesMicroMacro1D M lam eta kappa T0 nE uE phi gE nuEE nI ↔
      ∃ L : ℝ → ℝ → ℝ, (∀ t, ContDiff ℝ 2 (L t)) ∧
        SolvesAugmentedMicroMacro1D M lam eta kappa T0 nE uE L phi gE nuEE nI := by
  constructor
  · intro hMM
    refine ⟨augmentedAuxL1D M eta T0 nE phi gE, fun t ↦ ?_,
      solvesMicroMacro1D_implies_augmentedMicroMacro1D hM hkap hT0 hnC2 huC2
        (fun s ↦ cont_deriv_of_c2 (hphiC2 s)) (fun s ↦ cont_deriv_of_c2 (hpressC2 s))
        hgx1 hgx2 hMM⟩
    have hL_d : deriv (augmentedAuxL1D M eta T0 nE phi gE t) = fun x ↦
        (T0 * deriv (nE t) x - eta * nE t x * deriv (phi t) x +
          deriv (fun z ↦ ∫ v : ℝ, v ^ 2 * gE t z v) x) / M ^ 2 := funext fun x ↦
      (hasDerivAt_augmentedAuxL1D M eta T0 (contDiff_slice_space hnC2 t).continuous
        (cont_deriv_of_c2 (contDiff_slice_space hnC2 t)) (cont_deriv_of_c2 (hphiC2 t))
        (cont_deriv_of_c2 (hpressC2 t)) x).deriv
    have hdiff : Differentiable ℝ (augmentedAuxL1D M eta T0 nE phi gE t) := fun x ↦
      (hasDerivAt_augmentedAuxL1D M eta T0 (contDiff_slice_space hnC2 t).continuous
        (cont_deriv_of_c2 (contDiff_slice_space hnC2 t)) (cont_deriv_of_c2 (hphiC2 t))
        (cont_deriv_of_c2 (hpressC2 t)) x).differentiableAt
    have h2 : (2 : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 := by norm_num
    rw [h2, contDiff_succ_iff_deriv]
    refine ⟨hdiff, by simp, ?_⟩
    rw [hL_d]
    have hnt := contDiff_slice_space hnC2 t
    exact ((((contDiff_const.mul (contDiff_one_deriv hnt)).sub
      ((contDiff_const.mul (hnt.of_le (by norm_num))).mul (contDiff_one_deriv (hphiC2 t)))).add
      (contDiff_one_deriv (hpressC2 t))).div_const (M ^ 2))
  · rintro ⟨L, hLC2, hAug⟩
    exact solvesAugmentedMicroMacro1D_implies_microMacro1D hM hkap hT0 hnC2 huC2 hLC2
      hgx1 hgx2 hAug

end AugmentedEquivalence

/-! ### 2. Low-Mach Hilbert Limit and `∂_x L_0` (`prop2.4` Item 2) -/

section AugmentedHilbertLimit

/-- Equivalence between the limiting augmented wave--momentum--compatibility system and the
continuity--momentum limit equations `\eqref{eq:M0:1}`, `\eqref{eq:aug:2:0}` (`prop2.4pf`, lines
2189--2192). -/
theorem augmented_limit_wave_compat_iff
    {n0 u0 L0 : ℝ → ℝ → ℝ}
    (hn0C2 : ContDiff ℝ 2 (Function.uncurry n0))
    (hu0C2 : ContDiff ℝ 2 (Function.uncurry u0))
    (hL0C2 : ∀ t, ContDiff ℝ 2 (L0 t)) :
    ((∀ t x,
        deriv (deriv (fun τ ↦ n0 τ x)) t -
          deriv (deriv (fun y ↦ n0 t y * u0 t y ^ 2 + L0 t y)) x = 0) ∧
      (∀ t x,
        deriv (fun τ ↦ n0 τ x * u0 τ x) t + deriv (fun y ↦ n0 t y * u0 t y ^ 2) x +
          deriv (L0 t) x = 0) ∧
      (∀ x, deriv (fun τ ↦ n0 τ x) 0 = -deriv (fun y ↦ n0 0 y * u0 0 y) x)) ↔
    ((∀ t x, deriv (fun τ ↦ n0 τ x) t + deriv (fun y ↦ n0 t y * u0 t y) x = 0) ∧
      (∀ t x,
        deriv (fun τ ↦ n0 τ x * u0 τ x) t + deriv (fun y ↦ n0 t y * u0 t y ^ 2) x +
          deriv (L0 t) x = 0)) := by
  have hnuC2 : ContDiff ℝ 2 (Function.uncurry (fun τ y ↦ n0 τ y * u0 τ y)) := hn0C2.mul hu0C2
  have hn_d := diff_time_deriv_uncurry hn0C2
  have hnu_x_d := diff_time_deriv_space_uncurry hnuC2
  have hFlux_c2 : ∀ t, ContDiff ℝ 2 (fun y ↦ n0 t y * u0 t y ^ 2) := fun t ↦
    (contDiff_slice_space hn0C2 t).mul ((contDiff_slice_space hu0C2 t).pow 2)
  constructor
  · rintro ⟨hWave, hMom, hCompat⟩
    refine ⟨fun t x ↦ ?_, hMom⟩
    let C : ℝ → ℝ := fun τ ↦ deriv (fun s ↦ n0 s x) τ + deriv (fun y ↦ n0 τ y * u0 τ y) x
    have hCDiff : Differentiable ℝ C := fun τ ↦ (hn_d x τ).add (hnu_x_d x τ)
    have hCDeriv : ∀ τ, deriv C τ = 0 := fun τ ↦ by
      have hm2 : (fun y ↦ deriv (fun s ↦ n0 s y * u0 s y) τ) =
          fun y ↦ -(deriv (fun z ↦ n0 τ z * u0 τ z ^ 2 + L0 τ z) y) := funext fun y ↦ by
        have hdadd := (diff_of_c2 (hFlux_c2 τ) y).hasDerivAt.fun_add
          (diff_of_c2 (hL0C2 τ) y).hasDerivAt
        linarith [hMom τ y, hdadd.deriv]
      rw [show deriv C τ = deriv (deriv (fun s ↦ n0 s x)) τ +
          deriv (fun s ↦ deriv (fun y ↦ n0 s y * u0 s y) x) τ from
        deriv_fun_add (hn_d x τ) (hnu_x_d x τ), deriv_deriv_uncurry_comm hnuC2 τ x, hm2,
        show (fun y ↦ -(deriv (fun z ↦ n0 τ z * u0 τ z ^ 2 + L0 τ z) y)) =
          -(fun y ↦ deriv (fun z ↦ n0 τ z * u0 τ z ^ 2 + L0 τ z) y) from rfl, deriv.neg]
      linarith [hWave τ x]
    have hCeq : C t = C 0 := is_const_of_deriv_eq_zero hCDiff hCDeriv t 0
    dsimp only [C] at hCeq
    linarith [hCompat x]
  · rintro ⟨hCont, hMom⟩
    refine ⟨fun t x ↦ ?_, hMom, fun x ↦ by linarith [hCont 0 x]⟩
    have hm2 : deriv (fun y ↦ n0 t y * u0 t y ^ 2 + L0 t y) =
        -(fun y ↦ deriv (fun τ ↦ n0 τ y * u0 τ y) t) := funext fun y ↦ by
      have hdadd := (diff_of_c2 (hFlux_c2 t) y).hasDerivAt.fun_add
        (diff_of_c2 (hL0C2 t) y).hasDerivAt
      rw [hdadd.deriv]
      change deriv (fun y_1 ↦ n0 t y_1 * u0 t y_1 ^ 2) y + deriv (L0 t) y =
        -(deriv (fun τ ↦ n0 τ y * u0 τ y) t)
      linarith [hMom t y]
    rw [hm2, deriv.neg, ← deriv_deriv_uncurry_comm hnuC2 t x]
    have hc_eq : (fun τ ↦ deriv (fun y ↦ n0 τ y * u0 τ y) x) =
        -(fun τ ↦ deriv (fun s ↦ n0 s x) τ) := funext fun τ ↦ by
      change deriv (fun y ↦ n0 τ y * u0 τ y) x = -(deriv (fun s ↦ n0 s x) τ)
      linarith [hCont τ x]
    rw [hc_eq, deriv.neg]; ring

private lemma deriv2_flux_add_L {n u L : ℝ → ℝ}
    (hn : ContDiff ℝ 2 n) (hu : ContDiff ℝ 2 u) (hL : ContDiff ℝ 2 L) (x : ℝ) :
    deriv (deriv (fun y ↦ n y * u y ^ 2 + L y)) x =
      deriv (deriv (fun y ↦ n y * u y ^ 2)) x + deriv (deriv L) x := by
  have hFluxC2 : ContDiff ℝ 2 (fun y ↦ n y * u y ^ 2) := hn.mul (hu.pow 2)
  have hsum1 : deriv (fun y ↦ n y * u y ^ 2 + L y) =
      fun y ↦ deriv (fun z ↦ n z * u z ^ 2) y + deriv L y := funext fun y ↦
    ((diff_of_c2 hFluxC2 y).hasDerivAt.fun_add (diff_of_c2 hL y).hasDerivAt).deriv
  rw [hsum1]
  exact ((diff_deriv_of_c2 hFluxC2 x).hasDerivAt.fun_add
    (diff_deriv_of_c2 hL x).hasDerivAt).deriv

private lemma integrable_g_dx_weighted {g : ℝ → ℝ → ℝ} {Bg : ℝ}
    (hG_cd : ContDiff ℝ 3 (fun p : ℝ × ℝ ↦ g p.1 p.2))
    (hG_bd : ∀ x v : ℝ, ∀ m ≤ 3,
      (1 + v ^ 2) ^ 4 * ‖iteratedFDeriv ℝ m (fun p : ℝ × ℝ ↦ g p.1 p.2) (x, v)‖ ≤ Bg)
    (x : ℝ) :
    Integrable (fun w : ℝ ↦ w * deriv (fun y ↦ g y w) x) volume ∧
      Integrable (fun w : ℝ ↦ w ^ 2 * deriv (fun y ↦ g y w) x) volume := by
  let G : ℝ × ℝ → ℝ := fun p ↦ g p.1 p.2
  have hG1 : ContDiff ℝ 1 G := hG_cd.of_le (by decide)
  have hGx_cd : ContDiff ℝ 1 (dirDeriv1 G (1, 0)) :=
    contDiff_fderiv_dir (m := 1) (hG_cd.of_le (by decide)) (1, 0)
  have hgx_eq : ∀ w, deriv (fun y ↦ g y w) x = dirDeriv1 G (1, 0) (x, w) := fun w ↦
    (hasDerivAt_prod_x hG1 x w).deriv
  have hgx_m : AEStronglyMeasurable (fun w ↦ deriv (fun y ↦ g y w) x) volume := by
    rw [show (fun w ↦ deriv (fun y ↦ g y w) x) = fun w ↦ dirDeriv1 G (1, 0) (x, w) from
      funext hgx_eq]
    exact (hGx_cd.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  have hnu2 : ‖((1, 0) : ℝ × ℝ)‖ = 1 := by simp [Prod.norm_def]
  have hgx_b : ∀ w, (1 + w ^ 2) ^ 2 * |deriv (fun y ↦ g y w) x| ≤ Bg := fun w ↦ by
    rw [hgx_eq w]
    exact weighted_pow_down (by decide : 2 ≤ 4)
      ((mul_le_mul_of_nonneg_left (abs_dirDeriv1_le hnu2 (x, w)) (by positivity)).trans
        (hG_bd x w 1 (by decide)))
  refine ⟨?_, (abs_integral_pow_mul_le_pi hgx_m hgx_b (k := 2) le_rfl).1⟩
  exact ((abs_integral_pow_mul_le_pi hgx_m hgx_b (k := 1) (by decide)).1).congr
    (Eventually.of_forall fun w ↦ by dsimp only; rw [pow_one])

/-- Proposition 2.4 (`prop2.4` Item 2, asymptotics version): combining
`SolvesAugmentedMicroMacro1D` with `prop2_3_hilbert_asymptotics` under `κ / M^2 → 0` yields
`SolvesHilbertLimit1D`, the limiting auxiliary gradient `\eqref{eq:L0_grad_def}`, and
`SolvesAugmentedLimit1D` with initial compatibility `\eqref{eq:aug:compat}`. -/
theorem prop2_4_augmented_hilbert_asymptotics
    {lam eta T0 nStar nuStar Mmax Bn Bu Bphi Bnu Bg : ℝ}
    (hT : 0 < T0) (hnStar : 0 < nStar) (hnuStar : 0 < nuStar) (hMmax : 0 ≤ Mmax) (hBn : 0 ≤ Bn)
    (hBu : 0 ≤ Bu) (hBphi : 0 ≤ Bphi) (hBnu : 0 ≤ Bnu) (hBg : 0 ≤ Bg)
    {M kappa : ℕ → ℝ} {nE uE L phi : ℕ → ℝ → ℝ → ℝ} {gE : ℕ → ℝ → ℝ → ℝ → ℝ}
    {nuEE : ℕ → ℝ → ℝ → ℝ} {nI : ℝ → ℝ}
    {n0 u0 L0 phi0 n1 phi1 : ℝ → ℝ → ℝ}
    (hM_ne : ∀ k, M k ≠ 0) (hM_le : ∀ k, |M k| ≤ Mmax) (hM_zero : Tendsto M atTop (𝓝 0))
    (hkap_ne : ∀ k, kappa k ≠ 0) (hkm : Tendsto (fun k ↦ kappa k / (M k) ^ 2) atTop (𝓝 0))
    (haug : ∀ k, SolvesAugmentedMicroMacro1D (M k) lam eta (kappa k) T0
      (nE k) (uE k) (L k) (phi k) (gE k) (nuEE k) nI)
    (hzm : ∀ k, HasZeroMoments1D (gE k))
    (hn_uc : ∀ k, ContDiff ℝ 2 (Function.uncurry (nE k)))
    (hn_cd : ∀ k t, ContDiff ℝ 2 (nE k t)) (hn_lo : ∀ k t x, nStar ≤ nE k t x)
    (hn_bd : ∀ k t x, ∀ m ≤ 2, ‖iteratedFDeriv ℝ m (nE k t) x‖ ≤ Bn)
    (hu_uc : ∀ k, ContDiff ℝ 2 (Function.uncurry (uE k)))
    (hu_cd : ∀ k t, ContDiff ℝ 3 (uE k t))
    (hu_bd : ∀ k t x, ∀ m ≤ 3, ‖iteratedFDeriv ℝ m (uE k t) x‖ ≤ Bu)
    (hL_cd : ∀ k t, ContDiff ℝ 2 (L k t))
    (hphi_cd : ∀ k t, ContDiff ℝ 3 (phi k t))
    (hphi_bd : ∀ k t x, ∀ m, 1 ≤ m → m ≤ 3 → ‖iteratedFDeriv ℝ m (phi k t) x‖ ≤ Bphi)
    (hnu_cd : ∀ k t, ContDiff ℝ 2 (nuEE k t)) (hnu_lo : ∀ k t x, nuStar ≤ nuEE k t x)
    (hnu_bd : ∀ k t x, ∀ m, 1 ≤ m → m ≤ 2 → ‖iteratedFDeriv ℝ m (nuEE k t) x‖ ≤ Bnu)
    (hG_cd : ∀ k t, ContDiff ℝ 3 (fun p : ℝ × ℝ ↦ gE k t p.1 p.2))
    (hdt_cd : ∀ k t, ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ deriv (fun τ ↦ gE k τ p.1 p.2) t))
    (hG_bd : ∀ k t x v, ∀ m ≤ 3,
      (1 + v ^ 2) ^ 4 * ‖iteratedFDeriv ℝ m (fun p : ℝ × ℝ ↦ gE k t p.1 p.2) (x, v)‖ ≤ Bg)
    (hdt_bd : ∀ k t x v, ∀ m ≤ 2, (1 + v ^ 2) ^ 4 *
      ‖iteratedFDeriv ℝ m (fun p : ℝ × ℝ ↦ deriv (fun τ ↦ gE k τ p.1 p.2) t) (x, v)‖ ≤ Bg)
    (hn0_uc : ContDiff ℝ 2 (Function.uncurry n0))
    (hu0_uc : ContDiff ℝ 2 (Function.uncurry u0))
    (hL0_cd : ∀ t, ContDiff ℝ 2 (L0 t))
    (hphi0_cd : ∀ t, ContDiff ℝ 2 (phi0 t))
    (hdt_n : ∀ t x, Tendsto (fun k ↦ deriv (fun τ ↦ nE k τ x) t) atTop
      (𝓝 (deriv (fun τ ↦ n0 τ x) t)))
    (hdx_nu : ∀ t x, Tendsto (fun k ↦ deriv (fun y ↦ nE k t y * uE k t y) x) atTop
      (𝓝 (deriv (fun y ↦ n0 t y * u0 t y) x)))
    (hmom_lim : ∀ t x, Tendsto
      (fun k ↦ deriv (fun τ ↦ nE k τ x * uE k τ x) t + deriv (fun y ↦ nE k t y * uE k t y ^ 2) x)
      atTop (𝓝 (deriv (fun τ ↦ n0 τ x * u0 τ x) t + deriv (fun y ↦ n0 t y * u0 t y ^ 2) x)))
    (hn_0 : ∀ t x, Tendsto (fun k ↦ nE k t x) atTop (𝓝 (n0 t x)))
    (hn_1 : ∀ t x, Tendsto (fun k ↦ (nE k t x - n0 t x) / (M k) ^ 2) atTop (𝓝 (n1 t x)))
    (hdn_0 : ∀ t x, Tendsto (fun k ↦ deriv (nE k t) x) atTop (𝓝 (deriv (n0 t) x)))
    (hdn_1 : ∀ t x, Tendsto (fun k ↦ (deriv (nE k t) x - deriv (n0 t) x) / (M k) ^ 2) atTop
      (𝓝 (deriv (n1 t) x)))
    (hdphi_0 : ∀ t x, Tendsto (fun k ↦ deriv (phi k t) x) atTop (𝓝 (deriv (phi0 t) x)))
    (hdphi_1 : ∀ t x, Tendsto (fun k ↦ (deriv (phi k t) x - deriv (phi0 t) x) / (M k) ^ 2) atTop
      (𝓝 (deriv (phi1 t) x)))
    (hd2phi_0 : ∀ t x, Tendsto (fun k ↦ deriv (deriv (phi k t)) x) atTop
      (𝓝 (deriv (deriv (phi0 t)) x)))
    (hd2phi_1 : ∀ t x, Tendsto
      (fun k ↦ (deriv (deriv (phi k t)) x - deriv (deriv (phi0 t)) x) / (M k) ^ 2) atTop
      (𝓝 (deriv (deriv (phi1 t)) x)))
    (hdL_0 : ∀ t x, Tendsto (fun k ↦ deriv (L k t) x) atTop (𝓝 (deriv (L0 t) x))) :
    SolvesHilbertLimit1D lam eta T0 nI n0 u0 phi0 n1 phi1 (fun _ _ _ ↦ 0) ∧
      (∀ t x v, Tendsto (fun k ↦ gE k t x v) atTop (𝓝 0)) ∧
      (∀ t x, Tendsto (fun k ↦ deriv (fun y ↦ ∫ v : ℝ, v ^ 2 * gE k t y v) x / (M k) ^ 2)
        atTop (𝓝 0)) ∧
      (∀ t x, deriv (L0 t) x =
        T0 * deriv (n1 t) x - eta * (n0 t x * deriv (phi1 t) x + n1 t x * deriv (phi0 t) x)) ∧
      SolvesAugmentedLimit1D lam eta T0 nI n0 u0 L0 phi0 (fun _ _ _ ↦ 0) ∧
      (∀ x, deriv (fun τ ↦ n0 τ x) 0 = -deriv (fun y ↦ n0 0 y * u0 0 y) x) := by
  have hsol : ∀ k, SolvesMicroMacro1D (M k) lam eta (kappa k) T0
      (nE k) (uE k) (phi k) (gE k) (nuEE k) nI := fun k ↦ by
    have hgi : ∀ t x, Integrable (fun w ↦ w * deriv (fun y ↦ gE k t y w) x) volume ∧
        Integrable (fun w ↦ w ^ 2 * deriv (fun y ↦ gE k t y w) x) volume := fun t x ↦
      integrable_g_dx_weighted (hG_cd k t) (hG_bd k t) x
    exact solvesAugmentedMicroMacro1D_implies_microMacro1D (hM_ne k) (hkap_ne k) hT
      (hn_uc k) (hu_uc k) (hL_cd k) (fun t x ↦ (hgi t x).1) (fun t x ↦ (hgi t x).2) (haug k)
  obtain ⟨hHilb, hgLim, hpxLim⟩ := prop2_3_hilbert_asymptotics hT hnStar hnuStar hMmax hBn hBu
    hBphi hBnu hBg hM_ne hM_le hM_zero hkm hsol hzm hn_cd hn_lo hn_bd hu_cd hu_bd hphi_cd hphi_bd
    hnu_cd hnu_lo hnu_bd hG_cd hdt_cd hG_bd hdt_bd hdt_n hdx_nu hmom_lim hn_0 hn_1 hdn_0 hdn_1
    hdphi_0 hdphi_1 hd2phi_0 hd2phi_1
  rcases (solvesHilbertLimit1D_iff _ _ _ _ _ _ _ _ _ _).mp hHilb with
    ⟨hCont0, hBoltz0, hMom0, _, hPois0, _⟩
  have hL0_grad : ∀ t x, deriv (L0 t) x = T0 * deriv (n1 t) x -
      eta * (n0 t x * deriv (phi1 t) x + n1 t x * deriv (phi0 t) x) := fun t x ↦ by
    have hprod : Tendsto (fun k ↦ (nE k t x * deriv (phi k t) x -
          n0 t x * deriv (phi0 t) x) / (M k) ^ 2) atTop
        (𝓝 (n1 t x * deriv (phi0 t) x + n0 t x * deriv (phi1 t) x)) := by
      have heq : (fun k ↦ (nE k t x * deriv (phi k t) x - n0 t x * deriv (phi0 t) x) /
            (M k) ^ 2) = fun k ↦ ((nE k t x - n0 t x) / (M k) ^ 2) * deriv (phi k t) x +
            n0 t x * ((deriv (phi k t) x - deriv (phi0 t) x) / (M k) ^ 2) := funext fun k ↦ by
        ring
      rw [heq]
      exact ((hn_1 t x).mul (hdphi_0 t x)).add (tendsto_const_nhds.mul (hdphi_1 t x))
    have hRHS : Tendsto (fun k ↦
        T0 * ((deriv (nE k t) x - deriv (n0 t) x) / (M k) ^ 2) -
          eta * ((nE k t x * deriv (phi k t) x - n0 t x * deriv (phi0 t) x) / (M k) ^ 2) +
          deriv (fun y ↦ ∫ v : ℝ, v ^ 2 * gE k t y v) x / (M k) ^ 2) atTop
        (𝓝 (T0 * deriv (n1 t) x -
          eta * (n1 t x * deriv (phi0 t) x + n0 t x * deriv (phi1 t) x) + 0)) :=
      (((tendsto_const_nhds (x := T0)).mul (hdn_1 t x)).sub
        ((tendsto_const_nhds (x := eta)).mul hprod)).add (hpxLim t x)
    have hmatch : Tendsto (fun k ↦ deriv (L k t) x) atTop (𝓝 (T0 * deriv (n1 t) x -
        eta * (n1 t x * deriv (phi0 t) x + n0 t x * deriv (phi1 t) x) + 0)) := by
      refine hRHS.congr fun k ↦ ?_
      have hL3 := ((solvesAugmentedMicroMacro1D_iff _ _ _ _ _ _ _ _ _ _ _ _).mp
        (haug k)).2.2.1 t x
      have hB0 := hBoltz0 t x
      field_simp [hM_ne k]; linear_combination -hL3 - hB0
    have heq := tendsto_nhds_unique (hdL_0 t x) hmatch
    linarith
  have hMomL0 : ∀ t x, deriv (fun τ ↦ n0 τ x * u0 τ x) t +
      deriv (fun y ↦ n0 t y * u0 t y ^ 2) x + deriv (L0 t) x = 0 := fun t x ↦ by
    have hmx := hMom0 t x; have hLx := hL0_grad t x; linarith
  have hWC := (augmented_limit_wave_compat_iff hn0_uc hu0_uc hL0_cd).mpr ⟨hCont0, hMomL0⟩
  have hBoltzDeriv : ∀ t x, eta * deriv (fun y ↦ n0 t y * deriv (phi0 t) y) x =
      T0 * deriv (deriv (n0 t)) x := fun t x ↦ by
    have hn0t := contDiff_slice_space hn0_uc t
    have hEq0 : (fun y ↦ T0 * deriv (n0 t) y - eta * (n0 t y * deriv (phi0 t) y)) = fun _ ↦ 0 :=
      funext fun y ↦ by linarith [hBoltz0 t y]
    have hd : deriv (fun y ↦ T0 * deriv (n0 t) y - eta * (n0 t y * deriv (phi0 t) y)) x = 0 := by
      rw [hEq0, deriv_const]
    have hd1 := ((diff_deriv_of_c2 hn0t x).hasDerivAt.const_mul T0).fun_sub
      (((diff_of_c2 hn0t x).fun_mul (diff_deriv_of_c2 (hphi0_cd t) x)).hasDerivAt.const_mul eta)
    rw [hd1.deriv] at hd; linarith
  refine ⟨hHilb, hgLim, hpxLim, hL0_grad, ?_, hWC.2.2⟩
  rw [solvesAugmentedLimit1D_iff]
  refine ⟨fun t x ↦ ?_, hMomL0, hBoltzDeriv, fun _ _ _ ↦ rfl,
    fun t x ↦ by linarith [hPois0 t x]⟩
  have hsplit := deriv2_flux_add_L (contDiff_slice_space hn0_uc t)
    (contDiff_slice_space hu0_uc t) (hL0_cd t) x
  linarith [hWC.1 t x, hsplit]

/-- Power-series version of Proposition 2.4 (`prop2.4` Item 2): when `(n_e, u_e, L, φ)` are given
by convergent `hilbertSeries` expansions `\eqref{eq:hilbert_expansions}` with `κ / M^2 → 0`, the
zeroth and first coefficients satisfy `SolvesHilbertLimit1D`, `\eqref{eq:L0_grad_def}`, and
`SolvesAugmentedLimit1D`. -/
theorem prop2_4_augmented_hilbert_hasSum
    {lam eta T0 nStar nuStar Mmax Bn Bu Bphi Bnu Bg R : ℝ}
    (hT : 0 < T0) (hnStar : 0 < nStar) (hnuStar : 0 < nuStar) (hMmax : 0 ≤ Mmax) (hBn : 0 ≤ Bn)
    (hBu : 0 ≤ Bu) (hBphi : 0 ≤ Bphi) (hBnu : 0 ≤ Bnu) (hBg : 0 ≤ Bg) (hR : 0 < R)
    {M kappa : ℕ → ℝ} {gE : ℕ → ℝ → ℝ → ℝ → ℝ} {nuEE : ℕ → ℝ → ℝ → ℝ} {nI : ℝ → ℝ}
    {nC uC LC phiC : ℕ → ℝ → ℝ → ℝ}
    (hM_ne : ∀ k, M k ≠ 0) (hM_le : ∀ k, |M k| ≤ Mmax) (hM_zero : Tendsto M atTop (𝓝 0))
    (hkap_ne : ∀ k, kappa k ≠ 0) (hkm : Tendsto (fun k ↦ kappa k / (M k) ^ 2) atTop (𝓝 0))
    (haug : ∀ k, SolvesAugmentedMicroMacro1D (M k) lam eta (kappa k) T0
      (fun t x ↦ hilbertSeries (fun j ↦ nC j t x) (M k))
      (fun t x ↦ hilbertSeries (fun j ↦ uC j t x) (M k))
      (fun t x ↦ hilbertSeries (fun j ↦ LC j t x) (M k))
      (fun t x ↦ hilbertSeries (fun j ↦ phiC j t x) (M k)) (gE k) (nuEE k) nI)
    (hzm : ∀ k, HasZeroMoments1D (gE k))
    (hn_uc : ∀ k, ContDiff ℝ 2 (Function.uncurry
      (fun t x ↦ hilbertSeries (fun j ↦ nC j t x) (M k))))
    (hn_cd : ∀ k t, ContDiff ℝ 2 (fun x ↦ hilbertSeries (fun j ↦ nC j t x) (M k)))
    (hn_lo : ∀ k t x, nStar ≤ hilbertSeries (fun j ↦ nC j t x) (M k))
    (hn_bd : ∀ k t x, ∀ m ≤ 2,
      ‖iteratedFDeriv ℝ m (fun y ↦ hilbertSeries (fun j ↦ nC j t y) (M k)) x‖ ≤ Bn)
    (hu_uc : ∀ k, ContDiff ℝ 2 (Function.uncurry
      (fun t x ↦ hilbertSeries (fun j ↦ uC j t x) (M k))))
    (hu_cd : ∀ k t, ContDiff ℝ 3 (fun x ↦ hilbertSeries (fun j ↦ uC j t x) (M k)))
    (hu_bd : ∀ k t x, ∀ m ≤ 3,
      ‖iteratedFDeriv ℝ m (fun y ↦ hilbertSeries (fun j ↦ uC j t y) (M k)) x‖ ≤ Bu)
    (hL_cd : ∀ k t, ContDiff ℝ 2 (fun x ↦ hilbertSeries (fun j ↦ LC j t x) (M k)))
    (hphi_cd : ∀ k t, ContDiff ℝ 3 (fun x ↦ hilbertSeries (fun j ↦ phiC j t x) (M k)))
    (hphi_bd : ∀ k t x, ∀ m, 1 ≤ m → m ≤ 3 →
      ‖iteratedFDeriv ℝ m (fun y ↦ hilbertSeries (fun j ↦ phiC j t y) (M k)) x‖ ≤ Bphi)
    (hnu_cd : ∀ k t, ContDiff ℝ 2 (nuEE k t)) (hnu_lo : ∀ k t x, nuStar ≤ nuEE k t x)
    (hnu_bd : ∀ k t x, ∀ m, 1 ≤ m → m ≤ 2 → ‖iteratedFDeriv ℝ m (nuEE k t) x‖ ≤ Bnu)
    (hG_cd : ∀ k t, ContDiff ℝ 3 (fun p : ℝ × ℝ ↦ gE k t p.1 p.2))
    (hdt_cd : ∀ k t, ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ deriv (fun τ ↦ gE k τ p.1 p.2) t))
    (hG_bd : ∀ k t x v, ∀ m ≤ 3,
      (1 + v ^ 2) ^ 4 * ‖iteratedFDeriv ℝ m (fun p : ℝ × ℝ ↦ gE k t p.1 p.2) (x, v)‖ ≤ Bg)
    (hdt_bd : ∀ k t x v, ∀ m ≤ 2, (1 + v ^ 2) ^ 4 *
      ‖iteratedFDeriv ℝ m (fun p : ℝ × ℝ ↦ deriv (fun τ ↦ gE k τ p.1 p.2) t) (x, v)‖ ≤ Bg)
    (hn0_uc : ContDiff ℝ 2 (Function.uncurry (nC 0)))
    (hu0_uc : ContDiff ℝ 2 (Function.uncurry (uC 0)))
    (hL0_cd : ∀ t, ContDiff ℝ 2 (LC 0 t))
    (hphi0_cd : ∀ t, ContDiff ℝ 2 (phiC 0 t))
    (hnt_diff : ∀ j x, Differentiable ℝ (fun τ ↦ nC j τ x))
    (hut_diff : ∀ j x, Differentiable ℝ (fun τ ↦ uC j τ x))
    (hnx_diff : ∀ j t, Differentiable ℝ (nC j t))
    (hux_diff : ∀ j t, Differentiable ℝ (uC j t))
    (hLx_diff : ∀ j t, Differentiable ℝ (LC j t))
    (hphix_diff : ∀ j t, Differentiable ℝ (phiC j t))
    (hphi2_diff : ∀ j t, Differentiable ℝ (deriv (phiC j t)))
    (hn_sum : ∀ t x, Summable (fun j ↦ (R ^ 2) ^ j * |nC j t x|))
    (hu_sum : ∀ t x, Summable (fun j ↦ (R ^ 2) ^ j * |uC j t x|))
    (hL_sum : ∀ t x, Summable (fun j ↦ (R ^ 2) ^ j * |LC j t x|))
    (hphi_sum : ∀ t x, Summable (fun j ↦ (R ^ 2) ^ j * |phiC j t x|))
    (hnt_bd : ∀ x, ∃ B : ℕ → ℝ, Summable (fun j ↦ (R ^ 2) ^ j * B j) ∧
      ∀ j τ, |deriv (fun s ↦ nC j s x) τ| ≤ B j)
    (hut_bd : ∀ x, ∃ B : ℕ → ℝ, Summable (fun j ↦ (R ^ 2) ^ j * B j) ∧
      ∀ j τ, |deriv (fun s ↦ uC j s x) τ| ≤ B j)
    (hnx_bd : ∀ t, ∃ B : ℕ → ℝ, Summable (fun j ↦ (R ^ 2) ^ j * B j) ∧
      ∀ j y, |deriv (nC j t) y| ≤ B j)
    (hux_bd : ∀ t, ∃ B : ℕ → ℝ, Summable (fun j ↦ (R ^ 2) ^ j * B j) ∧
      ∀ j y, |deriv (uC j t) y| ≤ B j)
    (hLx_bd : ∀ t, ∃ B : ℕ → ℝ, Summable (fun j ↦ (R ^ 2) ^ j * B j) ∧
      ∀ j y, |deriv (LC j t) y| ≤ B j)
    (hphix_bd : ∀ t, ∃ B : ℕ → ℝ, Summable (fun j ↦ (R ^ 2) ^ j * B j) ∧
      ∀ j y, |deriv (phiC j t) y| ≤ B j)
    (hphi2_bd : ∀ t, ∃ B : ℕ → ℝ, Summable (fun j ↦ (R ^ 2) ^ j * B j) ∧
      ∀ j y, |deriv (deriv (phiC j t)) y| ≤ B j)
    (ht_ser_diff : ∀ k t x, DifferentiableAt ℝ (fun τ ↦ hilbertSeries (fun j ↦ nC j τ x) (M k)) t ∧
      DifferentiableAt ℝ (fun τ ↦ hilbertSeries (fun j ↦ uC j τ x) (M k)) t)
    (hx_ser_diff : ∀ k t x, DifferentiableAt ℝ (fun y ↦ hilbertSeries (fun j ↦ nC j t y) (M k)) x ∧
      DifferentiableAt ℝ (fun y ↦ hilbertSeries (fun j ↦ uC j t y) (M k)) x) :
    SolvesHilbertLimit1D lam eta T0 nI (nC 0) (uC 0) (phiC 0) (nC 1) (phiC 1) (fun _ _ _ ↦ 0) ∧
      (∀ t x v, Tendsto (fun k ↦ gE k t x v) atTop (𝓝 0)) ∧
      (∀ t x, Tendsto (fun k ↦ deriv (fun y ↦ ∫ v : ℝ, v ^ 2 * gE k t y v) x / (M k) ^ 2)
        atTop (𝓝 0)) ∧
      (∀ t x, deriv (LC 0 t) x = T0 * deriv (nC 1 t) x -
        eta * (nC 0 t x * deriv (phiC 1 t) x + nC 1 t x * deriv (phiC 0 t) x)) ∧
      SolvesAugmentedLimit1D lam eta T0 nI (nC 0) (uC 0) (LC 0) (phiC 0) (fun _ _ _ ↦ 0) ∧
      (∀ x, deriv (fun τ ↦ nC 0 τ x) 0 = -deriv (fun y ↦ nC 0 0 y * uC 0 0 y) x) := by
  have hsol : ∀ k, SolvesMicroMacro1D (M k) lam eta (kappa k) T0
      (fun t x ↦ hilbertSeries (fun j ↦ nC j t x) (M k))
      (fun t x ↦ hilbertSeries (fun j ↦ uC j t x) (M k))
      (fun t x ↦ hilbertSeries (fun j ↦ phiC j t x) (M k)) (gE k) (nuEE k) nI := fun k ↦ by
    have hgi : ∀ t x, Integrable (fun w ↦ w * deriv (fun y ↦ gE k t y w) x) volume ∧
        Integrable (fun w ↦ w ^ 2 * deriv (fun y ↦ gE k t y w) x) volume := fun t x ↦
      integrable_g_dx_weighted (hG_cd k t) (hG_bd k t) x
    exact solvesAugmentedMicroMacro1D_implies_microMacro1D (hM_ne k) (hkap_ne k) hT
      (hn_uc k) (hu_uc k) (hL_cd k) (fun t x ↦ (hgi t x).1) (fun t x ↦ (hgi t x).2) (haug k)
  obtain ⟨hHilb, hgLim, hpxLim⟩ := prop2_3_hilbert_hasSum hT hnStar hnuStar hMmax hBn hBu hBphi
    hBnu hBg hR hM_ne hM_le hM_zero hkm hsol hzm hn_cd hn_lo hn_bd hu_cd hu_bd hphi_cd hphi_bd
    hnu_cd hnu_lo hnu_bd hG_cd hdt_cd hG_bd hdt_bd hnt_diff hut_diff hnx_diff hux_diff hphix_diff
    hphi2_diff hn_sum hu_sum hphi_sum hnt_bd hut_bd hnx_bd hux_bd hphix_bd hphi2_bd ht_ser_diff
    hx_ser_diff
  have hsmall : ∀ᶠ k in atTop, |M k| ≤ R := by
    filter_upwards [hM_zero.eventually (Metric.ball_mem_nhds 0 hR)] with k hk
    simpa [Real.dist_eq] using hk.le
  have hdx_L_lim : ∀ t x,
      Tendsto (fun k ↦ deriv (fun y ↦ hilbertSeries (fun j ↦ LC j t y) (M k)) x) atTop
        (𝓝 (deriv (LC 0 t) x)) := fun t x ↦ by
    obtain ⟨B, hBsum, hB⟩ := hLx_bd t
    have hev : ∀ᶠ k in atTop,
        deriv (fun y ↦ hilbertSeries (fun j ↦ LC j t y) (M k)) x =
          hilbertSeries (fun j ↦ deriv (LC j t) x) (M k) := by
      filter_upwards [hsmall] with k hk
      exact hilbertSeries_deriv_eq (hL_sum t x) hBsum (fun j ↦ hLx_diff j t) hB hk x
    refine (tendsto_hilbertSeries_zero hR ?_ hM_zero).congr' (hev.mono fun k hk ↦ hk.symm)
    exact hBsum.of_nonneg_of_le (fun _ ↦ by positivity) fun j ↦
      mul_le_mul_of_nonneg_left (hB j x) (pow_nonneg (sq_nonneg _) j)
  rcases (solvesHilbertLimit1D_iff _ _ _ _ _ _ _ _ _ _).mp hHilb with
    ⟨hCont0, hBoltz0, hMom0, _, hPois0, _⟩
  have hL0_grad : ∀ t x, deriv (LC 0 t) x = T0 * deriv (nC 1 t) x -
      eta * (nC 0 t x * deriv (phiC 1 t) x + nC 1 t x * deriv (phiC 0 t) x) := fun t x ↦ by
    have hn_1 := tendsto_hilbertSeries_div_sq hR (hn_sum t x) hM_ne hM_zero
    have hdn_1 : Tendsto (fun k ↦
        (deriv (fun y ↦ hilbertSeries (fun j ↦ nC j t y) (M k)) x - deriv (nC 0 t) x) /
          (M k) ^ 2) atTop (𝓝 (deriv (nC 1 t) x)) := by
      obtain ⟨B, hBsum, hB⟩ := hnx_bd t
      have hev : ∀ᶠ k in atTop,
          deriv (fun y ↦ hilbertSeries (fun j ↦ nC j t y) (M k)) x =
            hilbertSeries (fun j ↦ deriv (nC j t) x) (M k) := by
        filter_upwards [hsmall] with k hk
        exact hilbertSeries_deriv_eq (hn_sum t x) hBsum (fun j ↦ hnx_diff j t) hB hk x
      have hdn_sum : Summable (fun j ↦ (R ^ 2) ^ j * |deriv (nC j t) x|) :=
        hBsum.of_nonneg_of_le (fun _ ↦ by positivity) fun j ↦
          mul_le_mul_of_nonneg_left (hB j x) (pow_nonneg (sq_nonneg _) j)
      exact (tendsto_hilbertSeries_div_sq hR hdn_sum hM_ne hM_zero).congr'
        (hev.mono fun k hk ↦ by dsimp only; rw [hk])
    have hdphi_0 : Tendsto (fun k ↦
        deriv (fun y ↦ hilbertSeries (fun j ↦ phiC j t y) (M k)) x) atTop
        (𝓝 (deriv (phiC 0 t) x)) := by
      obtain ⟨B, hBsum, hB⟩ := hphix_bd t
      have hev : ∀ᶠ k in atTop,
          deriv (fun y ↦ hilbertSeries (fun j ↦ phiC j t y) (M k)) x =
            hilbertSeries (fun j ↦ deriv (phiC j t) x) (M k) := by
        filter_upwards [hsmall] with k hk
        exact hilbertSeries_deriv_eq (hphi_sum t x) hBsum (fun j ↦ hphix_diff j t) hB hk x
      have hdphi_sum : Summable (fun j ↦ (R ^ 2) ^ j * |deriv (phiC j t) x|) :=
        hBsum.of_nonneg_of_le (fun _ ↦ by positivity) fun j ↦
          mul_le_mul_of_nonneg_left (hB j x) (pow_nonneg (sq_nonneg _) j)
      exact (tendsto_hilbertSeries_zero hR hdphi_sum hM_zero).congr'
        (hev.mono fun k hk ↦ hk.symm)
    have hdphi_1 : Tendsto (fun k ↦
        (deriv (fun y ↦ hilbertSeries (fun j ↦ phiC j t y) (M k)) x - deriv (phiC 0 t) x) /
          (M k) ^ 2) atTop (𝓝 (deriv (phiC 1 t) x)) := by
      obtain ⟨B, hBsum, hB⟩ := hphix_bd t
      have hev : ∀ᶠ k in atTop,
          deriv (fun y ↦ hilbertSeries (fun j ↦ phiC j t y) (M k)) x =
            hilbertSeries (fun j ↦ deriv (phiC j t) x) (M k) := by
        filter_upwards [hsmall] with k hk
        exact hilbertSeries_deriv_eq (hphi_sum t x) hBsum (fun j ↦ hphix_diff j t) hB hk x
      have hdphi_sum : Summable (fun j ↦ (R ^ 2) ^ j * |deriv (phiC j t) x|) :=
        hBsum.of_nonneg_of_le (fun _ ↦ by positivity) fun j ↦
          mul_le_mul_of_nonneg_left (hB j x) (pow_nonneg (sq_nonneg _) j)
      exact (tendsto_hilbertSeries_div_sq hR hdphi_sum hM_ne hM_zero).congr'
        (hev.mono fun k hk ↦ by dsimp only; rw [hk])
    have hprod : Tendsto (fun k ↦
        (hilbertSeries (fun j ↦ nC j t x) (M k) *
            deriv (fun y ↦ hilbertSeries (fun j ↦ phiC j t y) (M k)) x -
          nC 0 t x * deriv (phiC 0 t) x) / (M k) ^ 2) atTop
        (𝓝 (nC 1 t x * deriv (phiC 0 t) x + nC 0 t x * deriv (phiC 1 t) x)) := by
      have heq : (fun k ↦ (hilbertSeries (fun j ↦ nC j t x) (M k) *
              deriv (fun y ↦ hilbertSeries (fun j ↦ phiC j t y) (M k)) x -
            nC 0 t x * deriv (phiC 0 t) x) / (M k) ^ 2) =
          fun k ↦ ((hilbertSeries (fun j ↦ nC j t x) (M k) - nC 0 t x) / (M k) ^ 2) *
            deriv (fun y ↦ hilbertSeries (fun j ↦ phiC j t y) (M k)) x + nC 0 t x *
            ((deriv (fun y ↦ hilbertSeries (fun j ↦ phiC j t y) (M k)) x - deriv (phiC 0 t) x) /
              (M k) ^ 2) := funext fun k ↦ by ring
      rw [heq]; exact (hn_1.mul hdphi_0).add (tendsto_const_nhds.mul hdphi_1)
    have hRHS : Tendsto (fun k ↦
        T0 * ((deriv (fun y ↦ hilbertSeries (fun j ↦ nC j t y) (M k)) x - deriv (nC 0 t) x) /
            (M k) ^ 2) -
          eta * ((hilbertSeries (fun j ↦ nC j t x) (M k) *
              deriv (fun y ↦ hilbertSeries (fun j ↦ phiC j t y) (M k)) x -
            nC 0 t x * deriv (phiC 0 t) x) / (M k) ^ 2) +
          deriv (fun y ↦ ∫ v : ℝ, v ^ 2 * gE k t y v) x / (M k) ^ 2) atTop
        (𝓝 (T0 * deriv (nC 1 t) x -
          eta * (nC 1 t x * deriv (phiC 0 t) x + nC 0 t x * deriv (phiC 1 t) x) + 0)) :=
      (((tendsto_const_nhds (x := T0)).mul hdn_1).sub
        ((tendsto_const_nhds (x := eta)).mul hprod)).add (hpxLim t x)
    have hmatch : Tendsto (fun k ↦ deriv (fun y ↦ hilbertSeries (fun j ↦ LC j t y) (M k)) x)
        atTop (𝓝 (T0 * deriv (nC 1 t) x -
          eta * (nC 1 t x * deriv (phiC 0 t) x + nC 0 t x * deriv (phiC 1 t) x) + 0)) := by
      refine hRHS.congr fun k ↦ ?_
      have hL3 := ((solvesAugmentedMicroMacro1D_iff _ _ _ _ _ _ _ _ _ _ _ _).mp
        (haug k)).2.2.1 t x
      have hB0 := hBoltz0 t x
      field_simp [hM_ne k]; linear_combination -hL3 - hB0
    have heq := tendsto_nhds_unique (hdx_L_lim t x) hmatch
    linarith
  have hMomL0 : ∀ t x, deriv (fun τ ↦ nC 0 τ x * uC 0 τ x) t +
      deriv (fun y ↦ nC 0 t y * uC 0 t y ^ 2) x + deriv (LC 0 t) x = 0 := fun t x ↦ by
    have hmx := hMom0 t x; have hLx := hL0_grad t x; linarith
  have hWC := (augmented_limit_wave_compat_iff hn0_uc hu0_uc hL0_cd).mpr ⟨hCont0, hMomL0⟩
  have hBoltzDeriv : ∀ t x, eta * deriv (fun y ↦ nC 0 t y * deriv (phiC 0 t) y) x =
      T0 * deriv (deriv (nC 0 t)) x := fun t x ↦ by
    have hn0t := contDiff_slice_space hn0_uc t
    have hEq0 : (fun y ↦ T0 * deriv (nC 0 t) y - eta * (nC 0 t y * deriv (phiC 0 t) y)) =
        fun _ ↦ 0 := funext fun y ↦ by linarith [hBoltz0 t y]
    have hd : deriv (fun y ↦ T0 * deriv (nC 0 t) y - eta * (nC 0 t y * deriv (phiC 0 t) y)) x = 0 :=
      by rw [hEq0, deriv_const]
    have hd1 := ((diff_deriv_of_c2 hn0t x).hasDerivAt.const_mul T0).fun_sub
      (((diff_of_c2 hn0t x).fun_mul (diff_deriv_of_c2 (hphi0_cd t) x)).hasDerivAt.const_mul eta)
    rw [hd1.deriv] at hd; linarith
  refine ⟨hHilb, hgLim, hpxLim, hL0_grad, ?_, hWC.2.2⟩
  rw [solvesAugmentedLimit1D_iff]
  refine ⟨fun t x ↦ ?_, hMomL0, hBoltzDeriv, fun _ _ _ ↦ rfl,
    fun t x ↦ by linarith [hPois0 t x]⟩
  have hsplit := deriv2_flux_add_L (contDiff_slice_space hn0_uc t)
    (contDiff_slice_space hu0_uc t) (hL0_cd t) x
  linarith [hWC.1 t x, hsplit]

end AugmentedHilbertLimit

/-! ### 3. Joint `(M, λ) → (0, 0)` Limit (`prop2.4` Item 3) -/

section AugmentedLimitNonDegeneracy

private lemma tendsto_zero_mul_isBigO {f g : ℝ → ℝ} {l : Filter ℝ}
    (hf : Tendsto f l (𝓝 0)) (hg : g =O[l] fun _ : ℝ ↦ (1 : ℝ)) :
    Tendsto (fun M ↦ f M * g M) l (𝓝 0) := by
  have h1 := ((isLittleO_one_iff ℝ).mpr hf).mul_isBigO hg
  rw [show (fun _ : ℝ ↦ (1 : ℝ) * (1 : ℝ)) = fun _ ↦ 1 from by funext _; ring] at h1
  exact (isLittleO_one_iff ℝ).mp h1

/-- Proposition 2.4 (`prop2.4` Item 3, `M → 0` reduction): under `κ = o(M^2)`, `ν_ee ≠ 0`,
uniform `O(1)` kinetic bounds, `O(κ)` kinetic pressure gradient, and convergence of macroscopic
fields and derivatives, any family of solutions to `SolvesAugmentedMicroMacro1D` converges to a
solution of `SolvesAugmentedLimit1D` (with the repaired `+` sign in `\eqref{eq:aug:3:0}`). -/
theorem solvesAugmentedMicroMacro1D_limit_M_zero {lam eta T0 : ℝ}
    {nI : ℝ → ℝ} {nuEE : ℝ → ℝ → ℝ} {kappa : ℝ → ℝ}
    {nE uE L phi : ℝ → ℝ → ℝ → ℝ} {gE : ℝ → ℝ → ℝ → ℝ → ℝ}
    {n0 u0 L0 phi0 : ℝ → ℝ → ℝ} {g0 : ℝ → ℝ → ℝ → ℝ}
    (hAug : ∀ᶠ M in nhdsWithin 0 ({0}ᶜ),
      SolvesAugmentedMicroMacro1D M lam eta (kappa M) T0
        (nE M) (uE M) (L M) (phi M) (gE M) nuEE nI)
    (hkap_ne : ∀ᶠ M in nhdsWithin (0 : ℝ) ({0}ᶜ), kappa M ≠ 0)
    (hkappa : kappa =o[nhdsWithin 0 ({0}ᶜ)] fun M : ℝ ↦ M ^ 2)
    (hnuEE : ∀ t x : ℝ, nuEE t x ≠ 0)
    (hdtg_bdd : ∀ t x v : ℝ,
      (fun M : ℝ ↦ deriv (fun τ ↦ gE M τ x v) t) =O[nhdsWithin 0 ({0}ᶜ)] fun _ : ℝ ↦ (1 : ℝ))
    (htrans_bdd : ∀ t x v : ℝ, (fun M : ℝ ↦
      -(maxwellianProjPerp1D (nE M t x) (M * uE M t x) T0
          (fun w ↦ w * deriv (fun y ↦ gE M t y w) x) v) +
        eta * (-(deriv (phi M t) x)) * deriv (gE M t x) v -
        maxwellianProjPerp1D (nE M t x) (M * uE M t x) T0
          (fun w ↦ w * deriv (fun y ↦ maxwellian1D (nE M t y) (M * uE M t y) T0 w) x) v)
      =O[nhdsWithin 0 ({0}ᶜ)] fun _ : ℝ ↦ (1 : ℝ))
    (hpress_order : ∀ t x : ℝ, (fun M : ℝ ↦ deriv (fun y ↦ ∫ v : ℝ, v ^ 2 * gE M t y v) x)
      =O[nhdsWithin 0 ({0}ᶜ)] kappa)
    (hn0_c2 : ∀ t, ContDiff ℝ 2 (n0 t))
    (hu0_c2 : ∀ t, ContDiff ℝ 2 (u0 t))
    (hL0_c2 : ∀ t, ContDiff ℝ 2 (L0 t))
    (hphi0_c2 : ∀ t, ContDiff ℝ 2 (phi0 t))
    (hn_lim : ∀ t x, Tendsto (fun M ↦ nE M t x) (nhdsWithin 0 ({0}ᶜ)) (𝓝 (n0 t x)))
    (hdn_lim : ∀ t x, Tendsto (fun M ↦ deriv (nE M t) x) (nhdsWithin 0 ({0}ᶜ)) (𝓝 (deriv (n0 t) x)))
    (hd2t_n_lim : ∀ t x, Tendsto (fun M ↦ deriv (deriv (fun τ ↦ nE M τ x)) t)
      (nhdsWithin 0 ({0}ᶜ)) (𝓝 (deriv (deriv (fun τ ↦ n0 τ x)) t)))
    (hdt_nu_lim : ∀ t x, Tendsto (fun M ↦ deriv (fun τ ↦ nE M τ x * uE M τ x) t)
      (nhdsWithin 0 ({0}ᶜ)) (𝓝 (deriv (fun τ ↦ n0 τ x * u0 τ x) t)))
    (hdx_nu2_lim : ∀ t x, Tendsto (fun M ↦ deriv (fun y ↦ nE M t y * uE M t y ^ 2) x)
      (nhdsWithin 0 ({0}ᶜ)) (𝓝 (deriv (fun y ↦ n0 t y * u0 t y ^ 2) x)))
    (hd2_fluxL_lim : ∀ t x,
      Tendsto (fun M ↦ deriv (deriv (fun y ↦ nE M t y * uE M t y ^ 2 + L M t y)) x)
        (nhdsWithin 0 ({0}ᶜ)) (𝓝 (deriv (deriv (fun y ↦ n0 t y * u0 t y ^ 2 + L0 t y)) x)))
    (hdL_lim : ∀ t x, Tendsto (fun M ↦ deriv (L M t) x) (nhdsWithin 0 ({0}ᶜ)) (𝓝 (deriv (L0 t) x)))
    (hdphi_lim : ∀ t x, Tendsto (fun M ↦ deriv (phi M t) x)
      (nhdsWithin 0 ({0}ᶜ)) (𝓝 (deriv (phi0 t) x)))
    (hd2phi_lim : ∀ t x, Tendsto (fun M ↦ deriv (deriv (phi M t)) x)
      (nhdsWithin 0 ({0}ᶜ)) (𝓝 (deriv (deriv (phi0 t)) x)))
    (hg_lim : ∀ t x v, Tendsto (fun M ↦ gE M t x v) (nhdsWithin 0 ({0}ᶜ)) (𝓝 (g0 t x v))) :
    SolvesAugmentedLimit1D lam eta T0 nI n0 u0 L0 phi0 g0 := by
  have hid : Tendsto (fun M : ℝ ↦ M) (nhdsWithin 0 ({0}ᶜ)) (𝓝 0) :=
    continuous_id.continuousWithinAt
  have hM2 : Tendsto (fun M : ℝ ↦ M ^ 2) (nhdsWithin 0 ({0}ᶜ)) (𝓝 0) := by
    simpa only [zero_pow (by decide : 2 ≠ 0)] using hid.pow 2
  have hne : ∀ᶠ M in nhdsWithin (0 : ℝ) ({0}ᶜ), M ≠ 0 :=
    eventually_nhdsWithin_of_forall fun _ hM ↦ hM
  have hq := hkappa.tendsto_div_nhds_zero
  have hkM : Tendsto (fun M : ℝ ↦ kappa M / M) (nhdsWithin 0 ({0}ᶜ)) (𝓝 0) :=
    (by simpa only [zero_mul] using hq.mul hid : Tendsto (fun M : ℝ ↦ (kappa M / M ^ 2) * M)
      (nhdsWithin 0 ({0}ᶜ)) (𝓝 0)).congr' (hne.mono fun M hM ↦ by field_simp [hM])
  have hk0 : Tendsto (fun M : ℝ ↦ kappa M) (nhdsWithin 0 ({0}ᶜ)) (𝓝 0) :=
    (by simpa only [zero_mul] using hq.mul (hid.pow 2) :
      Tendsto (fun M : ℝ ↦ (kappa M / M ^ 2) * M ^ 2) (nhdsWithin 0 ({0}ᶜ)) (𝓝 0)).congr'
      (hne.mono fun M hM ↦ by field_simp [hM])
  have hgZero : ∀ t x v, Tendsto (fun M ↦ gE M t x v) (nhdsWithin 0 ({0}ᶜ)) (𝓝 0) :=
    fun t x v ↦ by
      have hsum : Tendsto (fun M ↦ (kappa M / M) *
          (-(maxwellianProjPerp1D (nE M t x) (M * uE M t x) T0
              (fun w ↦ w * deriv (fun y ↦ gE M t y w) x) v) +
            eta * (-(deriv (phi M t) x)) * deriv (gE M t x) v -
            maxwellianProjPerp1D (nE M t x) (M * uE M t x) T0
              (fun w ↦ w * deriv (fun y ↦ maxwellian1D (nE M t y) (M * uE M t y) T0 w) x) v) -
          kappa M * deriv (fun τ ↦ gE M τ x v) t) (nhdsWithin 0 ({0}ᶜ)) (𝓝 0) := by
        simpa only [sub_zero] using (tendsto_zero_mul_isBigO hkM (htrans_bdd t x v)).sub
          (tendsto_zero_mul_isBigO hk0 (hdtg_bdd t x v))
      have hdiv : Tendsto (fun M ↦ gE M t x v) (nhdsWithin 0 ({0}ᶜ)) (𝓝 (0 / nuEE t x)) :=
        (hsum.div_const (nuEE t x)).congr'
          ((hAug.and (hne.and hkap_ne)).mono fun M ⟨hA, hMn, hkn⟩ ↦ by
            have hm := ((solvesAugmentedMicroMacro1D_iff _ _ _ _ _ _ _ _ _ _ _ _).mp hA).2.2.2.1
              t x v
            dsimp only
            field_simp [hMn, hkn, hnuEE t x] at hm ⊢
            linear_combination -hm)
      simpa only [zero_div] using hdiv
  have hBoltz0 : ∀ t x, T0 * deriv (n0 t) x - eta * n0 t x * deriv (phi0 t) x = 0 := fun t x ↦ by
    have hpress0 : Tendsto (fun M ↦ deriv (fun y ↦ ∫ v : ℝ, v ^ 2 * gE M t y v) x)
        (nhdsWithin 0 ({0}ᶜ)) (𝓝 0) :=
      (isLittleO_one_iff ℝ).mp (((hpress_order t x).trans_isLittleO hkappa).trans_isBigO
        ((isLittleO_one_iff ℝ).mpr hM2).isBigO)
    have hLHS : Tendsto (fun M ↦ M ^ 2 * deriv (L M t) x) (nhdsWithin 0 ({0}ᶜ)) (𝓝 0) := by
      simpa only [zero_mul] using hM2.mul (hdL_lim t x)
    have hRHS : Tendsto (fun M ↦ T0 * deriv (nE M t) x - eta * nE M t x * deriv (phi M t) x +
        deriv (fun y ↦ ∫ v : ℝ, v ^ 2 * gE M t y v) x) (nhdsWithin 0 ({0}ᶜ))
        (𝓝 (T0 * deriv (n0 t) x - eta * n0 t x * deriv (phi0 t) x + 0)) :=
      (((tendsto_const_nhds (x := T0)).mul (hdn_lim t x)).sub
        (((tendsto_const_nhds (x := eta)).mul (hn_lim t x)).mul (hdphi_lim t x))).add hpress0
    have heq := tendsto_nhds_unique (hLHS.congr' (hAug.mono fun M hA ↦
      ((solvesAugmentedMicroMacro1D_iff _ _ _ _ _ _ _ _ _ _ _ _).mp hA).2.2.1 t x)) hRHS
    linarith
  rw [solvesAugmentedLimit1D_iff]
  refine ⟨fun t x ↦ ?_, fun t x ↦ ?_, fun t x ↦ ?_, fun t x v ↦ ?_, fun t x ↦ ?_⟩
  · have hLHS : Tendsto (fun M ↦ deriv (deriv (fun τ ↦ nE M τ x)) t -
        deriv (deriv (fun y ↦ nE M t y * uE M t y ^ 2 + L M t y)) x)
        (nhdsWithin 0 ({0}ᶜ))
        (𝓝 (deriv (deriv (fun τ ↦ n0 τ x)) t -
          deriv (deriv (fun y ↦ n0 t y * u0 t y ^ 2 + L0 t y)) x)) :=
      (hd2t_n_lim t x).sub (hd2_fluxL_lim t x)
    have hzero : Tendsto (fun M ↦ deriv (deriv (fun τ ↦ nE M τ x)) t -
        deriv (deriv (fun y ↦ nE M t y * uE M t y ^ 2 + L M t y)) x)
        (nhdsWithin 0 ({0}ᶜ)) (𝓝 0) :=
      (tendsto_const_nhds (x := (0 : ℝ))).congr' (hAug.mono fun M hA ↦
        (((solvesAugmentedMicroMacro1D_iff _ _ _ _ _ _ _ _ _ _ _ _).mp hA).1 t x).symm)
    have hdiff := tendsto_nhds_unique hLHS hzero
    have hFluxC2 : ContDiff ℝ 2 (fun y ↦ n0 t y * u0 t y ^ 2) :=
      (hn0_c2 t).mul ((hu0_c2 t).pow 2)
    have hsum1 : deriv (fun y ↦ n0 t y * u0 t y ^ 2 + L0 t y) =
        fun y ↦ deriv (fun z ↦ n0 t z * u0 t z ^ 2) y + deriv (L0 t) y := funext fun y ↦
      ((diff_of_c2 hFluxC2 y).hasDerivAt.fun_add (diff_of_c2 (hL0_c2 t) y).hasDerivAt).deriv
    have hsum2 : deriv (deriv (fun y ↦ n0 t y * u0 t y ^ 2 + L0 t y)) x =
        deriv (deriv (fun y ↦ n0 t y * u0 t y ^ 2)) x + deriv (deriv (L0 t)) x := by
      rw [hsum1]
      exact ((diff_deriv_of_c2 hFluxC2 x).hasDerivAt.fun_add
        (diff_deriv_of_c2 (hL0_c2 t) x).hasDerivAt).deriv
    linarith
  · have hLHS : Tendsto (fun M ↦ deriv (fun τ ↦ nE M τ x * uE M τ x) t +
        deriv (fun y ↦ nE M t y * uE M t y ^ 2) x + deriv (L M t) x) (nhdsWithin 0 ({0}ᶜ))
        (𝓝 (deriv (fun τ ↦ n0 τ x * u0 τ x) t + deriv (fun y ↦ n0 t y * u0 t y ^ 2) x +
          deriv (L0 t) x)) :=
      ((hdt_nu_lim t x).add (hdx_nu2_lim t x)).add (hdL_lim t x)
    have hzero : Tendsto (fun M ↦ deriv (fun τ ↦ nE M τ x * uE M τ x) t +
        deriv (fun y ↦ nE M t y * uE M t y ^ 2) x + deriv (L M t) x) (nhdsWithin 0 ({0}ᶜ))
        (𝓝 0) :=
      (tendsto_const_nhds (x := (0 : ℝ))).congr' (hAug.mono fun M hA ↦
        (((solvesAugmentedMicroMacro1D_iff _ _ _ _ _ _ _ _ _ _ _ _).mp hA).2.1 t x).symm)
    exact tendsto_nhds_unique hLHS hzero
  · have hEq0 : (fun y ↦ T0 * deriv (n0 t) y - eta * (n0 t y * deriv (phi0 t) y)) = fun _ ↦ 0 :=
      funext fun y ↦ by linarith [hBoltz0 t y]
    have hd : deriv (fun y ↦ T0 * deriv (n0 t) y - eta * (n0 t y * deriv (phi0 t) y)) x = 0 := by
      rw [hEq0, deriv_const]
    have hd1 := ((diff_deriv_of_c2 (hn0_c2 t) x).hasDerivAt.const_mul T0).fun_sub
      (((diff_of_c2 (hn0_c2 t) x).fun_mul
        (diff_deriv_of_c2 (hphi0_c2 t) x)).hasDerivAt.const_mul eta)
    rw [hd1.deriv] at hd; linarith
  · exact tendsto_nhds_unique (hg_lim t x v) (hgZero t x v)
  · have hLHS : Tendsto (fun M ↦ -(lam ^ 2 * eta * deriv (deriv (phi M t)) x))
        (nhdsWithin 0 ({0}ᶜ)) (𝓝 (-(lam ^ 2 * eta * deriv (deriv (phi0 t)) x))) :=
      (tendsto_const_nhds.mul (hd2phi_lim t x)).neg
    have hRHS : Tendsto (fun M ↦ nI x - nE M t x) (nhdsWithin 0 ({0}ᶜ)) (𝓝 (nI x - n0 t x)) :=
      tendsto_const_nhds.sub (hn_lim t x)
    have heq := tendsto_nhds_unique (hLHS.congr' (hAug.mono fun M hA ↦
      ((solvesAugmentedMicroMacro1D_iff _ _ _ _ _ _ _ _ _ _ _ _).mp hA).2.2.2.2.1 t x)) hRHS
    linarith

/-- Explicit smooth, strictly positive solution of `SolvesAugmentedMicroMacro1D` for every
`M ≠ 0`, `κ ≠ 0`, and `λ : ℝ` showing that the `M → 0` limit satisfies the repaired `+` sign in
`SolvesAugmentedLimit1D` while failing the literal `-` sign of `\eqref{eq:aug:3:0}`
(`paper-arxiv.tex:2197`). -/
theorem eq_aug3_0_literal_sign_counterexample (lam : ℝ) :
    let nE : ℝ → ℝ → ℝ := fun _ x ↦ Real.exp (Real.cos x)
    let uE : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    let L : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    let phi : ℝ → ℝ → ℝ := fun _ x ↦ Real.cos x
    let gE : ℝ → ℝ → ℝ → ℝ := fun _ _ _ ↦ 0
    let nuEE : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    let nI : ℝ → ℝ := fun x ↦ Real.exp (Real.cos x) + lam ^ 2 * Real.cos x
    (∀ t x, Real.exp (-1) ≤ nE t x ∧ 0 < nE t x) ∧
      (∀ M kappa : ℝ,
        SolvesAugmentedMicroMacro1D M lam 1 kappa 1 nE uE L phi gE nuEE nI) ∧
      SolvesAugmentedLimit1D lam 1 1 nI nE uE L phi gE ∧
      -(1 * deriv (fun y ↦ nE 0 y * deriv (phi 0) y) 0) ≠ 1 * deriv (deriv (nE 0)) 0 := by
  intro nE uE L phi gE nuEE nI
  have hdn : ∀ x, HasDerivAt (fun y ↦ Real.exp (Real.cos y))
      (-(Real.sin x) * Real.exp (Real.cos x)) x := fun x ↦ by
    simpa only [mul_comm] using (Real.hasDerivAt_cos x).exp
  have hdphi : ∀ x, HasDerivAt (fun y ↦ Real.cos y) (-(Real.sin x)) x := Real.hasDerivAt_cos
  have hd2phi : ∀ x, deriv (deriv (fun y ↦ Real.cos y)) x = -(Real.cos x) := fun x ↦ by
    rw [show deriv (fun y ↦ Real.cos y) = fun y ↦ -(Real.sin y) from
      funext fun y ↦ (hdphi y).deriv]
    exact (Real.hasDerivAt_sin x).neg.deriv
  have hd2n : ∀ x, HasDerivAt (fun y ↦ -(Real.sin y) * Real.exp (Real.cos y))
      (-(Real.cos x) * Real.exp (Real.cos x) +
        (Real.sin x) ^ 2 * Real.exp (Real.cos x)) x := fun x ↦ by
    have h1 := ((Real.hasDerivAt_sin x).neg).fun_mul (hdn x)
    convert h1 using 1; simp only [Pi.neg_apply]; ring
  have hdn_fun : deriv (nE 0) = fun y ↦ -(Real.sin y) * Real.exp (Real.cos y) :=
    funext fun y ↦ (hdn y).deriv
  have hdphi_fun : deriv (phi 0) = fun y ↦ -(Real.sin y) :=
    funext fun y ↦ (hdphi y).deriv
  have hprod_d : ∀ x, deriv (fun y ↦ nE 0 y * deriv (phi 0) y) x =
      -(Real.cos x) * Real.exp (Real.cos x) + (Real.sin x) ^ 2 * Real.exp (Real.cos x) :=
    fun x ↦ by
      rw [show (fun y ↦ nE 0 y * deriv (phi 0) y) =
          fun y ↦ -(Real.sin y) * Real.exp (Real.cos y) from funext fun y ↦ by
        rw [hdphi_fun]; dsimp only [nE]; ring]
      exact (hd2n x).deriv
  refine ⟨fun _ x ↦ ⟨Real.exp_le_exp.mpr (Real.neg_one_le_cos x), Real.exp_pos _⟩,
    fun M kappa ↦ ?_, ?_, ?_⟩
  · rw [solvesAugmentedMicroMacro1D_iff]
    refine ⟨fun _ _ ↦ by simp [nE, uE, L], fun _ _ ↦ by simp [uE, L], fun t x ↦ ?_,
      fun t x v ↦ ?_, fun _ x ↦ ?_, fun _ ↦ by simp [nE, uE]⟩
    · simp only [L, nE, phi, gE, deriv_const', mul_zero, one_mul, integral_zero, add_zero]
      rw [(hdn x).deriv, (hdphi x).deriv]; ring
    · simp only [gE, uE, deriv_const', mul_zero, add_zero]
      have h0 : maxwellianProjPerp1D (nE t x) 0 1 (fun _ ↦ 0) v = 0 := by
        simp [maxwellianProjPerp1D_apply, maxwellianProj1D_apply]
      have hproj_fn : (fun w ↦ w * deriv (fun y ↦ maxwellian1D (nE t y) 0 1 w) x) =
          fun w ↦ (-(Real.sin x)) * (w * maxwellian1D (nE t x) 0 1 w) :=
        funext fun w ↦ by
          have hm := hasDerivAt_maxwellian1D_param (hdn x) (hasDerivAt_const x (0 : ℝ))
            one_ne_zero w
          rw [hm.deriv]; simp only [zero_mul, add_zero]
          rw [maxwellian1D_apply]
          change w * (-Real.sin x * Real.exp (Real.cos x) / Real.sqrt (2 * Real.pi * 1) *
              Real.exp (-(w - 0) ^ 2 / (2 * 1))) =
            -Real.sin x * (w * (Real.exp (Real.cos x) / Real.sqrt (2 * Real.pi * 1) *
              Real.exp (-(w - 0) ^ 2 / (2 * 1))))
          ring
      rw [h0, neg_zero, zero_sub, hproj_fn, maxwellianProjPerp1D_smul, maxwellianProjPerp1D_apply,
        maxwellianProj1D_mul_self (Real.exp_pos (Real.cos x)).ne' 0 one_pos v, sub_self,
        mul_zero, neg_zero]
    · simp only [phi, nI, nE]; rw [hd2phi x]; ring
  · rw [solvesAugmentedLimit1D_iff]
    refine ⟨fun _ _ ↦ by simp [nE, uE, L], fun _ _ ↦ by simp [uE, L], fun t x ↦ ?_,
      fun _ _ _ ↦ rfl, fun t x ↦ ?_⟩
    · rw [one_mul, one_mul, show nE t = nE 0 from rfl, show phi t = phi 0 from rfl,
        hprod_d x, show deriv (nE 0) = fun y ↦ -(Real.sin y) * Real.exp (Real.cos y) from hdn_fun,
        (hd2n x).deriv]
    · simp only [nE, nI, phi, mul_one]; rw [hd2phi x]; ring
  · rw [one_mul, one_mul, hprod_d 0, hdn_fun, (hd2n 0).deriv]
    simp only [Real.cos_zero, Real.sin_zero, zero_pow two_ne_zero, zero_mul, add_zero]
    have hpos : 0 < Real.exp 1 := Real.exp_pos 1
    linarith

/-- Quasi-neutral specialization (`λ = 0`) of `SolvesAugmentedLimit1D` (repaired
`\eqref{eq:aug:3:0}`): Poisson collapses to `n_e = n_i`, `φ` solves
`η ∂_x(n_i ∂_x φ) = T0 ∂_{xx} n_i`, `L` solves `-∂_{xx} L = ∂_{xx}(n_i u_e^2)`, `n_i u_e` stays
evolutionary, and `g_e = 0`. -/
theorem solvesAugmentedLimit1D_lam_zero_iff (eta T0 : ℝ) (nI : ℝ → ℝ)
    (nE uE L phi : ℝ → ℝ → ℝ) (gE : ℝ → ℝ → ℝ → ℝ) :
    SolvesAugmentedLimit1D 0 eta T0 nI nE uE L phi gE ↔
      (∀ t x, nE t x = nI x) ∧
      (∀ t x, eta * deriv (fun y ↦ nI y * deriv (phi t) y) x = T0 * deriv (deriv nI) x) ∧
      (∀ t x, -(deriv (deriv (L t)) x) = deriv (deriv (fun y ↦ nI y * uE t y ^ 2)) x) ∧
      (∀ t x, deriv (fun τ ↦ nI x * uE τ x) t + deriv (fun y ↦ nI y * uE t y ^ 2) x +
        deriv (L t) x = 0) ∧
      (∀ t x v, gE t x v = 0) := by
  rw [solvesAugmentedLimit1D_iff]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    have hnEq : nE = fun _ ↦ nI := funext fun t ↦ funext fun x ↦ by
      have h5x := h5 t x; simp only [zero_pow (by decide : 2 ≠ 0), zero_mul, add_zero] at h5x
      exact h5x
    subst hnEq
    refine ⟨fun _ _ ↦ rfl, h3, fun t x ↦ ?_, h2, h4⟩
    have h1x := h1 t x
    simp only [deriv_const', neg_zero, zero_add] at h1x
    exact h1x
  · rintro ⟨h1, h2, h3, h4, h5⟩
    have hnEq : nE = fun _ ↦ nI := funext fun t ↦ funext (h1 t)
    subst hnEq
    refine ⟨fun t x ↦ ?_, h4, h2, h5, fun t x ↦ by simp⟩
    simp only [deriv_const', neg_zero, zero_add, h3 t x]

/-- Non-quasi-neutral specialization (`λ ≠ 0`) of `SolvesAugmentedLimit1D`: substituting
`η ∂_{xx} φ = (n_e - n_i) / λ^2` into repaired `\eqref{eq:aug:3:0}` gives the nonlinear
screened elliptic density equation `T0 ∂_{xx} n_e - η ∂_x n_e ∂_x φ - (n_e / λ^2)(n_e - n_i) = 0`.
-/
theorem solvesAugmentedLimit1D_lam_ne_zero_iff {lam eta T0 : ℝ} (hlam : lam ≠ 0)
    (nI : ℝ → ℝ) (nE uE L phi : ℝ → ℝ → ℝ) (gE : ℝ → ℝ → ℝ → ℝ)
    (hnDiff : ∀ t, Differentiable ℝ (nE t)) (hdphiDiff : ∀ t, Differentiable ℝ (deriv (phi t))) :
    SolvesAugmentedLimit1D lam eta T0 nI nE uE L phi gE ↔
      (∀ t x, -(deriv (deriv (L t)) x) = -(deriv (deriv (fun τ ↦ nE τ x)) t) +
        deriv (deriv (fun y ↦ nE t y * uE t y ^ 2)) x) ∧
      (∀ t x, deriv (fun τ ↦ nE τ x * uE τ x) t + deriv (fun y ↦ nE t y * uE t y ^ 2) x +
        deriv (L t) x = 0) ∧
      (∀ t x, T0 * deriv (deriv (nE t)) x - eta * deriv (nE t) x * deriv (phi t) x -
        (nE t x / lam ^ 2) * (nE t x - nI x) = 0) ∧
      (∀ t x v, gE t x v = 0) ∧
      (∀ t x, nE t x = nI x + lam ^ 2 * eta * deriv (deriv (phi t)) x) := by
  rw [solvesAugmentedLimit1D_iff]
  refine ⟨fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, fun t x ↦ ?_, h4, h5⟩,
    fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, fun t x ↦ ?_, h4, h5⟩⟩
  · have h3x := h3 t x; have h5x := h5 t x
    rw [deriv_fun_mul (hnDiff t x) (hdphiDiff t x)] at h3x
    field_simp [hlam]; linear_combination -(lam ^ 2) * h3x - nE t x * h5x
  · have h3x := h3 t x; have h5x := h5 t x
    rw [deriv_fun_mul (hnDiff t x) (hdphiDiff t x)]
    field_simp [hlam] at h3x
    apply mul_left_cancel₀ (pow_ne_zero 2 hlam)
    linear_combination -h3x - nE t x * h5x

end AugmentedLimitNonDegeneracy

end Papers.arxiv_2608_07197
