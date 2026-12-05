module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elana F Todd-Miller, Eva-Maria Graefe,
   "Action on the Sphere: An Interfering Mean-Field Propagator for the Bose-Hubbard Dimer",
   arXiv:2606.30276 (v2), https://arxiv.org/abs/2606.30276v2, DOI:
   https://doi.org/10.1088/1751-8121/aea277. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_30276.CoherentStates
public import TauCeti.Analysis.Complex.Wirtinger.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# $\mathrm{SU}(2)$ Coherent State Wirtinger Calculus and Expectation Values

Formalizes Sections 2.1–2.2 (lines 120–131, 181–189) and Appendices B–C (`\label{sec-CS-expval}`,
lines 592–664; `\label{sec-appendix-TDVP}`, lines 687–690, 711–714) of *Action on the Sphere:
An Interfering Mean-Field Propagator for the Bose-Hubbard Dimer* (`arXiv:2606.30276v2`,
`RESUMBIT.tex`):

* Hadamard conjugation identities `hadamard_Jz_Jminus`, `hadamard_Jminus_Jplus`, and
  `hadamard_Jplus_Jminus` (Appendix B, `\label{Had1}`–`\label{Had3}`, lines 598–600).
* Holomorphic derivative `hasDerivAt_unnormCoherentState`, Wirtinger derivatives of normalized
  coherent states and bras (Appendix C, lines 688–689, 712–713), and spin operator actions
  (Appendix B, `\label{Jminusaction}`–`\label{Jplusaction}`, lines 605–619, 650–651).
* Coherent-state expectation values `coherentExp` and `sphereCoherentExp`, single-spin
  expectations (Section 2.1, lines 122–125; Appendix B, lines 631, 636, 641,
  655–656), and Bloch sphere normalization
  (lines 122–130).
* Repaired coherent product expectation rules (`coherentExp_comp_J*` and `coherentExp_J*_comp`),
  formalization-note counterexample `expJkA_main_tex_counterexample` to the unswapped
  `RESUMBIT.tex` Appendix B lines 661–663 (`\label{expJkA}`; see `README.md`
  `## Formalization Notes`), quadratic expectations (line 183), and the Bose-Hubbard coherent
  expectation (line 187, retaining the additive constant $\kappa / j$ omitted at line 189).

All results hold under standard Lean axioms.
-/

public section

noncomputable section

open ComplexConjugate
open scoped InnerProductSpace

namespace Papers.arxiv_2606_30276

/-! ### 1. Hadamard Conjugation Lemmas -/

private lemma exp_neg_mul_exp {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸]
    (X : 𝔸) : NormedSpace.exp (-X) * NormedSpace.exp X = 1 := by
  have hmem : ∀ Y : 𝔸, Y ∈ Metric.eball (0 : 𝔸) (NormedSpace.expSeries ℂ 𝔸).radius := fun Y ↦ by
    rw [NormedSpace.expSeries_radius_eq_top ℂ 𝔸]; exact edist_lt_top Y 0
  rw [← NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℂ) (Commute.refl X).neg_left
    (hmem (-X)) (hmem X), neg_add_cancel, NormedSpace.exp_zero]

private lemma hadamard_conj_of_comm_cube_eq_zero {𝔸 : Type*}
    [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸] (X B C₁ C₂ : 𝔸)
    (h₁ : X * B - B * X = C₁) (h₂ : X * C₁ - C₁ * X = C₂) (h₃ : X * C₂ - C₂ * X = 0) :
    NormedSpace.exp (-X) * B * NormedSpace.exp X = B - C₁ + (1 / 2 : ℂ) • C₂ := by
  let P : ℂ → 𝔸 := fun t ↦ B - t • C₁ + (t ^ 2 / 2 : ℂ) • C₂
  let f : ℂ → 𝔸 := fun t ↦ NormedSpace.exp (t • X) * P t * NormedSpace.exp (t • (-X))
  have hP : ∀ t : ℂ, HasDerivAt P (-C₁ + t • C₂) t := fun t ↦ by
    have hA : HasDerivAt (fun u : ℂ ↦ B - u • C₁) (-C₁) t := by
      simpa using (hasDerivAt_const t B).fun_sub ((hasDerivAt_id t).smul_const C₁)
    have hsq : HasDerivAt (fun u : ℂ ↦ u ^ 2 / 2) t t := by
      convert (hasDerivAt_pow 2 t).div_const (2 : ℂ) using 1; ring
    exact hA.fun_add (hsq.smul_const C₂)
  have hf : ∀ t : ℂ, HasDerivAt f 0 t := fun t ↦ by
    have hmul := ((hasDerivAt_exp_smul_const X t).fun_mul (hP t)).fun_mul
      (hasDerivAt_exp_smul_const' (-X) t)
    convert hmul using 1
    have hinner : X * P t + (-C₁ + t • C₂) - P t * X = 0 := by
      dsimp only [P]
      rw [mul_add, mul_sub, add_mul, sub_mul, mul_smul_comm, smul_mul_assoc, mul_smul_comm,
        smul_mul_assoc]
      calc X * B - t • (X * C₁) + (t ^ 2 / 2 : ℂ) • (X * C₂) + (-C₁ + t • C₂) -
            (B * X - t • (C₁ * X) + (t ^ 2 / 2 : ℂ) • (C₂ * X))
          = (X * B - B * X - C₁) - t • (X * C₁ - C₁ * X - C₂) +
              (t ^ 2 / 2 : ℂ) • (X * C₂ - C₂ * X) := by simp only [smul_sub]; abel
        _ = 0 := by simp [h₁, h₂, h₃]
    calc (0 : 𝔸)
        = NormedSpace.exp (t • X) * (X * P t + (-C₁ + t • C₂) - P t * X) *
            NormedSpace.exp (t • (-X)) := by rw [hinner, mul_zero, zero_mul]
      _ = (NormedSpace.exp (t • X) * X * P t + NormedSpace.exp (t • X) * (-C₁ + t • C₂)) *
            NormedSpace.exp (t • (-X)) +
            NormedSpace.exp (t • X) * P t * (-X * NormedSpace.exp (t • (-X))) := by noncomm_ring
  have hconst := is_const_of_deriv_eq_zero (fun t ↦ (hf t).differentiableAt)
    (fun t ↦ (hf t).deriv) 1 0
  simp only [f, one_smul, zero_smul, NormedSpace.exp_zero, one_mul, mul_one, P,
    zero_pow two_ne_zero, zero_div, sub_zero, add_zero, one_pow] at hconst
  calc NormedSpace.exp (-X) * B * NormedSpace.exp X
      = NormedSpace.exp (-X) *
          (NormedSpace.exp X * (B - C₁ + (1 / 2 : ℂ) • C₂) * NormedSpace.exp (-X)) *
          NormedSpace.exp X := by rw [hconst]
    _ = (NormedSpace.exp (-X) * NormedSpace.exp X) * (B - C₁ + (1 / 2 : ℂ) • C₂) *
          (NormedSpace.exp (-X) * NormedSpace.exp X) := by noncomm_ring
    _ = B - C₁ + (1 / 2 : ℂ) • C₂ := by rw [exp_neg_mul_exp, one_mul, mul_one]

private lemma comm_smul_left {𝔸 : Type*} [Ring 𝔸] [Algebra ℂ 𝔸] (c : ℂ) (X B : 𝔸) :
    (c • X) * B - B * (c • X) = c • (X * B - B * X) := by
  rw [smul_mul_assoc, mul_smul_comm, smul_sub]

private lemma comm_smul_right {𝔸 : Type*} [Ring 𝔸] [Algebra ℂ 𝔸] (c : ℂ) (X B : 𝔸) :
    X * (c • B) - (c • B) * X = c • (X * B - B * X) := by
  rw [mul_smul_comm, smul_mul_assoc, smul_sub]

/-- Hadamard conjugation lemma $e^{-\zeta \hat{J}_-} \hat{J}_z e^{\zeta \hat{J}_-} =
\hat{J}_z - \zeta \hat{J}_-$ (`RESUMBIT.tex`, Appendix B, line 598). -/
theorem hadamard_Jz_Jminus (N : ℕ) (ζ : ℂ) :
    NormedSpace.exp (-(ζ • Jminus N)) ∘L Jz N ∘L NormedSpace.exp (ζ • Jminus N) =
      Jz N - ζ • Jminus N := by
  change NormedSpace.exp (-(ζ • Jminus N)) * (Jz N * NormedSpace.exp (ζ • Jminus N)) = _
  rw [← mul_assoc]
  have h1 : (ζ • Jminus N) * Jz N - Jz N * (ζ • Jminus N) = ζ • Jminus N := by
    rw [comm_smul_left, ← neg_sub (Jz N * Jminus N),
      show Jz N * Jminus N - Jminus N * Jz N = -Jminus N from Jz_comm_Jminus N, neg_neg]
  simpa using hadamard_conj_of_comm_cube_eq_zero (ζ • Jminus N) (Jz N) (ζ • Jminus N) 0 h1
    (sub_self _) (by simp)

/-- Hadamard conjugation lemma $e^{-\zeta \hat{J}_+} \hat{J}_- e^{\zeta \hat{J}_+} =
\hat{J}_- - 2\zeta \hat{J}_z - \zeta^2 \hat{J}_+$ (`RESUMBIT.tex`, Appendix B,
line 599). -/
theorem hadamard_Jminus_Jplus (N : ℕ) (ζ : ℂ) :
    NormedSpace.exp (-(ζ • Jplus N)) ∘L Jminus N ∘L NormedSpace.exp (ζ • Jplus N) =
      Jminus N - (2 * ζ) • Jz N - (ζ ^ 2) • Jplus N := by
  change NormedSpace.exp (-(ζ • Jplus N)) * (Jminus N * NormedSpace.exp (ζ • Jplus N)) = _
  rw [← mul_assoc]
  have h1 : (ζ • Jplus N) * Jminus N - Jminus N * (ζ • Jplus N) = (2 * ζ) • Jz N := by
    rw [comm_smul_left,
      show Jplus N * Jminus N - Jminus N * Jplus N = (2 : ℂ) • Jz N from Jplus_comm_Jminus N,
      smul_smul, mul_comm]
  have h2 : (ζ • Jplus N) * ((2 * ζ) • Jz N) - ((2 * ζ) • Jz N) * (ζ • Jplus N) =
      (-(2 * ζ ^ 2)) • Jplus N := by
    rw [comm_smul_left, comm_smul_right, ← neg_sub (Jz N * Jplus N),
      show Jz N * Jplus N - Jplus N * Jz N = Jplus N from Jz_comm_Jplus N, smul_smul,
      smul_neg, ← neg_smul]; congr 1; ring
  have h3 : (ζ • Jplus N) * ((-(2 * ζ ^ 2)) • Jplus N) -
      ((-(2 * ζ ^ 2)) • Jplus N) * (ζ • Jplus N) = 0 := by
    rw [comm_smul_left, comm_smul_right, sub_self, smul_zero, smul_zero]
  rw [hadamard_conj_of_comm_cube_eq_zero _ _ _ _ h1 h2 h3, smul_smul,
    show (1 / 2 : ℂ) * -(2 * ζ ^ 2) = -(ζ ^ 2) by ring, neg_smul]; abel

/-- Hadamard conjugation lemma $e^{-\zeta \hat{J}_-} \hat{J}_+ e^{\zeta \hat{J}_-} =
\hat{J}_+ + 2\zeta \hat{J}_z - \zeta^2 \hat{J}_-$ (`RESUMBIT.tex`, Appendix B,
line 600). -/
theorem hadamard_Jplus_Jminus (N : ℕ) (ζ : ℂ) :
    NormedSpace.exp (-(ζ • Jminus N)) ∘L Jplus N ∘L NormedSpace.exp (ζ • Jminus N) =
      Jplus N + (2 * ζ) • Jz N - (ζ ^ 2) • Jminus N := by
  change NormedSpace.exp (-(ζ • Jminus N)) * (Jplus N * NormedSpace.exp (ζ • Jminus N)) = _
  rw [← mul_assoc]
  have h1 : (ζ • Jminus N) * Jplus N - Jplus N * (ζ • Jminus N) = (-(2 * ζ)) • Jz N := by
    rw [comm_smul_left, ← neg_sub (Jplus N * Jminus N),
      show Jplus N * Jminus N - Jminus N * Jplus N = (2 : ℂ) • Jz N from Jplus_comm_Jminus N,
      smul_neg, smul_smul, ← neg_smul]; congr 1; ring
  have h2 : (ζ • Jminus N) * ((-(2 * ζ)) • Jz N) - ((-(2 * ζ)) • Jz N) * (ζ • Jminus N) =
      (-(2 * ζ ^ 2)) • Jminus N := by
    rw [comm_smul_left, comm_smul_right, ← neg_sub (Jz N * Jminus N),
      show Jz N * Jminus N - Jminus N * Jz N = -Jminus N from Jz_comm_Jminus N, neg_neg,
      smul_smul]; congr 1; ring
  have h3 : (ζ • Jminus N) * ((-(2 * ζ ^ 2)) • Jminus N) -
      ((-(2 * ζ ^ 2)) • Jminus N) * (ζ • Jminus N) = 0 := by
    rw [comm_smul_left, comm_smul_right, sub_self, smul_zero, smul_zero]
  rw [hadamard_conj_of_comm_cube_eq_zero _ _ _ _ h1 h2 h3, neg_smul, sub_neg_eq_add, smul_smul,
    show (1 / 2 : ℂ) * -(2 * ζ ^ 2) = -(ζ ^ 2) by ring, neg_smul]; abel

/-! ### 2. Holomorphic and Wirtinger Derivatives of Coherent States -/

/-- Holomorphic derivative $\frac{\mathrm{d}}{\mathrm{d}\zeta} ||\zeta\rangle =
\hat{J}_- ||\zeta\rangle$ (`RESUMBIT.tex`, Appendix B, lines 606–607). -/
theorem hasDerivAt_unnormCoherentState (N : ℕ) (ζ : ℂ) :
    HasDerivAt (unnormCoherentState N) (Jminus N (unnormCoherentState N ζ)) ζ := by
  rw [show unnormCoherentState N =
    fun u : ℂ ↦ NormedSpace.exp (u • Jminus N) (spinBasis N 0) from
      funext (unnormCoherentState_def N)]
  have hcomp :=
    (ContinuousLinearMap.apply ℂ (SpinSpace N) (spinBasis N 0)).hasFDerivAt.comp_hasDerivAt
      ζ (hasDerivAt_exp_smul_const' (Jminus N) ζ)
  exact hcomp.congr_deriv (by rw [ContinuousLinearMap.apply_apply, mul_apply_eq_comp])

theorem differentiableAt_unnormCoherentState (N : ℕ) (ζ : ℂ) :
    DifferentiableAt ℂ (unnormCoherentState N) ζ :=
  (hasDerivAt_unnormCoherentState N ζ).differentiableAt

theorem wirtingerDeriv_unnormCoherentState (N : ℕ) (ζ : ℂ) :
    TauCeti.wirtingerDeriv (unnormCoherentState N) ζ 1 = Jminus N (unnormCoherentState N ζ) := by
  rw [(differentiableAt_unnormCoherentState N ζ).wirtingerDeriv_eq_fderiv,
    (hasDerivAt_unnormCoherentState N ζ).hasFDerivAt.fderiv,
    ContinuousLinearMap.toSpanSingleton_apply, one_smul]

theorem conjWirtingerDeriv_unnormCoherentState (N : ℕ) (ζ : ℂ) :
    TauCeti.conjWirtingerDeriv (unnormCoherentState N) ζ 1 = 0 := by
  rw [(differentiableAt_unnormCoherentState N ζ).conjWirtingerDeriv_eq_zero, zero_apply]

/-- Action of $\hat{J}_-$ on the unnormalized coherent state (`RESUMBIT.tex`, Appendix B,
lines 605–607). -/
theorem Jminus_unnormCoherentState (N : ℕ) (ζ : ℂ) :
    Jminus N (unnormCoherentState N ζ) = TauCeti.wirtingerDeriv (unnormCoherentState N) ζ 1 :=
  (wirtingerDeriv_unnormCoherentState N ζ).symm

private lemma exp_Jminus_comm_left (N : ℕ) (ζ : ℂ) (A B : SpinSpace N →L[ℂ] SpinSpace N)
    (h : NormedSpace.exp (-(ζ • Jminus N)) ∘L A ∘L NormedSpace.exp (ζ • Jminus N) = B) :
    A ∘L NormedSpace.exp (ζ • Jminus N) = NormedSpace.exp (ζ • Jminus N) ∘L B := by
  rw [← h]
  refine ContinuousLinearMap.ext fun v ↦ ?_
  change (A ∘L NormedSpace.exp (ζ • Jminus N)) v =
    (NormedSpace.exp (ζ • Jminus N) * NormedSpace.exp (-(ζ • Jminus N)))
      (A (NormedSpace.exp (ζ • Jminus N) v))
  rw [show NormedSpace.exp (ζ • Jminus N) * NormedSpace.exp (-(ζ • Jminus N)) = 1 by
    simpa only [neg_neg] using exp_neg_mul_exp (-(ζ • Jminus N))]; rfl

private lemma exp_Jminus_apply_Jminus (N : ℕ) (ζ : ℂ) :
    NormedSpace.exp (ζ • Jminus N) (Jminus N (spinBasis N 0)) =
      Jminus N (unnormCoherentState N ζ) := by
  rw [unnormCoherentState_def]
  exact congrArg (fun T : SpinSpace N →L[ℂ] SpinSpace N ↦ T (spinBasis N 0))
    ((Commute.refl (Jminus N)).smul_right ζ).exp_right.eq.symm

/-- Action of $\hat{J}_+$ on the unnormalized coherent state (`RESUMBIT.tex`, Appendix B,
lines 611–613). -/
theorem Jplus_unnormCoherentState (N : ℕ) (ζ : ℂ) :
    Jplus N (unnormCoherentState N ζ) =
      ((N : ℂ) * ζ) • unnormCoherentState N ζ -
        (ζ ^ 2) • TauCeti.wirtingerDeriv (unnormCoherentState N) ζ 1 := by
  have hcomp := exp_Jminus_comm_left N ζ (Jplus N) _ (hadamard_Jplus_Jminus N ζ)
  have hv := congrArg (fun T : SpinSpace N →L[ℂ] SpinSpace N ↦ T (spinBasis N 0)) hcomp
  simp only [ContinuousLinearMap.comp_apply, sub_apply, add_apply, smul_apply, map_sub,
    map_smul, Jplus_spinBasis_zero, Jz_spinBasis, spinM_apply, Fin.val_zero, Nat.cast_zero,
    sub_zero, Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_ofNat, zero_add] at hv
  rw [← unnormCoherentState_def N ζ] at hv
  rw [hv, smul_smul, exp_Jminus_apply_Jminus, wirtingerDeriv_unnormCoherentState]
  congr 1; congr 1; ring

/-- Action of $\hat{J}_z$ on the unnormalized coherent state (`RESUMBIT.tex`, Appendix B,
lines 617–619). -/
theorem Jz_unnormCoherentState (N : ℕ) (ζ : ℂ) :
    Jz N (unnormCoherentState N ζ) =
      ((N : ℂ) / 2) • unnormCoherentState N ζ -
        ζ • TauCeti.wirtingerDeriv (unnormCoherentState N) ζ 1 := by
  have hcomp := exp_Jminus_comm_left N ζ (Jz N) _ (hadamard_Jz_Jminus N ζ)
  have hv := congrArg (fun T : SpinSpace N →L[ℂ] SpinSpace N ↦ T (spinBasis N 0)) hcomp
  simp only [ContinuousLinearMap.comp_apply, sub_apply, smul_apply, map_sub, map_smul,
    Jz_spinBasis, spinM_apply, Fin.val_zero, Nat.cast_zero, sub_zero, Complex.ofReal_div,
    Complex.ofReal_natCast, Complex.ofReal_ofNat] at hv
  rw [← unnormCoherentState_def N ζ] at hv
  rw [hv, exp_Jminus_apply_Jminus, wirtingerDeriv_unnormCoherentState]

/-- Action of $\hat{J}_x$ on the unnormalized coherent state (`RESUMBIT.tex`, Appendix B,
line 650). -/
theorem Jx_unnormCoherentState (N : ℕ) (ζ : ℂ) :
    Jx N (unnormCoherentState N ζ) =
      (1 / 2 : ℂ) •
        (((N : ℂ) * ζ) • unnormCoherentState N ζ +
          (1 - ζ ^ 2) • TauCeti.wirtingerDeriv (unnormCoherentState N) ζ 1) := by
  rw [Jx_eq, smul_apply, add_apply, Jplus_unnormCoherentState, Jminus_unnormCoherentState]
  congr 1; module

/-- Action of $\hat{J}_y$ on the unnormalized coherent state (`RESUMBIT.tex`, Appendix B,
line 651). -/
theorem Jy_unnormCoherentState (N : ℕ) (ζ : ℂ) :
    Jy N (unnormCoherentState N ζ) =
      (1 / (2 * Complex.I)) •
        (((N : ℂ) * ζ) • unnormCoherentState N ζ -
          (1 + ζ ^ 2) • TauCeti.wirtingerDeriv (unnormCoherentState N) ζ 1) := by
  rw [Jy_eq, smul_apply, sub_apply, Jplus_unnormCoherentState, Jminus_unnormCoherentState]
  congr 1; module

private lemma wirtingerDeriv_const {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    (c : W) (ζ : ℂ) : TauCeti.wirtingerDeriv (fun _ : ℂ ↦ c) ζ 1 = 0 := by
  rw [TauCeti.wirtingerDeriv_apply, fderiv_fun_const]; simp

private lemma conjWirtingerDeriv_const {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    (c : W) (ζ : ℂ) : TauCeti.conjWirtingerDeriv (fun _ : ℂ ↦ c) ζ 1 = 0 := by
  rw [TauCeti.conjWirtingerDeriv_apply, fderiv_fun_const]; simp

private lemma ofReal_norm_sq (ζ : ℂ) : (‖ζ‖ : ℂ) ^ 2 = ζ * star ζ := by
  rw [← Complex.mul_conj', Complex.star_def]

private lemma one_add_norm_sq_ne_zero (ζ : ℂ) : (1 + (‖ζ‖ : ℂ) ^ 2) ≠ 0 := by
  rw [← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_add]
  exact Complex.ofReal_ne_zero.mpr (by positivity)

private lemma star_one_add_norm_sq (ζ : ℂ) :
    starRingEnd ℂ (1 + (‖ζ‖ : ℂ) ^ 2) = 1 + (‖ζ‖ : ℂ) ^ 2 := by
  rw [map_add, map_one, ← Complex.ofReal_pow, Complex.conj_ofReal]

private lemma hasFDerivAt_one_add_norm_sq_rpow (p : ℝ) (ζ : ℂ) :
    HasFDerivAt (fun z : ℂ ↦ (((1 + ‖z‖ ^ 2) ^ p : ℝ) : ℂ))
      (Complex.ofRealCLM.comp ((p * (1 + ‖ζ‖ ^ 2) ^ (p - 1)) • (2 • innerSL ℝ ζ))) ζ := by
  have hsq : HasFDerivAt (fun z : ℂ ↦ 1 + ‖z‖ ^ 2) (2 • innerSL ℝ ζ) ζ := by
    simpa using (hasStrictFDerivAt_norm_sq ζ).hasFDerivAt.const_add (1 : ℝ)
  exact Complex.ofRealCLM.hasFDerivAt.comp ζ (hsq.rpow_const (Or.inl (by positivity)))

private lemma wirtingerDeriv_one_add_norm_sq_rpow (p : ℝ) (ζ : ℂ) :
    TauCeti.wirtingerDeriv (fun z : ℂ ↦ (((1 + ‖z‖ ^ 2) ^ p : ℝ) : ℂ)) ζ 1 =
      ((p * (1 + ‖ζ‖ ^ 2) ^ (p - 1) : ℝ) : ℂ) * star ζ := by
  rw [TauCeti.wirtingerDeriv_apply, (hasFDerivAt_one_add_norm_sq_rpow p ζ).fderiv]
  simp only [ContinuousLinearMap.comp_apply, smul_apply, innerSL_apply_apply,
    Complex.ofRealCLM_apply, smul_eq_mul, Complex.ofReal_mul]
  have hid : (2 : ℂ)⁻¹ * (((2 * ⟪ζ, (1 : ℂ)⟫_ℝ : ℝ) : ℂ) -
      Complex.I * ((2 * ⟪ζ, Complex.I⟫_ℝ : ℝ) : ℂ)) = star ζ := by
    apply Complex.ext <;> simp [Complex.inner]
  rw [← hid]; push_cast; ring

private lemma conjWirtingerDeriv_one_add_norm_sq_rpow (p : ℝ) (ζ : ℂ) :
    TauCeti.conjWirtingerDeriv (fun z : ℂ ↦ (((1 + ‖z‖ ^ 2) ^ p : ℝ) : ℂ)) ζ 1 =
      ((p * (1 + ‖ζ‖ ^ 2) ^ (p - 1) : ℝ) : ℂ) * ζ := by
  rw [TauCeti.conjWirtingerDeriv_ofReal_comp_apply, wirtingerDeriv_one_add_norm_sq_rpow]
  simp

private lemma coherentNormSq_eq_rpow (N : ℕ) :
    (fun z : ℂ ↦ ((coherentNormSq N z : ℝ) : ℂ)) =
      fun z : ℂ ↦ (((1 + ‖z‖ ^ 2) ^ (N : ℝ) : ℝ) : ℂ) :=
  funext fun z ↦ by rw [coherentNormSq_apply, Real.rpow_natCast]

theorem differentiableAt_coherentNormSq (N : ℕ) (ζ : ℂ) :
    DifferentiableAt ℝ (fun z : ℂ ↦ ((coherentNormSq N z : ℝ) : ℂ)) ζ := by
  rw [coherentNormSq_eq_rpow]; exact (hasFDerivAt_one_add_norm_sq_rpow (N : ℝ) ζ).differentiableAt

/-- Wirtinger derivative $\partial M / \partial \zeta = N \zeta^* (1 + |\zeta|^2)^{N-1}$ of the
normalization factor $M(\zeta, \zeta^*)$ (`RESUMBIT.tex`, Appendix B, lines 624, 630). -/
theorem wirtingerDeriv_coherentNormSq (N : ℕ) (ζ : ℂ) :
    TauCeti.wirtingerDeriv (fun z : ℂ ↦ ((coherentNormSq N z : ℝ) : ℂ)) ζ 1 =
      (N : ℂ) * star ζ * (((1 + ‖ζ‖ ^ 2) ^ (N - 1) : ℝ) : ℂ) := by
  rw [coherentNormSq_eq_rpow, wirtingerDeriv_one_add_norm_sq_rpow]
  cases N with
  | zero => simp
  | succ n =>
    simp only [Nat.succ_sub_one, Nat.cast_add, Nat.cast_one, add_sub_cancel_right,
      Real.rpow_natCast, Complex.ofReal_mul]
    push_cast; ring

/-- Conjugate Wirtinger derivative $\partial M / \partial \zeta^* =
N \zeta (1 + |\zeta|^2)^{N-1}$ of $M(\zeta, \zeta^*)$ (`RESUMBIT.tex`, Appendix B,
line 624). -/
theorem conjWirtingerDeriv_coherentNormSq (N : ℕ) (ζ : ℂ) :
    TauCeti.conjWirtingerDeriv (fun z : ℂ ↦ ((coherentNormSq N z : ℝ) : ℂ)) ζ 1 =
      (N : ℂ) * ζ * (((1 + ‖ζ‖ ^ 2) ^ (N - 1) : ℝ) : ℂ) := by
  rw [TauCeti.conjWirtingerDeriv_ofReal_comp_apply, wirtingerDeriv_coherentNormSq]; simp

theorem differentiableAt_coherentNormFactor (N : ℕ) (ζ : ℂ) :
    DifferentiableAt ℝ (fun z : ℂ ↦ (((1 + ‖z‖ ^ 2) ^ (-(N : ℝ) / 2) : ℝ) : ℂ)) ζ :=
  (hasFDerivAt_one_add_norm_sq_rpow (-(N : ℝ) / 2) ζ).differentiableAt

theorem wirtingerDeriv_coherentNormFactor (N : ℕ) (ζ : ℂ) :
    TauCeti.wirtingerDeriv (fun z : ℂ ↦ (((1 + ‖z‖ ^ 2) ^ (-(N : ℝ) / 2) : ℝ) : ℂ)) ζ 1 =
      (-((N : ℂ) / 2) * star ζ / (1 + ‖ζ‖ ^ 2)) *
        (((1 + ‖ζ‖ ^ 2) ^ (-(N : ℝ) / 2) : ℝ) : ℂ) := by
  rw [wirtingerDeriv_one_add_norm_sq_rpow,
    Real.rpow_sub (by positivity : 0 < 1 + ‖ζ‖ ^ 2), Real.rpow_one]
  push_cast; ring

theorem conjWirtingerDeriv_coherentNormFactor (N : ℕ) (ζ : ℂ) :
    TauCeti.conjWirtingerDeriv (fun z : ℂ ↦ (((1 + ‖z‖ ^ 2) ^ (-(N : ℝ) / 2) : ℝ) : ℂ)) ζ 1 =
      (-((N : ℂ) / 2) * ζ / (1 + ‖ζ‖ ^ 2)) *
        (((1 + ‖ζ‖ ^ 2) ^ (-(N : ℝ) / 2) : ℝ) : ℂ) := by
  rw [TauCeti.conjWirtingerDeriv_ofReal_comp_apply, wirtingerDeriv_coherentNormFactor]
  simp only [map_mul, map_div₀, map_neg, map_natCast, map_ofNat, Complex.star_def,
    starRingEnd_self_apply, star_one_add_norm_sq, Complex.conj_ofReal]

private lemma coherentState_fun (N : ℕ) :
    coherentState N =
      fun z : ℂ ↦ (((1 + ‖z‖ ^ 2) ^ (-(N : ℝ) / 2) : ℝ) : ℂ) • unnormCoherentState N z :=
  funext (coherentState_def N)

theorem differentiableAt_coherentState (N : ℕ) (ζ : ℂ) :
    DifferentiableAt ℝ (coherentState N) ζ := by
  rw [coherentState_fun]
  exact (differentiableAt_coherentNormFactor N ζ).smul
    ((differentiableAt_unnormCoherentState N ζ).restrictScalars ℝ)

/-- Wirtinger derivative $\partial |\zeta\rangle / \partial \zeta =
\left(-\frac{j\zeta^*}{1 + |\zeta|^2} + \hat{J}_-\right)|\zeta\rangle$ (`RESUMBIT.tex`,
Appendix C, line 713). -/
theorem wirtingerDeriv_coherentState (N : ℕ) (ζ : ℂ) :
    TauCeti.wirtingerDeriv (coherentState N) ζ 1 =
      (-((N : ℂ) / 2) * star ζ / (1 + ‖ζ‖ ^ 2)) • coherentState N ζ +
        Jminus N (coherentState N ζ) := by
  rw [coherentState_fun,
    TauCeti.wirtingerDeriv_smul_apply (differentiableAt_coherentNormFactor N ζ)
      ((differentiableAt_unnormCoherentState N ζ).restrictScalars ℝ) 1,
    wirtingerDeriv_unnormCoherentState, wirtingerDeriv_coherentNormFactor, ← coherentState_fun,
    coherentState_def, map_smul, smul_smul, add_comm]

/-- Conjugate Wirtinger derivative $\partial |\zeta\rangle / \partial \zeta^* =
-\frac{j\zeta}{1 + |\zeta|^2}|\zeta\rangle$ (`RESUMBIT.tex`, Appendix C, line 712). -/
theorem conjWirtingerDeriv_coherentState (N : ℕ) (ζ : ℂ) :
    TauCeti.conjWirtingerDeriv (coherentState N) ζ 1 =
      (-((N : ℂ) / 2) * ζ / (1 + ‖ζ‖ ^ 2)) • coherentState N ζ := by
  rw [coherentState_fun,
    TauCeti.conjWirtingerDeriv_smul_apply (differentiableAt_coherentNormFactor N ζ)
      ((differentiableAt_unnormCoherentState N ζ).restrictScalars ℝ) 1,
    conjWirtingerDeriv_unnormCoherentState, conjWirtingerDeriv_coherentNormFactor, smul_zero,
    zero_add, ← coherentState_fun, coherentState_def, smul_smul]

theorem Jplus_coherentState (N : ℕ) (ζ : ℂ) :
    Jplus N (coherentState N ζ) =
      ((N : ℂ) * ζ) • coherentState N ζ - (ζ ^ 2) • Jminus N (coherentState N ζ) := by
  rw [coherentState_def]
  simp only [map_smul, Jplus_unnormCoherentState, wirtingerDeriv_unnormCoherentState,
    smul_sub, smul_smul]
  congr 1 <;> (congr 1; ring)

theorem Jz_coherentState (N : ℕ) (ζ : ℂ) :
    Jz N (coherentState N ζ) =
      ((N : ℂ) / 2) • coherentState N ζ - ζ • Jminus N (coherentState N ζ) := by
  rw [coherentState_def]
  simp only [map_smul, Jz_unnormCoherentState, wirtingerDeriv_unnormCoherentState,
    smul_sub, smul_smul]
  congr 1 <;> (congr 1; ring)

private lemma wirtingerDeriv_inner_fun {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {f g : ℂ → E} {ζ : ℂ} (hf : DifferentiableAt ℝ f ζ) (hg : DifferentiableAt ℝ g ζ) :
    TauCeti.wirtingerDeriv (fun z ↦ ⟪f z, g z⟫_ℂ) ζ 1 =
      ⟪f ζ, TauCeti.wirtingerDeriv g ζ 1⟫_ℂ + ⟪TauCeti.conjWirtingerDeriv f ζ 1, g ζ⟫_ℂ := by
  rw [TauCeti.wirtingerDeriv_apply, TauCeti.wirtingerDeriv_apply,
    TauCeti.conjWirtingerDeriv_apply, fderiv_inner_apply ℂ hf hg 1,
    fderiv_inner_apply ℂ hf hg (Complex.I • 1)]
  simp only [smul_eq_mul, inner_add_left, inner_sub_right, inner_smul_left, inner_smul_right,
    map_inv₀, map_ofNat, Complex.conj_I]
  ring

private lemma conjWirtingerDeriv_inner_fun {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {f g : ℂ → E} {ζ : ℂ}
    (hf : DifferentiableAt ℝ f ζ) (hg : DifferentiableAt ℝ g ζ) :
    TauCeti.conjWirtingerDeriv (fun z ↦ ⟪f z, g z⟫_ℂ) ζ 1 =
      ⟪f ζ, TauCeti.conjWirtingerDeriv g ζ 1⟫_ℂ + ⟪TauCeti.wirtingerDeriv f ζ 1, g ζ⟫_ℂ := by
  rw [TauCeti.conjWirtingerDeriv_apply, TauCeti.conjWirtingerDeriv_apply,
    TauCeti.wirtingerDeriv_apply, fderiv_inner_apply ℂ hf hg 1,
    fderiv_inner_apply ℂ hf hg (Complex.I • 1)]
  simp only [smul_eq_mul, inner_add_right, inner_sub_left, inner_smul_left, inner_smul_right,
    map_inv₀, map_ofNat, Complex.conj_I]
  ring

/-- Wirtinger derivative of the coherent bra $\partial \langle \zeta | / \partial \zeta =
-\frac{j \zeta^*}{1 + |\zeta|^2} \langle \zeta |$ (`RESUMBIT.tex`, Appendix C, line 688). -/
theorem wirtingerDeriv_inner_coherentState_left (N : ℕ) (v : SpinSpace N) (ζ : ℂ) :
    TauCeti.wirtingerDeriv (fun z ↦ ⟪coherentState N z, v⟫_ℂ) ζ 1 =
      -((N : ℂ) / 2) * star ζ / (1 + ‖ζ‖ ^ 2) * ⟪coherentState N ζ, v⟫_ℂ := by
  rw [wirtingerDeriv_inner_fun (differentiableAt_coherentState N ζ) (differentiableAt_const v),
    wirtingerDeriv_const, inner_zero_right, zero_add, conjWirtingerDeriv_coherentState,
    inner_smul_left]
  simp only [map_div₀, map_mul, map_neg, map_ofNat, Complex.conj_natCast, star_one_add_norm_sq]
  rw [← Complex.star_def]

/-- Conjugate Wirtinger derivative of the coherent bra
$\partial \langle \zeta | / \partial \zeta^* =
\langle \zeta | \left(-\frac{j\zeta}{1 + |\zeta|^2} + \hat{J}_+\right)$ (`RESUMBIT.tex`,
Appendix C, line 689). -/
theorem conjWirtingerDeriv_inner_coherentState_left (N : ℕ) (v : SpinSpace N) (ζ : ℂ) :
    TauCeti.conjWirtingerDeriv (fun z ↦ ⟪coherentState N z, v⟫_ℂ) ζ 1 =
      -((N : ℂ) / 2) * ζ / (1 + ‖ζ‖ ^ 2) * ⟪coherentState N ζ, v⟫_ℂ +
        ⟪coherentState N ζ, Jplus N v⟫_ℂ := by
  rw [conjWirtingerDeriv_inner_fun
      (differentiableAt_coherentState N ζ) (differentiableAt_const v),
    conjWirtingerDeriv_const, inner_zero_right, zero_add, wirtingerDeriv_coherentState,
    inner_add_left, inner_smul_left, ← Jplus_adjoint N, ContinuousLinearMap.adjoint_inner_left]
  simp only [map_div₀, map_mul, map_neg, map_ofNat, Complex.conj_natCast, starRingEnd_self_apply,
    star_one_add_norm_sq, Complex.star_def]

/-! ### 3. Coherent Expectation Values and Single-Spin Expectations -/

/-- Coherent-state expectation value $\langle \zeta | \hat{A} | \zeta \rangle$. -/
def coherentExp (N : ℕ) (A : SpinSpace N →L[ℂ] SpinSpace N) (ζ : ℂ) : ℂ :=
  ⟪coherentState N ζ, A (coherentState N ζ)⟫_ℂ

theorem coherentExp_def (N : ℕ) (A : SpinSpace N →L[ℂ] SpinSpace N) (ζ : ℂ) :
    coherentExp N A ζ = ⟪coherentState N ζ, A (coherentState N ζ)⟫_ℂ := by
  unfold coherentExp; rfl

@[simp] theorem coherentExp_apply (N : ℕ) (A : SpinSpace N →L[ℂ] SpinSpace N) (ζ : ℂ) :
    coherentExp N A ζ = ⟪coherentState N ζ, A (coherentState N ζ)⟫_ℂ :=
  coherentExp_def N A ζ

/-- Spherical-coordinate coherent-state expectation value
$\langle z, \phi | \hat{A} | z, \phi \rangle$. -/
def sphereCoherentExp (N : ℕ) (A : SpinSpace N →L[ℂ] SpinSpace N) (z φ : ℝ) : ℂ :=
  ⟪sphereCoherentState N z φ, A (sphereCoherentState N z φ)⟫_ℂ

theorem sphereCoherentExp_def (N : ℕ) (A : SpinSpace N →L[ℂ] SpinSpace N) (z φ : ℝ) :
    sphereCoherentExp N A z φ = ⟪sphereCoherentState N z φ, A (sphereCoherentState N z φ)⟫_ℂ := by
  unfold sphereCoherentExp; rfl

@[simp] theorem sphereCoherentExp_apply (N : ℕ) (A : SpinSpace N →L[ℂ] SpinSpace N) (z φ : ℝ) :
    sphereCoherentExp N A z φ = ⟪sphereCoherentState N z φ, A (sphereCoherentState N z φ)⟫_ℂ :=
  sphereCoherentExp_def N A z φ

theorem coherentExp_id (N : ℕ) (ζ : ℂ) :
    coherentExp N (ContinuousLinearMap.id ℂ (SpinSpace N)) ζ = 1 := by
  rw [coherentExp_apply, ContinuousLinearMap.id_apply, inner_coherentState_self]

theorem coherentExp_add (N : ℕ) (A B : SpinSpace N →L[ℂ] SpinSpace N) (ζ : ℂ) :
    coherentExp N (A + B) ζ = coherentExp N A ζ + coherentExp N B ζ := by simp [inner_add_right]

theorem coherentExp_sub (N : ℕ) (A B : SpinSpace N →L[ℂ] SpinSpace N) (ζ : ℂ) :
    coherentExp N (A - B) ζ = coherentExp N A ζ - coherentExp N B ζ := by simp [inner_sub_right]

theorem coherentExp_neg (N : ℕ) (A : SpinSpace N →L[ℂ] SpinSpace N) (ζ : ℂ) :
    coherentExp N (-A) ζ = -coherentExp N A ζ := by simp [inner_neg_right]

theorem coherentExp_smul (N : ℕ) (c : ℂ) (A : SpinSpace N →L[ℂ] SpinSpace N) (ζ : ℂ) :
    coherentExp N (c • A) ζ = c * coherentExp N A ζ := by simp [inner_smul_right]

theorem coherentExp_adjoint_eq_star (N : ℕ) (A : SpinSpace N →L[ℂ] SpinSpace N) (ζ : ℂ) :
    coherentExp N A.adjoint ζ = star (coherentExp N A ζ) := by
  rw [coherentExp_apply, coherentExp_apply, ContinuousLinearMap.adjoint_inner_right,
    ← starRingEnd_apply, inner_conj_symm]

theorem coherentExp_im_eq_zero_of_adjoint_eq {N : ℕ} {A : SpinSpace N →L[ℂ] SpinSpace N}
    (hA : A.adjoint = A) (ζ : ℂ) : (coherentExp N A ζ).im = 0 := by
  have h := coherentExp_adjoint_eq_star N A ζ; rw [hA] at h
  have him := congrArg Complex.im h.symm; simp only [Complex.star_def, Complex.conj_im] at him
  linarith

theorem differentiableAt_coherentExp (N : ℕ) (A : SpinSpace N →L[ℂ] SpinSpace N) (ζ : ℂ) :
    DifferentiableAt ℝ (coherentExp N A) ζ := by
  rw [show coherentExp N A = fun z ↦ ⟪coherentState N z, A (coherentState N z)⟫_ℂ from
    funext (coherentExp_apply N A)]
  exact (differentiableAt_coherentState N ζ).inner ℂ
    ((A.restrictScalars ℝ).differentiableAt.comp ζ (differentiableAt_coherentState N ζ))

theorem sphereCoherentExp_id (N : ℕ) {z : ℝ} (hz : z ∈ Set.Icc (-1 : ℝ) 1) (φ : ℝ) :
    sphereCoherentExp N (ContinuousLinearMap.id ℂ (SpinSpace N)) z φ = 1 := by
  rw [sphereCoherentExp_apply, ContinuousLinearMap.id_apply,
    inner_sphereCoherentState_self N hz φ]

theorem sphereCoherentExp_add (N : ℕ) (A B : SpinSpace N →L[ℂ] SpinSpace N) (z φ : ℝ) :
    sphereCoherentExp N (A + B) z φ = sphereCoherentExp N A z φ + sphereCoherentExp N B z φ := by
  simp [inner_add_right]

theorem sphereCoherentExp_sub (N : ℕ) (A B : SpinSpace N →L[ℂ] SpinSpace N) (z φ : ℝ) :
    sphereCoherentExp N (A - B) z φ = sphereCoherentExp N A z φ - sphereCoherentExp N B z φ := by
  simp [inner_sub_right]

theorem sphereCoherentExp_neg (N : ℕ) (A : SpinSpace N →L[ℂ] SpinSpace N) (z φ : ℝ) :
    sphereCoherentExp N (-A) z φ = -sphereCoherentExp N A z φ := by simp [inner_neg_right]

theorem sphereCoherentExp_smul (N : ℕ) (c : ℂ) (A : SpinSpace N →L[ℂ] SpinSpace N) (z φ : ℝ) :
    sphereCoherentExp N (c • A) z φ = c * sphereCoherentExp N A z φ := by simp [inner_smul_right]

theorem sphereCoherentExp_im_eq_zero_of_adjoint_eq {N : ℕ} {A : SpinSpace N →L[ℂ] SpinSpace N}
    (hA : A.adjoint = A) (z φ : ℝ) : (sphereCoherentExp N A z φ).im = 0 := by
  have h : sphereCoherentExp N A.adjoint z φ = star (sphereCoherentExp N A z φ) := by
    rw [sphereCoherentExp_apply, sphereCoherentExp_apply,
      ContinuousLinearMap.adjoint_inner_right, ← starRingEnd_apply, inner_conj_symm]
  rw [hA] at h
  have him := congrArg Complex.im h.symm; simp only [Complex.star_def, Complex.conj_im] at him
  linarith

private lemma fderiv_comp_coherentState (N : ℕ) (A : SpinSpace N →L[ℂ] SpinSpace N) (ζ : ℂ) :
    DifferentiableAt ℝ (fun z ↦ A (coherentState N z)) ζ ∧
      fderiv ℝ (fun z ↦ A (coherentState N z)) ζ =
        (A.restrictScalars ℝ).comp (fderiv ℝ (coherentState N) ζ) :=
  ⟨(A.restrictScalars ℝ).differentiableAt.comp ζ (differentiableAt_coherentState N ζ),
    ((A.restrictScalars ℝ).hasFDerivAt.comp ζ
      (differentiableAt_coherentState N ζ).hasFDerivAt).fderiv⟩

private lemma wirtingerDeriv_coherentExp_eq (N : ℕ) (A : SpinSpace N →L[ℂ] SpinSpace N) (ζ : ℂ) :
    TauCeti.wirtingerDeriv (coherentExp N A) ζ 1 =
      coherentExp N (A ∘L Jminus N) ζ -
        ((N : ℂ) * star ζ / (1 + ‖ζ‖ ^ 2)) * coherentExp N A ζ := by
  obtain ⟨hdiffA, hcomp⟩ := fderiv_comp_coherentState N A ζ
  have hwA : TauCeti.wirtingerDeriv (fun z ↦ A (coherentState N z)) ζ 1 =
      A (TauCeti.wirtingerDeriv (coherentState N) ζ 1) := by
    rw [TauCeti.wirtingerDeriv_apply, TauCeti.wirtingerDeriv_apply, hcomp]; simp
  rw [show coherentExp N A = fun z ↦ ⟪coherentState N z, A (coherentState N z)⟫_ℂ from
      funext (coherentExp_apply N A),
    wirtingerDeriv_inner_fun (differentiableAt_coherentState N ζ) hdiffA, hwA,
    wirtingerDeriv_coherentState, conjWirtingerDeriv_coherentState, map_add, map_smul,
    inner_add_right, inner_smul_right, inner_smul_left]
  simp only [map_div₀, map_mul, map_neg, map_ofNat, Complex.conj_natCast, star_one_add_norm_sq,
    coherentExp_apply, ContinuousLinearMap.comp_apply]
  rw [← Complex.star_def]; ring

private lemma conjWirtingerDeriv_coherentExp_eq (N : ℕ)
    (A : SpinSpace N →L[ℂ] SpinSpace N) (ζ : ℂ) :
    TauCeti.conjWirtingerDeriv (coherentExp N A) ζ 1 =
      coherentExp N (Jplus N ∘L A) ζ -
        ((N : ℂ) * ζ / (1 + ‖ζ‖ ^ 2)) * coherentExp N A ζ := by
  obtain ⟨hdiffA, hcomp⟩ := fderiv_comp_coherentState N A ζ
  have hcA : TauCeti.conjWirtingerDeriv (fun z ↦ A (coherentState N z)) ζ 1 =
      A (TauCeti.conjWirtingerDeriv (coherentState N) ζ 1) := by
    rw [TauCeti.conjWirtingerDeriv_apply, TauCeti.conjWirtingerDeriv_apply, hcomp]; simp
  rw [show coherentExp N A = fun z ↦ ⟪coherentState N z, A (coherentState N z)⟫_ℂ from
      funext (coherentExp_apply N A),
    conjWirtingerDeriv_inner_fun (differentiableAt_coherentState N ζ) hdiffA, hcA,
    conjWirtingerDeriv_coherentState, wirtingerDeriv_coherentState, map_smul, inner_smul_right,
    inner_add_left, inner_smul_left, ← Jplus_adjoint N, ContinuousLinearMap.adjoint_inner_left]
  simp only [map_div₀, map_mul, map_neg, map_ofNat, Complex.conj_natCast, star_one_add_norm_sq,
    coherentExp_apply, ContinuousLinearMap.comp_apply]
  rw [← Complex.star_def, star_star]; ring

/-- Coherent expectation value $\langle \zeta | \hat{J}_- | \zeta \rangle =
\frac{2j \zeta^*}{1 + |\zeta|^2}$ (`RESUMBIT.tex`, Appendix B, line 631). -/
theorem coherentExp_Jminus (N : ℕ) (ζ : ℂ) :
    coherentExp N (Jminus N) ζ = (N : ℂ) * star ζ / (1 + ‖ζ‖ ^ 2) := by
  have h := wirtingerDeriv_coherentExp_eq N (ContinuousLinearMap.id ℂ (SpinSpace N)) ζ
  rw [show coherentExp N (ContinuousLinearMap.id ℂ (SpinSpace N)) = fun _ ↦ (1 : ℂ) from
    funext (coherentExp_id N), wirtingerDeriv_const, ContinuousLinearMap.id_comp] at h
  simpa using (sub_eq_zero.mp h.symm)

/-- Coherent expectation value $\langle \zeta | \hat{J}_+ | \zeta \rangle =
\frac{2j \zeta}{1 + |\zeta|^2}$ (`RESUMBIT.tex`, Appendix B, line 636). -/
theorem coherentExp_Jplus (N : ℕ) (ζ : ℂ) :
    coherentExp N (Jplus N) ζ = (N : ℂ) * ζ / (1 + ‖ζ‖ ^ 2) := by
  rw [← Jminus_adjoint N, coherentExp_adjoint_eq_star, coherentExp_Jminus]
  simp only [Complex.star_def, map_div₀, map_mul, map_natCast, starRingEnd_self_apply,
    star_one_add_norm_sq]

/-- Coherent expectation value $\langle \zeta | \hat{J}_z | \zeta \rangle =
j \frac{1 - |\zeta|^2}{1 + |\zeta|^2}$ (`RESUMBIT.tex`, line 124 `\label{Jminusexp}`;
Appendix B, line 641). -/
theorem coherentExp_Jz (N : ℕ) (ζ : ℂ) :
    coherentExp N (Jz N) ζ = ((N : ℂ) / 2) * (1 - ‖ζ‖ ^ 2) / (1 + ‖ζ‖ ^ 2) := by
  rw [coherentExp_apply, Jz_coherentState, inner_sub_right, inner_smul_right, inner_smul_right,
    inner_coherentState_self, ← coherentExp_apply, coherentExp_Jminus, mul_one]
  field_simp [one_add_norm_sq_ne_zero ζ]; rw [ofReal_norm_sq]; ring

/-- Coherent expectation value $\langle \zeta | \hat{J}_x | \zeta \rangle =
\frac{j (\zeta + \zeta^*)}{1 + |\zeta|^2}$ (`RESUMBIT.tex`, line 122; Appendix B, line 655). -/
theorem coherentExp_Jx (N : ℕ) (ζ : ℂ) :
    coherentExp N (Jx N) ζ = ((N : ℂ) / 2) * (ζ + star ζ) / (1 + ‖ζ‖ ^ 2) := by
  rw [Jx_eq, coherentExp_smul, coherentExp_add, coherentExp_Jplus, coherentExp_Jminus]; ring

/-- Coherent expectation value $\langle \zeta | \hat{J}_y | \zeta \rangle =
\frac{j (\zeta - \zeta^*)}{\mathrm{i}(1 + |\zeta|^2)}$ (`RESUMBIT.tex`, line 123; Appendix B,
line 656). -/
theorem coherentExp_Jy (N : ℕ) (ζ : ℂ) :
    coherentExp N (Jy N) ζ = ((N : ℂ) / 2) * (ζ - star ζ) / (Complex.I * (1 + ‖ζ‖ ^ 2)) := by
  rw [Jy_eq, coherentExp_smul, coherentExp_sub, coherentExp_Jplus, coherentExp_Jminus]
  field_simp [Complex.I_ne_zero, one_add_norm_sq_ne_zero ζ]

private lemma sphereCoherentExp_neg_one_eval (N : ℕ) (A : SpinSpace N →L[ℂ] SpinSpace N)
    (φ : ℝ) :
    sphereCoherentExp N A (-1) φ =
      ⟪spinBasis N ⟨N, Nat.lt_succ_self N⟩, A (spinBasis N ⟨N, Nat.lt_succ_self N⟩)⟫_ℂ := by
  have hnorm1 : Complex.normSq (Complex.exp (Complex.I * (φ : ℂ) * (N : ℂ))) = 1 := by
    rw [Complex.normSq_eq_norm_sq, show Complex.I * (φ : ℂ) * (N : ℂ) =
      ((φ * (N : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_pow]
  rw [sphereCoherentExp_apply, sphereCoherentState_neg_one, inner_smul_left, map_smul,
    inner_smul_right, ← mul_assoc, ← Complex.normSq_eq_conj_mul_self, hnorm1,
    Complex.ofReal_one, one_mul]

private lemma sphereCoherentExp_of_Ioc (N : ℕ) (A : SpinSpace N →L[ℂ] SpinSpace N)
    {z : ℝ} (hz : z ∈ Set.Ioc (-1 : ℝ) 1) (φ : ℝ) :
    sphereCoherentExp N A z φ =
      coherentExp N A (((Real.sqrt ((1 - z) / (1 + z)) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (φ : ℂ))) := by
  rw [sphereCoherentExp_apply, sphereCoherentState_eq_coherentState N hz φ, coherentExp_apply]

private lemma sphere_coord_identities {z : ℝ} (hz : z ∈ Set.Ioc (-1 : ℝ) 1) (φ : ℝ) :
    let r : ℝ := Real.sqrt ((1 - z) / (1 + z))
    let ζ : ℂ := (r : ℂ) * Complex.exp (Complex.I * (φ : ℂ))
    ‖ζ‖ ^ 2 = (1 - z) / (1 + z) ∧
      r * (1 + z) = Real.sqrt (1 - z ^ 2) ∧
      ζ + star ζ = ((2 * r * Real.cos φ : ℝ) : ℂ) ∧
      ζ - star ζ = Complex.I * ((2 * r * Real.sin φ : ℝ) : ℂ) := by
  intro r ζ
  have hz1 : 0 < 1 + z := by linarith [hz.1]
  have hz2 : 0 ≤ 1 - z := by linarith [hz.2]
  have hnorm : ‖ζ‖ = r := by
    simp only [ζ, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_exp_I_mul_ofReal, mul_one]
    exact abs_of_nonneg (Real.sqrt_nonneg _)
  have h0 : ‖ζ‖ ^ 2 = (1 - z) / (1 + z) := by rw [hnorm, Real.sq_sqrt (div_nonneg hz2 hz1.le)]
  have h2 : r * (1 + z) = Real.sqrt (1 - z ^ 2) := by
    rw [show r * (1 + z) = Real.sqrt ((1 - z) / (1 + z) * (1 + z) ^ 2) from by
      rw [Real.sqrt_mul (div_nonneg hz2 hz1.le), Real.sqrt_sq hz1.le]]
    congr 1; field_simp [hz1.ne']; ring
  have hstar : star ζ = (r : ℂ) * Complex.exp ((-φ : ℝ) * Complex.I) := by
    simp only [ζ, star_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj]
    simp [mul_comm]
  have hexp : ∀ ψ : ℝ, Complex.exp ((ψ : ℂ) * Complex.I) =
      ((Real.cos ψ : ℝ) : ℂ) + ((Real.sin ψ : ℝ) : ℂ) * Complex.I := fun ψ ↦ by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  refine ⟨h0, h2, ?_, ?_⟩ <;>
    (dsimp only [ζ]; rw [hstar, show Complex.I * (φ : ℂ) = (φ : ℂ) * Complex.I by ring,
      hexp φ, hexp (-φ), Real.cos_neg, Real.sin_neg]; push_cast; ring)

/-- Spherical expectation value $\langle z, \phi | \hat{J}_x | z, \phi \rangle =
j \sqrt{1 - z^2} \cos\phi$ for all $z \in [-1, 1]$ (`RESUMBIT.tex`, line 122). -/
theorem sphereCoherentExp_Jx (N : ℕ) {z : ℝ} (hz : z ∈ Set.Icc (-1 : ℝ) 1) (φ : ℝ) :
    sphereCoherentExp N (Jx N) z φ =
      ((spinVal N * Real.sqrt (1 - z ^ 2) * Real.cos φ : ℝ) : ℂ) := by
  rcases eq_or_lt_of_le hz.1 with rfl | hz_gt
  · rw [sphereCoherentExp_neg_one_eval, Jx_eq, smul_apply, add_apply, Jminus_spinBasis_last,
      add_zero, inner_smul_right, ← ContinuousLinearMap.adjoint_inner_left, Jplus_adjoint,
      Jminus_spinBasis_last, inner_zero_left, mul_zero]; simp
  · have hz1 : 1 + z ≠ 0 := by linarith [hz_gt]
    obtain ⟨h0, h2, h3, _⟩ := sphere_coord_identities ⟨hz_gt, hz.2⟩ φ
    rw [sphereCoherentExp_of_Ioc N (Jx N) ⟨hz_gt, hz.2⟩ φ, coherentExp_Jx,
      show (‖_‖ : ℂ) ^ 2 = (((1 - z) / (1 + z) : ℝ) : ℂ) from by exact_mod_cast h0,
      h3, spinVal_apply]
    have hreal : (N : ℝ) / 2 * (2 * Real.sqrt ((1 - z) / (1 + z)) * Real.cos φ) /
        (1 + (1 - z) / (1 + z)) = (N : ℝ) / 2 * Real.sqrt (1 - z ^ 2) * Real.cos φ := by
      rw [← h2]; field_simp [hz1]; ring
    have hC := congrArg ((↑) : ℝ → ℂ) hreal
    simpa only [Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_one,
      Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_ofNat] using hC

/-- Spherical expectation value $\langle z, \phi | \hat{J}_y | z, \phi \rangle =
j \sqrt{1 - z^2} \sin\phi$ for all $z \in [-1, 1]$ (`RESUMBIT.tex`, line 123). -/
theorem sphereCoherentExp_Jy (N : ℕ) {z : ℝ} (hz : z ∈ Set.Icc (-1 : ℝ) 1) (φ : ℝ) :
    sphereCoherentExp N (Jy N) z φ =
      ((spinVal N * Real.sqrt (1 - z ^ 2) * Real.sin φ : ℝ) : ℂ) := by
  rcases eq_or_lt_of_le hz.1 with rfl | hz_gt
  · rw [sphereCoherentExp_neg_one_eval, Jy_eq, smul_apply, sub_apply, Jminus_spinBasis_last,
      sub_zero, inner_smul_right, ← ContinuousLinearMap.adjoint_inner_left, Jplus_adjoint,
      Jminus_spinBasis_last, inner_zero_left, mul_zero]; simp
  · have hz1 : 1 + z ≠ 0 := by linarith [hz_gt]
    obtain ⟨h0, h2, _, h4⟩ := sphere_coord_identities ⟨hz_gt, hz.2⟩ φ
    rw [sphereCoherentExp_of_Ioc N (Jy N) ⟨hz_gt, hz.2⟩ φ, coherentExp_Jy,
      show (‖_‖ : ℂ) ^ 2 = (((1 - z) / (1 + z) : ℝ) : ℂ) from by exact_mod_cast h0,
      h4, spinVal_apply, mul_left_comm ((N : ℂ) / 2) Complex.I _,
      mul_div_mul_left _ _ Complex.I_ne_zero]
    have hreal : (N : ℝ) / 2 * (2 * Real.sqrt ((1 - z) / (1 + z)) * Real.sin φ) /
        (1 + (1 - z) / (1 + z)) = (N : ℝ) / 2 * Real.sqrt (1 - z ^ 2) * Real.sin φ := by
      rw [← h2]; field_simp [hz1]; ring
    have hC := congrArg ((↑) : ℝ → ℂ) hreal
    simpa only [Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_one,
      Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_ofNat] using hC

/-- Spherical expectation value $\langle z, \phi | \hat{J}_z | z, \phi \rangle = j z$
for all $z \in [-1, 1]$ (`RESUMBIT.tex`, line 124). -/
theorem sphereCoherentExp_Jz (N : ℕ) {z : ℝ} (hz : z ∈ Set.Icc (-1 : ℝ) 1) (φ : ℝ) :
    sphereCoherentExp N (Jz N) z φ = ((spinVal N * z : ℝ) : ℂ) := by
  rcases eq_or_lt_of_le hz.1 with rfl | hz_gt
  · rw [sphereCoherentExp_neg_one_eval, Jz_spinBasis, inner_smul_right,
      orthonormal_iff_ite.mp (spinBasis N).orthonormal,
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), mul_one, spinM_apply, spinVal_apply]
    push_cast; ring
  · have hz1 : 1 + z ≠ 0 := by linarith [hz_gt]
    obtain ⟨h0, _, _, _⟩ := sphere_coord_identities ⟨hz_gt, hz.2⟩ φ
    rw [sphereCoherentExp_of_Ioc N (Jz N) ⟨hz_gt, hz.2⟩ φ, coherentExp_Jz,
      show (‖_‖ : ℂ) ^ 2 = (((1 - z) / (1 + z) : ℝ) : ℂ) from by exact_mod_cast h0,
      spinVal_apply]
    have hreal : (N : ℝ) / 2 * (1 - (1 - z) / (1 + z)) / (1 + (1 - z) / (1 + z)) =
        (N : ℝ) / 2 * z := by field_simp [hz1]; ring
    have hC := congrArg ((↑) : ℝ → ℂ) hreal
    simpa only [Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_one,
      Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_ofNat] using hC

/-- Bloch-sphere normalization $(\langle \hat{J}_x \rangle / j)^2 +
(\langle \hat{J}_y \rangle / j)^2 + (\langle \hat{J}_z \rangle / j)^2 = 1$ (`RESUMBIT.tex`,
lines 122–130). -/
theorem coherentExp_bloch_norm {N : ℕ} (hN : 1 ≤ N) (ζ : ℂ) :
    (coherentExp N (Jx N) ζ / (spinVal N : ℂ)) ^ 2 +
        (coherentExp N (Jy N) ζ / (spinVal N : ℂ)) ^ 2 +
        (coherentExp N (Jz N) ζ / (spinVal N : ℂ)) ^ 2 = 1 := by
  rw [coherentExp_Jx, coherentExp_Jy, coherentExp_Jz, spinVal_apply]
  push_cast
  field_simp [Nat.cast_ne_zero.mpr (by omega : N ≠ 0), one_add_norm_sq_ne_zero ζ,
    Complex.I_ne_zero]
  rw [show (Complex.I ^ 2 : ℂ) = -1 from Complex.I_sq, ofReal_norm_sq]; ring

/-- Spherical Bloch-sphere normalization $x^2 + y^2 + z^2 = 1$ for $z \in [-1, 1]$
(`RESUMBIT.tex`, lines 122–130). -/
theorem sphereCoherentExp_bloch_norm {N : ℕ} (hN : 1 ≤ N) {z : ℝ} (hz : z ∈ Set.Icc (-1 : ℝ) 1)
    (φ : ℝ) :
    (sphereCoherentExp N (Jx N) z φ / (spinVal N : ℂ)) ^ 2 +
        (sphereCoherentExp N (Jy N) z φ / (spinVal N : ℂ)) ^ 2 +
        (sphereCoherentExp N (Jz N) z φ / (spinVal N : ℂ)) ^ 2 = 1 := by
  have hj : spinVal N ≠ 0 := by
    rw [spinVal_apply]
    exact div_ne_zero (Nat.cast_ne_zero.mpr (by omega)) two_ne_zero
  rw [sphereCoherentExp_Jx N hz φ, sphereCoherentExp_Jy N hz φ, sphereCoherentExp_Jz N hz φ]
  have hreal : (spinVal N * Real.sqrt (1 - z ^ 2) * Real.cos φ / spinVal N) ^ 2 +
      (spinVal N * Real.sqrt (1 - z ^ 2) * Real.sin φ / spinVal N) ^ 2 +
      (spinVal N * z / spinVal N) ^ 2 = 1 := by
    field_simp [hj]
    rw [Real.sq_sqrt (by nlinarith [hz.1, hz.2]), Real.cos_sq_add_sin_sq]; ring
  exact_mod_cast hreal

/-! ### 4. Repaired Product Expectation Rules, Counterexample, and Quadratic Expectations -/

private lemma inv_one_add_norm_sq_eq :
    (fun z : ℂ ↦ (1 + (‖z‖ : ℂ) ^ 2)⁻¹) =
      fun z : ℂ ↦ (((1 + ‖z‖ ^ 2) ^ (-1 : ℝ) : ℝ) : ℂ) :=
  funext fun z ↦ by rw [Real.rpow_neg_one]; push_cast; rfl

private lemma wirtingerDeriv_inv_one_add_norm_sq (ζ : ℂ) :
    TauCeti.wirtingerDeriv (fun z : ℂ ↦ (1 + (‖z‖ : ℂ) ^ 2)⁻¹) ζ 1 =
      -(star ζ) / (1 + (‖ζ‖ : ℂ) ^ 2) ^ 2 := by
  rw [inv_one_add_norm_sq_eq, wirtingerDeriv_one_add_norm_sq_rpow,
    show (-1 : ℝ) - 1 = -(2 : ℕ) by norm_num,
    Real.rpow_neg (by positivity : 0 ≤ 1 + ‖ζ‖ ^ 2), Real.rpow_natCast]
  push_cast; ring

private lemma conjWirtingerDeriv_inv_one_add_norm_sq (ζ : ℂ) :
    TauCeti.conjWirtingerDeriv (fun z : ℂ ↦ (1 + (‖z‖ : ℂ) ^ 2)⁻¹) ζ 1 =
      -ζ / (1 + (‖ζ‖ : ℂ) ^ 2) ^ 2 := by
  rw [inv_one_add_norm_sq_eq, conjWirtingerDeriv_one_add_norm_sq_rpow,
    show (-1 : ℝ) - 1 = -(2 : ℕ) by norm_num,
    Real.rpow_neg (by positivity : 0 ≤ 1 + ‖ζ‖ ^ 2), Real.rpow_natCast]
  push_cast; ring

private lemma differentiableAt_inv_one_add_norm_sq (ζ : ℂ) :
    DifferentiableAt ℝ (fun z : ℂ ↦ (1 + (‖z‖ : ℂ) ^ 2)⁻¹) ζ := by
  rw [inv_one_add_norm_sq_eq]; exact (hasFDerivAt_one_add_norm_sq_rpow (-1) ζ).differentiableAt

private lemma wirtingerDeriv_star_fun {f : ℂ → ℂ} {ζ : ℂ} (hf : DifferentiableAt ℝ f ζ) :
    TauCeti.wirtingerDeriv (fun z ↦ star (f z)) ζ 1 =
      star (TauCeti.conjWirtingerDeriv f ζ 1) := by
  have hstar : fderiv ℝ (fun z ↦ star (f z)) ζ =
      Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ f ζ) :=
    (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp ζ hf.hasFDerivAt).fderiv
  rw [TauCeti.wirtingerDeriv_apply, TauCeti.conjWirtingerDeriv_apply, hstar]
  apply Complex.ext <;> (simp; ring)

private lemma conjWirtingerDeriv_star_fun {f : ℂ → ℂ} {ζ : ℂ} (hf : DifferentiableAt ℝ f ζ) :
    TauCeti.conjWirtingerDeriv (fun z ↦ star (f z)) ζ 1 =
      star (TauCeti.wirtingerDeriv f ζ 1) := by
  have hstar : fderiv ℝ (fun z ↦ star (f z)) ζ =
      Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ f ζ) :=
    (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp ζ hf.hasFDerivAt).fderiv
  rw [TauCeti.conjWirtingerDeriv_apply, TauCeti.wirtingerDeriv_apply, hstar]
  apply Complex.ext <;> simp

private lemma wirtingerDeriv_coherentExp_Jplus (N : ℕ) (ζ : ℂ) :
    TauCeti.wirtingerDeriv (coherentExp N (Jplus N)) ζ 1 = (N : ℂ) / (1 + ‖ζ‖ ^ 2) ^ 2 := by
  have hfun : coherentExp N (Jplus N) = fun z : ℂ ↦ ((N : ℂ) * z) * (1 + (‖z‖ : ℂ) ^ 2)⁻¹ :=
    funext fun z ↦ by rw [coherentExp_Jplus, div_eq_mul_inv]
  have hd1 : DifferentiableAt ℂ (fun z : ℂ ↦ (N : ℂ) * z) ζ :=
    ((hasDerivAt_id' ζ).const_mul (N : ℂ)).differentiableAt
  have hmul := TauCeti.wirtingerDeriv_smul_apply (hd1.restrictScalars ℝ)
    (differentiableAt_inv_one_add_norm_sq ζ) (1 : ℂ)
  have hw1 : TauCeti.wirtingerDeriv (fun z : ℂ ↦ (N : ℂ) * z) ζ 1 = (N : ℂ) := by
    rw [hd1.wirtingerDeriv_eq_fderiv, ((hasDerivAt_id' ζ).const_mul (N : ℂ)).hasFDerivAt.fderiv,
      ContinuousLinearMap.toSpanSingleton_apply, one_smul, mul_one]
  rw [hfun]; simp only [smul_eq_mul] at hmul
  rw [hmul, hw1, wirtingerDeriv_inv_one_add_norm_sq]
  field_simp [one_add_norm_sq_ne_zero ζ]; rw [ofReal_norm_sq]; ring

private lemma conjWirtingerDeriv_coherentExp_Jplus (N : ℕ) (ζ : ℂ) :
    TauCeti.conjWirtingerDeriv (coherentExp N (Jplus N)) ζ 1 =
      -(N : ℂ) * ζ ^ 2 / (1 + ‖ζ‖ ^ 2) ^ 2 := by
  have hfun : coherentExp N (Jplus N) = fun z : ℂ ↦ ((N : ℂ) * z) * (1 + (‖z‖ : ℂ) ^ 2)⁻¹ :=
    funext fun z ↦ by rw [coherentExp_Jplus, div_eq_mul_inv]
  have hd1 : DifferentiableAt ℂ (fun z : ℂ ↦ (N : ℂ) * z) ζ :=
    ((hasDerivAt_id' ζ).const_mul (N : ℂ)).differentiableAt
  have hmul := TauCeti.conjWirtingerDeriv_smul_apply (hd1.restrictScalars ℝ)
    (differentiableAt_inv_one_add_norm_sq ζ) (1 : ℂ)
  rw [hfun]; simp only [smul_eq_mul] at hmul
  rw [hmul, hd1.conjWirtingerDeriv_eq_zero, zero_apply, conjWirtingerDeriv_inv_one_add_norm_sq]
  ring

private lemma wirtingerDeriv_coherentExp_Jminus (N : ℕ) (ζ : ℂ) :
    TauCeti.wirtingerDeriv (coherentExp N (Jminus N)) ζ 1 =
      -(N : ℂ) * (star ζ) ^ 2 / (1 + ‖ζ‖ ^ 2) ^ 2 := by
  rw [show coherentExp N (Jminus N) = fun z : ℂ ↦ star (coherentExp N (Jplus N) z) from
    funext fun z ↦ by rw [← Jplus_adjoint N, coherentExp_adjoint_eq_star],
    wirtingerDeriv_star_fun (differentiableAt_coherentExp N (Jplus N) ζ),
    conjWirtingerDeriv_coherentExp_Jplus]
  simp only [Complex.star_def, map_div₀, map_mul, map_neg, map_pow, map_natCast,
    star_one_add_norm_sq]

private lemma conjWirtingerDeriv_coherentExp_Jminus (N : ℕ) (ζ : ℂ) :
    TauCeti.conjWirtingerDeriv (coherentExp N (Jminus N)) ζ 1 =
      (N : ℂ) / (1 + ‖ζ‖ ^ 2) ^ 2 := by
  rw [show coherentExp N (Jminus N) = fun z : ℂ ↦ star (coherentExp N (Jplus N) z) from
    funext fun z ↦ by rw [← Jplus_adjoint N, coherentExp_adjoint_eq_star],
    conjWirtingerDeriv_star_fun (differentiableAt_coherentExp N (Jplus N) ζ),
    wirtingerDeriv_coherentExp_Jplus]
  simp only [Complex.star_def, map_div₀, map_pow, map_natCast, star_one_add_norm_sq]

private lemma wirtingerDeriv_coherentExp_Jz (N : ℕ) (ζ : ℂ) :
    TauCeti.wirtingerDeriv (coherentExp N (Jz N)) ζ 1 =
      -(N : ℂ) * star ζ / (1 + ‖ζ‖ ^ 2) ^ 2 := by
  have hfun : coherentExp N (Jz N) =
      (fun z : ℂ ↦ (N : ℂ) * (1 + (‖z‖ : ℂ) ^ 2)⁻¹) - fun _ ↦ ((N : ℂ) / 2) :=
    funext fun z ↦ by
      rw [Pi.sub_apply, coherentExp_Jz]; field_simp [one_add_norm_sq_ne_zero z]; ring
  have h1 : DifferentiableAt ℝ (fun z : ℂ ↦ (N : ℂ) * (1 + (‖z‖ : ℂ) ^ 2)⁻¹) ζ :=
    ((differentiableAt_inv_one_add_norm_sq ζ).const_mul (N : ℂ)).restrictScalars ℝ
  have hsmul := TauCeti.wirtingerDeriv_smul_apply (differentiableAt_const (N : ℂ))
    (differentiableAt_inv_one_add_norm_sq ζ) 1
  rw [hfun, TauCeti.wirtingerDeriv_sub h1 (differentiableAt_const ((N : ℂ) / 2)), sub_apply,
    wirtingerDeriv_const, sub_zero]
  simpa [wirtingerDeriv_const (N : ℂ) ζ, smul_eq_mul, wirtingerDeriv_inv_one_add_norm_sq,
    mul_div_assoc', mul_neg] using hsmul

private lemma conjWirtingerDeriv_coherentExp_Jz (N : ℕ) (ζ : ℂ) :
    TauCeti.conjWirtingerDeriv (coherentExp N (Jz N)) ζ 1 =
      -(N : ℂ) * ζ / (1 + ‖ζ‖ ^ 2) ^ 2 := by
  have hreal : coherentExp N (Jz N) = fun z : ℂ ↦ (((coherentExp N (Jz N) z).re : ℝ) : ℂ) :=
    funext fun z ↦ Complex.ext rfl (by
      simp only [Complex.ofReal_im]; exact coherentExp_im_eq_zero_of_adjoint_eq (Jz_adjoint N) z)
  rw [hreal, TauCeti.conjWirtingerDeriv_ofReal_comp_apply, ← hreal, wirtingerDeriv_coherentExp_Jz]
  simp only [Complex.star_def, map_div₀, map_mul, map_neg, map_pow, map_natCast,
    starRingEnd_self_apply, star_one_add_norm_sq]

private lemma wirtingerDeriv_coherentExp_add (N : ℕ) (A B : SpinSpace N →L[ℂ] SpinSpace N)
    (ζ : ℂ) :
    TauCeti.wirtingerDeriv (coherentExp N (A + B)) ζ 1 =
      TauCeti.wirtingerDeriv (coherentExp N A) ζ 1 +
        TauCeti.wirtingerDeriv (coherentExp N B) ζ 1 := by
  rw [show coherentExp N (A + B) = coherentExp N A + coherentExp N B from
    funext (coherentExp_add N A B), TauCeti.wirtingerDeriv_add
      (differentiableAt_coherentExp N A ζ) (differentiableAt_coherentExp N B ζ), add_apply]

private lemma wirtingerDeriv_coherentExp_sub (N : ℕ) (A B : SpinSpace N →L[ℂ] SpinSpace N)
    (ζ : ℂ) :
    TauCeti.wirtingerDeriv (coherentExp N (A - B)) ζ 1 =
      TauCeti.wirtingerDeriv (coherentExp N A) ζ 1 -
        TauCeti.wirtingerDeriv (coherentExp N B) ζ 1 := by
  rw [show coherentExp N (A - B) = coherentExp N A - coherentExp N B from
    funext (coherentExp_sub N A B), TauCeti.wirtingerDeriv_sub
      (differentiableAt_coherentExp N A ζ) (differentiableAt_coherentExp N B ζ), sub_apply]

private lemma wirtingerDeriv_coherentExp_smul (N : ℕ) (c : ℂ) (A : SpinSpace N →L[ℂ] SpinSpace N)
    (ζ : ℂ) :
    TauCeti.wirtingerDeriv (coherentExp N (c • A)) ζ 1 =
      c * TauCeti.wirtingerDeriv (coherentExp N A) ζ 1 := by
  rw [show coherentExp N (c • A) = fun z ↦ c * coherentExp N A z from
    funext (coherentExp_smul N c A)]
  simpa [wirtingerDeriv_const c ζ, smul_eq_mul] using
    TauCeti.wirtingerDeriv_smul_apply (differentiableAt_const c)
      (differentiableAt_coherentExp N A ζ) 1

private lemma conjWirtingerDeriv_coherentExp_add (N : ℕ) (A B : SpinSpace N →L[ℂ] SpinSpace N)
    (ζ : ℂ) :
    TauCeti.conjWirtingerDeriv (coherentExp N (A + B)) ζ 1 =
      TauCeti.conjWirtingerDeriv (coherentExp N A) ζ 1 +
        TauCeti.conjWirtingerDeriv (coherentExp N B) ζ 1 := by
  rw [show coherentExp N (A + B) = coherentExp N A + coherentExp N B from
    funext (coherentExp_add N A B), TauCeti.conjWirtingerDeriv_add
      (differentiableAt_coherentExp N A ζ) (differentiableAt_coherentExp N B ζ), add_apply]

private lemma conjWirtingerDeriv_coherentExp_sub (N : ℕ) (A B : SpinSpace N →L[ℂ] SpinSpace N)
    (ζ : ℂ) :
    TauCeti.conjWirtingerDeriv (coherentExp N (A - B)) ζ 1 =
      TauCeti.conjWirtingerDeriv (coherentExp N A) ζ 1 -
        TauCeti.conjWirtingerDeriv (coherentExp N B) ζ 1 := by
  rw [show coherentExp N (A - B) = coherentExp N A - coherentExp N B from
    funext (coherentExp_sub N A B), TauCeti.conjWirtingerDeriv_sub
      (differentiableAt_coherentExp N A ζ) (differentiableAt_coherentExp N B ζ), sub_apply]

private lemma conjWirtingerDeriv_coherentExp_smul (N : ℕ) (c : ℂ)
    (A : SpinSpace N →L[ℂ] SpinSpace N) (ζ : ℂ) :
    TauCeti.conjWirtingerDeriv (coherentExp N (c • A)) ζ 1 =
      c * TauCeti.conjWirtingerDeriv (coherentExp N A) ζ 1 := by
  rw [show coherentExp N (c • A) = c • coherentExp N A from funext (coherentExp_smul N c A),
    TauCeti.conjWirtingerDeriv_const_smul, smul_apply, smul_eq_mul]

/-- Repaired coherent product expectation rule for $\langle \hat{A} \hat{J}_- \rangle$
(repairing `RESUMBIT.tex`, Appendix B, lines 661–663). -/
theorem coherentExp_comp_Jminus {N : ℕ} (hN : 1 ≤ N)
    (A : SpinSpace N →L[ℂ] SpinSpace N) (ζ : ℂ) :
    coherentExp N (A ∘L Jminus N) ζ =
      coherentExp N (Jminus N) ζ * coherentExp N A ζ +
        ((1 + ‖ζ‖ ^ 2) ^ 2 / (N : ℂ)) *
          TauCeti.conjWirtingerDeriv (coherentExp N (Jminus N)) ζ 1 *
          TauCeti.wirtingerDeriv (coherentExp N A) ζ 1 := by
  have hcomp := wirtingerDeriv_coherentExp_eq N A ζ
  rw [conjWirtingerDeriv_coherentExp_Jminus, coherentExp_Jminus]
  have hpf : ((1 + (‖ζ‖ : ℂ) ^ 2) ^ 2 / (N : ℂ)) * ((N : ℂ) / (1 + (‖ζ‖ : ℂ) ^ 2) ^ 2) = 1 := by
    field_simp [Nat.cast_ne_zero.mpr (by omega : N ≠ 0), one_add_norm_sq_ne_zero ζ]
  linear_combination -hcomp + (TauCeti.wirtingerDeriv (coherentExp N A) ζ 1) * hpf.symm

/-- Repaired coherent product expectation rule for $\langle \hat{J}_+ \hat{A} \rangle$
(repairing `RESUMBIT.tex`, Appendix B, lines 661–663). -/
theorem coherentExp_Jplus_comp {N : ℕ} (hN : 1 ≤ N)
    (A : SpinSpace N →L[ℂ] SpinSpace N) (ζ : ℂ) :
    coherentExp N (Jplus N ∘L A) ζ =
      coherentExp N (Jplus N) ζ * coherentExp N A ζ +
        ((1 + ‖ζ‖ ^ 2) ^ 2 / (N : ℂ)) *
          TauCeti.wirtingerDeriv (coherentExp N (Jplus N)) ζ 1 *
          TauCeti.conjWirtingerDeriv (coherentExp N A) ζ 1 := by
  have hcomp := conjWirtingerDeriv_coherentExp_eq N A ζ
  rw [wirtingerDeriv_coherentExp_Jplus, coherentExp_Jplus]
  have hpf : ((1 + (‖ζ‖ : ℂ) ^ 2) ^ 2 / (N : ℂ)) * ((N : ℂ) / (1 + (‖ζ‖ : ℂ) ^ 2) ^ 2) = 1 := by
    field_simp [Nat.cast_ne_zero.mpr (by omega : N ≠ 0), one_add_norm_sq_ne_zero ζ]
  linear_combination -hcomp + (TauCeti.conjWirtingerDeriv (coherentExp N A) ζ 1) * hpf.symm

/-- Repaired coherent product expectation rule for $\langle \hat{A} \hat{J}_+ \rangle$
(repairing `RESUMBIT.tex`, Appendix B, lines 661–663). -/
theorem coherentExp_comp_Jplus {N : ℕ} (hN : 1 ≤ N)
    (A : SpinSpace N →L[ℂ] SpinSpace N) (ζ : ℂ) :
    coherentExp N (A ∘L Jplus N) ζ =
      coherentExp N (Jplus N) ζ * coherentExp N A ζ +
        ((1 + ‖ζ‖ ^ 2) ^ 2 / (N : ℂ)) *
          TauCeti.conjWirtingerDeriv (coherentExp N (Jplus N)) ζ 1 *
          TauCeti.wirtingerDeriv (coherentExp N A) ζ 1 := by
  rw [show coherentExp N (A ∘L Jplus N) ζ =
      ((N : ℂ) * ζ) * coherentExp N A ζ - ζ ^ 2 * coherentExp N (A ∘L Jminus N) ζ from by
    simp only [coherentExp_apply, ContinuousLinearMap.comp_apply, Jplus_coherentState,
      map_sub, map_smul, inner_sub_right, inner_smul_right],
    coherentExp_comp_Jminus hN A ζ, coherentExp_Jminus, conjWirtingerDeriv_coherentExp_Jminus,
    conjWirtingerDeriv_coherentExp_Jplus, coherentExp_Jplus]
  field_simp [Nat.cast_ne_zero.mpr (by omega : N ≠ 0), one_add_norm_sq_ne_zero ζ]
  rw [ofReal_norm_sq]; ring

/-- Repaired coherent product expectation rule for $\langle \hat{J}_- \hat{A} \rangle$
(repairing `RESUMBIT.tex`, Appendix B, lines 661–663). -/
theorem coherentExp_Jminus_comp {N : ℕ} (hN : 1 ≤ N)
    (A : SpinSpace N →L[ℂ] SpinSpace N) (ζ : ℂ) :
    coherentExp N (Jminus N ∘L A) ζ =
      coherentExp N (Jminus N) ζ * coherentExp N A ζ +
        ((1 + ‖ζ‖ ^ 2) ^ 2 / (N : ℂ)) *
          TauCeti.wirtingerDeriv (coherentExp N (Jminus N)) ζ 1 *
          TauCeti.conjWirtingerDeriv (coherentExp N A) ζ 1 := by
  have hcomp : coherentExp N (Jminus N ∘L A) ζ =
      ((N : ℂ) * star ζ) * coherentExp N A ζ -
        (star ζ) ^ 2 * coherentExp N (Jplus N ∘L A) ζ := by
    simp only [coherentExp_apply, ContinuousLinearMap.comp_apply]
    rw [← ContinuousLinearMap.adjoint_inner_left (Jminus N), Jminus_adjoint, Jplus_coherentState,
      inner_sub_left, inner_smul_left, inner_smul_left, ← Jplus_adjoint N,
      ContinuousLinearMap.adjoint_inner_left]
    simp only [map_mul, map_pow, map_natCast, Complex.star_def]
  rw [hcomp, coherentExp_Jplus_comp hN A ζ, coherentExp_Jplus, wirtingerDeriv_coherentExp_Jplus,
    wirtingerDeriv_coherentExp_Jminus, coherentExp_Jminus]
  field_simp [Nat.cast_ne_zero.mpr (by omega : N ≠ 0), one_add_norm_sq_ne_zero ζ]
  rw [ofReal_norm_sq]; ring

/-- Repaired coherent product expectation rule for $\langle \hat{A} \hat{J}_z \rangle$
(repairing `RESUMBIT.tex`, Appendix B, lines 661–663). -/
theorem coherentExp_comp_Jz {N : ℕ} (hN : 1 ≤ N)
    (A : SpinSpace N →L[ℂ] SpinSpace N) (ζ : ℂ) :
    coherentExp N (A ∘L Jz N) ζ =
      coherentExp N (Jz N) ζ * coherentExp N A ζ +
        ((1 + ‖ζ‖ ^ 2) ^ 2 / (N : ℂ)) *
          TauCeti.conjWirtingerDeriv (coherentExp N (Jz N)) ζ 1 *
          TauCeti.wirtingerDeriv (coherentExp N A) ζ 1 := by
  rw [show coherentExp N (A ∘L Jz N) ζ =
      ((N : ℂ) / 2) * coherentExp N A ζ - ζ * coherentExp N (A ∘L Jminus N) ζ from by
    simp only [coherentExp_apply, ContinuousLinearMap.comp_apply, Jz_coherentState,
      map_sub, map_smul, inner_sub_right, inner_smul_right],
    coherentExp_comp_Jminus hN A ζ, coherentExp_Jminus, conjWirtingerDeriv_coherentExp_Jminus,
    conjWirtingerDeriv_coherentExp_Jz, coherentExp_Jz]
  field_simp [Nat.cast_ne_zero.mpr (by omega : N ≠ 0), one_add_norm_sq_ne_zero ζ]
  rw [ofReal_norm_sq]; ring

/-- Repaired coherent product expectation rule for $\langle \hat{J}_z \hat{A} \rangle$
(repairing `RESUMBIT.tex`, Appendix B, lines 661–663). -/
theorem coherentExp_Jz_comp {N : ℕ} (hN : 1 ≤ N)
    (A : SpinSpace N →L[ℂ] SpinSpace N) (ζ : ℂ) :
    coherentExp N (Jz N ∘L A) ζ =
      coherentExp N (Jz N) ζ * coherentExp N A ζ +
        ((1 + ‖ζ‖ ^ 2) ^ 2 / (N : ℂ)) *
          TauCeti.wirtingerDeriv (coherentExp N (Jz N)) ζ 1 *
          TauCeti.conjWirtingerDeriv (coherentExp N A) ζ 1 := by
  have hcomp : coherentExp N (Jz N ∘L A) ζ =
      ((N : ℂ) / 2) * coherentExp N A ζ - star ζ * coherentExp N (Jplus N ∘L A) ζ := by
    simp only [coherentExp_apply, ContinuousLinearMap.comp_apply]
    rw [← ContinuousLinearMap.adjoint_inner_left (Jz N), Jz_adjoint, Jz_coherentState,
      inner_sub_left, inner_smul_left, inner_smul_left, ← Jplus_adjoint N,
      ContinuousLinearMap.adjoint_inner_left]
    simp only [map_div₀, map_ofNat, Complex.conj_natCast, ← starRingEnd_apply]
  rw [hcomp, coherentExp_Jplus_comp hN A ζ, coherentExp_Jplus, wirtingerDeriv_coherentExp_Jplus,
    wirtingerDeriv_coherentExp_Jz, coherentExp_Jz]
  field_simp [Nat.cast_ne_zero.mpr (by omega : N ≠ 0), one_add_norm_sq_ne_zero ζ]
  rw [ofReal_norm_sq]; ring

/-- Repaired coherent product expectation rule for $\langle \hat{A} \hat{J}_x \rangle$
(repairing `RESUMBIT.tex`, Appendix B, lines 661–663). -/
theorem coherentExp_comp_Jx {N : ℕ} (hN : 1 ≤ N)
    (A : SpinSpace N →L[ℂ] SpinSpace N) (ζ : ℂ) :
    coherentExp N (A ∘L Jx N) ζ =
      coherentExp N (Jx N) ζ * coherentExp N A ζ +
        ((1 + ‖ζ‖ ^ 2) ^ 2 / (N : ℂ)) *
          TauCeti.conjWirtingerDeriv (coherentExp N (Jx N)) ζ 1 *
          TauCeti.wirtingerDeriv (coherentExp N A) ζ 1 := by
  rw [Jx_eq, ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_add, coherentExp_smul,
    coherentExp_add, coherentExp_smul, coherentExp_add, conjWirtingerDeriv_coherentExp_smul,
    conjWirtingerDeriv_coherentExp_add, coherentExp_comp_Jplus hN A ζ,
    coherentExp_comp_Jminus hN A ζ]
  ring

/-- Repaired coherent product expectation rule for $\langle \hat{J}_x \hat{A} \rangle$
(repairing `RESUMBIT.tex`, Appendix B, lines 661–663). -/
theorem coherentExp_Jx_comp {N : ℕ} (hN : 1 ≤ N)
    (A : SpinSpace N →L[ℂ] SpinSpace N) (ζ : ℂ) :
    coherentExp N (Jx N ∘L A) ζ =
      coherentExp N (Jx N) ζ * coherentExp N A ζ +
        ((1 + ‖ζ‖ ^ 2) ^ 2 / (N : ℂ)) *
          TauCeti.wirtingerDeriv (coherentExp N (Jx N)) ζ 1 *
          TauCeti.conjWirtingerDeriv (coherentExp N A) ζ 1 := by
  rw [Jx_eq, ContinuousLinearMap.smul_comp, ContinuousLinearMap.add_comp, coherentExp_smul,
    coherentExp_add, coherentExp_smul, coherentExp_add, wirtingerDeriv_coherentExp_smul,
    wirtingerDeriv_coherentExp_add, coherentExp_Jplus_comp hN A ζ, coherentExp_Jminus_comp hN A ζ]
  ring

/-- Repaired coherent product expectation rule for $\langle \hat{A} \hat{J}_y \rangle$
(repairing `RESUMBIT.tex`, Appendix B, lines 661–663). -/
theorem coherentExp_comp_Jy {N : ℕ} (hN : 1 ≤ N)
    (A : SpinSpace N →L[ℂ] SpinSpace N) (ζ : ℂ) :
    coherentExp N (A ∘L Jy N) ζ =
      coherentExp N (Jy N) ζ * coherentExp N A ζ +
        ((1 + ‖ζ‖ ^ 2) ^ 2 / (N : ℂ)) *
          TauCeti.conjWirtingerDeriv (coherentExp N (Jy N)) ζ 1 *
          TauCeti.wirtingerDeriv (coherentExp N A) ζ 1 := by
  rw [Jy_eq, ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_sub, coherentExp_smul,
    coherentExp_sub, coherentExp_smul, coherentExp_sub, conjWirtingerDeriv_coherentExp_smul,
    conjWirtingerDeriv_coherentExp_sub, coherentExp_comp_Jplus hN A ζ,
    coherentExp_comp_Jminus hN A ζ]
  ring

/-- Repaired coherent product expectation rule for $\langle \hat{J}_y \hat{A} \rangle$
(repairing `RESUMBIT.tex`, Appendix B, lines 661–663). -/
theorem coherentExp_Jy_comp {N : ℕ} (hN : 1 ≤ N)
    (A : SpinSpace N →L[ℂ] SpinSpace N) (ζ : ℂ) :
    coherentExp N (Jy N ∘L A) ζ =
      coherentExp N (Jy N) ζ * coherentExp N A ζ +
        ((1 + ‖ζ‖ ^ 2) ^ 2 / (N : ℂ)) *
          TauCeti.wirtingerDeriv (coherentExp N (Jy N)) ζ 1 *
          TauCeti.conjWirtingerDeriv (coherentExp N A) ζ 1 := by
  rw [Jy_eq, ContinuousLinearMap.smul_comp, ContinuousLinearMap.sub_comp, coherentExp_smul,
    coherentExp_sub, coherentExp_smul, coherentExp_sub, wirtingerDeriv_coherentExp_smul,
    wirtingerDeriv_coherentExp_sub, coherentExp_Jplus_comp hN A ζ, coherentExp_Jminus_comp hN A ζ]
  ring

/-- Formalization note counterexample (`RESUMBIT.tex`, Appendix B, lines 661–663; see
`README.md` `## Formalization Notes`) showing that both unswapped product
expectation formulas fail at $N = 2$, $\zeta = 0$, $\hat{A} = \hat{J}_y$, and
$\hat{J}_k = \hat{J}_x$. -/
theorem expJkA_main_tex_counterexample :
    coherentExp 2 (Jy 2 ∘L Jx 2) 0 ≠
      coherentExp 2 (Jx 2) 0 * coherentExp 2 (Jy 2) 0 +
        (((1 + ‖(0 : ℂ)‖ ^ 2) ^ 2 : ℝ) / (2 * spinVal 2 : ℂ)) *
          TauCeti.wirtingerDeriv (coherentExp 2 (Jx 2)) 0 1 *
          TauCeti.conjWirtingerDeriv (coherentExp 2 (Jy 2)) 0 1 ∧
    coherentExp 2 (Jx 2 ∘L Jy 2) 0 ≠
      coherentExp 2 (Jx 2) 0 * coherentExp 2 (Jy 2) 0 +
        (((1 + ‖(0 : ℂ)‖ ^ 2) ^ 2 : ℝ) / (2 * spinVal 2 : ℂ)) *
          TauCeti.conjWirtingerDeriv (coherentExp 2 (Jx 2)) 0 1 *
          TauCeti.wirtingerDeriv (coherentExp 2 (Jy 2)) 0 1 := by
  have hJx0 : coherentExp 2 (Jx 2) 0 = 0 := by rw [coherentExp_Jx]; simp
  have hJy0 : coherentExp 2 (Jy 2) 0 = 0 := by rw [coherentExp_Jy]; simp
  have hwJx : TauCeti.wirtingerDeriv (coherentExp 2 (Jx 2)) 0 1 = 1 := by
    rw [Jx_eq, wirtingerDeriv_coherentExp_smul, wirtingerDeriv_coherentExp_add,
      wirtingerDeriv_coherentExp_Jplus, wirtingerDeriv_coherentExp_Jminus]; norm_num
  have hcJx : TauCeti.conjWirtingerDeriv (coherentExp 2 (Jx 2)) 0 1 = 1 := by
    rw [Jx_eq, conjWirtingerDeriv_coherentExp_smul, conjWirtingerDeriv_coherentExp_add,
      conjWirtingerDeriv_coherentExp_Jplus, conjWirtingerDeriv_coherentExp_Jminus]; norm_num
  have hwJy : TauCeti.wirtingerDeriv (coherentExp 2 (Jy 2)) 0 1 = -Complex.I := by
    rw [Jy_eq, wirtingerDeriv_coherentExp_smul, wirtingerDeriv_coherentExp_sub,
      wirtingerDeriv_coherentExp_Jplus, wirtingerDeriv_coherentExp_Jminus]
    norm_num; field_simp [Complex.I_ne_zero]
  have hcJy : TauCeti.conjWirtingerDeriv (coherentExp 2 (Jy 2)) 0 1 = Complex.I := by
    rw [Jy_eq, conjWirtingerDeriv_coherentExp_smul, conjWirtingerDeriv_coherentExp_sub,
      conjWirtingerDeriv_coherentExp_Jplus, conjWirtingerDeriv_coherentExp_Jminus]
    norm_num; field_simp [Complex.I_ne_zero]
  rw [coherentExp_comp_Jx (by norm_num) (Jy 2) 0, coherentExp_Jx_comp (by norm_num) (Jy 2) 0,
    hJx0, hJy0, hwJx, hcJx, hwJy, hcJy]
  simp only [spinVal_apply, Nat.cast_ofNat, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, add_zero, one_pow, Complex.ofReal_one, zero_mul, zero_add]
  norm_num
  exact ⟨fun h ↦ by have him := congrArg Complex.im h; norm_num at him,
    fun h ↦ by have him := congrArg Complex.im h; norm_num at him⟩

/-- Quadratic coherent expectation $\langle \hat{J}_z^2 \rangle =
\langle \hat{J}_z \rangle^2 (1 - \frac{1}{2j}) + \frac{j}{2}$ (`RESUMBIT.tex`, line 183). -/
theorem coherentExp_sq_Jz {N : ℕ} (hN : 1 ≤ N) (ζ : ℂ) :
    coherentExp N (Jz N * Jz N) ζ =
      coherentExp N (Jz N) ζ ^ 2 * (1 - 1 / (2 * (spinVal N : ℂ))) + (spinVal N : ℂ) / 2 := by
  change coherentExp N (Jz N ∘L Jz N) ζ = _
  rw [coherentExp_Jz_comp hN (Jz N) ζ, wirtingerDeriv_coherentExp_Jz,
    conjWirtingerDeriv_coherentExp_Jz, coherentExp_Jz, spinVal_apply]
  push_cast; field_simp [Nat.cast_ne_zero.mpr (by omega : N ≠ 0), one_add_norm_sq_ne_zero ζ]
  rw [ofReal_norm_sq]; ring

/-- Quadratic coherent expectation $\langle \hat{J}_x^2 \rangle =
\langle \hat{J}_x \rangle^2 (1 - \frac{1}{2j}) + \frac{j}{2}$ (`RESUMBIT.tex`, line 183). -/
theorem coherentExp_sq_Jx {N : ℕ} (hN : 1 ≤ N) (ζ : ℂ) :
    coherentExp N (Jx N * Jx N) ζ =
      coherentExp N (Jx N) ζ ^ 2 * (1 - 1 / (2 * (spinVal N : ℂ))) + (spinVal N : ℂ) / 2 := by
  change coherentExp N (Jx N ∘L Jx N) ζ = _
  rw [coherentExp_Jx_comp hN (Jx N) ζ, Jx_eq, wirtingerDeriv_coherentExp_smul,
    wirtingerDeriv_coherentExp_add, wirtingerDeriv_coherentExp_Jplus,
    wirtingerDeriv_coherentExp_Jminus, conjWirtingerDeriv_coherentExp_smul,
    conjWirtingerDeriv_coherentExp_add, conjWirtingerDeriv_coherentExp_Jplus,
    conjWirtingerDeriv_coherentExp_Jminus, ← Jx_eq, coherentExp_Jx, spinVal_apply]
  push_cast; field_simp [Nat.cast_ne_zero.mpr (by omega : N ≠ 0), one_add_norm_sq_ne_zero ζ]
  rw [ofReal_norm_sq]; ring

/-- Quadratic coherent expectation $\langle \hat{J}_y^2 \rangle =
\langle \hat{J}_y \rangle^2 (1 - \frac{1}{2j}) + \frac{j}{2}$ (`RESUMBIT.tex`, line 183). -/
theorem coherentExp_sq_Jy {N : ℕ} (hN : 1 ≤ N) (ζ : ℂ) :
    coherentExp N (Jy N * Jy N) ζ =
      coherentExp N (Jy N) ζ ^ 2 * (1 - 1 / (2 * (spinVal N : ℂ))) + (spinVal N : ℂ) / 2 := by
  change coherentExp N (Jy N ∘L Jy N) ζ = _
  rw [coherentExp_Jy_comp hN (Jy N) ζ, Jy_eq, wirtingerDeriv_coherentExp_smul,
    wirtingerDeriv_coherentExp_sub, wirtingerDeriv_coherentExp_Jplus,
    wirtingerDeriv_coherentExp_Jminus, conjWirtingerDeriv_coherentExp_smul,
    conjWirtingerDeriv_coherentExp_sub, conjWirtingerDeriv_coherentExp_Jplus,
    conjWirtingerDeriv_coherentExp_Jminus, ← Jy_eq, coherentExp_Jy, spinVal_apply]
  push_cast
  field_simp [Nat.cast_ne_zero.mpr (by omega : N ≠ 0), one_add_norm_sq_ne_zero ζ,
    Complex.I_ne_zero]
  rw [show (Complex.I ^ 2 : ℂ) = -1 from Complex.I_sq, ofReal_norm_sq]; ring

/-- Spherical quadratic coherent expectation $\langle z, \phi | \hat{J}_z^2 | z, \phi \rangle =
\langle \hat{J}_z \rangle^2 (1 - \frac{1}{2j}) + \frac{j}{2}$ for all $z \in [-1, 1]$
(`RESUMBIT.tex`, line 183). -/
theorem sphereCoherentExp_sq_Jz {N : ℕ} (hN : 1 ≤ N) {z : ℝ} (hz : z ∈ Set.Icc (-1 : ℝ) 1)
    (φ : ℝ) :
    sphereCoherentExp N (Jz N * Jz N) z φ =
      sphereCoherentExp N (Jz N) z φ ^ 2 * (1 - 1 / (2 * (spinVal N : ℂ))) +
        (spinVal N : ℂ) / 2 := by
  rcases eq_or_lt_of_le hz.1 with rfl | hz_gt
  · have hJz2 : sphereCoherentExp N (Jz N * Jz N) (-1) φ = (spinVal N : ℂ) ^ 2 := by
      rw [sphereCoherentExp_neg_one_eval, mul_apply_eq_comp, Jz_spinBasis, map_smul,
        Jz_spinBasis, smul_smul, inner_smul_right,
        orthonormal_iff_ite.mp (spinBasis N).orthonormal,
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), mul_one, spinM_apply, spinVal_apply]
      push_cast; ring
    have hj : (spinVal N : ℂ) ≠ 0 := by
      rw [spinVal_apply]; push_cast
      exact div_ne_zero (Nat.cast_ne_zero.mpr (by omega)) two_ne_zero
    rw [hJz2, sphereCoherentExp_Jz N hz φ]; push_cast; field_simp [hj]; ring
  · rw [sphereCoherentExp_apply, sphereCoherentExp_apply,
      sphereCoherentState_eq_coherentState N ⟨hz_gt, hz.2⟩ φ, ← coherentExp_apply,
      ← coherentExp_apply, coherentExp_sq_Jz hN]

/-- Coherent expectation value $\langle z, \phi | \hat{H}_{BH} | z, \phi \rangle / j$ of the
Bose-Hubbard dimer Hamiltonian for all $z \in [-1, 1]$ (`RESUMBIT.tex`, line 187, including the
additive constant $\kappa / j$ corresponding to the constant $\kappa$ in
$\langle \hat{H}_{BH} \rangle$ omitted at line 189). -/
theorem sphereCoherentExp_boseHubbardHam {N : ℕ} (hN : 1 ≤ N) (ε ν κ : ℝ)
    {z : ℝ} (hz : z ∈ Set.Icc (-1 : ℝ) 1) (φ : ℝ) :
    sphereCoherentExp N (boseHubbardHam N ε ν κ) z φ / (spinVal N : ℂ) =
      ((2 * ε * z + 2 * ν * Real.cos φ * Real.sqrt (1 - z ^ 2) +
        2 * κ * (1 - 1 / (2 * spinVal N)) * z ^ 2 + κ / spinVal N : ℝ) : ℂ) := by
  have hj : (spinVal N : ℂ) ≠ 0 := by
    rw [spinVal_apply]; push_cast
    exact div_ne_zero (Nat.cast_ne_zero.mpr (by omega)) two_ne_zero
  rw [boseHubbardHam_def, sphereCoherentExp_add, sphereCoherentExp_add, sphereCoherentExp_smul,
    sphereCoherentExp_smul, sphereCoherentExp_smul, sphereCoherentExp_sq_Jz hN hz φ,
    sphereCoherentExp_Jz N hz φ, sphereCoherentExp_Jx N hz φ]
  push_cast; field_simp [hj]; ring

end Papers.arxiv_2606_30276

end
