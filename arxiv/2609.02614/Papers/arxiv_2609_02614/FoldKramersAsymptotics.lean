module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mickaël D. Chekroun, Valerio Lucarini,
   "Ruelle--Pollicott Theory for Metastable Systems: A Unified Framework for Tipping
   Transitions", arXiv:2609.02614 (v1), https://arxiv.org/abs/2609.02614. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Asymptotics.LaplaceMethod
public import PaperLib.Probability.Diffusion.ScaleSpeed
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2609_02614.FoldExample
public import Papers.arxiv_2609_02614.MetastableDoob

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# 1D Fold Committor Factor-1/2, Doob Q-Process, and Kramers Asymptotics

Section 7 (`\label{sec:1D_fold_example}`, Eqs. 117--126b) of Chekroun & Lucarini
(`arXiv:2609.02614v1`) on `ProbabilityTheory.ScaleSpeed` and `Asymptotics.LaplaceMethod`:
1D generator and committor (`foldGenerator`, `foldCommittor`), factor-1/2 saddle asymptotics
(Eq. 126), stationary Fokker--Planck density (Eq. 118), Doob Q-process generator and invariant
density $h^2\rho$ (Eqs. 119--120), Rayleigh/flux identities, and Matkowsky--Schuss escape clock.
-/

public section
noncomputable section
open Asymptotics Filter MeasureTheory Set Topology

namespace Papers.arxiv_2609_02614

private lemma continuous_exp_sub (ε s c σ : ℝ) :
    Continuous (fun y ↦ Real.exp (s * (foldPotential ε y - c) / σ ^ 2)) :=
  Real.continuous_exp.comp
    ((((continuous_foldPotential ε).sub continuous_const).const_mul s).div_const _)
private lemma continuous_exp_fold (ε s σ : ℝ) :
    Continuous (fun y ↦ Real.exp (s * foldPotential ε y / σ ^ 2)) :=
  Real.continuous_exp.comp (((continuous_foldPotential ε).const_mul s).div_const _)

/-! ### 1. 1D Diffusion Generator, Scale, Speed, and Committor -/

/-- 1D fold diffusion generator $(K_\epsilon f)(x) = b_\epsilon f' + (\sigma^2/2)f''$. -/
@[expose] def foldGenerator (ε σ : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ProbabilityTheory.diffusionGenerator (foldDrift ε) (fun _ ↦ σ ^ 2) f x
/-- Definitional equality for `foldGenerator`. -/
lemma foldGenerator_def (ε σ : ℝ) :
    foldGenerator ε σ = ProbabilityTheory.diffusionGenerator (foldDrift ε) (fun _ ↦ σ ^ 2) := rfl
/-- Pointwise evaluation of `foldGenerator`. -/
@[simp, grind =] lemma foldGenerator_apply (ε σ : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    foldGenerator ε σ f x = foldDrift ε x * deriv f x + (1 / 2 : ℝ) * σ ^ 2 * deriv (deriv f) x :=
  rfl
/-- Equivalence of `foldGenerator` with `ProbabilityTheory.itoGenerator`. -/
theorem foldGenerator_eq_itoGenerator (ε σ : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    foldGenerator ε σ f x = ProbabilityTheory.itoGenerator (foldDrift ε) (fun _ ↦ σ) f x := by
  rw [foldGenerator_apply, ProbabilityTheory.itoGenerator_apply]
/-- Diagonal carré du champ $\Gamma_{K_\epsilon}(f, f)(x) = \frac{1}{2}\sigma^2 f'(x)^2$. -/
theorem bilinearCarreDuChamp_foldGenerator_self (ε σ : ℝ) {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (x : ℝ) : ProbabilityTheory.bilinearCarreDuChamp (foldGenerator ε σ) f f x =
      (1 / 2 : ℝ) * σ ^ 2 * deriv f x ^ 2 :=
  foldGenerator_def ε σ ▸ ProbabilityTheory.bilinearCarreDuChamp_diffusionGenerator_self _ _ hf x

private lemma integral_two_mul_foldDrift_div_sq (ε σ x₀ x : ℝ) :
    ∫ u in x₀..x, 2 * foldDrift ε u / σ ^ 2 =
      -2 * (foldPotential ε x - foldPotential ε x₀) / σ ^ 2 := by
  have hd : ∀ u ∈ uIcc x₀ x, HasDerivAt (fun y ↦ -2 * foldPotential ε y / σ ^ 2)
      (2 * foldDrift ε u / σ ^ 2) u := fun u _ ↦
    (((hasDerivAt_foldPotential ε u).const_mul (-2)).div_const _).congr_deriv
      (by rw [foldDrift_apply]; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((((continuous_foldDrift ε).const_mul 2).div_const _).intervalIntegrable _ _)]; ring

/-- Feller scale derivative $s'(x) = \exp(2[U_\epsilon(x) - U_\epsilon(x_0)]/\sigma^2)$. -/
theorem scaleDeriv_foldDrift (ε σ x₀ x : ℝ) :
    ProbabilityTheory.scaleDeriv (foldDrift ε) (fun _ ↦ σ ^ 2) x₀ x =
      Real.exp (2 * (foldPotential ε x - foldPotential ε x₀) / σ ^ 2) := by
  rw [ProbabilityTheory.scaleDeriv_apply, integral_two_mul_foldDrift_div_sq]; congr 1; ring
/-- Feller speed density
$m(x) = \frac{2}{\sigma^2}\exp(-2[U_\epsilon(x)-U_\epsilon(x_0)]/\sigma^2)$. -/
theorem speedDensity_foldDrift (ε : ℝ) {σ : ℝ} (hσ : σ ≠ 0) (x₀ x : ℝ) :
    ProbabilityTheory.speedDensity (foldDrift ε) (fun _ ↦ σ ^ 2) x₀ x =
      (2 / σ ^ 2) * Real.exp (-2 * (foldPotential ε x - foldPotential ε x₀) / σ ^ 2) := by
  rw [ProbabilityTheory.speedDensity_apply, scaleDeriv_foldDrift,
    show -2 * (foldPotential ε x - foldPotential ε x₀) / σ ^ 2 =
      -(2 * (foldPotential ε x - foldPotential ε x₀) / σ ^ 2) by ring, Real.exp_neg]
  field_simp [hσ]

/-- Forward committor $q_+^\epsilon(x)$ hitting $x_+^\epsilon$ before $x_-^\epsilon$ (Eq. 125). -/
@[expose] def foldCommittor (ε σ x : ℝ) : ℝ :=
  ProbabilityTheory.harmonicExitProb (foldDrift ε) (fun _ ↦ σ ^ 2)
    (leftWell ε) (leftWell ε) (rightWell ε) x
/-- Definitional equality for `foldCommittor`. -/
lemma foldCommittor_def (ε σ : ℝ) : foldCommittor ε σ = ProbabilityTheory.harmonicExitProb
    (foldDrift ε) (fun _ ↦ σ ^ 2) (leftWell ε) (leftWell ε) (rightWell ε) := rfl
/-- Shifted integral ratio formula for `foldCommittor ε σ x`. -/
theorem foldCommittor_eq_ratio_sub (ε : ℝ) {σ : ℝ} (_hσ : σ ≠ 0) (c x : ℝ) :
    foldCommittor ε σ x =
      (∫ y in leftWell ε..x, Real.exp (2 * (foldPotential ε y - c) / σ ^ 2)) /
        (∫ y in leftWell ε..rightWell ε, Real.exp (2 * (foldPotential ε y - c) / σ ^ 2)) := by
  rw [foldCommittor_def, ProbabilityTheory.harmonicExitProb_apply,
    ProbabilityTheory.scaleFunction_self, sub_zero, sub_zero,
    ProbabilityTheory.scaleFunction_apply, ProbabilityTheory.scaleFunction_apply]
  have heq : ∀ z, (∫ y in leftWell ε..z,
      ProbabilityTheory.scaleDeriv (foldDrift ε) (fun _ ↦ σ ^ 2) (leftWell ε) y) =
      Real.exp (2 * (c - foldPotential ε (leftWell ε)) / σ ^ 2) *
        ∫ y in leftWell ε..z, Real.exp (2 * (foldPotential ε y - c) / σ ^ 2) := fun z ↦ by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun y _ ↦ by
      rw [scaleDeriv_foldDrift, ← Real.exp_add]; congr 1; ring
  rw [heq x, heq (rightWell ε), mul_div_mul_left _ _ (Real.exp_pos _).ne']
/-- Explicit committor ratio $q_+^\epsilon(x)$ (Eq. 125 verbatim). -/
theorem foldCommittor_eq_ratio (ε : ℝ) {σ : ℝ} (hσ : σ ≠ 0) (x : ℝ) :
    foldCommittor ε σ x =
      (∫ y in leftWell ε..x, Real.exp (2 * foldPotential ε y / σ ^ 2)) /
        (∫ y in leftWell ε..rightWell ε, Real.exp (2 * foldPotential ε y / σ ^ 2)) := by
  simpa using foldCommittor_eq_ratio_sub ε hσ 0 x
/-- Left boundary value $q_+^\epsilon(x_-^\epsilon) = 0$. -/
theorem foldCommittor_leftWell (ε σ : ℝ) : foldCommittor ε σ (leftWell ε) = 0 :=
  foldCommittor_def ε σ ▸ ProbabilityTheory.harmonicExitProb_left _ _ _ _ _
/-- Right boundary value $q_+^\epsilon(x_+^\epsilon) = 1$. -/
theorem foldCommittor_rightWell {ε σ : ℝ} (hε : |ε| < epsCrit) (hσ : σ ≠ 0) :
    foldCommittor ε σ (rightWell ε) = 1 := by
  have := leftWell_lt_xCrit_lt_saddlePoint_lt_rightWell hε; rw [foldCommittor_def]
  exact ProbabilityTheory.harmonicExitProb_right (continuous_foldDrift ε) continuous_const
    (fun _ ↦ sq_pos_of_ne_zero hσ) (leftWell ε) (by linarith)
/-- Unit-interval bounds $0 \le q_+^\epsilon(x) \le 1$ on $[x_-^\epsilon, x_+^\epsilon]$. -/
theorem foldCommittor_mem_Icc {ε σ x : ℝ} (hε : |ε| < epsCrit) (hσ : σ ≠ 0)
    (hx : x ∈ Icc (leftWell ε) (rightWell ε)) : foldCommittor ε σ x ∈ Icc 0 1 := by
  have := leftWell_lt_xCrit_lt_saddlePoint_lt_rightWell hε; rw [foldCommittor_def]
  exact ProbabilityTheory.harmonicExitProb_mem_Icc (continuous_foldDrift ε) continuous_const
    (fun _ ↦ sq_pos_of_ne_zero hσ) (leftWell ε) (by linarith) hx
/-- Smoothness $q_+^\epsilon \in C^2(\mathbb{R})$. -/
theorem contDiff_foldCommittor (ε : ℝ) {σ : ℝ} (hσ : σ ≠ 0) : ContDiff ℝ 2 (foldCommittor ε σ) :=
  foldCommittor_def ε σ ▸ ProbabilityTheory.contDiff_harmonicExitProb
    (continuous_foldDrift ε) continuous_const (fun _ ↦ sq_pos_of_ne_zero hσ) _ _ _
/-- Harmonicity $(K_\epsilon q_+^\epsilon)(x) = 0$ for all $x \in \mathbb{R}$. -/
theorem foldGenerator_foldCommittor (ε : ℝ) {σ : ℝ} (hσ : σ ≠ 0) (x : ℝ) :
    foldGenerator ε σ (foldCommittor ε σ) x = 0 := by
  rw [foldGenerator_def, foldCommittor_def]
  exact ProbabilityTheory.diffusionGenerator_harmonicExitProb (continuous_foldDrift ε)
    continuous_const (fun _ ↦ sq_pos_of_ne_zero hσ) _ _ _ x
/-- Two-point Dirichlet uniqueness: $K_\epsilon$-harmonic $h \in C^2$
is affine in $q_+^\epsilon$. -/
theorem harmonic_eq_affine_foldCommittor {ε σ : ℝ} (hε : |ε| < epsCrit) (hσ : σ ≠ 0)
    {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h) (hharm : ∀ x, foldGenerator ε σ h x = 0) (x : ℝ) :
    h x = h (leftWell ε) + (h (rightWell ε) - h (leftWell ε)) * foldCommittor ε σ x := by
  have := leftWell_lt_xCrit_lt_saddlePoint_lt_rightWell hε; rw [foldCommittor_def]
  exact ProbabilityTheory.harmonic_eq_affine_harmonicExitProb (continuous_foldDrift ε)
    continuous_const (fun _ ↦ sq_pos_of_ne_zero hσ) (leftWell ε) (by linarith) hh
    (fun y ↦ by rw [← foldGenerator_def]; exact hharm y) x

/-! ### 2. Factor-1/2 Laplace Asymptotics at the Saddle (Eq. 126) -/

private lemma tendsto_inv_sq_nhdsGT_zero : Tendsto (fun σ : ℝ ↦ (σ ^ 2)⁻¹) (𝓝[>] 0) atTop :=
  tendsto_inv_nhdsGT_zero.comp <| tendsto_nhdsWithin_iff.mpr
    ⟨((continuous_pow 2).tendsto 0).mono_left nhdsWithin_le_nhds |>.trans_eq (by norm_num),
      eventually_mem_nhdsWithin.mono fun _ (hσ : 0 < _) ↦ sq_pos_of_pos hσ⟩

private lemma laplace_foldPotential_isEquivalent {ε a b x₀ s c : ℝ}
    (ha : a < x₀) (hb : x₀ < b) (hc : 0 < c) (hderiv : deriv (foldPotential ε) x₀ = 0)
    (hcurv : s * deriv (deriv (foldPotential ε)) x₀ = c)
    (hmin : ∀ y ∈ Icc a b, y ≠ x₀ → 0 < s * (foldPotential ε y - foldPotential ε x₀)) :
    (fun σ : ℝ ↦ ∫ y in a..b,
      Real.exp (-2 * s * (foldPotential ε y - foldPotential ε x₀) / σ ^ 2)) ~[𝓝[>] 0]
      (fun σ ↦ σ * Real.sqrt (Real.pi / c)) := by
  let ϕ : ℝ → ℝ := fun y ↦ 2 * s * (foldPotential ε y - foldPotential ε x₀)
  have hϕ_c : ContDiff ℝ 2 ϕ := contDiff_const.mul ((contDiff_foldPotential ε 2).sub contDiff_const)
  have hϕ_d : deriv ϕ = fun y ↦ 2 * s * (y ^ 3 - y - ε) := funext fun y ↦
    (((hasDerivAt_foldPotential ε y).sub_const _).const_mul _).deriv
  have hϕ_d2 : iteratedDeriv 2 ϕ x₀ = 2 * c := by
    have h' : HasDerivAt (fun y ↦ 2 * s * (y ^ 3 - y - ε)) (2 * s * (3 * x₀ ^ 2 - 1)) x₀ :=
      ((((hasDerivAt_pow 3 x₀).sub (hasDerivAt_id x₀)).sub_const ε).const_mul _).congr_deriv
        (by ring)
    simp only [iteratedDeriv_succ, iteratedDeriv_zero, hϕ_d, h'.deriv]
    rw [deriv_deriv_foldPotential] at hcurv
    linear_combination 2 * hcurv
  have hlap := Asymptotics.isEquivalent_laplace_interior_min_of_contDiffAt
    (a := a) (b := b) (x₀ := x₀) (ϕ := ϕ) (g := fun _ ↦ (1 : ℝ)) ha hb
    hϕ_c.continuous.continuousOn (fun y hy hne ↦ by
      dsimp only [ϕ]; rw [sub_self, mul_zero]
      exact (mul_pos zero_lt_two (hmin y hy hne)).trans_eq (mul_assoc _ _ _).symm)
    hϕ_c.contDiffAt (by
      rw [hϕ_d]; dsimp only; rw [← deriv_foldPotential_eq_sub, hderiv, mul_zero])
    (by rw [hϕ_d2]; positivity) intervalIntegrable_const continuousAt_const one_ne_zero
  refine IsEquivalent.congr_right (IsEquivalent.congr_left (hlap.comp_tendsto
    tendsto_inv_sq_nhdsGT_zero) (Eventually.of_forall fun σ ↦ intervalIntegral.integral_congr
      fun y _ ↦ by rw [mul_one]; dsimp only [ϕ]; congr 1; ring))
    (eventually_mem_nhdsWithin.mono fun σ (hσ : 0 < σ) ↦ by
      dsimp only [Function.comp_apply]
      rw [show ϕ x₀ = 0 by dsimp only [ϕ]; ring, mul_zero, Real.exp_zero, one_mul, mul_one, hϕ_d2,
        show 2 * Real.pi / ((σ ^ 2)⁻¹ * (2 * c)) = σ ^ 2 * (Real.pi / c) by
          field_simp [hσ.ne', hc.ne'], Real.sqrt_mul (sq_nonneg σ), Real.sqrt_sq hσ.le])

/-- Laplace asymptotic of the full well-to-well denominator integral (Eq. 126). -/
theorem committorDenom_isEquivalent {ε : ℝ} (hε : |ε| < epsCrit) :
    (fun σ : ℝ ↦ ∫ y in leftWell ε..rightWell ε,
      Real.exp (2 * (foldPotential ε y - foldPotential ε (saddlePoint ε)) / σ ^ 2)) ~[𝓝[>] 0]
      (fun σ ↦ σ * Real.sqrt (Real.pi / |deriv (deriv (foldPotential ε)) (saddlePoint ε)|)) := by
  have := leftWell_lt_xCrit_lt_saddlePoint_lt_rightWell hε
  have hc_neg := deriv_deriv_foldPotential_saddlePoint_neg hε
  exact (laplace_foldPotential_isEquivalent (ε := ε) (a := leftWell ε) (b := rightWell ε)
    (x₀ := saddlePoint ε) (s := -1) (c := |deriv (deriv (foldPotential ε)) (saddlePoint ε)|)
    (by linarith) (by linarith) (abs_pos.mpr hc_neg.ne)
    (by rw [deriv_foldPotential, (saddlePoint_spec hε).2, neg_zero])
    (by rw [abs_of_neg hc_neg]; ring)
    fun y hy hne ↦ by linarith [foldPotential_strictMax_on_Icc_wells hε hy hne]).congr_left
    (Eventually.of_forall fun σ ↦ intervalIntegral.integral_congr fun _ _ ↦ by congr 1; ring)

private lemma committorDenom_pos {ε : ℝ} (hε : |ε| < epsCrit) (σ : ℝ) :
    0 < ∫ y in leftWell ε..rightWell ε,
      Real.exp (2 * (foldPotential ε y - foldPotential ε (saddlePoint ε)) / σ ^ 2) := by
  have := leftWell_lt_xCrit_lt_saddlePoint_lt_rightWell hε
  exact intervalIntegral.integral_pos (by linarith) (continuous_exp_sub ε 2 _ σ).continuousOn
    (fun _ _ ↦ (Real.exp_pos _).le) ⟨saddlePoint ε, ⟨by linarith, by linarith⟩, Real.exp_pos _⟩

private lemma abs_exp_neg_sub_exp_neg_le {M A B : ℝ} (hA : M ≤ A) (hB : M ≤ B) :
    |Real.exp (-A) - Real.exp (-B)| ≤ Real.exp (-M) * |A - B| := by
  wlog hab : A ≤ B
  · simpa [abs_sub_comm] using this hB hA (le_of_not_ge hab)
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg hab))), abs_sub_comm,
    abs_of_nonneg (sub_nonneg.mpr hab)]
  have h1 : Real.exp (-A) - Real.exp (-B) = Real.exp (-A) * (1 - Real.exp (-(B - A))) := by
    rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
  exact h1 ▸ (mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (-(B - A))])
    (Real.exp_pos _).le).trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hA)) (sub_nonneg.mpr hab))

private lemma foldPotential_saddle_taylor {ε : ℝ} (hε : |ε| < epsCrit) (z : ℝ) :
    2 * (foldPotential ε (saddlePoint ε) - foldPotential ε (saddlePoint ε + z)) =
      |deriv (deriv (foldPotential ε)) (saddlePoint ε)| * z ^ 2 -
        2 * saddlePoint ε * z ^ 3 - z ^ 4 / 2 := by
  have hr : saddlePoint ε ^ 3 - saddlePoint ε - ε = 0 := by
    linarith [(saddlePoint_spec hε).2, foldDrift_apply ε (saddlePoint ε)]
  rw [abs_of_neg (deriv_deriv_foldPotential_saddlePoint_neg hε), deriv_deriv_foldPotential]
  simp only [foldPotential_apply]; linear_combination -2 * z * hr

private lemma integral_cube_mul_exp_neg_sq_le {K : ℝ} (hK : 0 < K) (η : ℝ) :
    ∫ z in (0 : ℝ)..η, z ^ 3 * Real.exp (-K * z ^ 2) ≤ 1 / (2 * K ^ 2) := by
  let F : ℝ → ℝ := fun z ↦ -((z ^ 2 + 1 / K) / (2 * K)) * Real.exp (-K * z ^ 2)
  have hd : ∀ z ∈ uIcc (0 : ℝ) η, HasDerivAt F (z ^ 3 * Real.exp (-K * z ^ 2)) z := fun z _ ↦
    (((((hasDerivAt_pow 2 z).add_const (1 / K)).div_const (2 * K)).neg).mul
      (((hasDerivAt_pow 2 z).const_mul (-K)).exp)).congr_deriv (by simp; field_simp [hK.ne']; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun z : ℝ ↦ z ^ 3 * Real.exp (-K * z ^ 2)).intervalIntegrable _ _)]
  have hF0 : F 0 = -(1 / (2 * K ^ 2)) := by
    dsimp [F]; rw [zero_pow two_ne_zero, mul_zero, Real.exp_zero]; field_simp [hK.ne']; ring
  have hFη : F η ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity))
    (Real.exp_pos _).le
  linarith

private lemma foldDrift_neg_neg (ε x : ℝ) : foldDrift (-ε) (-x) = -foldDrift ε x := by
  simp only [foldDrift_apply]; ring

private lemma foldPotential_neg_neg (ε y : ℝ) : foldPotential (-ε) (-y) = foldPotential ε y := by
  simp only [foldPotential_apply]; ring

private lemma leftWell_neg {ε : ℝ} (hε : |ε| < epsCrit) : leftWell (-ε) = -rightWell ε := by
  have hε' : |-ε| < epsCrit := by simpa using hε
  have hr := rightWell_spec hε
  have hle : -rightWell ε ≤ xCrit := by rw [xCrit_def]; linarith [hr.1.1]
  have hroot : foldDrift (-ε) (-rightWell ε) = 0 := by
    rw [foldDrift_neg_neg, hr.2, neg_zero]
  exact (leftWell_eq_of_le_xCrit hε' hle hroot).symm

private lemma saddlePoint_neg {ε : ℝ} (hε : |ε| < epsCrit) :
    saddlePoint (-ε) = -saddlePoint ε := by
  have hε' : |-ε| < epsCrit := by simpa using hε
  have hs := saddlePoint_spec hε
  have hmem : -saddlePoint ε ∈ Icc xCrit (1 / Real.sqrt 3) := by
    rw [xCrit_def] at hs ⊢; exact ⟨by linarith [hs.1.2], by linarith [hs.1.1]⟩
  have hroot : foldDrift (-ε) (-saddlePoint ε) = 0 := by
    rw [foldDrift_neg_neg, hs.2, neg_zero]
  exact (saddlePoint_eq_of_mem_Icc hε' hmem hroot).symm

private lemma rightWell_neg {ε : ℝ} (hε : |ε| < epsCrit) : rightWell (-ε) = -leftWell ε := by
  have hε' : |-ε| < epsCrit := by simpa using hε
  have hl := leftWell_spec hε
  have hge : 1 / Real.sqrt 3 ≤ -leftWell ε := by rw [xCrit_def] at hl; linarith [hl.1.2]
  have hroot : foldDrift (-ε) (-leftWell ε) = 0 := by
    rw [foldDrift_neg_neg, hl.2, neg_zero]
  exact (rightWell_eq_of_ge hε' hge hroot).symm

private lemma abs_foldCommittor_neg_saddlePoint_sub_half {ε σ : ℝ} (hε : |ε| < epsCrit)
    (hσ : σ ≠ 0) :
    |foldCommittor (-ε) σ (saddlePoint (-ε)) - 1 / 2| =
      |foldCommittor ε σ (saddlePoint ε) - 1 / 2| := by
  set f : ℝ → ℝ := fun y ↦ Real.exp (2 * foldPotential ε y / σ ^ 2)
  have hfn : ∀ y, Real.exp (2 * foldPotential (-ε) y / σ ^ 2) = f (-y) := fun y ↦ by
    dsimp only [f]
    rw [show foldPotential (-ε) y = foldPotential ε (-y) by
      simpa using (foldPotential_neg_neg (-ε) y).symm]
  have hq : foldCommittor (-ε) σ (saddlePoint (-ε)) = 1 - foldCommittor ε σ (saddlePoint ε) := by
    rw [foldCommittor_eq_ratio (-ε) hσ (saddlePoint (-ε)),
      foldCommittor_eq_ratio ε hσ (saddlePoint ε),
      leftWell_neg hε, saddlePoint_neg hε, rightWell_neg hε]
    simp_rw [hfn, intervalIntegral.integral_comp_neg f, neg_neg]
    have hord := leftWell_lt_xCrit_lt_saddlePoint_lt_rightWell hε
    have hcf := continuous_exp_fold ε 2 σ
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hcf.intervalIntegrable (μ := volume) (leftWell ε) (saddlePoint ε))
      (hcf.intervalIntegrable (μ := volume) (saddlePoint ε) (rightWell ε))
    have hden_pos : 0 < ∫ y in leftWell ε..rightWell ε, f y :=
      intervalIntegral.integral_pos (by linarith) hcf.continuousOn
        (fun _ _ ↦ (Real.exp_pos _).le) ⟨saddlePoint ε, ⟨by linarith, by linarith⟩, Real.exp_pos _⟩
    dsimp only [f] at hsplit hden_pos ⊢
    rw [← hsplit] at hden_pos ⊢
    field_simp [hden_pos.ne']; ring
  rw [hq, show 1 - foldCommittor ε σ (saddlePoint ε) - 1 / 2 =
    -(foldCommittor ε σ (saddlePoint ε) - 1 / 2) by ring, abs_neg]

private lemma abs_deriv_deriv_foldPotential_saddlePoint_neg_eq {ε : ℝ} (hε : |ε| < epsCrit) :
    |deriv (deriv (foldPotential (-ε))) (saddlePoint (-ε))| =
      |deriv (deriv (foldPotential ε)) (saddlePoint ε)| := by
  rw [deriv_deriv_foldPotential, deriv_deriv_foldPotential, saddlePoint_neg hε, neg_sq]

private lemma saddlePoint_nonpos_of_nonneg {ε : ℝ} (hε : |ε| < epsCrit) (hε0 : 0 ≤ ε) :
    saddlePoint ε ≤ 0 := by
  by_contra! hs
  have h0 : deriv (foldPotential ε) 0 = -ε := by rw [deriv_foldPotential_eq_sub]; ring
  rw [foldPotential_deriv_factor hε 0] at h0
  have hord := leftWell_lt_xCrit_lt_saddlePoint_lt_rightWell hε
  have hx_neg : xCrit < 0 := xCrit_neg
  have hinv3 : (0 : ℝ) < 1 / Real.sqrt 3 := by positivity
  have hpos : 0 < (0 - leftWell ε) * (0 - saddlePoint ε) * (0 - rightWell ε) :=
    mul_pos_of_neg_of_neg
      (mul_neg_of_pos_of_neg (by linarith [hord.1, hx_neg]) (by linarith [hs]))
      (by linarith [hinv3, hord.2.2.2])
  linarith

private lemma saddle_curv_bounds {ε : ℝ} (hε : |ε| < epsCrit) :
    0 < |deriv (deriv (foldPotential ε)) (saddlePoint ε)| ∧
      |deriv (deriv (foldPotential ε)) (saddlePoint ε)| ≤ 1 ∧
      |deriv (deriv (foldPotential ε)) (saddlePoint ε)| = 1 - 3 * saddlePoint ε ^ 2 := by
  have hneg := deriv_deriv_foldPotential_saddlePoint_neg hε
  have heq : |deriv (deriv (foldPotential ε)) (saddlePoint ε)| = 1 - 3 * saddlePoint ε ^ 2 := by
    rw [abs_of_neg hneg, deriv_deriv_foldPotential]; ring
  exact ⟨abs_pos.mpr hneg.ne, by rw [heq]; linarith [sq_nonneg (saddlePoint ε)], heq⟩

private lemma saddle_well_gaps_of_nonneg {ε : ℝ} (hε : |ε| < epsCrit) (hε0 : 0 ≤ ε) :
    (leftWell ε - saddlePoint ε) * (rightWell ε - saddlePoint ε) =
        -|deriv (deriv (foldPotential ε)) (saddlePoint ε)| ∧
      1 ≤ rightWell ε ∧ rightWell ε < 2 ∧
      1 ≤ rightWell ε - saddlePoint ε ∧ rightWell ε - saddlePoint ε < 2 ∧
      |deriv (deriv (foldPotential ε)) (saddlePoint ε)| / 3 ≤ saddlePoint ε - leftWell ε ∧
      saddlePoint ε - leftWell ε ≤ |deriv (deriv (foldPotential ε)) (saddlePoint ε)| := by
  set x_m := leftWell ε; set x_s := saddlePoint ε; set x_p := rightWell ε
  set c := |deriv (deriv (foldPotential ε)) x_s|
  have hord := leftWell_lt_xCrit_lt_saddlePoint_lt_rightWell hε
  have hsq : ∀ a b, foldDrift ε a = 0 → foldDrift ε b = 0 → a ≠ b →
      a ^ 2 + a * b + b ^ 2 = 1 := fun a b ha hb hne ↦ by
    rw [foldDrift_apply] at ha hb
    have hmul : (a - b) * (a ^ 2 + a * b + b ^ 2 - 1) = 0 := by linear_combination hb - ha
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hne))
  have h12 := hsq x_m x_s (leftWell_spec hε).2 (saddlePoint_spec hε).2 (by linarith)
  have h23 := hsq x_s x_p (saddlePoint_spec hε).2 (rightWell_spec hε).2 (by linarith)
  have hsum : x_m + x_s + x_p = 0 := (mul_eq_zero.mp (by
    linear_combination h12 - h23 : (x_m - x_p) * (x_m + x_s + x_p) = 0)).resolve_left (by linarith)
  have hc_eq : c = 1 - 3 * x_s ^ 2 := (saddle_curv_bounds hε).2.2
  have hzm_zp : (x_m - x_s) * (x_p - x_s) = -c := by
    rw [hc_eq]; linear_combination (x_m - x_s) * hsum - h12
  have hxs_le : x_s ≤ 0 := saddlePoint_nonpos_of_nonneg hε hε0
  have hinv3 : 1 / Real.sqrt 3 < 1 :=
    (div_lt_one (Real.sqrt_pos.mpr (by norm_num))).mpr
      (Real.sqrt_one ▸ Real.sqrt_lt_sqrt zero_le_one (by norm_num))
  have hxs_lb1 : -(1 / Real.sqrt 3) < x_s := xCrit_def ▸ hord.2.1
  have hxs_gt : -1 < x_s := by linarith [hxs_lb1, hinv3]
  have hinv3_pos : (0 : ℝ) < 1 / Real.sqrt 3 := by positivity
  have hxp_ge_one : 1 ≤ x_p := by
    have hfac : (1 - x_p) * (1 + x_p + x_s) = x_s * (1 + x_s) := by linear_combination -h23
    have hpos : 0 < 1 + x_p + x_s := by linarith [hinv3_pos, hord.2.2.2, hxs_lb1]
    have hnonpos : x_s * (1 + x_s) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hxs_le (by linarith)
    nlinarith
  have hxp_lt_two : x_p < 2 := (rightWell_spec hε).1.2
  have hzp_lt_two : x_p - x_s < 2 := by
    have hsq_eq : (x_p + x_s / 2) ^ 2 = 1 - 3 / 4 * x_s ^ 2 := by linear_combination h23
    have hsq_half : (x_p + x_s / 2) ^ 2 ≤ 1 := by nlinarith [sq_nonneg x_s]
    have hpos_half : 0 < x_p + x_s / 2 := by linarith [hxs_lb1, hord.2.2.2]
    have hle_one : x_p + x_s / 2 ≤ 1 := by nlinarith only [hsq_half, hpos_half]
    have h32 : 1 / Real.sqrt 3 < 2 / 3 := by
      rw [div_lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)]
      nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
        Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]
    have hxs_lb : -(2 / 3) < x_s := by linarith [h32, hxs_lb1]
    linarith
  have hzp_ge_one : 1 ≤ x_p - x_s := by linarith
  have hxm_lt_xs : 0 < x_s - x_m := by linarith [hord.1, hord.2.1]
  have hprod_c : (x_s - x_m) * (x_p - x_s) = c := by linarith
  exact ⟨hzm_zp, hxp_ge_one, hxp_lt_two, hzp_ge_one, hzp_lt_two,
    by nlinarith only [hprod_c, hzp_lt_two, hxm_lt_xs],
    by nlinarith only [hprod_c, hzp_ge_one, hxm_lt_xs]⟩

private lemma saddle_quad_two_sided {ε s z : ℝ} (hε : |ε| < epsCrit) (hs : s ^ 2 = 1)
    (hz : z ∈ Icc 0 (|deriv (deriv (foldPotential ε)) (saddlePoint ε)| / 16)) :
    (|deriv (deriv (foldPotential ε)) (saddlePoint ε)| / 2) * z ^ 2 ≤
        2 * (foldPotential ε (saddlePoint ε) - foldPotential ε (saddlePoint ε + s * z)) ∧
      2 * (foldPotential ε (saddlePoint ε) - foldPotential ε (saddlePoint ε + s * z)) ≤
        2 * |deriv (deriv (foldPotential ε)) (saddlePoint ε)| * z ^ 2 := by
  rw [foldPotential_saddle_taylor hε (s * z)]
  set x_s := saddlePoint ε; set c := |deriv (deriv (foldPotential ε)) x_s|
  have hc_pos := (saddle_curv_bounds hε).1
  have hc_le := (saddle_curv_bounds hε).2.1
  have hinv3 : 1 / Real.sqrt 3 < 1 :=
    (div_lt_one (Real.sqrt_pos.mpr (by norm_num))).mpr
      (Real.sqrt_one ▸ Real.sqrt_lt_sqrt zero_le_one (by norm_num))
  have hxs_abs : |x_s| ≤ 1 := by
    have hsp : x_s ∈ Ioo (-(1 / Real.sqrt 3)) (1 / Real.sqrt 3) := by
      rw [← xCrit_def]; exact (saddlePoint_spec hε).1
    exact (abs_lt.mpr ⟨by linarith [hsp.1], by linarith [hsp.2]⟩).le
  have hsz : 2 * |x_s| * z + z ^ 2 / 2 ≤ c / 2 := by
    have hz16 : z ≤ 1 / 16 := hz.2.trans (by linarith)
    have h1 : 2 * |x_s| * z ≤ c / 8 := by nlinarith [hz.1, hz.2]
    have h2 : z ^ 2 / 2 ≤ c / 512 := by nlinarith [hz.1, hz.2, hz16]
    linarith
  have h3a : 2 * x_s * (s ^ 3 * z ^ 3) ≤ 2 * |x_s| * z ^ 3 := by
    rcases sq_eq_one_iff.mp hs with rfl | rfl <;>
      [nlinarith [le_abs_self x_s, pow_nonneg hz.1 3];
       nlinarith [neg_le_abs x_s, pow_nonneg hz.1 3]]
  have h3b : -(2 * x_s * (s ^ 3 * z ^ 3)) ≤ 2 * |x_s| * z ^ 3 := by
    rcases sq_eq_one_iff.mp hs with rfl | rfl <;>
      [nlinarith [neg_le_abs x_s, pow_nonneg hz.1 3];
       nlinarith [le_abs_self x_s, pow_nonneg hz.1 3]]
  simp_rw [mul_pow]
  rw [show s ^ 4 = (s ^ 2) ^ 2 by ring, hs, one_pow, one_mul]
  exact ⟨by nlinarith [sq_nonneg z], by nlinarith [sq_nonneg z, pow_nonneg hz.1 4]⟩

private lemma saddle_right_mid_quad_lower {ε z : ℝ} (hε : |ε| < epsCrit) (hε0 : 0 ≤ ε)
    (hz : z ∈ Icc 0 (1 / 2)) :
    (|deriv (deriv (foldPotential ε)) (saddlePoint ε)| / 2) * z ^ 2 ≤
      2 * (foldPotential ε (saddlePoint ε) - foldPotential ε (saddlePoint ε + z)) := by
  rw [foldPotential_saddle_taylor hε z]
  set x_s := saddlePoint ε; set c := |deriv (deriv (foldPotential ε)) x_s|
  have hc_pos := (saddle_curv_bounds hε).1
  have hc_eq := (saddle_curv_bounds hε).2.2
  have hxs_le := saddlePoint_nonpos_of_nonneg hε hε0
  rcases le_or_gt x_s (-1 / 4) with hx | hx
  · have h34 : 0 ≤ -2 * x_s * z - z ^ 2 / 2 := by nlinarith [hz.1, hz.2]
    nlinarith [sq_nonneg z]
  · have hsq : x_s ^ 2 ≤ 1 / 16 := by nlinarith
    have hc_lb : 13 / 16 ≤ c := by linarith
    have h24 : 0 ≤ c / 2 - z ^ 2 / 2 := by nlinarith [hz.1, hz.2]
    have h3 : 0 ≤ -2 * x_s * z := by nlinarith [hz.1]
    nlinarith [sq_nonneg z]

private lemma saddle_right_half_barrier {ε : ℝ} (hε : |ε| < epsCrit) (hε0 : 0 ≤ ε) :
    (1 : ℝ) / 32 ≤
      2 * (foldPotential ε (saddlePoint ε) - foldPotential ε (saddlePoint ε + 1 / 2)) := by
  rw [foldPotential_saddle_taylor hε (1 / 2), (saddle_curv_bounds hε).2.2]
  set x_s := saddlePoint ε
  have hxs_le := saddlePoint_nonpos_of_nonneg hε hε0
  rcases le_or_gt x_s (-1 / 3) with hx | hx
  · have hsp := (saddlePoint_spec hε).1
    have hsq_lt : x_s ^ 2 < 1 / 3 := by
      have hneg : -x_s < 1 / Real.sqrt 3 := by rw [xCrit_def] at hsp; linarith [hsp.1]
      have hsq1 : x_s ^ 2 < (1 / Real.sqrt 3) ^ 2 := by nlinarith
      rwa [div_pow, one_pow, Real.sq_sqrt (by norm_num)] at hsq1
    linarith
  · have hquad : x_s * (3 * x_s + 1) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hxs_le (by linarith)
    linarith

private lemma central_integrals_diff_le {ε σ : ℝ} (hε : |ε| < epsCrit) (hσ : 0 < σ) :
    let x_s := saddlePoint ε
    let η := |deriv (deriv (foldPotential ε)) x_s| / 16
    |(∫ y in (x_s - η)..x_s, Real.exp (2 * (foldPotential ε y - foldPotential ε x_s) / σ ^ 2)) -
      (∫ y in x_s..(x_s + η),
        Real.exp (2 * (foldPotential ε y - foldPotential ε x_s) / σ ^ 2))| ≤
      8 * σ ^ 2 / |deriv (deriv (foldPotential ε)) x_s| ^ 2 := by
  intro x_s η
  set c := |deriv (deriv (foldPotential ε)) x_s|
  have hc_pos : 0 < c := (saddle_curv_bounds hε).1
  have hη : 0 < η := by positivity
  set f : ℝ → ℝ := fun y ↦ Real.exp (2 * (foldPotential ε y - foldPotential ε x_s) / σ ^ 2)
  let Δ : ℝ → ℝ := fun z ↦ 2 * (foldPotential ε x_s - foldPotential ε (x_s + z))
  have hcf := continuous_exp_sub ε 2 (foldPotential ε x_s) σ
  have hcf1 : Continuous (fun z ↦ f (x_s - z)) := hcf.comp (continuous_const.sub continuous_id)
  have hcf2 : Continuous (fun z ↦ f (x_s + z)) := hcf.comp (continuous_const.add continuous_id)
  have h_eq : ∀ z, f (x_s + z) = Real.exp (-(Δ z / σ ^ 2)) := fun z ↦ by
    dsimp only [f, Δ]; congr 1; ring
  rw [show ∫ y in (x_s - η)..x_s, f y = ∫ z in (0 : ℝ)..η, f (x_s - z) by
      rw [intervalIntegral.integral_comp_sub_left f x_s, sub_zero],
    show ∫ y in x_s..(x_s + η), f y = ∫ z in (0 : ℝ)..η, f (x_s + z) by
      rw [intervalIntegral.integral_comp_add_left f x_s, add_zero],
    ← intervalIntegral.integral_sub (hcf1.intervalIntegrable _ _) (hcf2.intervalIntegrable _ _)]
  have hcg : Continuous (fun z : ℝ ↦
      (4 * |x_s| / σ ^ 2) * (z ^ 3 * Real.exp (-(c / (2 * σ ^ 2)) * z ^ 2))) := by fun_prop
  have hinv3 : 1 / Real.sqrt 3 < 1 :=
    (div_lt_one (Real.sqrt_pos.mpr (by norm_num))).mpr
      (Real.sqrt_one ▸ Real.sqrt_lt_sqrt zero_le_one (by norm_num))
  have hxs_abs : |x_s| ≤ 1 := by
    have hsp : x_s ∈ Ioo (-(1 / Real.sqrt 3)) (1 / Real.sqrt 3) := by
      rw [← xCrit_def]; exact (saddlePoint_spec hε).1
    exact (abs_lt.mpr ⟨by linarith [hsp.1], by linarith [hsp.2]⟩).le
  refine (intervalIntegral.abs_integral_le_integral_abs hη.le).trans ?_
  calc ∫ z in (0 : ℝ)..η, |f (x_s - z) - f (x_s + z)|
      ≤ ∫ z in (0 : ℝ)..η,
          (4 * |x_s| / σ ^ 2) * (z ^ 3 * Real.exp (-(c / (2 * σ ^ 2)) * z ^ 2)) := by
        refine intervalIntegral.integral_mono_on hη.le
          ((hcf1.sub hcf2).abs.intervalIntegrable _ _) (hcg.intervalIntegrable _ _) fun z hz ↦ ?_
        have hAB : ∀ s : ℝ, s ^ 2 = 1 → (c / (2 * σ ^ 2)) * z ^ 2 ≤ Δ (s * z) / σ ^ 2 :=
          fun s hs ↦ (show (c / (2 * σ ^ 2)) * z ^ 2 = (c / 2 * z ^ 2) / σ ^ 2 by ring) ▸
            div_le_div_of_nonneg_right (saddle_quad_two_sided hε hs hz).1 (sq_nonneg σ)
        have hdiff : |Δ (-z) / σ ^ 2 - Δ z / σ ^ 2| = 4 * |x_s| / σ ^ 2 * z ^ 3 := by
          have hsub : Δ (-z) - Δ z = 4 * x_s * z ^ 3 := by
            dsimp only [Δ]; rw [foldPotential_saddle_taylor hε (-z),
              foldPotential_saddle_taylor hε z]; ring
          rw [← sub_div, hsub, abs_div, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
            abs_of_nonneg (pow_nonneg hz.1 3), abs_of_nonneg (sq_nonneg σ)]; ring
        rw [show f (x_s - z) = f (x_s + -z) by rw [sub_eq_add_neg], h_eq (-z), h_eq z]
        exact (abs_exp_neg_sub_exp_neg_le (by simpa using hAB (-1) (by norm_num))
          (by simpa using hAB 1 (one_pow 2))).trans_eq (by rw [hdiff, neg_mul]; ring)
    _ ≤ (4 * |x_s| / σ ^ 2) * (1 / (2 * (c / (2 * σ ^ 2)) ^ 2)) := by
        rw [intervalIntegral.integral_const_mul]
        exact mul_le_mul_of_nonneg_left (integral_cube_mul_exp_neg_sq_le (by positivity) η)
          (by positivity)
    _ = (8 * |x_s| / c ^ 2) * σ ^ 2 := by field_simp [hc_pos.ne', hσ.ne']; ring
    _ ≤ 8 * σ ^ 2 / c ^ 2 :=
        (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
          (show 8 * |x_s| ≤ 8 by linarith) (sq_nonneg c)) (sq_nonneg σ)).trans_eq (by ring)

private lemma left_tail_integral_le {ε σ : ℝ} (hε : |ε| < epsCrit) (hε0 : 0 ≤ ε) (hσ : 0 < σ) :
    let x_s := saddlePoint ε
    let η := |deriv (deriv (foldPotential ε)) x_s| / 16
    0 ≤ ∫ y in leftWell ε..(x_s - η),
        Real.exp (2 * (foldPotential ε y - foldPotential ε x_s) / σ ^ 2) ∧
      ∫ y in leftWell ε..(x_s - η),
        Real.exp (2 * (foldPotential ε y - foldPotential ε x_s) / σ ^ 2) ≤
        512 * σ ^ 2 / |deriv (deriv (foldPotential ε)) x_s| ^ 2 := by
  intro x_s η
  set c := |deriv (deriv (foldPotential ε)) x_s|
  have hc_pos : 0 < c := (saddle_curv_bounds hε).1
  have hgaps := saddle_well_gaps_of_nonneg hε hε0
  have hη_pos : 0 < η := by positivity
  have hleft_lt : leftWell ε < x_s - η := by
    have hgap : c / 3 ≤ x_s - leftWell ε := hgaps.2.2.2.2.2.1
    dsimp only [η]; linarith
  have hlen : (x_s - η) - leftWell ε ≤ c := by
    have hgap : x_s - leftWell ε ≤ c := hgaps.2.2.2.2.2.2
    dsimp only [η]; linarith
  have hcf := continuous_exp_sub ε 2 (foldPotential ε x_s) σ
  refine ⟨intervalIntegral.integral_nonneg hleft_lt.le fun _ _ ↦ (Real.exp_pos _).le, ?_⟩
  have hlow : c ^ 3 / 512 ≤ 2 * (foldPotential ε x_s - foldPotential ε (x_s - η)) := by
    have hq := (saddle_quad_two_sided hε (s := -1) (z := η) (by norm_num) ⟨hη_pos.le, le_rfl⟩).1
    rw [show x_s + -1 * η = x_s - η by ring] at hq
    exact hq.trans_eq' (by dsimp only [η]; ring)
  have hexp_bound : Real.exp (-(c ^ 3 / (512 * σ ^ 2))) ≤ 512 * σ ^ 2 / c ^ 3 := by
    rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
    have hadd : c ^ 3 / (512 * σ ^ 2) ≤ Real.exp (c ^ 3 / (512 * σ ^ 2)) := by
      linarith [Real.add_one_le_exp (c ^ 3 / (512 * σ ^ 2))]
    have h1 : (512 * σ ^ 2 / c ^ 3) * (c ^ 3 / (512 * σ ^ 2)) = 1 := by
      field_simp [hc_pos.ne', hσ.ne']
    nlinarith [show 0 ≤ 512 * σ ^ 2 / c ^ 3 by positivity]
  have hmono_pt : ∀ y ∈ Icc (leftWell ε) (x_s - η),
      Real.exp (2 * (foldPotential ε y - foldPotential ε x_s) / σ ^ 2) ≤ 512 * σ ^ 2 / c ^ 3 :=
    fun y hy ↦ by
      have hpot : foldPotential ε y ≤ foldPotential ε (x_s - η) :=
        (foldPotential_strictMonoOn_left_saddle hε).monotoneOn
          ⟨hy.1, by linarith [hy.2]⟩ ⟨hleft_lt.le, by linarith⟩ hy.2
      have harg0 : 2 * (foldPotential ε y - foldPotential ε x_s) ≤ -(c ^ 3 / 512) := by linarith
      have harg : 2 * (foldPotential ε y - foldPotential ε x_s) / σ ^ 2 ≤
          -(c ^ 3 / (512 * σ ^ 2)) :=
        (div_le_div_of_nonneg_right harg0 (sq_nonneg σ)).trans_eq (by ring)
      exact (Real.exp_le_exp.mpr harg).trans hexp_bound
  calc ∫ y in leftWell ε..(x_s - η),
        Real.exp (2 * (foldPotential ε y - foldPotential ε x_s) / σ ^ 2)
      ≤ ∫ _ in leftWell ε..(x_s - η), (512 * σ ^ 2 / c ^ 3 : ℝ) :=
        intervalIntegral.integral_mono_on hleft_lt.le (hcf.intervalIntegrable _ _)
          intervalIntegrable_const hmono_pt
    _ = ((x_s - η) - leftWell ε) * (512 * σ ^ 2 / c ^ 3) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
    _ ≤ c * (512 * σ ^ 2 / c ^ 3) := mul_le_mul_of_nonneg_right hlen (by positivity)
    _ = 512 * σ ^ 2 / c ^ 2 := by field_simp [hc_pos.ne']

private lemma right_mid_integral_le {ε σ : ℝ} (hε : |ε| < epsCrit) (hε0 : 0 ≤ ε) (hσ : 0 < σ) :
    let x_s := saddlePoint ε
    let η := |deriv (deriv (foldPotential ε)) x_s| / 16
    0 ≤ ∫ y in (x_s + η)..(x_s + 1 / 2),
        Real.exp (2 * (foldPotential ε y - foldPotential ε x_s) / σ ^ 2) ∧
      ∫ y in (x_s + η)..(x_s + 1 / 2),
        Real.exp (2 * (foldPotential ε y - foldPotential ε x_s) / σ ^ 2) ≤
        32 * σ ^ 2 / |deriv (deriv (foldPotential ε)) x_s| ^ 2 := by
  intro x_s η
  set c := |deriv (deriv (foldPotential ε)) x_s|
  have hc_pos : 0 < c := (saddle_curv_bounds hε).1
  have hc_le : c ≤ 1 := (saddle_curv_bounds hε).2.1
  have hη_pos : 0 < η := by positivity
  have hη_le : η ≤ 1 / 2 := by dsimp only [η]; linarith
  set f : ℝ → ℝ := fun y ↦ Real.exp (2 * (foldPotential ε y - foldPotential ε x_s) / σ ^ 2)
  refine ⟨intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ (Real.exp_pos _).le, ?_⟩
  rw [(intervalIntegral.integral_comp_add_left f x_s).symm]
  set A : ℝ := c * η / (2 * σ ^ 2)
  have hA : 0 < A := by positivity
  have hcf : Continuous (fun z ↦ f (x_s + z)) :=
    (continuous_exp_sub ε 2 (foldPotential ε x_s) σ).comp (continuous_const.add continuous_id)
  have hcg : Continuous (fun z ↦ Real.exp (-A * z)) := by fun_prop
  have hle : ∀ z ∈ Icc η (1 / 2), f (x_s + z) ≤ Real.exp (-A * z) := fun z hz ↦ by
    apply Real.exp_le_exp.mpr
    have hz0 : z ∈ Icc 0 (1 / 2) := ⟨hη_pos.le.trans hz.1, hz.2⟩
    have hq : (c / 2) * z ^ 2 ≤ 2 * (foldPotential ε x_s - foldPotential ε (x_s + z)) :=
      saddle_right_mid_quad_lower hε hε0 hz0
    have hlin : (c / 2) * η * z ≤ (c / 2) * z ^ 2 := by
      have hηz : η * z ≤ z ^ 2 := by nlinarith only [hz.1, hz0.1]
      calc (c / 2) * η * z = (c / 2) * (η * z) := by ring
        _ ≤ (c / 2) * z ^ 2 := mul_le_mul_of_nonneg_left hηz (half_pos hc_pos).le
    have hneg : 2 * (foldPotential ε (x_s + z) - foldPotential ε x_s) ≤ -(c * η / 2 * z) := by
      linarith
    exact (div_le_div_of_nonneg_right hneg (sq_nonneg σ)).trans_eq (by dsimp only [A]; ring)
  let G : ℝ → ℝ := fun z ↦ -(A⁻¹) * Real.exp (-A * z)
  have hd : ∀ z ∈ uIcc η (1 / 2), HasDerivAt G (Real.exp (-A * z)) z := fun z _ ↦
    ((((hasDerivAt_id z).const_mul (-A)).exp).const_mul (-(A⁻¹))).congr_deriv
      (by simp; field_simp [hA.ne'])
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcg.intervalIntegrable _ _)
  have hG_bound : G (1 / 2) - G η ≤ A⁻¹ := by
    dsimp only [G]
    have h1 : Real.exp (-A * η) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have h2 : 0 < Real.exp (-A * (1 / 2)) := Real.exp_pos _
    have hinv : 0 ≤ A⁻¹ := inv_nonneg.mpr hA.le
    nlinarith
  have hA_eq : A⁻¹ = 32 * σ ^ 2 / c ^ 2 := by
    dsimp only [A, η, c]; field_simp [hc_pos.ne', hσ.ne']; ring
  exact (intervalIntegral.integral_mono_on hη_le (hcf.intervalIntegrable _ _)
    (hcg.intervalIntegrable _ _) hle).trans (by rw [hftc]; exact hG_bound.trans_eq hA_eq)

private lemma right_far_integral_le {ε σ : ℝ} (hε : |ε| < epsCrit) (hε0 : 0 ≤ ε) (hσ : 0 < σ) :
    0 ≤ ∫ y in (saddlePoint ε + 1 / 2)..rightWell ε,
        Real.exp (2 * (foldPotential ε y - foldPotential ε (saddlePoint ε)) / σ ^ 2) ∧
      ∫ y in (saddlePoint ε + 1 / 2)..rightWell ε,
        Real.exp (2 * (foldPotential ε y - foldPotential ε (saddlePoint ε)) / σ ^ 2) ≤
        64 * σ ^ 2 / |deriv (deriv (foldPotential ε)) (saddlePoint ε)| ^ 2 := by
  set x_s := saddlePoint ε; set c := |deriv (deriv (foldPotential ε)) x_s|
  have hc_pos : 0 < c := (saddle_curv_bounds hε).1
  have hc_le : c ≤ 1 := (saddle_curv_bounds hε).2.1
  have hgaps := saddle_well_gaps_of_nonneg hε hε0
  have hhalf_lt : x_s + 1 / 2 < rightWell ε := by linarith [hgaps.2.2.2.1]
  have hlen : rightWell ε - (x_s + 1 / 2) ≤ 2 := by linarith [hgaps.2.2.2.2.1]
  have hcf := continuous_exp_sub ε 2 (foldPotential ε x_s) σ
  refine ⟨intervalIntegral.integral_nonneg hhalf_lt.le fun _ _ ↦ (Real.exp_pos _).le, ?_⟩
  have hexp_bound : Real.exp (-(1 / (32 * σ ^ 2))) ≤ 32 * σ ^ 2 := by
    rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
    have hadd : 1 / (32 * σ ^ 2) ≤ Real.exp (1 / (32 * σ ^ 2)) := by
      linarith [Real.add_one_le_exp (1 / (32 * σ ^ 2))]
    have h1 : (32 * σ ^ 2) * (1 / (32 * σ ^ 2)) = 1 := by field_simp [hσ.ne']
    nlinarith [sq_nonneg σ]
  have hbar : (1 : ℝ) / 32 ≤ 2 * (foldPotential ε x_s - foldPotential ε (x_s + 1 / 2)) :=
    saddle_right_half_barrier hε hε0
  have hmono_pt : ∀ y ∈ Icc (x_s + 1 / 2) (rightWell ε),
      Real.exp (2 * (foldPotential ε y - foldPotential ε x_s) / σ ^ 2) ≤ 32 * σ ^ 2 :=
    fun y hy ↦ by
      have hpot : foldPotential ε y ≤ foldPotential ε (x_s + 1 / 2) :=
        (foldPotential_strictAntiOn_saddle_right hε).antitoneOn
          ⟨by linarith, hhalf_lt.le⟩ ⟨by linarith [hy.1], hy.2⟩ hy.1
      have harg0 : 2 * (foldPotential ε y - foldPotential ε x_s) ≤ -(1 / 32) := by linarith
      have harg : 2 * (foldPotential ε y - foldPotential ε x_s) / σ ^ 2 ≤ -(1 / (32 * σ ^ 2)) :=
        (div_le_div_of_nonneg_right harg0 (sq_nonneg σ)).trans_eq (by ring)
      exact (Real.exp_le_exp.mpr harg).trans hexp_bound
  have h64 : 64 * σ ^ 2 ≤ 64 * σ ^ 2 / c ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hc_pos)]
    nlinarith [sq_nonneg σ, show c ^ 2 ≤ 1 by nlinarith]
  calc ∫ y in (x_s + 1 / 2)..rightWell ε,
        Real.exp (2 * (foldPotential ε y - foldPotential ε x_s) / σ ^ 2)
      ≤ ∫ _ in (x_s + 1 / 2)..rightWell ε, (32 * σ ^ 2 : ℝ) :=
        intervalIntegral.integral_mono_on hhalf_lt.le (hcf.intervalIntegrable _ _)
          intervalIntegrable_const hmono_pt
    _ = (rightWell ε - (x_s + 1 / 2)) * (32 * σ ^ 2) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
    _ ≤ 2 * (32 * σ ^ 2) := mul_le_mul_of_nonneg_right hlen (by positivity)
    _ = 64 * σ ^ 2 := by ring
    _ ≤ 64 * σ ^ 2 / c ^ 2 := h64

private lemma abs_add_sub_add_add_le {a b c d e : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d) (he : 0 ≤ e) :
    |(a + b) - (c + d + e)| ≤ |b - c| + a + d + e := by
  have h1 := abs_add_le (b - c) a
  have h2 := abs_sub (b - c + a) d
  have h3 := abs_sub (b - c + a - d) e
  rw [abs_of_nonneg ha] at h1
  rw [abs_of_nonneg hd] at h2
  rw [abs_of_nonneg he] at h3
  rw [show (a + b) - (c + d + e) = (b - c + a) - d - e by ring]
  linarith

private lemma half_integrals_diff_le_of_nonneg {ε σ : ℝ} (hε : |ε| < epsCrit) (hε0 : 0 ≤ ε)
    (hσ : 0 < σ) :
    |(∫ y in leftWell ε..saddlePoint ε,
        Real.exp (2 * (foldPotential ε y - foldPotential ε (saddlePoint ε)) / σ ^ 2)) -
      (∫ y in saddlePoint ε..rightWell ε,
        Real.exp (2 * (foldPotential ε y - foldPotential ε (saddlePoint ε)) / σ ^ 2))| ≤
      616 * σ ^ 2 / |deriv (deriv (foldPotential ε)) (saddlePoint ε)| ^ 2 := by
  set x_s := saddlePoint ε; set c := |deriv (deriv (foldPotential ε)) x_s|; set η := c / 16
  set f : ℝ → ℝ := fun y ↦ Real.exp (2 * (foldPotential ε y - foldPotential ε x_s) / σ ^ 2)
  have hc := continuous_exp_sub ε 2 (foldPotential ε x_s) σ
  change Continuous f at hc
  have hL : ∫ y in leftWell ε..x_s, f y =
      (∫ y in leftWell ε..(x_s - η), f y) + ∫ y in (x_s - η)..x_s, f y :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (μ := volume) (leftWell ε) (x_s - η))
      (hc.intervalIntegrable (μ := volume) (x_s - η) x_s)).symm
  have hR1 : ∫ y in x_s..(x_s + 1 / 2), f y =
      (∫ y in x_s..(x_s + η), f y) + ∫ y in (x_s + η)..(x_s + 1 / 2), f y :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (μ := volume) x_s (x_s + η))
      (hc.intervalIntegrable (μ := volume) (x_s + η) (x_s + 1 / 2))).symm
  have hR2 : ∫ y in x_s..rightWell ε, f y =
      (∫ y in x_s..(x_s + 1 / 2), f y) + ∫ y in (x_s + 1 / 2)..rightWell ε, f y :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (μ := volume) x_s (x_s + 1 / 2))
      (hc.intervalIntegrable (μ := volume) (x_s + 1 / 2) (rightWell ε))).symm
  have h0 := central_integrals_diff_le hε hσ
  have h1 := left_tail_integral_le hε hε0 hσ
  have h2 := right_mid_integral_le hε hε0 hσ
  have h3 := right_far_integral_le hε hε0 hσ
  dsimp only [x_s, c, η, f] at hL hR1 hR2 h0 h1 h2 h3 ⊢
  rw [hL, hR2, hR1]
  exact (abs_add_sub_add_add_le h1.1 h2.1 h3.1).trans
    ((add_le_add (add_le_add (add_le_add h0 h1.2) h2.2) h3.2).trans_eq (by ring))

private lemma committorDenom_lower_bound {ε σ : ℝ} (hε : |ε| < epsCrit) (hε0 : 0 ≤ ε)
    (hσ : 0 < σ)
    (hsmall : σ < |deriv (deriv (foldPotential ε)) (saddlePoint ε)| ^ ((3 : ℝ) / 2) / 16) :
    (σ / Real.sqrt |deriv (deriv (foldPotential ε)) (saddlePoint ε)|) * Real.exp (-2) ≤
      ∫ y in leftWell ε..rightWell ε,
        Real.exp (2 * (foldPotential ε y - foldPotential ε (saddlePoint ε)) / σ ^ 2) := by
  set x_s := saddlePoint ε; set c := |deriv (deriv (foldPotential ε)) x_s|; set η := c / 16
  set δ₀ := σ / Real.sqrt c
  set f : ℝ → ℝ := fun y ↦ Real.exp (2 * (foldPotential ε y - foldPotential ε x_s) / σ ^ 2)
  have hc_pos : 0 < c := (saddle_curv_bounds hε).1
  have hsqrt_pos : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc_pos
  have hc32 : c ^ ((3 : ℝ) / 2) = c * Real.sqrt c := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hc_pos, Real.rpow_one,
      Real.sqrt_eq_rpow]
  have hδ₀_pos : 0 < δ₀ := div_pos hσ hsqrt_pos
  have hδ₀_lt : δ₀ < η := by
    rw [hc32] at hsmall
    calc δ₀ = σ / Real.sqrt c := rfl
      _ < (c * Real.sqrt c / 16) / Real.sqrt c := div_lt_div_of_pos_right hsmall hsqrt_pos
      _ = η := by dsimp only [η]; field_simp [hsqrt_pos.ne']
  have hgaps := saddle_well_gaps_of_nonneg hε hε0
  have hc_le := (saddle_curv_bounds hε).2.1
  have hord := leftWell_lt_xCrit_lt_saddlePoint_lt_rightWell hε
  have hr_gt : x_s + δ₀ < rightWell ε := by
    have : η < 1 := by dsimp only [η]; linarith
    linarith [hgaps.2.2.2.1]
  have hcf := continuous_exp_sub ε 2 (foldPotential ε x_s) σ
  change Continuous f at hcf
  have hsplit1 : ∫ y in leftWell ε..rightWell ε, f y =
      (∫ y in leftWell ε..x_s, f y) + ∫ y in x_s..rightWell ε, f y :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcf.intervalIntegrable (μ := volume) (leftWell ε) x_s)
      (hcf.intervalIntegrable (μ := volume) x_s (rightWell ε))).symm
  have hsplit2 : ∫ y in x_s..rightWell ε, f y =
      (∫ y in x_s..(x_s + δ₀), f y) + ∫ y in (x_s + δ₀)..rightWell ε, f y :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcf.intervalIntegrable (μ := volume) x_s (x_s + δ₀))
      (hcf.intervalIntegrable (μ := volume) (x_s + δ₀) (rightWell ε))).symm
  have hnn1 : 0 ≤ ∫ y in leftWell ε..x_s, f y :=
    intervalIntegral.integral_nonneg (by linarith [hord.1, hord.2.1]) fun _ _ ↦ (Real.exp_pos _).le
  have hnn2 : 0 ≤ ∫ y in (x_s + δ₀)..rightWell ε, f y :=
    intervalIntegral.integral_nonneg hr_gt.le fun _ _ ↦ (Real.exp_pos _).le
  have hpt : ∀ y ∈ Icc x_s (x_s + δ₀), Real.exp (-2) ≤ f y := fun y hy ↦ by
    apply Real.exp_le_exp.mpr
    have hz : y - x_s ∈ Icc 0 η := ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hq := (saddle_quad_two_sided hε (s := 1) (z := y - x_s) (one_pow 2) hz).2
    rw [one_mul, add_sub_cancel] at hq
    have hz_sq : (y - x_s) ^ 2 ≤ δ₀ ^ 2 := by nlinarith [hz.1, hy.2]
    have h2c : 2 * c * (y - x_s) ^ 2 ≤ 2 * σ ^ 2 := by
      have hδ_sq : c * δ₀ ^ 2 = σ ^ 2 := by
        dsimp only [δ₀]; rw [div_pow, Real.sq_sqrt hc_pos.le]; field_simp [hc_pos.ne']
      nlinarith
    have harg : -2 * σ ^ 2 ≤ 2 * (foldPotential ε y - foldPotential ε x_s) := by linarith
    exact (le_div_iff₀ (sq_pos_of_pos hσ)).mpr (by linarith)
  have hsub_lb : δ₀ * Real.exp (-2) ≤ ∫ y in x_s..(x_s + δ₀), f y :=
    calc δ₀ * Real.exp (-2) = ((x_s + δ₀) - x_s) * Real.exp (-2) := by ring
      _ = ∫ _ in x_s..(x_s + δ₀), Real.exp (-2) := by
          rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left]
      _ ≤ ∫ y in x_s..(x_s + δ₀), f y :=
          intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
            (hcf.intervalIntegrable _ _) hpt
  change δ₀ * Real.exp (-2) ≤ ∫ y in leftWell ε..rightWell ε, f y
  rw [hsplit1, hsplit2]
  linarith

private lemma foldCommittor_saddlePoint_sub_half_le_of_nonneg {ε σ : ℝ} (hε : |ε| < epsCrit)
    (hε0 : 0 ≤ ε) (hσ : 0 < σ) :
    |foldCommittor ε σ (saddlePoint ε) - 1 / 2| ≤
      308 * Real.exp 2 *
        (σ / |deriv (deriv (foldPotential ε)) (saddlePoint ε)| ^ ((3 : ℝ) / 2)) := by
  set x_s := saddlePoint ε; set c := |deriv (deriv (foldPotential ε)) x_s|
  have hc_pos : 0 < c := (saddle_curv_bounds hε).1
  rcases le_or_gt (c ^ ((3 : ℝ) / 2) / 16) σ with hbig | hsmall
  · have hord := leftWell_lt_xCrit_lt_saddlePoint_lt_rightWell hε
    have hmem := foldCommittor_mem_Icc (x := x_s) hε hσ.ne'
      ⟨by linarith [hord.1, hord.2.1], by linarith [hord.2.2.1, hord.2.2.2]⟩
    have hhalf : |foldCommittor ε σ x_s - 1 / 2| ≤ 1 / 2 :=
      abs_sub_le_iff.mpr ⟨by linarith [hmem.2], by linarith [hmem.1]⟩
    have hc32_pos : 0 < c ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hc_pos _
    have h8 : 1 / 2 ≤ 8 * (σ / c ^ ((3 : ℝ) / 2)) := by
      have : 1 / 2 = 8 * ((c ^ ((3 : ℝ) / 2) / 16) / c ^ ((3 : ℝ) / 2)) := by
        field_simp [hc32_pos.ne']; ring
      rw [this]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hbig hc32_pos.le) (by norm_num)
    have hexp : (1 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    have hrhs_nn : 0 ≤ σ / c ^ ((3 : ℝ) / 2) := div_nonneg hσ.le hc32_pos.le
    dsimp only [x_s, c] at hhalf h8 hrhs_nn ⊢
    nlinarith
  · set f : ℝ → ℝ := fun y ↦ Real.exp (2 * (foldPotential ε y - foldPotential ε x_s) / σ ^ 2)
    have hcf := (continuous_exp_sub ε 2 (foldPotential ε x_s) σ).intervalIntegrable (μ := volume)
    change ∀ a b, IntervalIntegrable f volume a b at hcf
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals
      (hcf (leftWell ε) x_s) (hcf x_s (rightWell ε))).symm
    set L := ∫ y in leftWell ε..x_s, f y
    set R := ∫ y in x_s..rightWell ε, f y
    set D := ∫ y in leftWell ε..rightWell ε, f y
    have hden_pos : 0 < D := committorDenom_pos hε σ
    have hdiff_eq : foldCommittor ε σ (saddlePoint ε) - 1 / 2 = (L - R) / (2 * D) := by
      rw [foldCommittor_eq_ratio_sub ε hσ.ne' (foldPotential ε x_s) x_s]
      change (L / D) - 1 / 2 = (L - R) / (2 * D)
      have hsplit' : D = L + R := hsplit
      rw [hsplit'] at hden_pos ⊢
      field_simp [hden_pos.ne']; ring
    have hnum := half_integrals_diff_le_of_nonneg hε hε0 hσ
    have hden_lb := committorDenom_lower_bound hε hε0 hσ hsmall
    have hsqrt_pos : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc_pos
    have hc32 : c ^ ((3 : ℝ) / 2) = c * Real.sqrt c := by
      rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hc_pos, Real.rpow_one,
        Real.sqrt_eq_rpow]
    rw [hdiff_eq, abs_div, abs_of_pos (mul_pos two_pos hden_pos)]
    calc |L - R| / (2 * D)
        ≤ (616 * σ ^ 2 / c ^ 2) / (2 * D) := div_le_div_of_nonneg_right hnum (by positivity)
      _ ≤ (616 * σ ^ 2 / c ^ 2) / (2 * ((σ / Real.sqrt c) * Real.exp (-2))) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul_of_nonneg_left hden_lb zero_le_two)
      _ = 308 * Real.exp 2 * (σ / c ^ ((3 : ℝ) / 2)) := by
          rw [hc32, Real.exp_neg]
          field_simp [hσ.ne', hc_pos.ne', hsqrt_pos.ne']
          rw [Real.sq_sqrt hc_pos.le]; ring

/-- Uniform quantitative error bound at the saddle (Eq. 126):
$|q_+^\epsilon(x_s^\epsilon) - \frac{1}{2}| \le
308\,\mathrm{e}^2\,\sigma / |U_\epsilon''(x_s^\epsilon)|^{3/2}$
for all $|\epsilon| < \epsilon_c$ and $\sigma > 0$. -/
theorem foldCommittor_saddlePoint_sub_half_le {ε σ : ℝ} (hε : |ε| < epsCrit) (hσ : 0 < σ) :
    |foldCommittor ε σ (saddlePoint ε) - 1 / 2| ≤
      308 * Real.exp 2 *
        (σ / |deriv (deriv (foldPotential ε)) (saddlePoint ε)| ^ ((3 : ℝ) / 2)) := by
  rcases le_or_gt 0 ε with hε0 | hε0
  · exact foldCommittor_saddlePoint_sub_half_le_of_nonneg hε hε0 hσ
  · have hε' : |-ε| < epsCrit := by simpa using hε
    rw [← abs_foldCommittor_neg_saddlePoint_sub_half hε hσ.ne',
      ← abs_deriv_deriv_foldPotential_saddlePoint_neg_eq hε]
    exact foldCommittor_saddlePoint_sub_half_le_of_nonneg hε' (by linarith) hσ

/-- Uniform error bound at the saddle (Eq. 126):
$q_+^\epsilon(x_s^\epsilon) - \frac{1}{2} = O(\sigma / |U_\epsilon''(x_s^\epsilon)|^{3/2})$
jointly on $\{(\epsilon, \sigma) : |\epsilon| < \epsilon_c,\ \sigma > 0\}$. -/
theorem foldCommittor_saddlePoint_sub_half_isBigO :
    (fun p : ℝ × ℝ ↦ foldCommittor p.1 p.2 (saddlePoint p.1) - 1 / 2)
      =O[𝓟 {p : ℝ × ℝ | |p.1| < epsCrit ∧ 0 < p.2}]
      (fun p : ℝ × ℝ ↦
        p.2 / |deriv (deriv (foldPotential p.1)) (saddlePoint p.1)| ^ ((3 : ℝ) / 2)) := by
  refine isBigO_iff.mpr ⟨308 * Real.exp 2, eventually_principal.mpr fun p hp ↦ ?_⟩
  rw [Real.norm_eq_abs,
    Real.norm_of_nonneg (div_nonneg hp.2.le (Real.rpow_nonneg (abs_nonneg _) _))]
  exact foldCommittor_saddlePoint_sub_half_le hp.1 hp.2

/-- Saddle committor correction in the approach to the fold ($\delta \to 0^+$):
$q_+^{\epsilon_c-\delta(\sigma)}(x_s) - \frac{1}{2} = O(\sigma\,\delta(\sigma)^{-3/4})$
(TeX line 2187), which is negligible on the Kramers window ($\sigma^{4/3} = o(\delta)$) and
$O(1)$ inside the stochastic fold layer ($\delta \sim \sigma^{4/3}$). -/
theorem foldCommittor_saddlePoint_sub_half_kramers_isBigO {δ : ℝ → ℝ}
    (hδ_pos : ∀ᶠ σ in 𝓝[>] (0 : ℝ), 0 < δ σ)
    (hδ_0 : Tendsto δ (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    (fun σ ↦ foldCommittor (epsCrit - δ σ) σ (saddlePoint (epsCrit - δ σ)) - 1 / 2) =O[𝓝[>] 0]
      (fun σ ↦ σ * δ σ ^ (-(3 / 4 : ℝ))) := by
  have hδ_gt : Tendsto δ (𝓝[>] 0) (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨hδ_0, hδ_pos⟩
  have h_eps : ∀ᶠ σ in 𝓝[>] (0 : ℝ), |epsCrit - δ σ| < epsCrit :=
    (hδ_gt.eventually (Ioo_mem_nhdsGT (mul_pos two_pos epsCrit_pos))).mono fun σ hδ ↦
      abs_lt.mpr ⟨by linarith [hδ.2], by linarith [hδ.1]⟩
  have hp_tend : Tendsto (fun σ ↦ (epsCrit - δ σ, σ)) (𝓝[>] 0)
      (𝓟 {p : ℝ × ℝ | |p.1| < epsCrit ∧ 0 < p.2}) :=
    tendsto_principal.mpr (h_eps.and eventually_mem_nhdsWithin)
  have hO1 := foldCommittor_saddlePoint_sub_half_isBigO.comp_tendsto hp_tend
  have hcurv : (fun σ ↦ |deriv (deriv (foldPotential (epsCrit - δ σ)))
      (saddlePoint (epsCrit - δ σ))|) ~[𝓝[>] 0]
      (fun σ ↦ 2 * (3 : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (δ σ)) :=
    abs_deriv_deriv_foldPotential_saddlePoint_isEquivalent.comp_tendsto hδ_gt
  have hlim : Tendsto (fun σ ↦ (2 * (3 : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (δ σ)) /
      |deriv (deriv (foldPotential (epsCrit - δ σ))) (saddlePoint (epsCrit - δ σ))|)
      (𝓝[>] 0) (𝓝 1) :=
    (isEquivalent_iff_tendsto_one (h_eps.mono fun σ hσ ↦
      abs_ne_zero.mpr (deriv_deriv_foldPotential_saddlePoint_neg hσ).ne)).mp hcurv.symm
  have hlim32 : Tendsto (fun σ ↦ ((2 * (3 : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (δ σ)) /
      |deriv (deriv (foldPotential (epsCrit - δ σ))) (saddlePoint (epsCrit - δ σ))|) ^
      ((3 : ℝ) / 2)) (𝓝[>] 0) (𝓝 1) := by
    simpa [Real.one_rpow] using hlim.rpow_const (Or.inl one_ne_zero)
  have hbd : ∀ᶠ σ in 𝓝[>] (0 : ℝ),
      ((2 * (3 : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (δ σ)) /
        |deriv (deriv (foldPotential (epsCrit - δ σ))) (saddlePoint (epsCrit - δ σ))|) ^
        ((3 : ℝ) / 2) ≤ 2 :=
    hlim32.eventually (Iic_mem_nhds (by norm_num : (1 : ℝ) < 2))
  have hO2 : (fun σ ↦ σ / |deriv (deriv (foldPotential (epsCrit - δ σ)))
        (saddlePoint (epsCrit - δ σ))| ^ ((3 : ℝ) / 2)) =O[𝓝[>] 0]
      (fun σ ↦ σ * δ σ ^ (-(3 / 4 : ℝ))) := by
    refine isBigO_iff.mpr ⟨2 * (2 * (3 : ℝ) ^ ((1 : ℝ) / 4)) ^ (-((3 : ℝ) / 2)), ?_⟩
    filter_upwards [h_eps, hδ_pos, eventually_mem_nhdsWithin, hbd] with σ hσ_eps hδs
        (hσ : 0 < σ) hratio
    set c := |deriv (deriv (foldPotential (epsCrit - δ σ))) (saddlePoint (epsCrit - δ σ))|
    have hc_pos : 0 < c := abs_pos.mpr (deriv_deriv_foldPotential_saddlePoint_neg hσ_eps).ne
    have hK_pos : 0 < 2 * (3 : ℝ) ^ ((1 : ℝ) / 4) := by positivity
    have hδ34_pos : 0 < δ σ ^ ((3 : ℝ) / 4) := Real.rpow_pos_of_pos hδs _
    have hc32_pos : 0 < c ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hc_pos _
    have hK32_pos : 0 < (2 * (3 : ℝ) ^ ((1 : ℝ) / 4)) ^ ((3 : ℝ) / 2) :=
      Real.rpow_pos_of_pos hK_pos _
    rw [Real.norm_of_nonneg (div_nonneg hσ.le hc32_pos.le),
      Real.norm_of_nonneg (mul_nonneg hσ.le (Real.rpow_nonneg hδs.le _))]
    have hrp_den : (2 * (3 : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (δ σ)) ^ ((3 : ℝ) / 2) =
        (2 * (3 : ℝ) ^ ((1 : ℝ) / 4)) ^ ((3 : ℝ) / 2) * δ σ ^ ((3 : ℝ) / 4) := by
      rw [Real.mul_rpow hK_pos.le (Real.sqrt_nonneg _), Real.sqrt_eq_rpow (δ σ),
        ← Real.rpow_mul hδs.le, show ((1 : ℝ) / 2) * ((3 : ℝ) / 2) = (3 : ℝ) / 4 by norm_num]
    rw [Real.div_rpow (by positivity) hc_pos.le, hrp_den] at hratio
    have hdiv : 1 / c ^ ((3 : ℝ) / 2) ≤ 2 * (2 * (3 : ℝ) ^ ((1 : ℝ) / 4)) ^ (-((3 : ℝ) / 2)) *
        δ σ ^ (-(3 / 4 : ℝ)) := by
      rw [Real.rpow_neg hK_pos.le, Real.rpow_neg hδs.le]
      have h1 : (2 * (3 : ℝ) ^ ((1 : ℝ) / 4)) ^ ((3 : ℝ) / 2) * δ σ ^ ((3 : ℝ) / 4) ≤
          2 * c ^ ((3 : ℝ) / 2) := (div_le_iff₀ hc32_pos).mp hratio
      calc 1 / c ^ ((3 : ℝ) / 2)
          ≤ 2 / ((2 * (3 : ℝ) ^ ((1 : ℝ) / 4)) ^ ((3 : ℝ) / 2) * δ σ ^ ((3 : ℝ) / 4)) := by
            rw [div_le_div_iff₀ hc32_pos (mul_pos hK32_pos hδ34_pos)]; linarith
        _ = 2 * ((2 * (3 : ℝ) ^ ((1 : ℝ) / 4)) ^ ((3 : ℝ) / 2))⁻¹ *
              (δ σ ^ ((3 : ℝ) / 4))⁻¹ := by rw [div_eq_mul_inv, mul_inv]; ring
    calc σ / c ^ ((3 : ℝ) / 2) = σ * (1 / c ^ ((3 : ℝ) / 2)) := by ring
      _ ≤ σ * (2 * (2 * (3 : ℝ) ^ ((1 : ℝ) / 4)) ^ (-((3 : ℝ) / 2)) *
            δ σ ^ (-(3 / 4 : ℝ))) := mul_le_mul_of_nonneg_left hdiv hσ.le
      _ = 2 * (2 * (3 : ℝ) ^ ((1 : ℝ) / 4)) ^ (-((3 : ℝ) / 2)) *
            (σ * δ σ ^ (-(3 / 4 : ℝ))) := by ring
  exact hO1.trans hO2

/-- Factor-$1/2$ saddle committor limit outside the stochastic fold layer
($\sigma^{4/3} = o(\delta(\sigma))$, TeX line 2187). -/
theorem foldCommittor_saddlePoint_kramers_tendsto {δ : ℝ → ℝ}
    (hδ_pos : ∀ᶠ σ in 𝓝[>] (0 : ℝ), 0 < δ σ)
    (hδ_0 : Tendsto δ (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hkram : foldLayerScale =o[𝓝[>] (0 : ℝ)] δ) :
    Tendsto (fun σ ↦ foldCommittor (epsCrit - δ σ) σ (saddlePoint (epsCrit - δ σ)))
      (𝓝[>] 0) (𝓝 (1 / 2)) := by
  have hδ_gt : Tendsto δ (𝓝[>] 0) (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨hδ_0, hδ_pos⟩
  have h_eps : ∀ᶠ σ in 𝓝[>] (0 : ℝ), |epsCrit - δ σ| < epsCrit :=
    (hδ_gt.eventually (Ioo_mem_nhdsGT (mul_pos two_pos epsCrit_pos))).mono fun σ hδ ↦
      abs_lt.mpr ⟨by linarith [hδ.2], by linarith [hδ.1]⟩
  have hO : (fun σ ↦ foldCommittor (epsCrit - δ σ) σ (saddlePoint (epsCrit - δ σ)) - 1 / 2)
      =O[𝓝[>] 0] (fun σ ↦ σ / |deriv (deriv (foldPotential (epsCrit - δ σ)))
        (saddlePoint (epsCrit - δ σ))| ^ ((3 : ℝ) / 2)) :=
    isBigO_iff.mpr ⟨308 * Real.exp 2,
      (h_eps.and eventually_mem_nhdsWithin).mono fun σ ⟨hσε, (hσ : 0 < σ)⟩ ↦ by
        rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
        exact foldCommittor_saddlePoint_sub_half_le hσε hσ⟩
  have ht := (quasipotentialBarrier_div_sq_tendsto_atTop_of_kramers hδ_pos hδ_0 hkram).2
  have hzero : Tendsto (fun σ ↦
      foldCommittor (epsCrit - δ σ) σ (saddlePoint (epsCrit - δ σ)) - 1 / 2)
      (𝓝[>] 0) (𝓝 0) := hO.trans_tendsto ht
  have hhalf : Tendsto (fun σ ↦
      (foldCommittor (epsCrit - δ σ) σ (saddlePoint (epsCrit - δ σ)) - 1 / 2) + 1 / 2)
      (𝓝[>] 0) (𝓝 (0 + 1 / 2)) := hzero.add_const (1 / 2 : ℝ)
  rw [zero_add] at hhalf
  exact hhalf.congr (fun σ ↦ by ring)

/-- Factor-$1/2$ saddle committor limit $q_+^\epsilon(x_s^\epsilon) \to \frac{1}{2}$ (Eq. 126). -/
theorem foldCommittor_saddlePoint_tendsto {ε : ℝ} (hε : |ε| < epsCrit) :
    Tendsto (fun σ : ℝ ↦ foldCommittor ε σ (saddlePoint ε)) (𝓝[>] 0) (𝓝 (1 / 2)) := by
  have hO : (fun σ : ℝ ↦ foldCommittor ε σ (saddlePoint ε) - 1 / 2) =O[𝓝[>] 0]
      (fun σ ↦ σ / |deriv (deriv (foldPotential ε)) (saddlePoint ε)| ^ ((3 : ℝ) / 2)) :=
    isBigO_iff.mpr ⟨308 * Real.exp 2, eventually_mem_nhdsWithin.mono fun σ (hσ : 0 < σ) ↦ by
      rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
      exact foldCommittor_saddlePoint_sub_half_le hε hσ⟩
  have ht : Tendsto (fun σ : ℝ ↦
      σ / |deriv (deriv (foldPotential ε)) (saddlePoint ε)| ^ ((3 : ℝ) / 2)) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((continuous_id (X := ℝ).div_const _).tendsto 0).mono_left nhdsWithin_le_nhds
  simpa using (hO.trans_tendsto ht).const_add (1 / 2 : ℝ) |>.congr (fun σ ↦ by ring)

private lemma foldCommittor_saddlePoint_isEquivalent {ε : ℝ} (hε : |ε| < epsCrit) :
    (fun σ : ℝ ↦ foldCommittor ε σ (saddlePoint ε)) ~[𝓝[>] 0] (fun _ ↦ (1 / 2 : ℝ)) :=
  (isEquivalent_iff_tendsto_one (Eventually.of_forall fun _ ↦ by norm_num)).mpr <| by
    rw [Pi.div_def]; simpa using (foldCommittor_saddlePoint_tendsto hε).div_const (1 / 2 : ℝ)

/-- Half-interval Laplace asymptotic for the left committor numerator (Eq. 126). -/
theorem committorNum_saddlePoint_isEquivalent {ε : ℝ} (hε : |ε| < epsCrit) :
    (fun σ : ℝ ↦ ∫ y in leftWell ε..saddlePoint ε,
      Real.exp (2 * (foldPotential ε y - foldPotential ε (saddlePoint ε)) / σ ^ 2)) ~[𝓝[>] 0]
      (fun σ ↦ (σ / 2) *
        Real.sqrt (Real.pi / |deriv (deriv (foldPotential ε)) (saddlePoint ε)|)) := by
  refine IsEquivalent.congr_right (IsEquivalent.congr_left
    ((foldCommittor_saddlePoint_isEquivalent hε).mul (committorDenom_isEquivalent hε))
    (eventually_mem_nhdsWithin.mono fun σ (hσ : 0 < σ) ↦ ?_))
    (Eventually.of_forall fun σ ↦ by dsimp; ring)
  dsimp only [Pi.mul_apply]
  rw [foldCommittor_eq_ratio_sub ε hσ.ne' (foldPotential ε (saddlePoint ε)) (saddlePoint ε),
    div_mul_cancel₀ _ (committorDenom_pos hε σ).ne']

/-! ### 3. Stationary Density, Doob Q-Process, and Matkowsky--Schuss Escape Clock -/

/-- Unnormalized Gibbs weight $\tilde{\rho}_\epsilon(x) = \exp(-2 U_\epsilon(x)/\sigma^2)$. -/
@[expose] def unnormStationaryWeight (ε σ x : ℝ) : ℝ := Real.exp (-2 * foldPotential ε x / σ ^ 2)
/-- Definitional equality for `unnormStationaryWeight`. -/
lemma unnormStationaryWeight_def (ε σ : ℝ) :
    unnormStationaryWeight ε σ = fun x ↦ Real.exp (-2 * foldPotential ε x / σ ^ 2) := rfl
/-- Pointwise evaluation of `unnormStationaryWeight`. -/
@[simp, grind =] lemma unnormStationaryWeight_apply (ε σ x : ℝ) :
    unnormStationaryWeight ε σ x = Real.exp (-2 * foldPotential ε x / σ ^ 2) := rfl
/-- Strict positivity of `unnormStationaryWeight`. -/
theorem unnormStationaryWeight_pos (ε σ x : ℝ) : 0 < unnormStationaryWeight ε σ x := Real.exp_pos _
/-- Continuity of `unnormStationaryWeight ε σ`. -/
lemma continuous_unnormStationaryWeight (ε σ : ℝ) : Continuous (unnormStationaryWeight ε σ) :=
  unnormStationaryWeight_def ε σ ▸ continuous_exp_fold ε (-2) σ

/-- Global integrability of $\tilde{\rho}_\epsilon$ on $\mathbb{R}$ for $\sigma \ne 0$. -/
theorem integrable_unnormStationaryWeight (ε : ℝ) {σ : ℝ} (hσ : σ ≠ 0) :
    Integrable (unnormStationaryWeight ε σ) := by
  refine Integrable.mono' ((integrable_exp_neg_mul_sq (div_pos zero_lt_one
      (sq_pos_of_ne_zero hσ))).const_mul (Real.exp (2 * (4 + ε ^ 2 / 4) / σ ^ 2)))
    (continuous_unnormStationaryWeight ε σ).aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (unnormStationaryWeight_pos ε σ x).le, unnormStationaryWeight_apply,
    ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hq : x ^ 2 / 2 - (4 + ε ^ 2 / 4) ≤ foldPotential ε x := by
    rw [foldPotential_apply]; nlinarith [sq_nonneg (x ^ 2 / 2 - 2), sq_nonneg (x - ε / 2)]
  linarith [div_le_div_of_nonneg_right (mul_le_mul_of_nonpos_left hq (by norm_num : (-2 : ℝ) ≤ 0))
    (sq_nonneg σ), show (-2 * (x ^ 2 / 2 - (4 + ε ^ 2 / 4))) / σ ^ 2 =
      2 * (4 + ε ^ 2 / 4) / σ ^ 2 + -(1 / σ ^ 2) * x ^ 2 by ring]

/-- Partition function $Z_\epsilon = \int_{\mathbb{R}} \exp(-2 U_\epsilon(x)/\sigma^2)\,dx$. -/
@[expose] def stationaryPartition (ε σ : ℝ) : ℝ := ∫ x : ℝ, unnormStationaryWeight ε σ x
/-- Definitional equality for `stationaryPartition`. -/
lemma stationaryPartition_def (ε σ : ℝ) :
    stationaryPartition ε σ = ∫ x : ℝ, unnormStationaryWeight ε σ x := rfl
/-- Positivity of the partition function $Z_\epsilon > 0$ for $\sigma \ne 0$. -/
theorem stationaryPartition_pos (ε : ℝ) {σ : ℝ} (hσ : σ ≠ 0) : 0 < stationaryPartition ε σ := by
  rw [stationaryPartition_def]
  have h01 : 0 < ∫ x in (0 : ℝ)..1, unnormStationaryWeight ε σ x :=
    intervalIntegral.integral_pos zero_lt_one (continuous_unnormStationaryWeight ε σ).continuousOn
      (fun x _ ↦ (unnormStationaryWeight_pos ε σ x).le)
      ⟨0, ⟨le_rfl, zero_le_one⟩, unnormStationaryWeight_pos ε σ 0⟩
  rw [intervalIntegral.integral_of_le zero_le_one] at h01
  exact h01.trans_le (setIntegral_le_integral (integrable_unnormStationaryWeight ε hσ)
    (Eventually.of_forall fun x ↦ (unnormStationaryWeight_pos ε σ x).le))

/-- Normalized stationary density
$\rho_\epsilon(x) = Z_\epsilon^{-1}\exp(-2U_\epsilon(x)/\sigma^2)$ (Eq. 118). -/
@[expose] def foldStationaryDensity (ε σ x : ℝ) : ℝ :=
  unnormStationaryWeight ε σ x / stationaryPartition ε σ
/-- Definitional equality for `foldStationaryDensity`. -/
lemma foldStationaryDensity_def (ε σ : ℝ) :
    foldStationaryDensity ε σ = fun x ↦ unnormStationaryWeight ε σ x / stationaryPartition ε σ :=
  rfl
/-- Strict positivity of `foldStationaryDensity` for $\sigma \ne 0$. -/
theorem foldStationaryDensity_pos (ε : ℝ) {σ : ℝ} (hσ : σ ≠ 0) (x : ℝ) :
    0 < foldStationaryDensity ε σ x :=
  div_pos (unnormStationaryWeight_pos ε σ x) (stationaryPartition_pos ε hσ)
/-- Total mass normalization $\int_{\mathbb{R}} \rho_\epsilon(x)\,dx = 1$ for $\sigma \ne 0$. -/
theorem integral_foldStationaryDensity_eq_one (ε : ℝ) {σ : ℝ} (hσ : σ ≠ 0) :
    ∫ x : ℝ, foldStationaryDensity ε σ x = 1 := by
  rw [foldStationaryDensity_def]; simp_rw [div_eq_mul_inv, integral_mul_const]
  exact mul_inv_cancel₀ (stationaryPartition_pos ε hσ).ne'
/-- Pointwise derivative $\rho_\epsilon'(x) = \frac{2 b_\epsilon(x)}{\sigma^2} \rho_\epsilon(x)$. -/
theorem hasDerivAt_foldStationaryDensity (ε σ x : ℝ) :
    HasDerivAt (foldStationaryDensity ε σ)
      ((2 * foldDrift ε x / σ ^ 2) * foldStationaryDensity ε σ x) x := by
  rw [foldStationaryDensity_def, unnormStationaryWeight_def]
  have hd : HasDerivAt (fun y ↦ -2 * foldPotential ε y / σ ^ 2) (2 * foldDrift ε x / σ ^ 2) x :=
    (((hasDerivAt_foldPotential ε x).const_mul (-2)).div_const _).congr_deriv
      (by rw [foldDrift_apply]; ring)
  exact (hd.exp.div_const (stationaryPartition ε σ)).congr_deriv (by ring)
/-- Zero-flux identity $b_\epsilon(x)\rho_\epsilon(x) - \frac{\sigma^2}{2}\rho_\epsilon'(x) = 0$. -/
theorem foldStationaryDensity_zero_flux (ε : ℝ) {σ : ℝ} (hσ : σ ≠ 0) (x : ℝ) :
    foldDrift ε x * foldStationaryDensity ε σ x -
      (σ ^ 2 / 2) * deriv (foldStationaryDensity ε σ) x = 0 := by
  rw [(hasDerivAt_foldStationaryDensity ε σ x).deriv]; field_simp [hσ]; ring
/-- Fokker--Planck stationarity $K_\epsilon^* \rho_\epsilon = 0$ (Eq. 118). -/
theorem foldStationaryDensity_fokkerPlanck (ε : ℝ) {σ : ℝ} (hσ : σ ≠ 0) (x : ℝ) :
    deriv (fun y ↦ foldDrift ε y * foldStationaryDensity ε σ y -
      (σ ^ 2 / 2) * deriv (foldStationaryDensity ε σ) y) x = 0 := by
  rw [show (fun y ↦ foldDrift ε y * foldStationaryDensity ε σ y -
      (σ ^ 2 / 2) * deriv (foldStationaryDensity ε σ) y) = fun _ ↦ (0 : ℝ) from
    funext (foldStationaryDensity_zero_flux ε hσ)]
  exact deriv_const x 0

/-- Doob conditioned $Q$-process generator (Eq. 119). -/
@[expose] def foldQGenerator (ε σ : ℝ) (h f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ProbabilityTheory.diffusionGenerator (fun y ↦ foldDrift ε y + σ ^ 2 * (deriv h y / h y))
    (fun _ ↦ σ ^ 2) f x
/-- Definitional equality for `foldQGenerator`. -/
lemma foldQGenerator_def (ε σ : ℝ) (h : ℝ → ℝ) :
    foldQGenerator ε σ h = ProbabilityTheory.diffusionGenerator
      (fun y ↦ foldDrift ε y + σ ^ 2 * (deriv h y / h y)) (fun _ ↦ σ ^ 2) := rfl
/-- Pointwise evaluation of `foldQGenerator`. -/
@[simp, grind =] lemma foldQGenerator_apply (ε σ : ℝ) (h f : ℝ → ℝ) (x : ℝ) :
    foldQGenerator ε σ h f x =
      (foldDrift ε x + σ ^ 2 * (deriv h x / h x)) * deriv f x +
        (1 / 2 : ℝ) * σ ^ 2 * deriv (deriv f) x := rfl

/-- Algebraic Doob generator identity:
$K^Q f = h^{-1} K_\epsilon(h f) - h^{-1} (K_\epsilon h) f$. -/
theorem foldQGenerator_eq_doob (ε σ : ℝ) {h f : ℝ → ℝ} (hh : ContDiff ℝ 2 h)
    (hf : ContDiff ℝ 2 f) {x : ℝ} (hx : h x ≠ 0) :
    foldQGenerator ε σ h f x = (h x)⁻¹ * foldGenerator ε σ (fun y ↦ h y * f y) x -
      (h x)⁻¹ * foldGenerator ε σ h x * f x := by
  have hd1 : deriv (fun y ↦ h y * f y) = fun y ↦ deriv h y * f y + h y * deriv f y := funext fun y ↦
    ((hh.differentiable two_ne_zero y).hasDerivAt.mul
      (hf.differentiable two_ne_zero y).hasDerivAt).deriv
  have hd2 : deriv (deriv (fun y ↦ h y * f y)) x =
      deriv (deriv h) x * f x + 2 * deriv h x * deriv f x + h x * deriv (deriv f) x := by
    rw [hd1]
    exact (((hh.differentiable_deriv_two x).hasDerivAt.mul
        (hf.differentiable two_ne_zero x).hasDerivAt).add
      ((hh.differentiable two_ne_zero x).hasDerivAt.mul
        (hf.differentiable_deriv_two x).hasDerivAt)).deriv.trans (by ring)
  rw [foldQGenerator_apply, foldGenerator_apply, foldGenerator_apply, hd2, hd1]
  field_simp [hx]; ring

/-- Eigenfunction Doob identity: if $K_\epsilon h = -\kappa h$,
then $K^Q f = h^{-1} K_\epsilon(h f) + \kappa f$. -/
theorem foldQGenerator_eq_doob_of_eigenfunction (ε σ κ : ℝ) {h f : ℝ → ℝ} (hh : ContDiff ℝ 2 h)
    (hf : ContDiff ℝ 2 f) {x : ℝ} (hx : h x ≠ 0) (heig : foldGenerator ε σ h x = -κ * h x) :
    foldQGenerator ε σ h f x = (h x)⁻¹ * foldGenerator ε σ (fun y ↦ h y * f y) x + κ * f x := by
  rw [foldQGenerator_eq_doob ε σ hh hf hx, heig]; field_simp [hx]; ring

/-- Conditioned $Q$-process invariant density $h(x)^2 \rho_\epsilon(x)$ (Eq. 120). -/
@[expose] def foldQInvariantDensity (ε σ : ℝ) (h : ℝ → ℝ) (x : ℝ) : ℝ :=
  h x ^ 2 * foldStationaryDensity ε σ x
/-- Definitional equality for `foldQInvariantDensity`. -/
lemma foldQInvariantDensity_def (ε σ : ℝ) (h : ℝ → ℝ) :
    foldQInvariantDensity ε σ h = fun x ↦ h x ^ 2 * foldStationaryDensity ε σ x := rfl

private lemma hasDerivAt_foldQInvariantDensity_mul_deriv (ε : ℝ) {σ : ℝ} (hσ : σ ≠ 0)
    {h f : ℝ → ℝ} (hh : ContDiff ℝ 2 h) (hf : ContDiff ℝ 2 f) (x : ℝ) :
    HasDerivAt (fun y ↦ foldQInvariantDensity ε σ h y * deriv f y)
      ((2 / σ ^ 2) * (foldQInvariantDensity ε σ h x * foldQGenerator ε σ h f x)) x := by
  have hdh := (hh.differentiable two_ne_zero x).hasDerivAt
  have hsq : HasDerivAt (fun y ↦ h y ^ 2) (2 * h x * deriv h x) x :=
    ((hdh.mul hdh).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ sq (h y))).congr_deriv
      (by ring)
  have hqd : HasDerivAt (foldQInvariantDensity ε σ h)
      (2 * h x * deriv h x * foldStationaryDensity ε σ x +
        h x ^ 2 * ((2 * foldDrift ε x / σ ^ 2) * foldStationaryDensity ε σ x)) x := by
    rw [foldQInvariantDensity_def]; exact hsq.mul (hasDerivAt_foldStationaryDensity ε σ x)
  refine (hqd.mul (hf.differentiable_deriv_two x).hasDerivAt).congr_deriv ?_
  rw [foldQInvariantDensity_def, foldQGenerator_apply]
  by_cases hx : h x = 0 <;> [simp [hx]; (field_simp [hx, hσ]; ring)]

/-- Feller divergence form for $h^2 \rho_\epsilon$:
$h^2 \rho_\epsilon (K^Q f) = \frac{\sigma^2}{2}\frac{d}{dx}[h^2 \rho_\epsilon f']$. -/
theorem foldQInvariantDensity_mul_foldQGenerator_eq_deriv (ε : ℝ) {σ : ℝ} (hσ : σ ≠ 0)
    {h f : ℝ → ℝ} (hh : ContDiff ℝ 2 h) (hf : ContDiff ℝ 2 f) (x : ℝ) :
    foldQInvariantDensity ε σ h x * foldQGenerator ε σ h f x =
      (σ ^ 2 / 2) * deriv (fun y ↦ foldQInvariantDensity ε σ h y * deriv f y) x := by
  rw [(hasDerivAt_foldQInvariantDensity_mul_deriv ε hσ hh hf x).deriv]; field_simp [hσ]

/-- Dirichlet IBP and reversibility for `foldQGenerator` against $h^2 \rho_\epsilon$. -/
theorem integral_foldQInvariantDensity_foldQGenerator_eq (ε : ℝ) {σ : ℝ} (hσ : σ ≠ 0)
    {h f g : ℝ → ℝ} (hh : ContDiff ℝ 2 h) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (l r : ℝ) :
    ∫ x in l..r, g x * foldQGenerator ε σ h f x * foldQInvariantDensity ε σ h x =
      (σ ^ 2 / 2) * (g r * deriv f r * foldQInvariantDensity ε σ h r -
          g l * deriv f l * foldQInvariantDensity ε σ h l) -
        (σ ^ 2 / 2) * ∫ x in l..r, deriv g x * deriv f x * foldQInvariantDensity ε σ h x := by
  let ρ := foldStationaryDensity ε σ
  have hρ_c : Continuous ρ := (continuous_unnormStationaryWeight ε σ).div_const _
  have hc_h := hh.continuous; have hdh := hh.continuous_deriv one_le_two
  have hdf := hf.continuous_deriv one_le_two; have hc_b := continuous_foldDrift ε
  have hd2f : Continuous (deriv (deriv f)) :=
    (contDiff_succ_iff_deriv.mp (hf : ContDiff ℝ ((1 : WithTop ℕ∞) + 1) f)).2.2.continuous_deriv
      le_rfl
  have hQ : (fun x ↦ foldQInvariantDensity ε σ h x * foldQGenerator ε σ h f x) = fun x ↦
      (σ ^ 2 * h x * deriv h x * ρ x + h x ^ 2 * foldDrift ε x * ρ x) * deriv f x +
        (1 / 2 : ℝ) * σ ^ 2 * h x ^ 2 * ρ x * deriv (deriv f) x := funext fun x ↦ by
    rw [foldQInvariantDensity_def, foldQGenerator_apply]
    by_cases hx : h x = 0 <;> [simp [hx]; (field_simp [hx]; ring)]
  have hQ_c : Continuous (fun x ↦ foldQInvariantDensity ε σ h x * foldQGenerator ε σ h f x) := by
    rw [hQ]; fun_prop
  have h1c : Continuous (fun x ↦ g x * foldQGenerator ε σ h f x * foldQInvariantDensity ε σ h x) :=
    (hg.continuous.mul hQ_c).congr fun x ↦ by dsimp only [Pi.mul_apply]; ring
  have h2c : Continuous (fun x ↦ deriv g x * deriv f x * foldQInvariantDensity ε σ h x) :=
    ((hg.continuous_deriv one_le_two).mul hdf).mul ((hc_h.pow 2).mul hρ_c)
  have hd : ∀ x ∈ uIcc l r, HasDerivAt (fun y ↦ g y * foldQInvariantDensity ε σ h y * deriv f y)
      (deriv g x * deriv f x * foldQInvariantDensity ε σ h x +
        (2 / σ ^ 2) * (g x * foldQGenerator ε σ h f x * foldQInvariantDensity ε σ h x)) x :=
    fun x _ ↦ ((hg.differentiable two_ne_zero x).hasDerivAt.mul
      (hasDerivAt_foldQInvariantDensity_mul_deriv ε hσ hh hf x)).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by dsimp; ring) |>.congr_deriv (by ring)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((h2c.add (h1c.const_mul (2 / σ ^ 2))).intervalIntegrable (μ := volume) l r)
  rw [intervalIntegral.integral_add (h2c.intervalIntegrable _ _)
      ((h1c.const_mul (2 / σ ^ 2)).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul] at hftc
  have hm := congrArg (fun t ↦ (σ ^ 2 / 2) * t) hftc
  rw [mul_add, ← mul_assoc, show (σ ^ 2 / 2) * (2 / σ ^ 2) = 1 by field_simp [hσ], one_mul] at hm
  linarith

private lemma feller_eigen_ibp_Icc {ε σ κ b l : ℝ} (hσ : σ ≠ 0) {h g : ℝ → ℝ}
    (hh : ContDiff ℝ 2 h) (hg : ContDiff ℝ 2 g)
    (heig : ∀ x ∈ uIcc l b, foldGenerator ε σ h x = -κ * h x) :
    κ * ∫ x in l..b, g x * h x * foldStationaryDensity ε σ x =
      (σ ^ 2 / 2) * (g l * deriv h l * foldStationaryDensity ε σ l -
        g b * deriv h b * foldStationaryDensity ε σ b +
        ∫ x in l..b, deriv g x * deriv h x * foldStationaryDensity ε σ x) := by
  let C := Real.exp (2 * foldPotential ε 0 / σ ^ 2) * stationaryPartition ε σ
  have hC : C ≠ 0 := mul_ne_zero (Real.exp_pos _).ne' (stationaryPartition_pos ε hσ).ne'
  have hexp : ∀ x, Real.exp (-2 * (foldPotential ε x - foldPotential ε 0) / σ ^ 2) =
      C * foldStationaryDensity ε σ x := fun x ↦ by
    rw [foldStationaryDensity_def]; dsimp only
    rw [unnormStationaryWeight_apply, show -2 * (foldPotential ε x - foldPotential ε 0) / σ ^ 2 =
        2 * foldPotential ε 0 / σ ^ 2 + -2 * foldPotential ε x / σ ^ 2 by ring, Real.exp_add]
    dsimp only [C]; field_simp [(stationaryPartition_pos ε hσ).ne']
  have hm : ∀ x, ProbabilityTheory.speedDensity (foldDrift ε) (fun _ ↦ σ ^ 2) 0 x =
      (2 / σ ^ 2) * C * foldStationaryDensity ε σ x := fun x ↦ by
    rw [speedDensity_foldDrift ε hσ, hexp x]; ring
  have hs : ∀ x, (ProbabilityTheory.scaleDeriv (foldDrift ε) (fun _ ↦ σ ^ 2) 0 x)⁻¹ =
      C * foldStationaryDensity ε σ x := fun x ↦ by
    rw [scaleDeriv_foldDrift, ← Real.exp_neg, ← hexp x]; congr 1; ring
  have hibp := ProbabilityTheory.integral_speedDensity_diffusionGenerator_eq
    (continuous_foldDrift ε) continuous_const (fun _ ↦ sq_pos_of_ne_zero hσ) 0 hh hg l b
  have hfun : ∀ x ∈ uIcc l b,
      g x * ProbabilityTheory.diffusionGenerator (foldDrift ε) (fun _ ↦ σ ^ 2) h x *
          ProbabilityTheory.speedDensity (foldDrift ε) (fun _ ↦ σ ^ 2) 0 x =
        -((2 / σ ^ 2) * C * κ) * (g x * h x * foldStationaryDensity ε σ x) := fun x hx ↦ by
    have := heig x hx; rw [foldGenerator_def] at this; rw [this, hm x]; ring
  rw [intervalIntegral.integral_congr hfun, intervalIntegral.integral_const_mul] at hibp
  simp_rw [div_eq_mul_inv, hs, show ∀ x, deriv g x * deriv h x * (C * foldStationaryDensity ε σ x) =
      C * (deriv g x * deriv h x * foldStationaryDensity ε σ x) from fun _ ↦ by ring,
    intervalIntegral.integral_const_mul] at hibp
  have hc := mul_left_cancel₀ hC (by linear_combination -hibp :
    C * ((2 / σ ^ 2) * (κ * ∫ x in l..b, g x * h x * foldStationaryDensity ε σ x)) =
      C * (g l * deriv h l * foldStationaryDensity ε σ l -
        g b * deriv h b * foldStationaryDensity ε σ b +
        ∫ x in l..b, deriv g x * deriv h x * foldStationaryDensity ε σ x))
  have hm2 := congrArg (fun t ↦ (σ ^ 2 / 2) * t) hc
  rwa [← mul_assoc, show (σ ^ 2 / 2) * (2 / σ ^ 2) = 1 by field_simp [hσ], one_mul] at hm2

/-- Finite-interval Rayleigh identity for a Dirichlet eigenfunction $K_\epsilon h = -\kappa h$
with $h(b) = 0$. -/
theorem rayleigh_dirichlet_eigenfunction_Icc (ε : ℝ) {σ κ b l : ℝ} (hσ : σ ≠ 0) {h : ℝ → ℝ}
    (hh : ContDiff ℝ 2 h) (hb : h b = 0)
    (heig : ∀ x ∈ uIcc l b, foldGenerator ε σ h x = -κ * h x) :
    κ * ∫ x in l..b, h x ^ 2 * foldStationaryDensity ε σ x =
      (σ ^ 2 / 2) * (h l * deriv h l * foldStationaryDensity ε σ l) +
        (σ ^ 2 / 2) * ∫ x in l..b, deriv h x ^ 2 * foldStationaryDensity ε σ x := by
  have hibp := feller_eigen_ibp_Icc hσ hh hh heig
  simp_rw [← sq] at hibp; rw [hb, zero_mul, zero_mul, sub_zero] at hibp; linarith

/-- Half-line Matkowsky--Schuss Rayleigh identity on $(-\infty, b]$. -/
theorem rayleigh_dirichlet_eigenfunction_Iic (ε : ℝ) {σ κ b : ℝ} (hσ : σ ≠ 0) {h : ℝ → ℝ}
    (hh : ContDiff ℝ 2 h) (hb : h b = 0) (heig : ∀ x ≤ b, foldGenerator ε σ h x = -κ * h x)
    (hbd : Tendsto (fun l ↦ h l * deriv h l * foldStationaryDensity ε σ l) atBot (𝓝 0))
    (hint1 : IntegrableOn (fun x ↦ h x ^ 2 * foldStationaryDensity ε σ x) (Iic b))
    (hint2 : IntegrableOn (fun x ↦ deriv h x ^ 2 * foldStationaryDensity ε σ x) (Iic b)) :
    κ * ∫ x in Iic b, h x ^ 2 * foldStationaryDensity ε σ x =
      (σ ^ 2 / 2) * ∫ x in Iic b, deriv h x ^ 2 * foldStationaryDensity ε σ x := by
  have hl := ((intervalIntegral_tendsto_integral_Iic b hint1 tendsto_id).const_mul κ).congr'
    ((eventually_le_atBot b).mono fun l hlb ↦ rayleigh_dirichlet_eigenfunction_Icc ε hσ hh hb
      fun x hx ↦ heig x (by dsimp at hx; rw [uIcc_of_le hlb] at hx; exact hx.2))
  have hr := (hbd.const_mul (σ ^ 2 / 2)).add
    ((intervalIntegral_tendsto_integral_Iic b hint2 tendsto_id).const_mul (σ ^ 2 / 2))
  simpa using tendsto_nhds_unique hl hr

/-- Matkowsky--Schuss Feller flux relation
$\kappa \int_{-\infty}^b h \rho_\epsilon = -\frac{\sigma^2}{2} h'(b) \rho_\epsilon(b)$. -/
theorem feller_flux_dirichlet_eigenfunction_Iic (ε : ℝ) {σ κ b : ℝ} (hσ : σ ≠ 0) {h : ℝ → ℝ}
    (hh : ContDiff ℝ 2 h) (heig : ∀ x ≤ b, foldGenerator ε σ h x = -κ * h x)
    (hbd : Tendsto (fun l ↦ deriv h l * foldStationaryDensity ε σ l) atBot (𝓝 0))
    (hint : IntegrableOn (fun x ↦ h x * foldStationaryDensity ε σ x) (Iic b)) :
    κ * ∫ x in Iic b, h x * foldStationaryDensity ε σ x =
      -(σ ^ 2 / 2) * deriv h b * foldStationaryDensity ε σ b := by
  have heq : ∀ l ≤ b, κ * ∫ x in l..b, h x * foldStationaryDensity ε σ x =
      (σ ^ 2 / 2) * (deriv h l * foldStationaryDensity ε σ l -
        deriv h b * foldStationaryDensity ε σ b) := fun l hlb ↦ by
    have hibp := feller_eigen_ibp_Icc hσ hh (contDiff_const (c := (1 : ℝ)))
      (fun x hx ↦ heig x (by rw [uIcc_of_le hlb] at hx; exact hx.2))
    have hd1 : deriv (fun _ : ℝ ↦ (1 : ℝ)) = 0 := funext fun _ ↦ deriv_const _ 1
    simpa [hd1] using hibp
  have hl := ((intervalIntegral_tendsto_integral_Iic b hint tendsto_id).const_mul κ).congr'
    ((eventually_le_atBot b).mono heq)
  have hr := (hbd.sub_const (deriv h b * foldStationaryDensity ε σ b)).const_mul (σ ^ 2 / 2)
  simpa [mul_assoc] using (tendsto_nhds_unique hl hr).trans (by ring)

/-- Feller inverse mean-exit-time escape rate $\kappa(b)$ on $(-\infty, b]$ (valid for
$\sigma \ne 0$ and $x_-^\epsilon < b$, where it is strictly positive; totalized to `0` at
$\sigma = 0$ or $b = x_-^\epsilon$). -/
@[expose] def foldFellerEscapeRate (ε σ b : ℝ) : ℝ :=
  ((∫ y in leftWell ε..b,
      ProbabilityTheory.scaleDeriv (foldDrift ε) (fun _ ↦ σ ^ 2) (leftWell ε) y) *
    (∫ y in Iic b,
      ProbabilityTheory.speedDensity (foldDrift ε) (fun _ ↦ σ ^ 2) (leftWell ε) y))⁻¹
/-- Definitional equality for `foldFellerEscapeRate`. -/
lemma foldFellerEscapeRate_def (ε σ b : ℝ) :
    foldFellerEscapeRate ε σ b = ((∫ y in leftWell ε..b,
      ProbabilityTheory.scaleDeriv (foldDrift ε) (fun _ ↦ σ ^ 2) (leftWell ε) y) *
      (∫ y in Iic b,
        ProbabilityTheory.speedDensity (foldDrift ε) (fun _ ↦ σ ^ 2) (leftWell ε) y))⁻¹ := rfl

/-- Explicit Gibbs representation of `foldFellerEscapeRate` for $\sigma \ne 0$. -/
theorem foldFellerEscapeRate_eq (ε : ℝ) {σ : ℝ} (hσ : σ ≠ 0) (b : ℝ) :
    foldFellerEscapeRate ε σ b = (σ ^ 2 / 2) /
      ((∫ y in leftWell ε..b, Real.exp (2 * foldPotential ε y / σ ^ 2)) *
        (∫ y in Iic b, Real.exp (-2 * foldPotential ε y / σ ^ 2))) := by
  rw [foldFellerEscapeRate_def]
  let k : ℝ := Real.exp (2 * foldPotential ε (leftWell ε) / σ ^ 2)
  have hk : k ≠ 0 := (Real.exp_pos _).ne'
  have h1 : (∫ y in leftWell ε..b,
      ProbabilityTheory.scaleDeriv (foldDrift ε) (fun _ ↦ σ ^ 2) (leftWell ε) y) =
      k⁻¹ * ∫ y in leftWell ε..b, Real.exp (2 * foldPotential ε y / σ ^ 2) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun y _ ↦ by
      rw [scaleDeriv_foldDrift, ← Real.exp_neg, ← Real.exp_add]; congr 1; ring
  have h2 : (∫ y in Iic b,
      ProbabilityTheory.speedDensity (foldDrift ε) (fun _ ↦ σ ^ 2) (leftWell ε) y) =
      (2 / σ ^ 2) * k * ∫ y in Iic b, Real.exp (-2 * foldPotential ε y / σ ^ 2) := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Iic fun y _ ↦ by
      rw [speedDensity_foldDrift ε hσ, mul_assoc, ← Real.exp_add]; congr 2; ring
  rw [h1, h2, show k⁻¹ * (∫ y in leftWell ε..b, Real.exp (2 * foldPotential ε y / σ ^ 2)) *
    ((2 / σ ^ 2) * k * ∫ y in Iic b, Real.exp (-2 * foldPotential ε y / σ ^ 2)) =
    (2 / σ ^ 2) * ((∫ y in leftWell ε..b, Real.exp (2 * foldPotential ε y / σ ^ 2)) *
      (∫ y in Iic b, Real.exp (-2 * foldPotential ε y / σ ^ 2))) by field_simp [hk, hσ],
    mul_inv, inv_div, ← div_eq_mul_inv]

/-- Exact cancellation in $q_\pm(b) = \kappa(b)\,q_+^\epsilon(b)$ (TeX line 2199). -/
theorem foldFellerEscapeRate_mul_foldCommittor_eq {ε σ b : ℝ} (hσ : σ ≠ 0) (hb : leftWell ε < b) :
    foldFellerEscapeRate ε σ b * foldCommittor ε σ b = (σ ^ 2 / 2) /
      ((∫ y in leftWell ε..rightWell ε, Real.exp (2 * foldPotential ε y / σ ^ 2)) *
        (∫ y in Iic b, Real.exp (-2 * foldPotential ε y / σ ^ 2))) := by
  have hb_pos : 0 < ∫ y in leftWell ε..b, Real.exp (2 * foldPotential ε y / σ ^ 2) :=
    intervalIntegral.integral_pos hb (continuous_exp_fold ε 2 σ).continuousOn
      (fun _ _ ↦ (Real.exp_pos _).le) ⟨leftWell ε, ⟨le_rfl, hb.le⟩, Real.exp_pos _⟩
  rw [foldFellerEscapeRate_eq ε hσ b, foldCommittor_eq_ratio ε hσ b]; field_simp [hb_pos.ne']

private lemma integrableOn_Iic_exp_neg_sub (ε c : ℝ) {σ : ℝ} (hσ : σ ≠ 0) (b : ℝ) :
    IntegrableOn (fun y ↦ Real.exp (-2 * (foldPotential ε y - c) / σ ^ 2)) (Iic b) := by
  refine ((integrable_unnormStationaryWeight ε hσ).const_mul
    (Real.exp (2 * c / σ ^ 2))).integrableOn.congr_fun (fun y _ ↦ ?_) measurableSet_Iic
  dsimp only; rw [unnormStationaryWeight_apply, ← Real.exp_add]; congr 1; ring

/-- Strict positivity $0 < \kappa(b)$ for $\sigma \ne 0$ and $x_-^\epsilon < b$. -/
theorem foldFellerEscapeRate_pos {ε σ b : ℝ} (hσ : σ ≠ 0) (hb : leftWell ε < b) :
    0 < foldFellerEscapeRate ε σ b := by
  rw [foldFellerEscapeRate_eq ε hσ b]
  have h1 : 0 < ∫ y in leftWell ε..b, Real.exp (2 * foldPotential ε y / σ ^ 2) :=
    intervalIntegral.integral_pos hb (continuous_exp_fold ε 2 σ).continuousOn
      (fun _ _ ↦ (Real.exp_pos _).le) ⟨leftWell ε, ⟨le_rfl, hb.le⟩, Real.exp_pos _⟩
  have h2_int : IntegrableOn (fun y ↦ Real.exp (-2 * foldPotential ε y / σ ^ 2)) (Iic b) := by
    simpa using integrableOn_Iic_exp_neg_sub ε 0 hσ b
  have h2_sub : 0 < ∫ y in (b - 1)..b, Real.exp (-2 * foldPotential ε y / σ ^ 2) :=
    intervalIntegral.integral_pos (by linarith) (continuous_exp_fold ε (-2) σ).continuousOn
      (fun _ _ ↦ (Real.exp_pos _).le) ⟨b, ⟨by linarith, le_rfl⟩, Real.exp_pos _⟩
  rw [intervalIntegral.integral_of_le (by linarith)] at h2_sub
  have h2 : 0 < ∫ y in Iic b, Real.exp (-2 * foldPotential ε y / σ ^ 2) :=
    h2_sub.trans_le (setIntegral_mono_set h2_int (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
      (Eventually.of_forall (fun _ hy ↦ hy.2)))
  exact div_pos (div_pos (sq_pos_of_ne_zero hσ) zero_lt_two) (mul_pos h1 h2)

/-- Laplace asymptotic for the half-line speed integral on $(-\infty, b]$
for $b \in (x_-^\epsilon, x_s^\epsilon]$. -/
theorem leftWell_Iic_integral_isEquivalent {ε b : ℝ} (hε : |ε| < epsCrit)
    (hb : b ∈ Ioc (leftWell ε) (saddlePoint ε)) :
    (fun σ : ℝ ↦ ∫ y in Iic b,
      Real.exp (-2 * (foldPotential ε y - foldPotential ε (leftWell ε)) / σ ^ 2)) ~[𝓝[>] 0]
      (fun σ ↦ σ * Real.sqrt (Real.pi / deriv (deriv (foldPotential ε)) (leftWell ε))) := by
  set x_m := leftWell ε; have hxm_gt : (-2 : ℝ) < x_m := (leftWell_spec hε).1.1
  have hmain : (fun σ : ℝ ↦ ∫ y in (-2 : ℝ)..b,
      Real.exp (-2 * (foldPotential ε y - foldPotential ε x_m) / σ ^ 2)) ~[𝓝[>] 0]
      (fun σ ↦ σ * Real.sqrt (Real.pi / deriv (deriv (foldPotential ε)) x_m)) :=
    (laplace_foldPotential_isEquivalent (ε := ε) (a := (-2 : ℝ)) (b := b) (x₀ := x_m)
      (s := 1) (c := deriv (deriv (foldPotential ε)) x_m) hxm_gt hb.1
      (deriv_deriv_foldPotential_leftWell_pos hε)
      (by rw [deriv_foldPotential, (leftWell_spec hε).2, neg_zero]) (one_mul _)
      fun y hy hne ↦ by simpa using foldPotential_strictMin_on_Iic_saddle hε (hy.2.trans hb.2) hne
      ).congr_left (Eventually.of_forall fun σ ↦
        intervalIntegral.integral_congr fun y _ ↦ by congr 1; ring)
  let ϕ : ℝ → ℝ := fun y ↦ 2 * (foldPotential ε y - foldPotential ε x_m)
  have hϕ_c : Continuous ϕ := ((continuous_foldPotential ε).sub continuous_const).const_mul 2
  have hη : 0 < ϕ (-2) := by
    dsimp only [ϕ]; linarith [foldPotential_strictAntiOn_Iic_left hε hxm_gt.le le_rfl hxm_gt]
  have hint1 : IntegrableOn (fun y ↦ Real.exp (-1 * ϕ y) • (1 : ℝ)) (Iic (-2)) :=
    (integrableOn_Iic_exp_neg_sub ε (foldPotential ε x_m) one_ne_zero (-2)).congr_fun
      (fun y _ ↦ by dsimp only [ϕ]; rw [smul_eq_mul, mul_one, one_pow, div_one]; congr 1; ring)
      measurableSet_Iic
  have hlo := Asymptotics.isLittleO_exp_mul_smul_setIntegral_rpow_neg measurableSet_Iic
    (ϕ := ϕ) hϕ_c.aemeasurable (ϕ₀ := 0) (η := ϕ (-2)) (σ₀ := 1) hη (fun y (hy : y ≤ -2) ↦ by
      have hsub : foldPotential ε (-2) ≤ foldPotential ε y :=
        (foldPotential_strictAntiOn_Iic_left hε).antitoneOn (hy.trans hxm_gt.le) hxm_gt.le hy
      dsimp only [ϕ]; linarith) hint1 (1 / 2 : ℝ)
  have htail_o : (fun σ : ℝ ↦ ∫ y in Iic (-2 : ℝ),
      Real.exp (-2 * (foldPotential ε y - foldPotential ε x_m) / σ ^ 2)) =o[𝓝[>] 0]
      (fun σ ↦ σ * Real.sqrt (Real.pi / deriv (deriv (foldPotential ε)) x_m)) := by
    have hK_ne := (Real.sqrt_pos.mpr (div_pos Real.pi_pos
      (deriv_deriv_foldPotential_leftWell_pos hε))).ne'
    refine ((hlo.comp_tendsto tendsto_inv_sq_nhdsGT_zero).const_mul_right hK_ne).congr'
      (Eventually.of_forall fun σ ↦ ?_) (eventually_mem_nhdsWithin.mono fun σ (hσ : 0 < σ) ↦ ?_)
    · dsimp only [Function.comp_apply, ϕ]
      simp only [mul_zero, Real.exp_zero, smul_eq_mul, one_mul, mul_one]
      exact setIntegral_congr_fun measurableSet_Iic fun y _ ↦ congrArg Real.exp (by ring)
    · dsimp only [Function.comp_apply]
      rw [← Real.rpow_natCast, ← Real.rpow_neg hσ.le, ← Real.rpow_mul hσ.le]
      norm_num; rw [Real.sqrt_eq_rpow, mul_comm]
  refine (hmain.add_isLittleO htail_o).congr_left
    (eventually_mem_nhdsWithin.mono fun σ (hσ : 0 < σ) ↦ ?_)
  have hint_b := integrableOn_Iic_exp_neg_sub ε (foldPotential ε x_m) hσ.ne' b
  have hsub := intervalIntegral.integral_Iic_sub_Iic
    (hint_b.mono_set (Iic_subset_Iic.mpr (hxm_gt.le.trans hb.1.le))) hint_b
  dsimp only [Pi.add_apply]; linarith

/-- Boundary-independence of
$\kappa(b)\,q_+^\epsilon(b) \sim \Gamma_\pm(\epsilon) e^{-\Delta\mathcal{V}_\pm(\epsilon)/\sigma^2}$
for $b \in (x_-^\epsilon, x_s^\epsilon]$ (TeX line 2199). -/
theorem foldFellerEscapeRate_mul_foldCommittor_isEquivalent {ε b : ℝ} (hε : |ε| < epsCrit)
    (hb : b ∈ Ioc (leftWell ε) (saddlePoint ε)) :
    (fun σ : ℝ ↦ foldFellerEscapeRate ε σ b * foldCommittor ε σ b) ~[𝓝[>] 0]
      (fun σ ↦ ekPrefactor ε * Real.exp (-quasipotentialBarrier ε / σ ^ 2)) := by
  have hfull := (IsEquivalent.refl (u := fun σ : ℝ ↦ Real.exp (-quasipotentialBarrier ε / σ ^ 2))
    (l := 𝓝[>] 0)).mul ((IsEquivalent.refl (u := fun σ : ℝ ↦ σ ^ 2 / 2) (l := 𝓝[>] 0)).mul
      ((committorDenom_isEquivalent hε).mul (leftWell_Iic_integral_isEquivalent hε hb)).inv)
  have h1 := deriv_deriv_foldPotential_leftWell_pos hε
  have h2 := abs_pos.mpr (deriv_deriv_foldPotential_saddlePoint_neg hε).ne
  refine IsEquivalent.congr_right (IsEquivalent.congr_left hfull
    (eventually_mem_nhdsWithin.mono fun σ (hσ : 0 < σ) ↦ ?_))
    (eventually_mem_nhdsWithin.mono fun σ (hσ : 0 < σ) ↦ ?_)
  · dsimp only [Pi.mul_apply, Pi.inv_apply]
    rw [foldFellerEscapeRate_mul_foldCommittor_eq hσ.ne' hb.1]
    have hfa : (∫ y in leftWell ε..rightWell ε, Real.exp (2 * foldPotential ε y / σ ^ 2)) =
        Real.exp (2 * foldPotential ε (saddlePoint ε) / σ ^ 2) * ∫ y in leftWell ε..rightWell ε,
          Real.exp (2 * (foldPotential ε y - foldPotential ε (saddlePoint ε)) / σ ^ 2) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun _ _ ↦ by rw [← Real.exp_add]; congr 1; ring
    have hfb : (∫ y in Iic b, Real.exp (-2 * foldPotential ε y / σ ^ 2)) =
        Real.exp (-2 * foldPotential ε (leftWell ε) / σ ^ 2) * ∫ y in Iic b,
          Real.exp (-2 * (foldPotential ε y - foldPotential ε (leftWell ε)) / σ ^ 2) := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Iic fun _ _ ↦ by rw [← Real.exp_add]; congr 1; ring
    have hexp : Real.exp (-(2 * (foldPotential ε (saddlePoint ε) - foldPotential ε (leftWell ε))) /
        σ ^ 2) = (Real.exp (2 * foldPotential ε (saddlePoint ε) / σ ^ 2) *
          Real.exp (-2 * foldPotential ε (leftWell ε) / σ ^ 2))⁻¹ := by
      rw [← Real.exp_add, ← Real.exp_neg]; congr 1; ring
    rw [hfa, hfb, quasipotentialBarrier_def, ← div_eq_mul_inv, hexp]; ring
  · dsimp only [Pi.mul_apply, Pi.inv_apply]; rw [ekPrefactor_def, Real.sqrt_mul h1.le]
    have hpi : Real.sqrt (Real.pi / |deriv (deriv (foldPotential ε)) (saddlePoint ε)|) *
        Real.sqrt (Real.pi / deriv (deriv (foldPotential ε)) (leftWell ε)) =
        Real.pi / (Real.sqrt (deriv (deriv (foldPotential ε)) (leftWell ε)) *
          Real.sqrt (|deriv (deriv (foldPotential ε)) (saddlePoint ε)|)) := by
      rw [Real.sqrt_div Real.pi_pos.le, Real.sqrt_div Real.pi_pos.le, div_mul_div_comm,
        Real.mul_self_sqrt Real.pi_pos.le]; ring
    rw [← div_eq_mul_inv, show (σ *
        Real.sqrt (Real.pi / |deriv (deriv (foldPotential ε)) (saddlePoint ε)|) *
        (σ * Real.sqrt (Real.pi / deriv (deriv (foldPotential ε)) (leftWell ε)))) =
      σ ^ 2 * (Real.sqrt (Real.pi / |deriv (deriv (foldPotential ε)) (saddlePoint ε)|) *
        Real.sqrt (Real.pi / deriv (deriv (foldPotential ε)) (leftWell ε))) by ring, hpi]
    field_simp [hσ.ne', Real.pi_pos.ne', (Real.sqrt_pos.mpr h1).ne', (Real.sqrt_pos.mpr h2).ne']

/-- Matkowsky--Schuss escape clock factor-2 asymptotic (Eq. 126b). -/
theorem foldFellerEscapeRate_saddlePoint_isEquivalent {ε : ℝ} (hε : |ε| < epsCrit) :
    (fun σ : ℝ ↦ foldFellerEscapeRate ε σ (saddlePoint ε)) ~[𝓝[>] 0]
      (fun σ ↦ 2 * ekPrefactor ε * Real.exp (-quasipotentialBarrier ε / σ ^ 2)) := by
  have hord := leftWell_lt_xCrit_lt_saddlePoint_lt_rightWell hε
  refine IsEquivalent.congr_right (IsEquivalent.congr_left
    ((foldFellerEscapeRate_mul_foldCommittor_isEquivalent hε ⟨by linarith, le_rfl⟩).div
      (foldCommittor_saddlePoint_isEquivalent hε))
    (eventually_mem_nhdsWithin.mono fun σ (hσ : 0 < σ) ↦ ?_))
    (Eventually.of_forall fun σ ↦ by dsimp; ring)
  dsimp only [Pi.div_apply]
  have hpos : 0 < foldCommittor ε σ (saddlePoint ε) := by
    rw [foldCommittor_eq_ratio ε hσ.ne' (saddlePoint ε)]
    have hI := fun r (hr : leftWell ε < r) ↦ intervalIntegral.integral_pos hr
      (continuous_exp_fold ε 2 σ).continuousOn (fun _ _ ↦ (Real.exp_pos _).le)
      ⟨leftWell ε, ⟨le_rfl, hr.le⟩, Real.exp_pos _⟩
    exact div_pos (hI _ (by linarith)) (hI _ (by linarith))
  field_simp [hpos.ne']

end Papers.arxiv_2609_02614
end
end
