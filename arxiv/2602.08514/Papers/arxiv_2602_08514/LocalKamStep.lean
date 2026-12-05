module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolaos Karaliolios, "A note on cocycles
   in $\mathbb{T}\times SO(3)$", arXiv:2602.08514, https://arxiv.org/abs/2602.08514. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.IntervalMap.GaussMap.RecurrentDiophantine
public import PaperLib.Dynamics.Torus.CompactCocycle.SmoothLogTame
public import PaperLib.Dynamics.Torus.CompactCocycle.Basic
public import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Local KAM Conjugation Step in `SU(2)` Model Coordinates

Formalizes the single-step KAM conjugation estimate for smooth `1`-periodic perturbations of the
anti-commuting geodesic model `su2Model x = su2AntiDiag * su2Geodesic (1 / 2) x` under the dual
Diophantine condition `Dynamics.IsDualDC γ τ α`:

1. `periodicFourierCoeff`, `fourierTruncC`, `fourierTruncR`, `fourierTruncCoord`: `1`-periodic
   Fourier truncation with `s`-fold integration-by-parts decay and `C^r` remainder estimates.
2. `su2Model`, `su2ModelAdInv`: adjoint action of `(su2Model x)⁻¹` on `ℝ × ℂ` coordinates and its
   tame `C^r` bounds.
3. `homologicalSolveTrunc`: exact solver for the linearized homological equation on Fourier modes
   `[-N, N]` (with off-diagonal support `[-N - 1, N]`) and polynomial-in-`N` `C^r` bounds.
4. `kamUpdatedPerturbation`: full local conjugation identity via `Dynamics.bchRemainderCoord` and
   quadratic/tame `C^0` and `C^s` bounds.
-/

public section

namespace Papers.arxiv_2602_08514

open PaperLib
open scoped Interval

/-! ### Section 1: `1`-Periodic Fourier Truncation and Rapid Decay -/

section FourierTruncation

/-- The `k`-th Fourier coefficient of a `1`-periodic map `f : ℝ → ℂ`. -/
noncomputable def periodicFourierCoeff (f : ℝ → ℂ) (k : ℤ) : ℂ :=
  ∫ t in (0 : ℝ)..1, Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) * f t

/-- Definitional formula for `periodicFourierCoeff`. -/
theorem periodicFourierCoeff_def (f : ℝ → ℂ) (k : ℤ) : periodicFourierCoeff f k =
    ∫ t in (0 : ℝ)..1, Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) * f t :=
  (rfl)

/-- Symmetric `N`-th Fourier truncation of `f : ℝ → ℂ` with period `1`. -/
noncomputable def fourierTruncC (N : ℕ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
    periodicFourierCoeff f k * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))

/-- Function-level definitional formula for `fourierTruncC`. -/
theorem fourierTruncC_def (N : ℕ) (f : ℝ → ℂ) : fourierTruncC N f = fun x : ℝ ↦
    ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      periodicFourierCoeff f k * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ)) :=
  (rfl)

@[simp, grind =]
theorem fourierTruncC_apply (N : ℕ) (f : ℝ → ℂ) (x : ℝ) : fourierTruncC N f x =
    ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      periodicFourierCoeff f k * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ)) :=
  (rfl)

/-- Symmetric `N`-th Fourier truncation of a real-valued `1`-periodic function `f : ℝ → ℝ`. -/
noncomputable def fourierTruncR (N : ℕ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (fourierTruncC N (fun t ↦ (f t : ℂ)) x).re

/-- Function-level definitional formula for `fourierTruncR`. -/
theorem fourierTruncR_def (N : ℕ) (f : ℝ → ℝ) :
    fourierTruncR N f = fun x : ℝ ↦ (fourierTruncC N (fun t ↦ (f t : ℂ)) x).re := (rfl)

@[simp, grind =]
theorem fourierTruncR_apply (N : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    fourierTruncR N f x = (fourierTruncC N (fun t ↦ (f t : ℂ)) x).re := (rfl)

/-- Symmetric `N`-th Fourier truncation of an `su(2)` coordinate map `U : ℝ → ℝ × ℂ`. -/
noncomputable def fourierTruncCoord (N : ℕ) (U : ℝ → ℝ × ℂ) (x : ℝ) : ℝ × ℂ :=
  (fourierTruncR N (fun t ↦ (U t).1) x, fourierTruncC N (fun t ↦ (U t).2) x)

/-- Function-level definitional formula for `fourierTruncCoord`. -/
theorem fourierTruncCoord_def (N : ℕ) (U : ℝ → ℝ × ℂ) : fourierTruncCoord N U = fun x : ℝ ↦
    (fourierTruncR N (fun t ↦ (U t).1) x, fourierTruncC N (fun t ↦ (U t).2) x) := (rfl)

@[simp, grind =]
theorem fourierTruncCoord_apply (N : ℕ) (U : ℝ → ℝ × ℂ) (x : ℝ) : fourierTruncCoord N U x =
    (fourierTruncR N (fun t ↦ (U t).1) x, fourierTruncC N (fun t ↦ (U t).2) x) := (rfl)

private noncomputable def cexpMode (k : ℤ) (x : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))

private lemma cexpMode_eq_fourier (k : ℤ) (x : ℝ) :
    cexpMode k x = fourier (T := (1 : ℝ)) k (x : UnitAddCircle) := by
  simp only [cexpMode, fourier_coe_apply, Complex.ofReal_one, div_one]

private lemma norm_cexpMode (k : ℤ) (x : ℝ) : ‖cexpMode k x‖ = 1 := by
  rw [cexpMode_eq_fourier, fourier_apply, Circle.norm_coe]

private lemma cexpMode_add (k : ℤ) (x y : ℝ) :
    cexpMode k (x + y) = cexpMode k x * cexpMode k y := by
  simp only [cexpMode, ← Complex.exp_add]; congr 1; push_cast; ring

private lemma conj_cexpMode (k : ℤ) (x : ℝ) : starRingEnd ℂ (cexpMode k x) = cexpMode (-k) x := by
  simp only [cexpMode, ← Complex.exp_conj]; congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_intCast, Int.cast_neg]
  ring

private lemma contDiff_cexpMode (k : ℤ) : ContDiff ℝ (⊤ : ℕ∞) (cexpMode k) :=
  (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp

private lemma iteratedDeriv_cexpMode (j : ℕ) (k : ℤ) (x : ℝ) :
    iteratedDeriv j (cexpMode k) x = (2 * Real.pi * Complex.I * (k : ℂ)) ^ j * cexpMode k x := by
  induction j generalizing x with
  | zero => simp
  | succ j ih =>
    have hd : HasDerivAt (cexpMode k) (2 * Real.pi * Complex.I * (k : ℂ) * cexpMode k x) x :=
      ((Complex.hasDerivAt_exp _).scomp x (by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul
          (2 * Real.pi * Complex.I * (k : ℂ)))).congr_deriv (by simp [cexpMode])
    rw [iteratedDeriv_succ, show iteratedDeriv j (cexpMode k) = _ from funext ih,
      deriv_const_mul _ hd.differentiableAt, hd.deriv]; ring

private lemma contDiff_iteratedDeriv_top {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (s : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (iteratedDeriv s f) :=
  contDiff_of_differentiable_iteratedDeriv fun m _ ↦ by
    rw [iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, ← Function.iterate_add_apply,
      ← iteratedDeriv_eq_iterate]
    exact hf.differentiable_iteratedDeriv (m + s) (WithTop.coe_lt_coe.2 (WithTop.coe_lt_top _))

private noncomputable def trigPoly (S : Finset ℤ) (a : ℤ → ℂ) (x : ℝ) : ℂ :=
  ∑ k ∈ S, a k * cexpMode k x

private lemma periodic_trigPoly (S : Finset ℤ) (a : ℤ → ℂ) : Function.Periodic (trigPoly S a) 1 :=
  fun x ↦ Finset.sum_congr rfl fun k _ ↦ by simp only [cexpMode_eq_fourier]; simp

private lemma norm_two_pi_I_mul_int (k : ℤ) :
    ‖2 * Real.pi * Complex.I * (k : ℂ)‖ = 2 * Real.pi * |(k : ℝ)| := by
  simp [abs_of_nonneg Real.pi_nonneg]

private lemma iteratedDeriv_trigPoly (S : Finset ℤ) (a : ℤ → ℂ) (j : ℕ) (x : ℝ) :
    iteratedDeriv j (trigPoly S a) x =
      ∑ k ∈ S, a k * (2 * Real.pi * Complex.I * (k : ℂ)) ^ j * cexpMode k x := by
  change iteratedDeriv j (fun y : ℝ ↦ ∑ k ∈ S, a k * cexpMode k y) x = _
  rw [iteratedDeriv_fun_sum fun k _ ↦
    (contDiff_const.mul (contDiff_cexpMode k)).contDiffAt.of_le (by simp)]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_cexpMode, ← mul_assoc]

private lemma isSmoothBounded_trigPoly (S : Finset ℤ) (a : ℤ → ℂ) :
    Dynamics.IsSmoothBounded (trigPoly S a) :=
  ⟨ContDiff.sum fun k _ ↦ contDiff_const.mul (contDiff_cexpMode k), fun j ↦
    ⟨∑ k ∈ S, ‖a k‖ * (2 * Real.pi * |(k : ℝ)|) ^ j, by
      rintro _ ⟨x, rfl⟩; dsimp only
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_trigPoly]
      refine (norm_sum_le S _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
      rw [norm_mul, norm_mul, norm_pow, norm_two_pi_I_mul_int, norm_cexpMode, mul_one]⟩⟩

private lemma cNorm_trigPoly_le (S : Finset ℤ) (a : ℤ → ℂ) (r : ℕ) {M K : ℝ}
    (hM : 0 ≤ M) (hK : 0 ≤ K) (ha : ∀ k ∈ S, ‖a k‖ ≤ M) (hk : ∀ k ∈ S, |(k : ℝ)| ≤ K) :
    Dynamics.cNorm r (trigPoly S a) ≤ (S.card : ℝ) * (1 + 2 * Real.pi * K) ^ r * M := by
  have hsum : ∑ j ∈ Finset.range (r + 1), (2 * Real.pi * K) ^ j ≤ (1 + 2 * Real.pi * K) ^ r := by
    induction r with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, pow_succ (1 + 2 * Real.pi * K), mul_add, mul_one]
      have h1 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
        (by linarith : 2 * Real.pi * K ≤ 1 + 2 * Real.pi * K) n)
        (by positivity : 0 ≤ 2 * Real.pi * K)
      rw [← pow_succ] at h1; linarith
  have hj (j : ℕ) : Dynamics.derivSup j (trigPoly S a) ≤ (S.card : ℝ) * (2 * Real.pi * K) ^ j * M :=
    Dynamics.derivSup_le fun x ↦ by
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_trigPoly]
      refine (norm_sum_le S _).trans ((Finset.sum_le_sum (g := fun _ ↦ M * (2 * Real.pi * K) ^ j)
        fun k hks ↦ ?_).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul]; ring))
      rw [norm_mul, norm_mul, norm_pow, norm_two_pi_I_mul_int, norm_cexpMode, mul_one]
      have := ha k hks; have := hk k hks; gcongr
  refine (Finset.sum_le_sum fun j _ ↦ hj j).trans ?_
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _)) hM

private lemma cNorm_re_comp_le {f : ℝ → ℂ} (k : ℕ) (hf : Dynamics.IsSmoothBounded f) :
    Dynamics.cNorm k (Complex.reCLM ∘ f) ≤ Dynamics.cNorm k f :=
  (Dynamics.cNorm_comp_clm_left_le k Complex.reCLM hf).trans (mul_le_of_le_one_left
    (Dynamics.cNorm_nonneg k f) (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by
      simpa [Complex.reCLM_apply] using Complex.abs_re_le_norm z))

private lemma cNorm_complexOfReal_le (k : ℕ) {f : ℝ → ℝ} (hf : Dynamics.IsSmoothBounded f) :
    Dynamics.cNorm k (fun t ↦ (f t : ℂ)) ≤ Dynamics.cNorm k f :=
  (Dynamics.cNorm_comp_clm_left_le k Complex.ofRealCLM hf).trans (mul_le_of_le_one_left
    (Dynamics.cNorm_nonneg k f) (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun t ↦ by simp))

private lemma norm_apply_le_cNorm_zero_of_continuous_periodic {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → F}
    (hf_cont : Continuous f) (hf_per : Function.Periodic f 1) (x : ℝ) :
    ‖f x‖ ≤ Dynamics.cNorm 0 f := by
  rw [Dynamics.cNorm_zero_eq, Dynamics.derivSup_zero_eq]
  obtain ⟨M, hM⟩ := (isCompact_Icc.image hf_cont.norm).bddAbove
  refine le_ciSup (f := fun y : ℝ ↦ ‖f y‖) ⟨M, by
    rintro _ ⟨y, rfl⟩; dsimp only
    have hy := hf_per.zsmul ⌊y⌋ (Int.fract y)
    rw [zsmul_eq_mul, mul_one, Int.fract, sub_add_cancel] at hy
    exact hy ▸ hM ⟨Int.fract y, ⟨Int.fract_nonneg y, (Int.fract_lt_one y).le⟩, rfl⟩⟩ x

/-- `fourierTruncC N f` is `1`-periodic. -/
theorem periodic_fourierTruncC (N : ℕ) (f : ℝ → ℂ) : Function.Periodic (fourierTruncC N f) 1 :=
  periodic_trigPoly _ _

/-- `fourierTruncR N f` is `1`-periodic. -/
theorem periodic_fourierTruncR (N : ℕ) (f : ℝ → ℝ) : Function.Periodic (fourierTruncR N f) 1 :=
  fun x ↦ by simp only [fourierTruncR_apply, periodic_fourierTruncC N (fun t ↦ (f t : ℂ)) x]

/-- `fourierTruncCoord N U` is `1`-periodic. -/
theorem periodic_fourierTruncCoord (N : ℕ) (U : ℝ → ℝ × ℂ) :
    Function.Periodic (fourierTruncCoord N U) 1 := fun x ↦
  Prod.ext (periodic_fourierTruncR N _ x) (periodic_fourierTruncC N _ x)

/-- `fourierTruncC N f` is smooth and bounded in every `C^r` norm. -/
theorem isSmoothBounded_fourierTruncC (N : ℕ) (f : ℝ → ℂ) :
    Dynamics.IsSmoothBounded (fourierTruncC N f) := isSmoothBounded_trigPoly _ _

/-- `fourierTruncR N f` is smooth and bounded in every `C^r` norm. -/
theorem isSmoothBounded_fourierTruncR (N : ℕ) (f : ℝ → ℝ) :
    Dynamics.IsSmoothBounded (fourierTruncR N f) :=
  (isSmoothBounded_fourierTruncC N (fun t ↦ (f t : ℂ))).comp_clm_left Complex.reCLM

/-- `fourierTruncCoord N U` is smooth and bounded in every `C^r` norm. -/
theorem isSmoothBounded_fourierTruncCoord (N : ℕ) (U : ℝ → ℝ × ℂ) :
    Dynamics.IsSmoothBounded (fourierTruncCoord N U) :=
  (isSmoothBounded_fourierTruncR N _).prodMk (isSmoothBounded_fourierTruncC N _)

/-- Bridge from `periodicFourierCoeff f k` to `fourierCoeff (Dynamics.toAddCircleMap f ...)` on
`UnitAddCircle`. -/
theorem periodicFourierCoeff_eq_fourierCoeff {f : ℝ → ℂ} (hf_cont : Continuous f)
    (hf_per : Function.Periodic f 1) (k : ℤ) :
    periodicFourierCoeff f k = fourierCoeff (Dynamics.toAddCircleMap f hf_per hf_cont) k := by
  rw [periodicFourierCoeff_def, fourierCoeff_eq_intervalIntegral _ k 0, zero_add, one_div,
    inv_one, one_smul]
  exact intervalIntegral.integral_congr fun t _ ↦ by
    rw [Dynamics.toAddCircleMap_coe, smul_eq_mul, ← cexpMode_eq_fourier]; simp [cexpMode]

/-- Zero-order bound `‖periodicFourierCoeff f k‖ ≤ Dynamics.cNorm 0 f` for continuous `1`-periodic
functions. -/
theorem norm_periodicFourierCoeff_le {f : ℝ → ℂ} (hf_cont : Continuous f)
    (hf_per : Function.Periodic f 1) (k : ℤ) :
    ‖periodicFourierCoeff f k‖ ≤ Dynamics.cNorm 0 f := by
  rw [periodicFourierCoeff_def]
  refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans ?_
  have hnorm : (∫ t in (0 : ℝ)..1, ‖Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) *
      f t‖) = ∫ t in (0 : ℝ)..1, ‖f t‖ := intervalIntegral.integral_congr fun t _ ↦ by
    rw [norm_mul, show (-2 : ℂ) * Real.pi * Complex.I * (k : ℂ) * (t : ℂ) =
      (((-2 * Real.pi * (k : ℝ) * t : ℝ) : ℂ) * Complex.I) by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul]
  exact hnorm ▸ (intervalIntegral.integral_mono_on zero_le_one (hf_cont.norm.intervalIntegrable 0 1)
    intervalIntegrable_const fun t _ ↦
    norm_apply_le_cNorm_zero_of_continuous_periodic hf_cont hf_per t).trans_eq (by simp)

private lemma periodicFourierCoeff_iteratedDeriv {f : ℝ → ℂ}
    (hf : Dynamics.IsSmoothBounded f) (hf_per : Function.Periodic f 1) (s : ℕ) (k : ℤ) :
    periodicFourierCoeff (iteratedDeriv s f) k =
      (2 * Real.pi * Complex.I * (k : ℂ)) ^ s * periodicFourierCoeff f k := by
  have hfc (g : ℝ → ℂ) (m : ℤ) : periodicFourierCoeff g m = fourierCoeffOn zero_lt_one g m := by
    rw [periodicFourierCoeff_def, fourierCoeffOn_eq_integral, sub_zero, one_div, inv_one, one_smul]
    exact intervalIntegral.integral_congr fun t _ ↦ by rw [smul_eq_mul, fourier_coe_apply]; simp
  induction s with
  | zero => simp
  | succ s ih =>
    have hgs := contDiff_iteratedDeriv_top hf.1 s
    have hg10 : iteratedDeriv s f 1 = iteratedDeriv s f 0 := by simpa using hf_per.iteratedDeriv s 0
    by_cases hk : k = 0
    · subst hk; simp only [Int.cast_zero, mul_zero, zero_pow (Nat.succ_ne_zero s), zero_mul,
        periodicFourierCoeff_def, Complex.exp_zero, one_mul, iteratedDeriv_succ]
      rw [intervalIntegral.integral_deriv_eq_sub (fun t _ ↦ hgs.differentiable (by simp) t)
        ((hgs.continuous_deriv (by simp)).intervalIntegrable 0 1), hg10, sub_self]
    · have hibp := fourierCoeffOn_of_hasDerivAt zero_lt_one hk (fun t _ ↦ (hgs.differentiable
        (by simp) t).hasDerivAt) ((hgs.continuous_deriv (by simp)).intervalIntegrable 0 1)
      rw [← hfc, ← hfc] at hibp
      simp only [hg10, sub_self, mul_zero, zero_sub, Complex.ofReal_one, Complex.ofReal_zero,
        sub_zero, one_mul] at hibp
      have hden : (2 * Real.pi * Complex.I * (k : ℂ)) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero, hk]
      rw [iteratedDeriv_succ, show periodicFourierCoeff (deriv (iteratedDeriv s f)) k =
          2 * Real.pi * Complex.I * (k : ℂ) * periodicFourierCoeff (iteratedDeriv s f) k by
        rw [hibp]; field_simp [hden], ih, pow_succ']; ring

private lemma norm_periodicFourierCoeff_mul_pow_le_derivSup {f : ℝ → ℂ}
    (hf : Dynamics.IsSmoothBounded f) (hf_per : Function.Periodic f 1) (s : ℕ) (k : ℤ) :
    (2 * Real.pi * |(k : ℝ)|) ^ s * ‖periodicFourierCoeff f k‖ ≤ Dynamics.derivSup s f :=
  (show ‖periodicFourierCoeff (iteratedDeriv s f) k‖ = (2 * Real.pi * |(k : ℝ)|) ^ s *
      ‖periodicFourierCoeff f k‖ by rw [periodicFourierCoeff_iteratedDeriv hf hf_per s k,
    norm_mul, norm_pow, norm_two_pi_I_mul_int]) ▸ (norm_periodicFourierCoeff_le
    (contDiff_iteratedDeriv_top hf.1 s).continuous (hf_per.iteratedDeriv s) k).trans
    (Dynamics.cNorm_zero_le fun x ↦ (norm_iteratedFDeriv_eq_norm_iteratedDeriv (𝕜 := ℝ)
      (f := f) (n := s) (x := x)) ▸ Dynamics.norm_iteratedFDeriv_le_derivSup (hf.2 s) x)

/-- Rapid decay of Fourier coefficients: `(2π|k|)^s ‖c_k(f)‖ ≤ cNorm s f` for smooth `1`-periodic
`f`. -/
theorem norm_periodicFourierCoeff_mul_pow_le {f : ℝ → ℂ}
    (hf : Dynamics.IsSmoothBounded f) (hf_per : Function.Periodic f 1) (s : ℕ) (k : ℤ) :
    (2 * Real.pi * |(k : ℝ)|) ^ s * ‖periodicFourierCoeff f k‖ ≤ Dynamics.cNorm s f :=
  (norm_periodicFourierCoeff_mul_pow_le_derivSup hf hf_per s k).trans
    (Dynamics.derivSup_le_cNorm le_rfl f)

/-- `C^r` bound for `fourierTruncC N f`. -/
theorem cNorm_fourierTruncC_le (N r : ℕ) {f : ℝ → ℂ}
    (hf_cont : Continuous f) (hf_per : Function.Periodic f 1) :
    Dynamics.cNorm r (fourierTruncC N f) ≤
      (2 * (N : ℝ) + 1) * (1 + 2 * Real.pi * (N : ℝ)) ^ r * Dynamics.cNorm 0 f := by
  have hcard : ((Finset.Icc (-(N : ℤ)) (N : ℤ)).card : ℝ) = 2 * (N : ℝ) + 1 := by
    have := Int.card_Icc_of_le (a := -(N : ℤ)) (b := (N : ℤ)) (by omega)
    rw [show (Finset.Icc (-(N : ℤ)) (N : ℤ)).card = 2 * N + 1 by omega]; push_cast; ring
  change Dynamics.cNorm r (trigPoly (Finset.Icc (-(N : ℤ)) (N : ℤ)) (periodicFourierCoeff f)) ≤ _
  simpa only [hcard] using cNorm_trigPoly_le (Finset.Icc (-(N : ℤ)) (N : ℤ))
    (periodicFourierCoeff f) r (Dynamics.cNorm_nonneg 0 f) (Nat.cast_nonneg N)
    (fun k _ ↦ norm_periodicFourierCoeff_le hf_cont hf_per k)
    fun k hks ↦ by rcases Finset.mem_Icc.mp hks with ⟨hl, hr⟩; exact_mod_cast abs_le.mpr ⟨hl, hr⟩

/-- `C^r` bound for `fourierTruncR N f`. -/
theorem cNorm_fourierTruncR_le (N r : ℕ) {f : ℝ → ℝ}
    (hf_cont : Continuous f) (hf_per : Function.Periodic f 1) :
    Dynamics.cNorm r (fourierTruncR N f) ≤
      (2 * (N : ℝ) + 1) * (1 + 2 * Real.pi * (N : ℝ)) ^ r * Dynamics.cNorm 0 f :=
  (cNorm_re_comp_le r (isSmoothBounded_fourierTruncC N _)).trans
    ((cNorm_fourierTruncC_le N r (Complex.continuous_ofReal.comp hf_cont)
      (fun x ↦ by simp [hf_per x])).trans (mul_le_mul_of_nonneg_left
      (Dynamics.cNorm_zero_le fun x ↦ by
        dsimp only [Function.comp_apply]; rw [Complex.norm_real]
        exact norm_apply_le_cNorm_zero_of_continuous_periodic hf_cont hf_per x) (by positivity)))

/-- `C^r` bound for `fourierTruncCoord N U`. -/
theorem cNorm_fourierTruncCoord_le (N r : ℕ) {U : ℝ → ℝ × ℂ}
    (hU_cont : Continuous U) (hU_per : Function.Periodic U 1) :
    Dynamics.cNorm r (fourierTruncCoord N U) ≤
      4 * ((N : ℝ) + 1) * (1 + 2 * Real.pi * (N : ℝ)) ^ r * Dynamics.cNorm 0 U := by
  let u1 : ℝ → ℝ := fun t ↦ (U t).1; let u2 : ℝ → ℂ := fun t ↦ (U t).2
  have h0 (x : ℝ) := norm_apply_le_cNorm_zero_of_continuous_periodic hU_cont hU_per x
  have hr1 := (cNorm_fourierTruncR_le N r (continuous_fst.comp hU_cont)
    (fun x ↦ congrArg Prod.fst (hU_per x))).trans (mul_le_mul_of_nonneg_left
    (Dynamics.cNorm_zero_le fun x ↦ (norm_fst_le (U x)).trans (h0 x)) (by positivity))
  have hr2 := (cNorm_fourierTruncC_le N r (continuous_snd.comp hU_cont)
    (fun x ↦ congrArg Prod.snd (hU_per x))).trans (mul_le_mul_of_nonneg_left
    (Dynamics.cNorm_zero_le fun x ↦ (norm_snd_le (U x)).trans (h0 x)) (by positivity))
  refine (Dynamics.cNorm_prodMk_le r (isSmoothBounded_fourierTruncR N u1)
    (isSmoothBounded_fourierTruncC N u2)).trans ((add_le_add hr1 hr2).trans ?_)
  nlinarith [mul_nonneg (by positivity : 0 ≤ (1 + 2 * Real.pi * (N : ℝ)) ^ r)
    (Dynamics.cNorm_nonneg 0 U)]

private lemma tail_nat_rpow_le (N d : ℕ) (hN : 1 ≤ N) (hd : 2 ≤ d) :
    Summable (fun n : ℕ ↦ ((N + 1 + n : ℕ) : ℝ)⁻¹ ^ d) ∧
      ∑' n : ℕ, ((N + 1 + n : ℕ) : ℝ)⁻¹ ^ d ≤ (N : ℝ) ^ (-((d : ℝ) - 1)) := by
  let u (n : ℕ) : ℝ := ((N + 1 + n : ℕ) : ℝ)⁻¹ ^ d
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hterm (n : ℕ) : u n ≤
      (N : ℝ)⁻¹ ^ (d - 2) * (((N + n : ℕ) : ℝ)⁻¹ - ((N + (n + 1) : ℕ) : ℝ)⁻¹) := by
    have hNn : (0 : ℝ) < ((N + n : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N + n)
    have hNm : (0 : ℝ) < ((N + 1 + n : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N + 1 + n)
    have hpow := pow_le_pow_left₀ (by positivity)
      ((inv_le_inv₀ hNm hNpos).2 (by exact_mod_cast (by omega : N ≤ N + 1 + n))) (d - 2)
    have hsq : ((N + 1 + n : ℕ) : ℝ)⁻¹ ^ 2 ≤
        ((N + n : ℕ) : ℝ)⁻¹ - ((N + (n + 1) : ℕ) : ℝ)⁻¹ := by
      rw [show ((N + (n + 1) : ℕ) : ℝ) = ((N + 1 + n : ℕ) : ℝ) by push_cast; ring,
        inv_sub_inv hNn.ne' hNm.ne', show ((N + 1 + n : ℕ) : ℝ) - ((N + n : ℕ) : ℝ) = 1 by
          push_cast; ring, one_div, sq, ← mul_inv]
      exact (inv_le_inv₀ (mul_pos hNm hNm) (mul_pos hNn hNm)).2
        (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : N + n ≤ N + 1 + n)) hNm.le)
    rw [show u n = ((N + 1 + n : ℕ) : ℝ)⁻¹ ^ (d - 2) * ((N + 1 + n : ℕ) : ℝ)⁻¹ ^ 2 by
      dsimp only [u]; rw [← pow_add, Nat.sub_add_cancel hd] ]
    exact mul_le_mul hpow hsq (by positivity) (by positivity)
  have hbd (K : ℕ) : ∑ n ∈ Finset.range K, u n ≤ (N : ℝ) ^ (-((d : ℝ) - 1)) :=
    ((Finset.sum_le_sum fun n _ ↦ hterm n).trans_eq (by
      rw [← Finset.mul_sum, Finset.sum_range_sub' (fun n : ℕ ↦ ((N + n : ℕ) : ℝ)⁻¹) K,
        add_zero])).trans ((mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity))
      (by positivity)).trans_eq (by
      rw [← pow_succ, show d - 2 + 1 = d - 1 by omega, inv_pow, ← Real.rpow_natCast (N : ℝ) _,
        ← Real.rpow_neg hNpos.le, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]))
  exact ⟨summable_of_sum_range_le (fun _ ↦ by positivity) hbd,
    Real.tsum_le_of_sum_range_le (fun _ ↦ by positivity) hbd⟩

private lemma tail_int_inv_pow_le (N d : ℕ) (hN : 1 ≤ N) (hd : 2 ≤ d) :
    Summable (fun k : ℤ ↦ if k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) then (0 : ℝ) else |(k : ℝ)|⁻¹ ^ d) ∧
      (∑' k : ℤ, if k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) then (0 : ℝ) else |(k : ℝ)|⁻¹ ^ d) ≤
        2 * (N : ℝ) ^ (-((d : ℝ) - 1)) := by
  let f (k : ℤ) : ℝ := if k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) then 0 else |(k : ℝ)|⁻¹ ^ d
  obtain ⟨hs_nat, hts_nat⟩ := tail_nat_rpow_le N d hN hd
  have hshift (n : ℕ) : ((N + 1 + n : ℕ) : ℝ)⁻¹ ^ d = f ((n + (N + 1) : ℕ) : ℤ) := by
    have hm : ((N + 1 + n : ℕ) : ℤ) ∉ Finset.Icc (-(N : ℤ)) (N : ℤ) := by rw [Finset.mem_Icc]; omega
    rw [add_comm n (N + 1)]
    simp only [f, hm, ↓reduceIte, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
  have hpos := (summable_nat_add_iff (f := fun m : ℕ ↦ f (m : ℤ)) (N + 1)).mp
    (hs_nat.congr hshift)
  have hts_pos : ∑' m : ℕ, f (m : ℤ) ≤ (N : ℝ) ^ (-((d : ℝ) - 1)) := by
    rw [← hpos.sum_add_tsum_nat_add (N + 1), Finset.sum_eq_zero (fun m hm ↦ by
      have : (m : ℤ) ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
        rw [Finset.mem_Icc]; have := Finset.mem_range.mp hm; omega
      simp only [f, this, ↓reduceIte]), zero_add, tsum_congr (fun n ↦ (hshift n).symm)]
    exact hts_nat
  have heven (m : ℕ) : f (-(m : ℤ)) = f (m : ℤ) := by
    have hiff : -(m : ℤ) ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) ↔
        (m : ℤ) ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) := by simp only [Finset.mem_Icc]; omega
    simp only [f, hiff]; split_ifs <;> simp [abs_neg]
  have hneg := hpos.congr fun m ↦ (heven m).symm
  refine ⟨Summable.of_nat_of_neg hpos hneg, ?_⟩
  rw [hpos.tsum_of_nat_of_neg hneg, show f 0 = 0 by simp [f, Finset.mem_Icc], sub_zero,
    tsum_congr heven]; linarith

private lemma norm_coeff_le_of_mul_pow {g : ℝ → ℂ} {d : ℕ} {k : ℤ} {M : ℝ} (hk : k ≠ 0)
    (h : (2 * Real.pi * |(k : ℝ)|) ^ d * ‖periodicFourierCoeff g k‖ ≤ M) :
    ‖periodicFourierCoeff g k‖ ≤ (2 * Real.pi)⁻¹ ^ d * M * |(k : ℝ)|⁻¹ ^ d := by
  have hkpos : 0 < 2 * Real.pi * |(k : ℝ)| := by positivity
  rw [show ‖periodicFourierCoeff g k‖ = (2 * Real.pi * |(k : ℝ)|)⁻¹ ^ d *
      ((2 * Real.pi * |(k : ℝ)|) ^ d * ‖periodicFourierCoeff g k‖) by
    rw [inv_pow, inv_mul_cancel_left₀ (pow_ne_zero d hkpos.ne')] ]
  exact (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (by rw [mul_inv, mul_pow]; ring)

/-- `C^r` remainder estimate for `f - fourierTruncC N f`. -/
theorem cNorm_sub_fourierTruncC_le (r d : ℕ) (hd : 2 ≤ d) :
    ∃ C > 0, ∀ (N : ℕ) (f : ℝ → ℂ), Dynamics.IsSmoothBounded f → Function.Periodic f 1 →
      1 ≤ N → Dynamics.cNorm r (fun x ↦ f x - fourierTruncC N f x) ≤
        C * ((N : ℝ) ^ (-((d : ℝ) - 1))) * Dynamics.cNorm (r + d) f := by
  let C : ℝ := ((r + 1 : ℕ) : ℝ) * (2 * (2 * Real.pi)⁻¹ ^ d)
  refine ⟨C, by positivity, fun N f hf hf_per hN ↦ ?_⟩
  have hs2_int : Summable (fun k : ℤ ↦ |(k : ℝ)|⁻¹ ^ 2) :=
    have hpos : Summable (fun n : ℕ ↦ |(n : ℝ)|⁻¹ ^ 2) := (summable_nat_add_iff 2).mp
      ((tail_nat_rpow_le 1 2 le_rfl le_rfl).1.congr fun n ↦ by
        rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _), show 1 + 1 + n = n + 2 by omega])
    Summable.of_nat_of_neg hpos (hpos.congr fun n ↦ by simp [abs_neg])
  have hj_bound (j : ℕ) (hj : j ≤ r) (x : ℝ) :
      ‖iteratedFDeriv ℝ j (fun y ↦ f y - fourierTruncC N f y) x‖ ≤
        (2 * (2 * Real.pi)⁻¹ ^ d) * ((N : ℝ) ^ (-((d : ℝ) - 1))) * Dynamics.cNorm (r + d) f := by
    let g := iteratedDeriv j f
    have hg_sb : Dynamics.IsSmoothBounded g := ⟨contDiff_iteratedDeriv_top hf.1 j, fun i ↦
      let ⟨M, hM⟩ := hf.2 (i + j); ⟨M, by
        rintro _ ⟨y, rfl⟩; dsimp only [g]
        rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate,
          iteratedDeriv_eq_iterate, ← Function.iterate_add_apply, ← iteratedDeriv_eq_iterate,
          ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
        exact hM ⟨y, rfl⟩⟩⟩
    have hg_cont := hg_sb.1.continuous; have hg_per := hf_per.iteratedDeriv j
    have h0 : Summable (fun k : ℤ ↦ if k = 0 then Dynamics.cNorm 0 g else 0) :=
      summable_of_ne_finset_zero (s := {(0 : ℤ)}) fun k hk ↦ ite_eq_right_iff.mpr fun h ↦
        absurd (Finset.mem_singleton.mpr h) hk
    have hg_sum : Summable (fourierCoeff (Dynamics.toAddCircleMap g hg_per hg_cont)) := by
      refine Summable.of_norm_bounded
        ((hs2_int.mul_left ((2 * Real.pi)⁻¹ ^ 2 * Dynamics.cNorm 2 g)).add h0) fun k ↦ ?_
      rw [← periodicFourierCoeff_eq_fourierCoeff hg_cont hg_per k]
      by_cases hk : k = 0
      · subst hk; simp [norm_periodicFourierCoeff_le hg_cont hg_per 0]
      · simp only [hk, ↓reduceIte, add_zero]
        exact (norm_coeff_le_of_mul_pow hk
          (norm_periodicFourierCoeff_mul_pow_le hg_sb hg_per 2 k)).trans_eq (by ring)
    have hpt' : HasSum (fun k : ℤ ↦ periodicFourierCoeff g k * cexpMode k x) (g x) :=
      (Dynamics.toAddCircleMap_coe g hg_per hg_cont x ▸
        has_pointwise_sum_fourier_series_of_summable hg_sum (x : UnitAddCircle)).congr_fun
        fun k ↦ by rw [periodicFourierCoeff_eq_fourierCoeff hg_cont hg_per k, smul_eq_mul,
          cexpMode_eq_fourier]
    have hdt : iteratedDeriv j (fourierTruncC N f) = fourierTruncC N g := by
      ext y; change iteratedDeriv j (trigPoly (Finset.Icc (-(N : ℤ)) (N : ℤ)) _) y = _
      rw [iteratedDeriv_trigPoly, fourierTruncC_apply]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [periodicFourierCoeff_iteratedDeriv hf hf_per j k]; simp only [cexpMode]; ring
    have hderiv_sub : iteratedDeriv j (fun y ↦ f y - fourierTruncC N f y) x =
        g x - fourierTruncC N g x := by
      rw [show (fun y ↦ f y - fourierTruncC N f y) = f - fourierTruncC N f from rfl,
        iteratedDeriv_sub (hf.1.contDiffAt.of_le (by simp))
          ((isSmoothBounded_fourierTruncC N f).1.contDiffAt.of_le (by simp)), hdt]
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, hderiv_sub]
    let S := Finset.Icc (-(N : ℤ)) (N : ℤ)
    let term (k : ℤ) : ℂ := periodicFourierCoeff g k * cexpMode k x
    let tail (k : ℤ) : ℂ := if k ∈ S then 0 else term k
    have hts : (∑' k : ℤ, if k ∈ S then term k else 0) = fourierTruncC N g x :=
      (tsum_eq_sum (L := .unconditional ℤ) (s := S) (fun k hk ↦ by simp [hk])).trans (by
        rw [fourierTruncC_apply]
        exact Finset.sum_congr rfl fun k hk ↦ by simp only [term, cexpMode, S, hk, ↓reduceIte])
    have htail_sum : HasSum tail (g x - fourierTruncC N g x) :=
      (hpt'.sub (hts ▸ (summable_of_ne_finset_zero (s := S) fun k hk ↦
        by simp [hk]).hasSum)).congr_fun fun k ↦ by
        dsimp only [tail, term]; by_cases hmem : k ∈ S <;> simp [hmem]
    obtain ⟨hs_int, hts_int⟩ := tail_int_inv_pow_le N d hN hd
    have hbd_all (k : ℤ) : ‖tail k‖ ≤ (2 * Real.pi)⁻¹ ^ d * Dynamics.cNorm (r + d) f *
        (if k ∈ S then (0 : ℝ) else |(k : ℝ)|⁻¹ ^ d) := by
      dsimp only [tail]; split_ifs with hmem
      · rw [norm_zero, mul_zero]
      · have hk0 : k ≠ 0 := fun hk0 ↦ hmem (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        rw [show ‖term k‖ = ‖periodicFourierCoeff g k‖ by simp [term, norm_cexpMode] ]
        refine norm_coeff_le_of_mul_pow hk0 ((norm_periodicFourierCoeff_mul_pow_le_derivSup
          hg_sb hg_per d k).trans ((Dynamics.derivSup_le fun y ↦ ?_).trans
            (Dynamics.derivSup_le_cNorm (by omega : j + d ≤ r + d) f)))
        rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
        change ‖iteratedDeriv d (iteratedDeriv j f) y‖ ≤ Dynamics.derivSup (j + d) f
        rw [iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, ← Function.iterate_add_apply,
          add_comm d j, ← iteratedDeriv_eq_iterate, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
        exact Dynamics.norm_iteratedFDeriv_le_derivSup (hf.2 (j + d)) y
    have htail_norm : Summable (fun k : ℤ ↦ ‖tail k‖) := Summable.of_norm_bounded
      (hs_int.mul_left ((2 * Real.pi)⁻¹ ^ d * Dynamics.cNorm (r + d) f))
      fun k ↦ by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hbd_all k
    refine htail_sum.tsum_eq ▸ (norm_tsum_le_tsum_norm htail_norm).trans
      (((htail_norm.tsum_le_tsum hbd_all (hs_int.mul_left _)).trans_eq
        (by rw [tsum_mul_left])).trans ((mul_le_mul_of_nonneg_left hts_int
          (mul_nonneg (by positivity) (Dynamics.cNorm_nonneg (r + d) f))).trans_eq (by ring)))
  exact (Finset.sum_le_sum fun j hj ↦ Dynamics.derivSup_le
    (hj_bound j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))).trans_eq
    (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; simp only [C]; ring)

/-- `C^r` remainder estimate for `u - fourierTruncR N u`. -/
theorem cNorm_sub_fourierTruncR_le (r d : ℕ) (hd : 2 ≤ d) :
    ∃ C > 0, ∀ (N : ℕ) (u : ℝ → ℝ), Dynamics.IsSmoothBounded u → Function.Periodic u 1 →
      1 ≤ N → Dynamics.cNorm r (fun x ↦ u x - fourierTruncR N u x) ≤
        C * ((N : ℝ) ^ (-((d : ℝ) - 1))) * Dynamics.cNorm (r + d) u := by
  obtain ⟨C, hC, hbd⟩ := cNorm_sub_fourierTruncC_le r d hd
  refine ⟨C, hC, fun N u hu hu_per hN ↦ ?_⟩
  have hsb_c := hu.comp_clm_left Complex.ofRealCLM
  rw [show (fun x ↦ u x - fourierTruncR N u x) = Complex.reCLM ∘ fun x ↦ (u x : ℂ) -
      fourierTruncC N (fun t ↦ (u t : ℂ)) x by
    ext x; simp [Complex.reCLM_apply, fourierTruncR_apply] ]
  exact (cNorm_re_comp_le r (hsb_c.sub (isSmoothBounded_fourierTruncC N _))).trans
    ((hbd N _ hsb_c (fun x ↦ by simp [hu_per x]) hN).trans
      (mul_le_mul_of_nonneg_left (cNorm_complexOfReal_le (r + d) hu) (by positivity)))

/-- `C^r` remainder estimate for `U - fourierTruncCoord N U`. -/
theorem cNorm_sub_fourierTruncCoord_le (r d : ℕ) (hd : 2 ≤ d) :
    ∃ C > 0, ∀ (N : ℕ) (U : ℝ → ℝ × ℂ), Dynamics.IsSmoothBounded U →
      Function.Periodic U 1 → 1 ≤ N →
      Dynamics.cNorm r (fun x ↦ U x - fourierTruncCoord N U x) ≤
        C * ((N : ℝ) ^ (-((d : ℝ) - 1))) * Dynamics.cNorm (r + d) U := by
  obtain ⟨Cr, _, hR⟩ := cNorm_sub_fourierTruncR_le r d hd
  obtain ⟨Cc, _, hC⟩ := cNorm_sub_fourierTruncC_le r d hd
  refine ⟨Cr + Cc, by positivity, fun N U hU hU_per hN ↦ ?_⟩
  let u1 : ℝ → ℝ := fun t ↦ (U t).1; let u2 : ℝ → ℂ := fun t ↦ (U t).2
  have hU1_sb := hU.comp_clm_left (ContinuousLinearMap.fst ℝ ℝ ℂ)
  have hU2_sb := hU.comp_clm_left (ContinuousLinearMap.snd ℝ ℝ ℂ)
  have h1 := (hR N u1 hU1_sb (fun x ↦ congrArg Prod.fst (hU_per x)) hN).trans
    (mul_le_mul_of_nonneg_left (Dynamics.cNorm_fst_le (r + d) hU) (by positivity))
  have h2 := (hC N u2 hU2_sb (fun x ↦ congrArg Prod.snd (hU_per x)) hN).trans
    (mul_le_mul_of_nonneg_left (Dynamics.cNorm_snd_le (r + d) hU) (by positivity))
  change Dynamics.cNorm r (fun x ↦ (u1 x - fourierTruncR N u1 x, u2 x - fourierTruncC N u2 x)) ≤ _
  exact (Dynamics.cNorm_prodMk_le r (hU1_sb.sub (isSmoothBounded_fourierTruncR N u1))
    (hU2_sb.sub (isSmoothBounded_fourierTruncC N u2))).trans ((add_le_add h1 h2).trans_eq (by ring))

end FourierTruncation

/-! ### Section 2: Adjoint Action of `(A E_{1/2}(·))⁻¹` on `ℝ × ℂ` Coordinates -/

section ModelAdjoint

/-- The anti-commuting `SU(2)` model cocycle `su2AntiDiag * su2Geodesic (1 / 2) x`. -/
noncomputable def su2Model (x : ℝ) : TauCeti.SU2 :=
  Dynamics.su2AntiDiag * Dynamics.su2Geodesic (1 / 2) x

/-- Definitional formula for `su2Model`. -/
theorem su2Model_def :
    su2Model = fun x ↦ Dynamics.su2AntiDiag * Dynamics.su2Geodesic (1 / 2) x := (rfl)

@[simp, grind =]
theorem su2Model_apply (x : ℝ) :
    su2Model x = Dynamics.su2AntiDiag * Dynamics.su2Geodesic (1 / 2) x := (rfl)

/-- Half-integer geodesic antiperiodicity: `su2Model (x + 1) = -su2Model x` as `2 × 2` matrices. -/
theorem su2Model_add_one (x : ℝ) :
    (su2Model (x + 1) : Matrix (Fin 2) (Fin 2) ℂ) = -(su2Model x : Matrix (Fin 2) (Fin 2) ℂ) := by
  simp only [su2Model_apply, Submonoid.coe_mul, Dynamics.su2Geodesic_add_one_half, mul_neg]

/-- Inverse adjoint action of `su2Model x` on `su(2)` coordinates `ℝ × ℂ`. -/
noncomputable def su2ModelAdInv (x : ℝ) (p : ℝ × ℂ) : ℝ × ℂ :=
  (-p.1, Complex.exp (-2 * Real.pi * (x : ℂ) * Complex.I) * starRingEnd ℂ p.2)

/-- Definitional formula for `su2ModelAdInv`. -/
theorem su2ModelAdInv_def : su2ModelAdInv = fun (x : ℝ) (p : ℝ × ℂ) ↦
    (-p.1, Complex.exp (-2 * Real.pi * (x : ℂ) * Complex.I) * starRingEnd ℂ p.2) := (rfl)

@[simp, grind =]
theorem su2ModelAdInv_apply (x : ℝ) (p : ℝ × ℂ) : su2ModelAdInv x p =
    (-p.1, Complex.exp (-2 * Real.pi * (x : ℂ) * Complex.I) * starRingEnd ℂ p.2) := (rfl)

/-- Adjoint conjugation identity `(su2Model x)⁻¹ * su2Exp p.1 p.2 * su2Model x`. -/
theorem su2Model_inv_conj_su2Exp (x : ℝ) (p : ℝ × ℂ) :
    (su2Model x)⁻¹ * Dynamics.su2Exp p.1 p.2 * su2Model x =
      Dynamics.su2Exp (su2ModelAdInv x p).1 (su2ModelAdInv x p).2 := by
  have hanti : Dynamics.su2AntiDiag⁻¹ * Dynamics.su2Exp p.1 p.2 * Dynamics.su2AntiDiag =
      Dynamics.su2Exp (-p.1) (starRingEnd ℂ p.2) :=
    (Subtype.ext (by
      simp only [Submonoid.coe_mul, Dynamics.su2AntiDiag_inv, neg_mul, mul_neg])).trans
      (Dynamics.su2AntiDiag_conj_su2Exp p.1 p.2)
  have hgeo := Dynamics.su2Geodesic_conj_su2Exp (1 / 2) (-x) (-p.1) (starRingEnd ℂ p.2)
  rw [Dynamics.su2Geodesic_neg, inv_inv, show 4 * Real.pi * ((1 / 2 : ℝ) : ℂ) * ((-x : ℝ) : ℂ) *
    Complex.I = -2 * Real.pi * (x : ℂ) * Complex.I by push_cast; ring] at hgeo
  rwa [show (su2Model x)⁻¹ * Dynamics.su2Exp p.1 p.2 * su2Model x =
    (Dynamics.su2Geodesic (1 / 2) x)⁻¹ * (Dynamics.su2AntiDiag⁻¹ * Dynamics.su2Exp p.1 p.2 *
      Dynamics.su2AntiDiag) * Dynamics.su2Geodesic (1 / 2) x by
    simp only [su2Model_apply, mul_inv_rev]; group, hanti]

/-- `su2ModelAdInv x p` is `1`-periodic in `x`. -/
theorem su2ModelAdInv_add_one (x : ℝ) (p : ℝ × ℂ) :
    su2ModelAdInv (x + 1) p = su2ModelAdInv x p := by
  simp only [su2ModelAdInv_apply, Prod.mk.injEq, true_and]; congr 1
  rw [show -2 * Real.pi * ((x + 1 : ℝ) : ℂ) * Complex.I = -2 * Real.pi * (x : ℂ) * Complex.I +
    ((-1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring, Complex.exp_add,
    Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- `su2ModelAdInv x` is isometric on `ℝ × ℂ`. -/
theorem norm_su2ModelAdInv (x : ℝ) (p : ℝ × ℂ) : ‖su2ModelAdInv x p‖ = ‖p‖ := by
  rw [su2ModelAdInv_apply, Prod.norm_def, Prod.norm_def, norm_neg, norm_mul, Complex.norm_conj,
    show (-2 : ℂ) * Real.pi * (x : ℂ) * Complex.I = ((-2 * Real.pi * x : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul]

private lemma isSmoothBounded_comp_add {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} (hf : Dynamics.IsSmoothBounded f) (α : ℝ) :
    Dynamics.IsSmoothBounded (fun x ↦ f (x + α)) :=
  ⟨hf.1.comp (contDiff_id.add contDiff_const), fun j ↦ let ⟨M, hM⟩ := hf.2 j; ⟨M, by
    rintro _ ⟨x, rfl⟩; dsimp only; rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,
      iteratedDeriv_comp_add_const, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact hM ⟨x + α, rfl⟩⟩⟩

private lemma cNorm_comp_add {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (k : ℕ) (f : ℝ → F) (α : ℝ) : Dynamics.cNorm k (fun x ↦ f (x + α)) = Dynamics.cNorm k f :=
  Finset.sum_congr rfl fun j _ ↦ by
    have heq : (fun x : ℝ ↦ ‖iteratedFDeriv ℝ j (fun y ↦ f (y + α)) x‖) =
        fun x : ℝ ↦ ‖iteratedFDeriv ℝ j f (x + α)‖ := funext fun x ↦ by
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_comp_add_const,
        ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact (congrArg iSup heq).trans
      ((Equiv.addRight α).iSup_comp (g := fun x : ℝ ↦ ‖iteratedFDeriv ℝ j f x‖))

/-- Tame `C^r` bound for `x ↦ su2ModelAdInv x (B x)`. -/
theorem cNorm_su2ModelAdInv_comp_le (r : ℕ) :
    ∃ C > 0, ∀ (B : ℝ → ℝ × ℂ), Dynamics.IsSmoothBounded B → Function.Periodic B 1 →
      Dynamics.IsSmoothBounded (fun x ↦ su2ModelAdInv x (B x)) ∧
        Dynamics.cNorm r (fun x ↦ su2ModelAdInv x (B x)) ≤ C * Dynamics.cNorm r B := by
  let m : ℝ → ℂ := fun x ↦ cexpMode (-1) x
  have hm_sb : Dynamics.IsSmoothBounded m := (show m = trigPoly {(-1 : ℤ)} (fun _ ↦ 1) by
    ext x; simp [m, trigPoly]) ▸ isSmoothBounded_trigPoly _ _
  let mulℂ := ContinuousLinearMap.mul ℝ ℂ
  let conjCLM : ℂ →L[ℝ] ℂ := Complex.conjCLE.toContinuousLinearMap
  let kMul : ℝ := ((r + 1 : ℕ) : ℝ) * (2 : ℝ) ^ r * (9 : ℝ) ^ (r ^ 2)
  have hkMul_nn : 0 ≤ kMul := by dsimp [kMul]; positivity
  let C₂ : ℝ := kMul * ‖mulℂ‖ * (Dynamics.cNorm 0 m + Dynamics.cNorm r m)
  have hC₂_nn : 0 ≤ C₂ := mul_nonneg (mul_nonneg hkMul_nn (norm_nonneg _))
    (add_nonneg (Dynamics.cNorm_nonneg 0 m) (Dynamics.cNorm_nonneg r m))
  refine ⟨1 + C₂, by linarith, fun B hB _ ↦ ?_⟩
  have h1_sb : Dynamics.IsSmoothBounded (fun x ↦ -(B x).1) :=
    (hB.comp_clm_left (ContinuousLinearMap.fst ℝ ℝ ℂ)).neg
  have h2_sb : Dynamics.IsSmoothBounded (fun x ↦ starRingEnd ℂ (B x).2) :=
    (hB.comp_clm_left (ContinuousLinearMap.snd ℝ ℝ ℂ)).comp_clm_left conjCLM
  have hmul_eq : (fun x : ℝ ↦ Complex.exp (-2 * Real.pi * (x : ℂ) * Complex.I) *
      starRingEnd ℂ (B x).2) = fun x : ℝ ↦ mulℂ (m x) (starRingEnd ℂ (B x).2) := by
    ext x; rw [ContinuousLinearMap.mul_apply']; dsimp only [m, cexpMode]; congr 2; push_cast; ring
  have hmul_sb := hmul_eq ▸ hm_sb.bilinear mulℂ h2_sb
  refine ⟨h1_sb.prodMk hmul_sb, ?_⟩
  have hfst : Dynamics.cNorm r (fun x ↦ -(B x).1) ≤ Dynamics.cNorm r B :=
    (Dynamics.cNorm_neg r (fun x ↦ (B x).1)).symm ▸ Dynamics.cNorm_fst_le r hB
  have h2_bd (k : ℕ) (hk : k ≤ r) :
      Dynamics.cNorm k (fun x ↦ starRingEnd ℂ (B x).2) ≤ Dynamics.cNorm r B :=
    ((Dynamics.cNorm_comp_clm_left_le k conjCLM
      (hB.comp_clm_left (ContinuousLinearMap.snd ℝ ℝ ℂ))).trans (mul_le_of_le_one_left
      (Dynamics.cNorm_nonneg k _) (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by
        simp [conjCLM]))).trans ((Dynamics.cNorm_snd_le k hB).trans (Dynamics.cNorm_mono hk B))
  have hcomb : Dynamics.cNorm 0 m * Dynamics.cNorm r (fun x ↦ starRingEnd ℂ (B x).2) +
      Dynamics.cNorm r m * Dynamics.cNorm 0 (fun x ↦ starRingEnd ℂ (B x).2) ≤
      (Dynamics.cNorm 0 m + Dynamics.cNorm r m) * Dynamics.cNorm r B := by
    have := h2_bd r le_rfl; have := h2_bd 0 (Nat.zero_le r)
    have := Dynamics.cNorm_nonneg 0 m; have := Dynamics.cNorm_nonneg r m; nlinarith
  have hmul_cr : Dynamics.cNorm r (fun x : ℝ ↦ Complex.exp (-2 * Real.pi * (x : ℂ) * Complex.I) *
      starRingEnd ℂ (B x).2) ≤ C₂ * Dynamics.cNorm r B :=
    hmul_eq ▸ ((Dynamics.tame_bilinear_cNorm mulℂ r hm_sb h2_sb).trans ((mul_le_mul_of_nonneg_left
      hcomb (mul_nonneg hkMul_nn (norm_nonneg _))).trans_eq (by simp only [C₂, kMul]; ring)))
  exact (Dynamics.cNorm_prodMk_le r h1_sb hmul_sb).trans (by linarith)

/-- Exact `C^0` isometry for `x ↦ su2ModelAdInv x (B (x + α))`. -/
theorem cNorm_zero_su2ModelAdInv_comp_add_le (α : ℝ) (B : ℝ → ℝ × ℂ) :
    Dynamics.cNorm 0 (fun x ↦ su2ModelAdInv x (B (x + α))) ≤ Dynamics.cNorm 0 B := by
  rw [← cNorm_comp_add 0 B α]
  simp only [Dynamics.cNorm_zero_eq, Dynamics.derivSup_zero_eq, norm_su2ModelAdInv]; exact le_rfl

end ModelAdjoint

/-! ### Section 3: Exact Truncated Homological Solver -/

section HomologicalSolver

/-- Complex trigonometric polynomial before taking the real part in `homologicalSolveTruncDiag`. -/
noncomputable def homologicalSolveTruncDiagC (α : ℝ) (N : ℕ) (u : ℝ → ℝ) (x : ℝ) : ℂ :=
  ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
    (periodicFourierCoeff (fun t ↦ (u t : ℂ)) k /
      (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (α : ℂ)) + 1)) *
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))

/-- Definitional formula for `homologicalSolveTruncDiagC`. -/
theorem homologicalSolveTruncDiagC_def (α : ℝ) (N : ℕ) (u : ℝ → ℝ) (x : ℝ) :
    homologicalSolveTruncDiagC α N u x = ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      (periodicFourierCoeff (fun t ↦ (u t : ℂ)) k /
        (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (α : ℂ)) + 1)) *
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ)) := (rfl)

/-- Truncated homological solution for the diagonal `ℝ`-component. -/
noncomputable def homologicalSolveTruncDiag (α : ℝ) (N : ℕ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  (homologicalSolveTruncDiagC α N u x).re

/-- Function-level definitional formula for `homologicalSolveTruncDiag`. -/
theorem homologicalSolveTruncDiag_def (α : ℝ) (N : ℕ) (u : ℝ → ℝ) :
    homologicalSolveTruncDiag α N u = fun x : ℝ ↦ (homologicalSolveTruncDiagC α N u x).re := (rfl)

@[simp, grind =]
theorem homologicalSolveTruncDiag_apply (α : ℝ) (N : ℕ) (u : ℝ → ℝ) (x : ℝ) :
    homologicalSolveTruncDiag α N u x = (homologicalSolveTruncDiagC α N u x).re := (rfl)

/-- Fourier coefficient truncated to modes `k ∈ [-N, N]`. -/
noncomputable def truncCoeff (N : ℕ) (u : ℝ → ℂ) (k : ℤ) : ℂ :=
  if k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) then periodicFourierCoeff u k else 0

/-- Definitional formula for `truncCoeff`. -/
theorem truncCoeff_def (N : ℕ) (u : ℝ → ℂ) (k : ℤ) : truncCoeff N u k =
    if k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) then periodicFourierCoeff u k else 0 := (rfl)

/-- Truncated homological solution for the off-diagonal `ℂ`-component on `[-N - 1, N]`. -/
noncomputable def homologicalSolveTruncOff (α : ℝ) (N : ℕ) (u : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∑ m ∈ Finset.Icc (-(N + 1 : ℤ)) (N : ℤ),
    ((-truncCoeff N u m - Complex.exp (2 * Real.pi * Complex.I * ((m + 1 : ℤ) : ℂ) * (α : ℂ)) *
        starRingEnd ℂ (truncCoeff N u (-m - 1))) /
      (Complex.exp (2 * Real.pi * Complex.I * ((2 * m + 1 : ℤ) : ℂ) * (α : ℂ)) - 1)) *
      Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (x : ℂ))

/-- Function-level definitional formula for `homologicalSolveTruncOff`. -/
theorem homologicalSolveTruncOff_def (α : ℝ) (N : ℕ) (u : ℝ → ℂ) :
    homologicalSolveTruncOff α N u = fun x : ℝ ↦ ∑ m ∈ Finset.Icc (-(N + 1 : ℤ)) (N : ℤ),
      ((-truncCoeff N u m - Complex.exp (2 * Real.pi * Complex.I * ((m + 1 : ℤ) : ℂ) * (α : ℂ)) *
          starRingEnd ℂ (truncCoeff N u (-m - 1))) /
        (Complex.exp (2 * Real.pi * Complex.I * ((2 * m + 1 : ℤ) : ℂ) * (α : ℂ)) - 1)) *
        Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (x : ℂ)) := (rfl)

@[simp, grind =]
theorem homologicalSolveTruncOff_apply (α : ℝ) (N : ℕ) (u : ℝ → ℂ) (x : ℝ) :
    homologicalSolveTruncOff α N u x = ∑ m ∈ Finset.Icc (-(N + 1 : ℤ)) (N : ℤ),
      ((-truncCoeff N u m - Complex.exp (2 * Real.pi * Complex.I * ((m + 1 : ℤ) : ℂ) * (α : ℂ)) *
          starRingEnd ℂ (truncCoeff N u (-m - 1))) /
        (Complex.exp (2 * Real.pi * Complex.I * ((2 * m + 1 : ℤ) : ℂ) * (α : ℂ)) - 1)) *
        Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (x : ℂ)) := (rfl)

/-- Full truncated homological solver on `ℝ × ℂ` coordinates. -/
noncomputable def homologicalSolveTrunc (α : ℝ) (N : ℕ) (U : ℝ → ℝ × ℂ) (x : ℝ) : ℝ × ℂ :=
  (homologicalSolveTruncDiag α N (fun t ↦ (U t).1) x,
    homologicalSolveTruncOff α N (fun t ↦ (U t).2) x)

/-- Definitional formula for `homologicalSolveTrunc`. -/
theorem homologicalSolveTrunc_def (α : ℝ) (N : ℕ) (U : ℝ → ℝ × ℂ) :
    homologicalSolveTrunc α N U = fun x : ℝ ↦
      (homologicalSolveTruncDiag α N (fun t ↦ (U t).1) x,
        homologicalSolveTruncOff α N (fun t ↦ (U t).2) x) := (rfl)

@[simp, grind =]
theorem homologicalSolveTrunc_apply (α : ℝ) (N : ℕ) (U : ℝ → ℝ × ℂ) (x : ℝ) :
    homologicalSolveTrunc α N U x =
      (homologicalSolveTruncDiag α N (fun t ↦ (U t).1) x,
        homologicalSolveTruncOff α N (fun t ↦ (U t).2) x) := (rfl)

/-- The complex diagonal trigonometric polynomial has zero imaginary part for real `u`. -/
theorem homologicalSolveTruncDiagC_im_eq_zero (α : ℝ) (N : ℕ) (u : ℝ → ℝ) (x : ℝ) :
    (homologicalSolveTruncDiagC α N u x).im = 0 := by
  have hconj_c (k : ℤ) : starRingEnd ℂ (periodicFourierCoeff (fun t ↦ (u t : ℂ)) k) =
      periodicFourierCoeff (fun t ↦ (u t : ℂ)) (-k) := by
    rw [periodicFourierCoeff_def, periodicFourierCoeff_def,
      ← intervalIntegral.intervalIntegral_conj]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]; congr 2
    simp only [map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_intCast,
      Int.cast_neg]; ring
  have hconj_sum : starRingEnd ℂ (homologicalSolveTruncDiagC α N u x) =
      homologicalSolveTruncDiagC α N u x := by
    simp only [homologicalSolveTruncDiagC_def, map_sum]
    refine Finset.sum_bij (fun k _ ↦ -k) (fun k hk ↦ by rw [Finset.mem_Icc] at hk ⊢; omega)
      (fun _ _ _ _ h ↦ by omega)
      (fun m hm ↦ ⟨-m, by rw [Finset.mem_Icc] at hm ⊢; omega, by ring⟩) fun k _ ↦ ?_
    change starRingEnd ℂ ((periodicFourierCoeff _ k / (cexpMode k α + 1)) * cexpMode k x) =
      (periodicFourierCoeff _ (-k) / (cexpMode (-k) α + 1)) * cexpMode (-k) x
    simp only [map_mul, map_div₀, map_add, map_one, hconj_c, conj_cexpMode]
  have him := congrArg Complex.im hconj_sum; simp only [Complex.conj_im] at him; linarith

/-- `homologicalSolveTrunc α N U` is smooth and bounded in every `C^r` norm. -/
theorem isSmoothBounded_homologicalSolveTrunc (α : ℝ) (N : ℕ) (U : ℝ → ℝ × ℂ) :
    Dynamics.IsSmoothBounded (homologicalSolveTrunc α N U) :=
  ((isSmoothBounded_trigPoly _ _).comp_clm_left Complex.reCLM).prodMk (isSmoothBounded_trigPoly _ _)

/-- `homologicalSolveTrunc α N U` is `1`-periodic. -/
theorem periodic_homologicalSolveTrunc (α : ℝ) (N : ℕ) (U : ℝ → ℝ × ℂ) :
    Function.Periodic (homologicalSolveTrunc α N U) 1 := fun x ↦
  Prod.ext (congrArg Complex.re (periodic_trigPoly (Finset.Icc (-(N : ℤ)) (N : ℤ)) _ x))
    (periodic_trigPoly (Finset.Icc (-(N + 1 : ℤ)) (N : ℤ)) _ x)

private lemma norm_cexp_add_one_ge_of_isDualDC {γ τ α : ℝ} (hdual : Dynamics.IsDualDC γ τ α)
    (k : ℤ) : (k = 0 → ‖cexpMode k α + 1‖ = 2) ∧
      (k ≠ 0 → 4 * γ⁻¹ * |(k : ℝ)| ^ (-τ) ≤ ‖cexpMode k α + 1‖) := by
  refine ⟨fun hk ↦ by subst hk; simp [cexpMode]; norm_num, fun hk ↦ ?_⟩
  have hbd := (Dynamics.isHalfShiftedDC_iff.mp (Dynamics.isDualDC_iff.mp hdual).2).2.2 k hk
  have htrig := Dynamics.four_mul_intDist_sub_half_le_norm_cexp_add_one ((k : ℝ) * α)
  rw [show 2 * Real.pi * ((k : ℝ) * α : ℝ) * Complex.I =
      2 * Real.pi * Complex.I * (k : ℂ) * (α : ℂ) by push_cast; ring] at htrig
  change 4 * γ⁻¹ * |(k : ℝ)| ^ (-τ) ≤ ‖Complex.exp _ + 1‖; linarith

private lemma norm_cexp_odd_sub_one_ge_of_isDualDC {γ τ α : ℝ} (hdual : Dynamics.IsDualDC γ τ α)
    (m : ℤ) : 4 * γ⁻¹ * |((2 * m + 1 : ℤ) : ℝ)| ^ (-τ) ≤ ‖cexpMode (2 * m + 1) α - 1‖ := by
  have hbd := (Dynamics.isDiophantineDC_iff.mp
    (Dynamics.isDualDC_iff.mp hdual).1).2.2 (2 * m + 1) (by omega)
  have htrig := Dynamics.four_mul_intDist_le_norm_cexp_sub_one (((2 * m + 1 : ℤ) : ℝ) * α)
  rw [show 2 * Real.pi * (((2 * m + 1 : ℤ) : ℝ) * α : ℝ) * Complex.I =
      2 * Real.pi * Complex.I * ((2 * m + 1 : ℤ) : ℂ) * (α : ℂ) by push_cast; ring] at htrig
  dsimp only [cexpMode]; push_cast at hbd htrig ⊢; linarith

/-- Exact solution identity for the linearized truncated homological equation. -/
theorem homologicalSolveTrunc_eq {γ τ α : ℝ} (hdual : Dynamics.IsDualDC γ τ α)
    (N : ℕ) (U : ℝ → ℝ × ℂ) (x : ℝ) :
    su2ModelAdInv x (homologicalSolveTrunc α N U (x + α)) + fourierTruncCoord N U x -
        homologicalSolveTrunc α N U x = 0 := by
  obtain ⟨hγ, _, _⟩ := Dynamics.isDiophantineDC_iff.mp (Dynamics.isDualDC_iff.mp hdual).1
  ext
  · simp only [Prod.fst_sub, Prod.fst_add, su2ModelAdInv_apply, homologicalSolveTrunc_apply,
      fourierTruncCoord_apply, homologicalSolveTruncDiag_apply, fourierTruncR_apply, Prod.fst_zero]
    let c := fun k ↦ periodicFourierCoeff (fun t ↦ ((U t).1 : ℂ)) k
    have hc : homologicalSolveTruncDiagC α N (fun t ↦ (U t).1) (x + α) +
        homologicalSolveTruncDiagC α N (fun t ↦ (U t).1) x =
        fourierTruncC N (fun t ↦ ((U t).1 : ℂ)) x := by
      simp only [homologicalSolveTruncDiagC_def, fourierTruncC_apply, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hden : cexpMode k α + 1 ≠ 0 := by
        rcases eq_or_ne k 0 with rfl | hk
        · simp [cexpMode]
        · have : (0 : ℝ) < |(k : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hk)
          exact norm_pos_iff.mp (lt_of_lt_of_le (by positivity)
            ((norm_cexp_add_one_ge_of_isDualDC hdual k).2 hk))
      change (c k / (cexpMode k α + 1)) * cexpMode k (x + α) +
          (c k / (cexpMode k α + 1)) * cexpMode k x = c k * cexpMode k x
      rw [cexpMode_add]; field_simp [hden]
    have hre := congrArg Complex.re hc; simp only [Complex.add_re] at hre; linarith
  · simp only [Prod.snd_sub, Prod.snd_add, su2ModelAdInv_apply, homologicalSolveTrunc_apply,
      fourierTruncCoord_apply, Prod.snd_zero]
    let u := fun t ↦ (U t).2; let S := Finset.Icc (-(N + 1 : ℤ)) (N : ℤ)
    let b (m : ℤ) : ℂ := (-truncCoeff N u m -
      cexpMode (m + 1) α * starRingEnd ℂ (truncCoeff N u (-m - 1))) / (cexpMode (2 * m + 1) α - 1)
    have hAd_term : Complex.exp (-2 * Real.pi * (x : ℂ) * Complex.I) *
        starRingEnd ℂ (homologicalSolveTruncOff α N u (x + α)) =
        ∑ m ∈ S, (starRingEnd ℂ (b (-m - 1)) * cexpMode (m + 1) α) * cexpMode m x := by
      simp only [homologicalSolveTruncOff_apply, map_sum, Finset.mul_sum]
      refine Finset.sum_bij (fun m _ ↦ -m - 1)
        (fun m hm ↦ by rw [Finset.mem_Icc] at hm ⊢; omega) (fun _ _ _ _ h ↦ by omega)
        (fun k hk ↦ ⟨-k - 1, by rw [Finset.mem_Icc] at hk ⊢; omega, by omega⟩) fun m _ ↦ ?_
      change Complex.exp (-2 * Real.pi * (x : ℂ) * Complex.I) *
          starRingEnd ℂ (b m * cexpMode m (x + α)) =
        (starRingEnd ℂ (b (-(-m - 1) - 1)) * cexpMode (-m - 1 + 1) α) * cexpMode (-m - 1) x
      rw [cexpMode_add, map_mul, map_mul, conj_cexpMode, conj_cexpMode,
        show (-(-m - 1) - 1 : ℤ) = m by omega, show (-m - 1 + 1 : ℤ) = -m by omega,
        show Complex.exp (-2 * Real.pi * (x : ℂ) * Complex.I) = cexpMode (-1) x by
          simp only [cexpMode]; congr 1; push_cast; ring]
      have hexp : cexpMode (-1) x * cexpMode (-m) x = cexpMode (-m - 1) x := by
        simp only [cexpMode, ← Complex.exp_add]; congr 1; push_cast; ring
      linear_combination (starRingEnd ℂ (b m) * cexpMode (-m) α) * hexp
    have hU_sum : fourierTruncC N u x = ∑ m ∈ S, truncCoeff N u m * cexpMode m x :=
      (Finset.sum_congr rfl fun k hk ↦ by simp only [truncCoeff, hk, ↓reduceIte]; rfl).trans
        (Finset.sum_subset (fun k hk ↦ by rw [Finset.mem_Icc] at hk ⊢; omega)
          fun k _ hk ↦ by simp only [truncCoeff, hk, ↓reduceIte, zero_mul])
    have hcoeff (m : ℤ) (_ : m ∈ S) :
        starRingEnd ℂ (b (-m - 1)) * cexpMode (m + 1) α + truncCoeff N u m - b m = 0 := by
      have hm : (0 : ℝ) < |((2 * m + 1 : ℤ) : ℝ)| := by exact_mod_cast abs_pos.mpr (by omega)
      have hden : cexpMode (2 * m + 1) α - 1 ≠ 0 := norm_pos_iff.mp
        (lt_of_lt_of_le (by positivity) (norm_cexp_odd_sub_one_ge_of_isDualDC hdual m))
      have hb_conj : starRingEnd ℂ (b (-m - 1)) =
          (-starRingEnd ℂ (truncCoeff N u (-m - 1)) - cexpMode m α * truncCoeff N u m) /
            (cexpMode (2 * m + 1) α - 1) := by
        dsimp only [b]; rw [map_div₀, map_sub, map_sub, map_neg, map_mul, map_one,
          show (-(-m - 1) - 1 : ℤ) = m by omega, Complex.conj_conj, conj_cexpMode, conj_cexpMode,
          show -(-m - 1 + 1 : ℤ) = m by omega, show -(2 * (-m - 1) + 1 : ℤ) = 2 * m + 1 by omega]
      have hexp : cexpMode m α * cexpMode (m + 1) α = cexpMode (2 * m + 1) α := by
        simp only [cexpMode, ← Complex.exp_add]; congr 1; push_cast; ring
      rw [hb_conj]; dsimp only [b]; field_simp [hden]; linear_combination -(truncCoeff N u m) * hexp
    rw [hAd_term, hU_sum]
    change (∑ m ∈ S, (starRingEnd ℂ (b (-m - 1)) * cexpMode (m + 1) α) * cexpMode m x) +
        (∑ m ∈ S, truncCoeff N u m * cexpMode m x) - (∑ m ∈ S, b m * cexpMode m x) = 0
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_eq_zero fun m hm ↦ by linear_combination cexpMode m x * hcoeff m hm

private lemma cNorm_trigPoly_poly_le (S : Finset ℤ) (a : ℤ → ℂ) (r N : ℕ) {γ τ M : ℝ}
    (hγ : 0 < γ) (hM : 0 ≤ M) (hS_sub : S ⊆ Finset.Icc (-(N + 1 : ℤ)) (N : ℤ))
    (ha : ∀ k ∈ S, ‖a k‖ ≤ (1 + γ) * (2 * (N : ℝ) + 3) ^ Nat.ceil τ * M) :
    Dynamics.cNorm r (trigPoly S a) ≤
      (1 + 2 * Real.pi) ^ r * (1 + γ) * (2 * (N : ℝ) + 3) ^ (r + Nat.ceil τ + 2) * M := by
  have hk (k : ℤ) (hks : k ∈ S) : |(k : ℝ)| ≤ 2 * (N : ℝ) + 3 := by
    have ⟨hl, hr⟩ := Finset.mem_Icc.mp (hS_sub hks)
    exact (by exact_mod_cast abs_le.mpr ⟨hl, by omega⟩ : |(k : ℝ)| ≤ (N : ℝ) + 1).trans
      (by linarith)
  have hcard : (S.card : ℝ) ≤ (2 * (N : ℝ) + 3) ^ 2 := by
    have := Int.card_Icc_of_le (a := -(N + 1 : ℤ)) (b := (N : ℤ)) (by omega)
    have hle : (S.card : ℝ) ≤ 2 * (N : ℝ) + 2 := by
      exact_mod_cast (Finset.card_le_card hS_sub).trans_eq (by omega)
    nlinarith [Nat.cast_nonneg (α := ℝ) N]
  have h12pi : (1 + 2 * Real.pi * (2 * (N : ℝ) + 3)) ^ r ≤
      (1 + 2 * Real.pi) ^ r * (2 * (N : ℝ) + 3) ^ r :=
    (mul_pow (1 + 2 * Real.pi) (2 * (N : ℝ) + 3) r).symm ▸
      pow_le_pow_left₀ (by positivity) (by nlinarith [Real.pi_pos]) r
  refine (cNorm_trigPoly_le S a r (K := 2 * (N : ℝ) + 3) (by positivity) (by positivity) ha
    hk).trans ((mul_le_mul_of_nonneg_right (mul_le_mul hcard h12pi (by positivity) (by positivity))
      (by positivity)).trans_eq ?_)
  rw [show r + Nat.ceil τ + 2 = 2 + r + Nat.ceil τ by omega, pow_add, pow_add]; ring

private lemma inv_rpow_le_ceil {γ τ : ℝ} (hγ : 0 < γ) (hτ0 : 0 ≤ τ) (N : ℕ) {z : ℂ} {x : ℝ}
    (_hx0 : x ≠ 0) (hx : |x| ≤ 2 * (N : ℝ) + 3) (hz : 4 * γ⁻¹ * |x| ^ (-τ) ≤ ‖z‖) :
    ‖z‖⁻¹ ≤ (γ / 4) * (2 * (N : ℝ) + 3) ^ Nat.ceil τ :=
  (inv_anti₀ (by positivity) hz).trans ((by
    rw [mul_inv, mul_inv, inv_inv, Real.rpow_neg (abs_nonneg _), inv_inv]; ring :
    (4 * γ⁻¹ * |x| ^ (-τ))⁻¹ = (γ / 4) * |x| ^ τ).trans_le (mul_le_mul_of_nonneg_left
    (((Real.rpow_le_rpow (abs_nonneg _) hx hτ0).trans (Real.rpow_le_rpow_of_exponent_le
      (by linarith [Nat.cast_nonneg (α := ℝ) N]) (Nat.le_ceil τ))).trans_eq
      (Real.rpow_natCast _ _)) (by positivity)))

/-- `C^r` polynomial bound for `homologicalSolveTrunc α N U` under `IsDualDC γ τ α`. -/
theorem cNorm_homologicalSolveTrunc_le (r : ℕ) :
    ∃ C > 0, ∀ (γ τ α : ℝ) (N : ℕ) (U : ℝ → ℝ × ℂ),
      Dynamics.IsDualDC γ τ α → Dynamics.IsSmoothBounded U → Function.Periodic U 1 →
      Dynamics.cNorm r (homologicalSolveTrunc α N U) ≤
        C * (1 + γ) * (2 * (N : ℝ) + 3) ^ (r + Nat.ceil τ + 2) * Dynamics.cNorm 0 U := by
  let C : ℝ := 2 * (1 + 2 * Real.pi) ^ r
  refine ⟨C, by positivity, fun γ τ α N U hdual hU_sb hU_per ↦ ?_⟩
  obtain ⟨hγ, hτ1, _⟩ := Dynamics.isDiophantineDC_iff.mp (Dynamics.isDualDC_iff.mp hdual).1
  have hτ0 : 0 ≤ τ := zero_le_one.trans hτ1; have hU_nn := Dynamics.cNorm_nonneg 0 U
  have hcU1 (k : ℤ) : ‖periodicFourierCoeff (fun t ↦ ((U t).1 : ℂ)) k‖ ≤ Dynamics.cNorm 0 U :=
    (norm_periodicFourierCoeff_le (Complex.continuous_ofReal.comp
      (continuous_fst.comp hU_sb.1.continuous)) (fun t ↦ by simp [congrArg Prod.fst (hU_per t)])
      k).trans ((cNorm_complexOfReal_le 0 (hU_sb.comp_clm_left
        (ContinuousLinearMap.fst ℝ ℝ ℂ))).trans (Dynamics.cNorm_fst_le 0 hU_sb))
  have hcU2 (k : ℤ) : ‖truncCoeff N (fun t ↦ (U t).2) k‖ ≤ Dynamics.cNorm 0 U := by
    dsimp only [truncCoeff]; split_ifs
    · exact (norm_periodicFourierCoeff_le (continuous_snd.comp hU_sb.1.continuous)
        (fun t ↦ congrArg Prod.snd (hU_per t)) k).trans (Dynamics.cNorm_snd_le 0 hU_sb)
    · simpa using hU_nn
  let Sd := Finset.Icc (-(N : ℤ)) (N : ℤ)
  let ad (k : ℤ) := periodicFourierCoeff (fun t ↦ ((U t).1 : ℂ)) k / (cexpMode k α + 1)
  have had_bd (k : ℤ) (hkS : k ∈ Sd) :
      ‖ad k‖ ≤ (1 + γ) * (2 * (N : ℝ) + 3) ^ Nat.ceil τ * Dynamics.cNorm 0 U := by
    have ⟨hl, hr⟩ := Finset.mem_Icc.mp hkS
    have hinv : ‖cexpMode k α + 1‖⁻¹ ≤ (1 + γ) * (2 * (N : ℝ) + 3) ^ Nat.ceil τ := by
      rcases eq_or_ne k 0 with rfl | hk0
      · rw [(norm_cexp_add_one_ge_of_isDualDC hdual 0).1 rfl]
        exact le_trans (by norm_num) (one_le_mul_of_one_le_of_one_le (by linarith)
          (one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) N])))
      · exact (inv_rpow_le_ceil hγ hτ0 N (Int.cast_ne_zero.mpr hk0)
          ((by exact_mod_cast abs_le.mpr ⟨hl, hr⟩ : |(k : ℝ)| ≤ (N : ℝ)).trans (by linarith))
          ((norm_cexp_add_one_ge_of_isDualDC hdual k).2 hk0)).trans
          (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    rw [show ad k = _ from rfl, norm_div, div_eq_mul_inv, mul_comm]
    exact mul_le_mul hinv (hcU1 k) (norm_nonneg _) (by positivity)
  have hdiag_le := (cNorm_re_comp_le r (isSmoothBounded_trigPoly Sd ad)).trans
    (cNorm_trigPoly_poly_le Sd ad r N hγ hU_nn
      (fun k hk ↦ by rw [Finset.mem_Icc] at hk ⊢; omega) had_bd)
  let So := Finset.Icc (-(N + 1 : ℤ)) (N : ℤ)
  let ao (m : ℤ) := (-truncCoeff N (fun t ↦ (U t).2) m -
    cexpMode (m + 1) α * starRingEnd ℂ (truncCoeff N (fun t ↦ (U t).2) (-m - 1))) /
    (cexpMode (2 * m + 1) α - 1)
  have hao_bd (m : ℤ) (hmS : m ∈ So) :
      ‖ao m‖ ≤ (1 + γ) * (2 * (N : ℝ) + 3) ^ Nat.ceil τ * Dynamics.cNorm 0 U := by
    have ⟨hl, hr⟩ := Finset.mem_Icc.mp hmS
    have hnum : ‖-truncCoeff N (fun t ↦ (U t).2) m - cexpMode (m + 1) α *
        starRingEnd ℂ (truncCoeff N (fun t ↦ (U t).2) (-m - 1))‖ ≤ 2 * Dynamics.cNorm 0 U :=
      (norm_sub_le _ _).trans (by
        rw [norm_neg, norm_mul, norm_cexpMode, one_mul, Complex.norm_conj]
        linarith [hcU2 m, hcU2 (-m - 1)])
    have hinv := inv_rpow_le_ceil hγ hτ0 N (by exact_mod_cast (show 2 * m + 1 ≠ 0 by omega))
      ((by exact_mod_cast abs_le.mpr ⟨by omega, by omega⟩ :
        |((2 * m + 1 : ℤ) : ℝ)| ≤ 2 * (N : ℝ) + 1).trans (by linarith))
      (norm_cexp_odd_sub_one_ge_of_isDualDC hdual m)
    rw [show ao m = _ from rfl, norm_div, div_eq_mul_inv, mul_comm]
    refine (mul_le_mul hinv hnum (norm_nonneg _) (by positivity)).trans ?_
    nlinarith [show (0 : ℝ) ≤ (2 * (N : ℝ) + 3) ^ Nat.ceil τ * Dynamics.cNorm 0 U by positivity]
  exact (Dynamics.cNorm_prodMk_le r ((isSmoothBounded_trigPoly Sd ad).comp_clm_left Complex.reCLM)
    (isSmoothBounded_trigPoly So ao)).trans ((add_le_add hdiag_le
      (cNorm_trigPoly_poly_le So ao r N hγ hU_nn (fun _ h ↦ h) hao_bd)).trans_eq
      (by simp only [C]; ring))

/-- `C^0` polynomial bound for `homologicalSolveTrunc α N U` under `IsDualDC γ τ α`. -/
theorem cNorm_zero_homologicalSolveTrunc_le :
    ∃ C₀ > 0, ∀ (γ τ α : ℝ) (N : ℕ) (U : ℝ → ℝ × ℂ),
      Dynamics.IsDualDC γ τ α → Dynamics.IsSmoothBounded U → Function.Periodic U 1 →
      Dynamics.cNorm 0 (homologicalSolveTrunc α N U) ≤
        C₀ * (1 + γ) * (2 * (N : ℝ) + 3) ^ (Nat.ceil τ + 2) * Dynamics.cNorm 0 U :=
  let ⟨C₀, hC₀, hbd⟩ := cNorm_homologicalSolveTrunc_le 0
  ⟨C₀, hC₀, fun γ τ α N U hdual hU_sb hU_per ↦ by
    simpa only [zero_add] using hbd γ τ α N U hdual hU_sb hU_per⟩

end HomologicalSolver

/-! ### Section 4: One Full KAM Conjugation Step -/

section LocalKAMStep

/-- Updated Lie-algebra perturbation `U_new` after one local KAM conjugation step. -/
noncomputable def kamUpdatedPerturbation (α : ℝ) (N : ℕ) (U : ℝ → ℝ × ℂ) (x : ℝ) : ℝ × ℂ :=
  (U x - fourierTruncCoord N U x) +
    Dynamics.bchRemainderCoord
      (su2ModelAdInv x (homologicalSolveTrunc α N U (x + α)))
      (U x) (-(homologicalSolveTrunc α N U x))

/-- Function-level definitional formula for `kamUpdatedPerturbation`. -/
theorem kamUpdatedPerturbation_def (α : ℝ) (N : ℕ) (U : ℝ → ℝ × ℂ) :
    kamUpdatedPerturbation α N U = fun x : ℝ ↦ (U x - fourierTruncCoord N U x) +
      Dynamics.bchRemainderCoord (su2ModelAdInv x (homologicalSolveTrunc α N U (x + α)))
        (U x) (-(homologicalSolveTrunc α N U x)) := (rfl)

@[simp, grind =]
theorem kamUpdatedPerturbation_apply (α : ℝ) (N : ℕ) (U : ℝ → ℝ × ℂ) (x : ℝ) :
    kamUpdatedPerturbation α N U x = (U x - fourierTruncCoord N U x) +
      Dynamics.bchRemainderCoord (su2ModelAdInv x (homologicalSolveTrunc α N U (x + α)))
        (U x) (-(homologicalSolveTrunc α N U x)) := (rfl)

private lemma kamStep_inputs_ok (α : ℝ) (N : ℕ) {U : ℝ → ℝ × ℂ}
    (hB0 : Dynamics.cNorm 0 (homologicalSolveTrunc α N U) ≤ 1 / 16) :
    let B := homologicalSolveTrunc α N U
    Dynamics.IsSmoothBounded (fun x ↦ su2ModelAdInv x (B (x + α))) ∧
      Dynamics.cNorm 0 (fun x ↦ su2ModelAdInv x (B (x + α))) ≤ 1 / 16 ∧
      Dynamics.IsSmoothBounded (-B) ∧ Dynamics.cNorm 0 (-B) ≤ 1 / 16 :=
  let B := homologicalSolveTrunc α N U; let hB_sb := isSmoothBounded_homologicalSolveTrunc α N U
  ⟨((cNorm_su2ModelAdInv_comp_le 0).choose_spec.2 _ (isSmoothBounded_comp_add hB_sb α) fun x ↦ by
      rw [add_right_comm]; exact periodic_homologicalSolveTrunc α N U (x + α)).1,
    (cNorm_zero_su2ModelAdInv_comp_add_le α B).trans hB0, hB_sb.neg,
    by simpa [Dynamics.cNorm_neg] using hB0⟩

/-- `kamUpdatedPerturbation α N U` is `1`-periodic whenever `U` is `1`-periodic. -/
theorem periodic_kamUpdatedPerturbation (α : ℝ) (N : ℕ) {U : ℝ → ℝ × ℂ}
    (hU_per : Function.Periodic U 1) :
    Function.Periodic (kamUpdatedPerturbation α N U) 1 := fun x ↦ by
  simp only [kamUpdatedPerturbation_apply, hU_per x, periodic_fourierTruncCoord N U x,
    periodic_homologicalSolveTrunc α N U x, show x + 1 + α = (x + α) + 1 by ring,
    periodic_homologicalSolveTrunc α N U (x + α), su2ModelAdInv_add_one]

/-- Smoothness and global boundedness of `kamUpdatedPerturbation α N U`. -/
theorem isSmoothBounded_kamUpdatedPerturbation {α : ℝ} {N : ℕ} {U : ℝ → ℝ × ℂ}
    (hU_sb : Dynamics.IsSmoothBounded U) (hU0 : Dynamics.cNorm 0 U ≤ 1 / 16)
    (hB0 : Dynamics.cNorm 0 (homologicalSolveTrunc α N U) ≤ 1 / 16) :
    Dynamics.IsSmoothBounded (kamUpdatedPerturbation α N U) :=
  let ⟨hX_sb, hX0, hZ_sb, hZ0⟩ := kamStep_inputs_ok α N hB0
  (hU_sb.sub (isSmoothBounded_fourierTruncCoord N U)).add
    (Dynamics.isSmoothBounded_bchRemainderCoord hX_sb hU_sb hZ_sb hX0 hU0 hZ0)

private lemma su2DistOneSq_mul3_lt_one {x y z : ℝ × ℂ}
    (hx : ‖x‖ ≤ 1 / 16) (hy : ‖y‖ ≤ 1 / 16) (hz : ‖z‖ ≤ 1 / 16) :
    Dynamics.su2DistOneSq
      (Dynamics.su2Exp x.1 x.2 * Dynamics.su2Exp y.1 y.2 * Dynamics.su2Exp z.1 z.2) < 1 := by
  open scoped Matrix.Norms.L2Operator Matrix in
  have hsu2 (g : TauCeti.SU2) : ‖(g : Matrix (Fin 2) (Fin 2) ℂ)‖ = 1 := by
    have hu : (g : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * (g : Matrix (Fin 2) (Fin 2) ℂ) = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp (Matrix.specialUnitaryGroup_le_unitaryGroup g.2)
    nlinarith [norm_nonneg (g : Matrix (Fin 2) (Fin 2) ℂ), show ‖(g : Matrix (Fin 2) (Fin 2) ℂ)‖ *
      ‖(g : Matrix (Fin 2) (Fin 2) ℂ)‖ = 1 by rw [← Matrix.l2_opNorm_conjTranspose_mul_self, hu,
      ← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]; simp]
  have hrad (p : ℝ × ℂ) (hp : ‖p‖ ≤ 1 / 16) :
      ‖(Dynamics.su2Exp p.1 p.2 : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ 1 / 6 := by
    set r := Dynamics.su2BracketRadius p.1 p.2
    have hr : r ≤ 1 / 8 := (Dynamics.su2BracketRadius_le_two_mul_norm p.1 p.2).trans (by linarith)
    have hsq := pow_le_pow_left₀ (Dynamics.su2BracketRadius_nonneg p.1 p.2) hr 2
    have hcos : |Real.cos r - 1| ≤ r ^ 2 / 2 := by
      rw [abs_sub_comm, abs_of_nonneg (by linarith [Real.cos_le_one r])]
      linarith [Dynamics.su2DistOneSq_su2Exp p.1 p.2, Dynamics.su2DistOneSq_su2Exp_le p.1 p.2]
    have h1 : ‖((Real.cos r : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - 1)‖ ≤ r ^ 2 / 2 := by
      rw [show (Real.cos r : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - 1 =
          ((Real.cos r - 1 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) by simp [sub_smul],
        norm_smul, Complex.norm_real, Real.norm_eq_abs, ← Matrix.diagonal_one,
        Matrix.l2_opNorm_diagonal]
      simpa using hcos
    have h2 : ‖(Real.sinc r : ℂ) • Dynamics.su2Bracket p.1 p.2‖ ≤ r := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, Dynamics.norm_su2Bracket]
      exact mul_le_of_le_one_left (Dynamics.su2BracketRadius_nonneg p.1 p.2)
        (Real.abs_sinc_le_one r)
    rw [Dynamics.su2Exp_rodrigues, add_comm, add_sub_assoc]
    exact (norm_add_le _ _).trans (by linarith)
  set A := (Dynamics.su2Exp x.1 x.2 : Matrix (Fin 2) (Fin 2) ℂ)
  set B := (Dynamics.su2Exp y.1 y.2 : Matrix (Fin 2) (Fin 2) ℂ)
  set C := (Dynamics.su2Exp z.1 z.2 : Matrix (Fin 2) (Fin 2) ℂ)
  have hABC : ‖A * B * C - 1‖ ≤ 1 / 2 := by
    rw [show A * B * C - 1 = (A - 1) * B * C + (B - 1) * C + (C - 1) by noncomm_ring]
    have hA : ‖(A - 1) * B * C‖ ≤ 1 / 6 := ((Matrix.l2_opNorm_mul _ _).trans
      (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))).trans
      (by rw [hsu2 _, hsu2 _, mul_one, mul_one]; exact hrad x hx)
    have hB : ‖(B - 1) * C‖ ≤ 1 / 6 :=
      (Matrix.l2_opNorm_mul _ _).trans (by rw [hsu2 _, mul_one]; exact hrad y hy)
    exact norm_add₃_le.trans (by linarith [hrad z hz])
  rw [Dynamics.su2DistOneSq_eq_chordSq, show ((Dynamics.su2Exp x.1 x.2 * Dynamics.su2Exp y.1 y.2 *
      Dynamics.su2Exp z.1 z.2 : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ) = A * B * C by
    simp only [A, B, C, Submonoid.coe_mul] ]
  have h00 := (Matrix.norm_apply_le_l2_opNorm (A * B * C - 1) 0 0).trans hABC
  have h01 := (Matrix.norm_apply_le_l2_opNorm (A * B * C - 1) 0 1).trans hABC
  simp only [Matrix.sub_apply, Matrix.one_apply_eq,
    Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1), sub_zero] at h00 h01
  nlinarith [pow_le_pow_left₀ (norm_nonneg ((A * B * C) 0 0 - 1)) h00 2,
    pow_le_pow_left₀ (norm_nonneg ((A * B * C) 0 1)) h01 2]

/-- Full KAM conjugation identity for one local step. -/
theorem localKamStep_conjugate_eq {γ τ α : ℝ} (hdual : Dynamics.IsDualDC γ τ α)
    {N : ℕ} {U : ℝ → ℝ × ℂ} (hU_sb : Dynamics.IsSmoothBounded U)
    (hU0 : Dynamics.cNorm 0 U ≤ 1 / 16)
    (hB0 : Dynamics.cNorm 0 (homologicalSolveTrunc α N U) ≤ 1 / 16) (x : ℝ) :
    Dynamics.conjugateCocycle α
        (fun y ↦ Dynamics.su2Exp (homologicalSolveTrunc α N U y).1
          (homologicalSolveTrunc α N U y).2)
        (fun y ↦ su2Model y * Dynamics.su2Exp (U y).1 (U y).2) x =
      su2Model x * Dynamics.su2Exp (kamUpdatedPerturbation α N U x).1
          (kamUpdatedPerturbation α N U x).2 := by
  let B := homologicalSolveTrunc α N U; let Xx := su2ModelAdInv x (B (x + α))
  have hB_sb := isSmoothBounded_homologicalSolveTrunc α N U
  have hXx : ‖Xx‖ ≤ 1 / 16 := (norm_su2ModelAdInv x (B (x + α))).symm ▸
    ((Dynamics.norm_apply_le_cNorm_zero hB_sb (x + α)).trans hB0)
  have hUx : ‖U x‖ ≤ 1 / 16 := (Dynamics.norm_apply_le_cNorm_zero hU_sb x).trans hU0
  have hBx : ‖-B x‖ ≤ 1 / 16 := (norm_neg (B x)).symm ▸
    ((Dynamics.norm_apply_le_cNorm_zero hB_sb x).trans hB0)
  have hlog := Dynamics.bchCoord_def Xx (U x) (-B x) ▸
    (Dynamics.su2Exp_su2LogCoord (su2DistOneSq_mul3_lt_one hXx hUx hBx)).symm
  have hcoord : Dynamics.bchCoord Xx (U x) (-B x) = kamUpdatedPerturbation α N U x := by
    rw [kamUpdatedPerturbation_apply, Dynamics.bchRemainderCoord_def,
      show Xx + U x + -B x = U x - fourierTruncCoord N U x by
        rw [show Xx + U x + -B x = (U x - fourierTruncCoord N U x) +
          (Xx + fourierTruncCoord N U x - B x) by abel, homologicalSolveTrunc_eq hdual N U x,
          add_zero] ]
    exact (by dsimp only [Xx, B]; abel)
  rw [Dynamics.conjugateCocycle_apply]
  calc Dynamics.su2Exp (B (x + α)).1 (B (x + α)).2 *
        (su2Model x * Dynamics.su2Exp (U x).1 (U x).2) * (Dynamics.su2Exp (B x).1 (B x).2)⁻¹
      = su2Model x * (((su2Model x)⁻¹ * Dynamics.su2Exp (B (x + α)).1 (B (x + α)).2 *
          su2Model x) * Dynamics.su2Exp (U x).1 (U x).2 * Dynamics.su2Exp (-B x).1 (-B x).2) := by
        rw [← Dynamics.su2Exp_neg, ← Prod.fst_neg, ← Prod.snd_neg]; group
    _ = su2Model x * Dynamics.su2Exp (kamUpdatedPerturbation α N U x).1
          (kamUpdatedPerturbation α N U x).2 := by rw [su2Model_inv_conj_su2Exp, hlog, hcoord]

/-- Quadratic-plus-truncation `C^0` bound for `kamUpdatedPerturbation`. -/
theorem cNorm_zero_kamUpdatedPerturbation_le (d : ℕ) (hd : 2 ≤ d) :
    ∃ C C' : ℝ, 0 < C ∧ 0 < C' ∧
      ∀ (γ τ α : ℝ) (N : ℕ) (U : ℝ → ℝ × ℂ),
        Dynamics.IsDualDC γ τ α → Dynamics.IsSmoothBounded U → Function.Periodic U 1 →
        1 ≤ N → Dynamics.cNorm 0 U ≤ 1 / 16 →
        Dynamics.cNorm 0 (homologicalSolveTrunc α N U) ≤ 1 / 16 →
        Dynamics.cNorm 0 (kamUpdatedPerturbation α N U) ≤
          C * ((N : ℝ) ^ (-((d : ℝ) - 1))) * Dynamics.cNorm d U +
            C' * ((1 + γ) * (2 * (N : ℝ) + 3) ^ (Nat.ceil τ + 2) * Dynamics.cNorm 0 U) ^ 2 := by
  obtain ⟨C, hC, htail⟩ := cNorm_sub_fourierTruncCoord_le 0 d hd
  obtain ⟨Cbch, hCbch, hbch⟩ := Dynamics.cNorm_zero_bchRemainderCoord_le
  obtain ⟨CB, hCB, hBbd⟩ := cNorm_zero_homologicalSolveTrunc_le
  refine ⟨C, Cbch * (2 * CB + 1) ^ 2, hC, by positivity,
    fun γ τ α N U hdual hU_sb hU_per hN hU0 hB0 ↦ ?_⟩
  let B := homologicalSolveTrunc α N U
  obtain ⟨hX_sb, hX0, hZ_sb, hZ0⟩ := kamStep_inputs_ok α N hB0
  have hsum := Dynamics.cNorm_add_le 0 (hU_sb.sub (isSmoothBounded_fourierTruncCoord N U))
    (Dynamics.isSmoothBounded_bchRemainderCoord hX_sb hU_sb hZ_sb hX0 hU0 hZ0)
  have hγ := (Dynamics.isDiophantineDC_iff.mp (Dynamics.isDualDC_iff.mp hdual).1).1
  have hB_poly := hBbd γ τ α N U hdual hU_sb hU_per
  have hXYZ : Dynamics.cNorm 0 (fun x ↦ su2ModelAdInv x (B (x + α))) + Dynamics.cNorm 0 U +
      Dynamics.cNorm 0 (-B) ≤
      (2 * CB + 1) * ((1 + γ) * (2 * (N : ℝ) + 3) ^ (Nat.ceil τ + 2) * Dynamics.cNorm 0 U) := by
    have := (cNorm_zero_su2ModelAdInv_comp_add_le α B).trans hB_poly
    have := (Dynamics.cNorm_neg 0 B) ▸ hB_poly
    have : Dynamics.cNorm 0 U ≤
        (1 + γ) * (2 * (N : ℝ) + 3) ^ (Nat.ceil τ + 2) * Dynamics.cNorm 0 U :=
      le_mul_of_one_le_left (Dynamics.cNorm_nonneg 0 U) (one_le_mul_of_one_le_of_one_le
        (by linarith) (one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) N])))
    linarith
  have hrem_bd : Dynamics.cNorm 0 (fun t ↦ Dynamics.bchRemainderCoord
      (su2ModelAdInv t (B (t + α))) (U t) ((-B) t)) ≤
      Cbch * (2 * CB + 1) ^ 2 *
        ((1 + γ) * (2 * (N : ℝ) + 3) ^ (Nat.ceil τ + 2) * Dynamics.cNorm 0 U) ^ 2 :=
    (hbch _ U (-B) hX_sb hU_sb hZ_sb hX0 hU0 hZ0).trans
      ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (add_nonneg (add_nonneg
        (Dynamics.cNorm_nonneg _ _) (Dynamics.cNorm_nonneg _ _)) (Dynamics.cNorm_nonneg _ _))
        hXYZ 2) hCbch.le).trans_eq (by ring))
  exact hsum.trans (add_le_add (by rw [zero_add] at htail; exact htail N U hU_sb hU_per hN)
    hrem_bd)

/-- Tame `C^s` bound for `kamUpdatedPerturbation`. -/
theorem cNorm_kamUpdatedPerturbation_le (s : ℕ) :
    ∃ C > 0, ∀ (γ τ α : ℝ) (N : ℕ) (U : ℝ → ℝ × ℂ),
      Dynamics.IsDualDC γ τ α → Dynamics.IsSmoothBounded U → Function.Periodic U 1 →
      Dynamics.cNorm 0 U ≤ 1 / 16 →
      Dynamics.cNorm 0 (homologicalSolveTrunc α N U) ≤ 1 / 16 →
      Dynamics.cNorm s (kamUpdatedPerturbation α N U) ≤
        C * (Dynamics.cNorm s U +
          (2 * (N : ℝ) + 3) ^ (s + Nat.ceil τ + 2) * (1 + γ) * Dynamics.cNorm 0 U) := by
  obtain ⟨Cbch, hCbch, hbch⟩ := Dynamics.cNorm_bchRemainderCoord_le s
  obtain ⟨CB, hCB, hBbd⟩ := cNorm_homologicalSolveTrunc_le s
  obtain ⟨Cad, hCad, hAd⟩ := cNorm_su2ModelAdInv_comp_le s
  let Ctrunc : ℝ := 4 * (1 + 2 * Real.pi) ^ s
  let C : ℝ := max (1 + Cbch) (Ctrunc + Cbch * (Cad + 1) * CB)
  refine ⟨C, by positivity, fun γ τ α N U hdual hU_sb hU_per hU0 hB0 ↦ ?_⟩
  let B := homologicalSolveTrunc α N U
  let P : ℝ := (2 * (N : ℝ) + 3) ^ (s + Nat.ceil τ + 2) * (1 + γ) * Dynamics.cNorm 0 U
  have hB_sb := isSmoothBounded_homologicalSolveTrunc α N U
  obtain ⟨hX_sb, hX_cs⟩ := hAd _ (isSmoothBounded_comp_add hB_sb α) fun x ↦ by
    rw [add_right_comm]; exact periodic_homologicalSolveTrunc α N U (x + α)
  obtain ⟨_, hX0, hZ_sb, hZ0⟩ := kamStep_inputs_ok α N hB0
  have hsum := Dynamics.cNorm_add_le s (hU_sb.sub (isSmoothBounded_fourierTruncCoord N U))
    (Dynamics.isSmoothBounded_bchRemainderCoord hX_sb hU_sb hZ_sb hX0 hU0 hZ0)
  have hγ := (Dynamics.isDiophantineDC_iff.mp (Dynamics.isDualDC_iff.mp hdual).1).1
  have htrunc_bd : Dynamics.cNorm s (fourierTruncCoord N U) ≤ Ctrunc * P := by
    have h12pi : (1 + 2 * Real.pi * (N : ℝ)) ^ s ≤
        (1 + 2 * Real.pi) ^ s * (2 * (N : ℝ) + 3) ^ s :=
      (mul_pow (1 + 2 * Real.pi) (2 * (N : ℝ) + 3) s).symm ▸
        pow_le_pow_left₀ (by positivity) (by nlinarith [Real.pi_pos]) s
    have hpow : (2 * (N : ℝ) + 3) * (2 * (N : ℝ) + 3) ^ s ≤
        (2 * (N : ℝ) + 3) ^ (s + Nat.ceil τ + 2) * (1 + γ) :=
      ((pow_succ' (2 * (N : ℝ) + 3) s ▸ pow_le_pow_right₀ (by linarith) (by omega) :
        _ ≤ (2 * (N : ℝ) + 3) ^ (s + Nat.ceil τ + 2))).trans
        (le_mul_of_one_le_right (by positivity) (by linarith))
    have hm1 := mul_le_mul (by linarith : 4 * ((N : ℝ) + 1) ≤ 4 * (2 * (N : ℝ) + 3))
      h12pi (by positivity) (by positivity)
    refine (cNorm_fourierTruncCoord_le N s hU_sb.1.continuous hU_per).trans ?_
    exact ((mul_le_mul_of_nonneg_right hm1 (Dynamics.cNorm_nonneg 0 U)).trans_eq
      (by simp only [Ctrunc]; ring)).trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ Ctrunc))
      (Dynamics.cNorm_nonneg 0 U)).trans_eq (by dsimp only [P]; ring))
  have hB_cs : Dynamics.cNorm s B ≤ CB * P := by
    have := hBbd γ τ α N U hdual hU_sb hU_per; dsimp only [P]; linarith
  have hX_cs' : Dynamics.cNorm s (fun x ↦ su2ModelAdInv x (B (x + α))) ≤ Cad * CB * P :=
    (cNorm_comp_add s B α ▸ hX_cs).trans
      ((mul_le_mul_of_nonneg_left hB_cs hCad.le).trans_eq (by ring))
  have hrem_bd : Dynamics.cNorm s (fun t ↦ Dynamics.bchRemainderCoord
      (su2ModelAdInv t (B (t + α))) (U t) ((-B) t)) ≤
      Cbch * (Dynamics.cNorm s U + (Cad + 1) * CB * P) :=
    (hbch _ U (-B) hX_sb hU_sb hZ_sb hX0 hU0 hZ0).trans ((mul_le_mul
      (mul_le_mul_of_nonneg_left (by linarith :
        Dynamics.cNorm 0 (fun x ↦ su2ModelAdInv x (B (x + α))) +
          Dynamics.cNorm 0 U + Dynamics.cNorm 0 (-B) ≤ 1) hCbch.le)
      (add_le_add (add_le_add hX_cs' le_rfl) (by simpa [Dynamics.cNorm_neg] using hB_cs))
      (add_nonneg (add_nonneg (Dynamics.cNorm_nonneg _ _) (Dynamics.cNorm_nonneg _ _))
        (Dynamics.cNorm_nonneg _ _)) (by positivity)).trans_eq (by ring))
  have hfin : Dynamics.cNorm s (kamUpdatedPerturbation α N U) ≤
      (1 + Cbch) * Dynamics.cNorm s U + (Ctrunc + Cbch * (Cad + 1) * CB) * P :=
    (hsum.trans (add_le_add ((Dynamics.cNorm_sub_le s hU_sb
      (isSmoothBounded_fourierTruncCoord N U)).trans (add_le_add le_rfl htrunc_bd))
      hrem_bd)).trans_eq (by ring)
  exact (hfin.trans (add_le_add
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (Dynamics.cNorm_nonneg s U))
    (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (mul_nonneg (mul_nonneg (by positivity) (by linarith))
        (Dynamics.cNorm_nonneg 0 U))))).trans_eq (by dsimp only [P]; ring)

end LocalKAMStep

end Papers.arxiv_2602_08514
