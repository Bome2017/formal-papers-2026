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

public import Papers.arxiv_2606_30276.JordanSchwinger
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod

/-!
# $\mathrm{SU}(2)$ Coherent States and Resolution of the Identity

Formalizes Section 2.1 (lines 99–118) and Appendix A (`\label{firstapp}`, lines 560–588) of
*Action on the Sphere: An Interfering Mean-Field Propagator for the Bose-Hubbard Dimer*
(`arXiv:2606.30276v2`, `RESUMBIT.tex`; normalization $M(\zeta, \zeta^*)$ in Appendix B,
line 624):

* Unnormalized and normalized $\mathrm{SU}(2)$ coherent states (`unnormCoherentState`,
  `coherentState`, `sphereCoherentState`), their $\hat{J}_z$-basis expansions (lines 102,
  106–108), stereographic correspondence
  (`sphereCoherentState_eq_coherentState`, `sphereCoherentState_cos`), and exact Fock-state
  identification (`fockSpinEquiv_condensedState_eq_sphereCoherentState`, Section 2.1 lines 109–112
  and Appendix A `\label{firstapp}`, lines 560–588).
* Overcompleteness / resolution of the identity on the sphere and stereographic complex plane
  (`resolution_of_identity_sphere`, `resolution_of_identity_plane`, lines 114–118).

All results hold under standard Lean axioms.
-/

public section

noncomputable section

open ComplexConjugate
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2606_30276

/-! ### 1. $\mathrm{SU}(2)$ Coherent States -/

/-- Unnormalized $\mathrm{SU}(2)$ coherent state
$||\zeta\rangle = e^{\zeta \hat{J}_-} |j, j\rangle$ on `SpinSpace N` (`RESUMBIT.tex`,
Section 2.1 line 102; Appendix B line 596). -/
def unnormCoherentState (N : ℕ) (ζ : ℂ) : SpinSpace N :=
  NormedSpace.exp (ζ • Jminus N) (spinBasis N 0)

theorem unnormCoherentState_def (N : ℕ) (ζ : ℂ) :
    unnormCoherentState N ζ = NormedSpace.exp (ζ • Jminus N) (spinBasis N 0) := by
  unfold unnormCoherentState; rfl

private lemma choose_mul_succ_sub (N m : ℕ) (hm : m < N) :
    N.choose m * ((m + 1) * (N - m)) = (m + 1) ^ 2 * N.choose (m + 1) := by
  have hm1 : m + 1 ≤ N := hm
  have h1 := Nat.choose_mul_factorial_mul_factorial (Nat.le_of_lt hm)
  have h2 := Nat.choose_mul_factorial_mul_factorial hm1
  have hfac1 : (m + 1).factorial = (m + 1) * m.factorial := Nat.factorial_succ m
  have hfac2 : (N - m).factorial = (N - m) * (N - (m + 1)).factorial := by
    have : N - m = (N - (m + 1)) + 1 := by omega
    rw [this, Nat.factorial_succ]
  have hlhs : N.choose m * ((m + 1) * (N - m)) * (m.factorial * (N - (m + 1)).factorial) =
      (m + 1) * (N.choose m * m.factorial * (N - m).factorial) := by
    rw [hfac2]; ring
  have hrhs : ((m + 1) ^ 2 * N.choose (m + 1)) * (m.factorial * (N - (m + 1)).factorial) =
      (m + 1) * (N.choose (m + 1) * (m + 1).factorial * (N - (m + 1)).factorial) := by
    rw [hfac1]; ring
  have hpos : 0 < m.factorial * (N - (m + 1)).factorial :=
    Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  apply Nat.eq_of_mul_eq_mul_right hpos
  rw [hlhs, hrhs, h1, h2]

private lemma Jminus_pow_spinBasis_zero (N m : ℕ) :
    (Jminus N ^ m) (spinBasis N 0) =
      if h : m ≤ N then
        ((m.factorial : ℂ) * ((Real.sqrt (N.choose m : ℝ) : ℝ) : ℂ)) •
          spinBasis N ⟨m, Nat.lt_succ_of_le h⟩
      else 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, ih]
    by_cases hm : m ≤ N
    · simp only [hm, ↓reduceDIte]
      by_cases hm1 : m + 1 ≤ N
      · have hm_lt : m < N := hm1
        simp only [hm1, ↓reduceDIte, map_smul, Jminus_spinBasis, hm_lt, smul_smul]
        congr 1
        have hnat := choose_mul_succ_sub N m hm_lt
        have hreal : (m.factorial : ℝ) *
            Real.sqrt (N.choose m : ℝ) * Real.sqrt (((m + 1) * (N - m) : ℕ) : ℝ) =
            ((m + 1).factorial : ℝ) * Real.sqrt (N.choose (m + 1) : ℝ) := by
          rw [mul_assoc, ← Real.sqrt_mul (Nat.cast_nonneg _)]
          have hsq : Real.sqrt ((N.choose m : ℝ) * (((m + 1) * (N - m) : ℕ) : ℝ)) =
              ((m + 1 : ℕ) : ℝ) * Real.sqrt (N.choose (m + 1) : ℝ) := by
            have hcast : (N.choose m : ℝ) * (((m + 1) * (N - m) : ℕ) : ℝ) =
                (((m + 1 : ℕ) : ℝ) ^ 2) * (N.choose (m + 1) : ℝ) := by
              exact_mod_cast hnat
            rw [hcast, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)]
          rw [hsq, Nat.factorial_succ]
          push_cast
          ring
        have hC := congrArg ((↑) : ℝ → ℂ) hreal
        simpa only [Complex.ofReal_mul, Complex.ofReal_natCast] using hC
      · simp only [hm1, ↓reduceDIte]
        have hm_eq : m = N := by omega
        subst hm_eq
        rw [map_smul, Jminus_spinBasis_last m, smul_zero]
    · have hm1 : ¬ m + 1 ≤ N := by omega
      simp only [hm, hm1, ↓reduceDIte, map_zero]

/-- $\hat{J}_z$-basis expansion of `unnormCoherentState N ζ` (`RESUMBIT.tex`, line 106
numerator). -/
theorem unnormCoherentState_eq_sum (N : ℕ) (ζ : ℂ) :
    unnormCoherentState N ζ =
      ∑ k : Fin (N + 1),
        (((Real.sqrt (N.choose k.val : ℝ) : ℝ) : ℂ) * ζ ^ k.val) • spinBasis N k := by
  rw [unnormCoherentState_def, NormedSpace.exp_eq_tsum ℂ]
  have hsum : Summable fun m : ℕ ↦ (m.factorial : ℂ)⁻¹ • (ζ • Jminus N) ^ m := by
    simpa [NormedSpace.expSeries_apply_eq] using
      NormedSpace.expSeries_summable (𝕂 := ℂ) (ζ • Jminus N)
  have heval : (∑' m : ℕ, (m.factorial : ℂ)⁻¹ • (ζ • Jminus N) ^ m) (spinBasis N 0) =
      ∑' m : ℕ, ((m.factorial : ℂ)⁻¹ • (ζ • Jminus N) ^ m) (spinBasis N 0) :=
    (ContinuousLinearMap.apply ℂ (SpinSpace N) (spinBasis N 0)).map_tsum hsum
  dsimp only
  rw [heval]
  have hterm : ∀ m : ℕ,
      ((m.factorial : ℂ)⁻¹ • (ζ • Jminus N) ^ m) (spinBasis N 0) =
        if h : m ≤ N then
          (((Real.sqrt (N.choose m : ℝ) : ℝ) : ℂ) * ζ ^ m) •
            spinBasis N ⟨m, Nat.lt_succ_of_le h⟩
        else 0 := by
    intro m
    rw [smul_apply, smul_pow, smul_apply, Jminus_pow_spinBasis_zero]
    split_ifs with hm
    · rw [smul_smul, smul_smul]
      congr 1
      have hfac : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      field_simp [hfac]
    · simp
  simp_rw [hterm]
  rw [tsum_eq_sum (s := Finset.range (N + 1)) (fun m hm ↦ by
    simp only [Finset.mem_range, not_lt] at hm
    simp [Nat.not_le_of_lt hm])]
  rw [← Fin.sum_univ_eq_sum_range (f := fun m : ℕ ↦
    if h : m ≤ N then
      (((Real.sqrt (N.choose m : ℝ) : ℝ) : ℂ) * ζ ^ m) •
        spinBasis N ⟨m, Nat.lt_succ_of_le h⟩
    else 0) (N + 1)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk : k.val ≤ N := Nat.le_of_lt_succ k.isLt
  simp [hk]

@[simp] theorem unnormCoherentState_zero (N : ℕ) :
    unnormCoherentState N 0 = spinBasis N 0 := by
  rw [unnormCoherentState_def, zero_smul, NormedSpace.exp_zero]
  rfl

theorem inner_spinBasis_unnormCoherentState (N : ℕ) (ζ : ℂ) (k : Fin (N + 1)) :
    ⟪spinBasis N k, unnormCoherentState N ζ⟫_ℂ =
      ((Real.sqrt (N.choose k.val : ℝ) : ℝ) : ℂ) * ζ ^ k.val := by
  rw [unnormCoherentState_eq_sum, inner_sum]
  rw [Finset.sum_eq_single k (fun l _ hlk ↦ by
    rw [inner_smul_right, orthonormal_iff_ite.mp (spinBasis N).orthonormal,
      ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hlk), mul_zero])
    (fun hk ↦ absurd (Finset.mem_univ k) hk)]
  rw [inner_smul_right, orthonormal_iff_ite.mp (spinBasis N).orthonormal,
    ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), mul_one]

/-- Normalization factor $M(\zeta, \zeta^*) = (1 + |\zeta|^2)^N$ (`RESUMBIT.tex`, Appendix B,
line 624). -/
def coherentNormSq (N : ℕ) (ζ : ℂ) : ℝ := (1 + ‖ζ‖ ^ 2) ^ N

theorem coherentNormSq_def (N : ℕ) (ζ : ℂ) :
    coherentNormSq N ζ = (1 + ‖ζ‖ ^ 2) ^ N := by
  unfold coherentNormSq; rfl

@[simp] theorem coherentNormSq_apply (N : ℕ) (ζ : ℂ) :
    coherentNormSq N ζ = (1 + ‖ζ‖ ^ 2) ^ N :=
  coherentNormSq_def N ζ

/-- Overlap $\langle \zeta_1 || || \zeta_2 \rangle = (1 + \zeta_1^* \zeta_2)^N$ of two
unnormalized coherent states. -/
theorem inner_unnormCoherentState (N : ℕ) (ζ₁ ζ₂ : ℂ) :
    ⟪unnormCoherentState N ζ₁, unnormCoherentState N ζ₂⟫_ℂ = (1 + star ζ₁ * ζ₂) ^ N := by
  rw [unnormCoherentState_eq_sum, unnormCoherentState_eq_sum, sum_inner]
  have hterm : ∀ k : Fin (N + 1),
      ⟪(((Real.sqrt (N.choose k.val : ℝ) : ℝ) : ℂ) * ζ₁ ^ k.val) • spinBasis N k,
        ∑ l : Fin (N + 1),
          (((Real.sqrt (N.choose l.val : ℝ) : ℝ) : ℂ) * ζ₂ ^ l.val) • spinBasis N l⟫_ℂ =
        (N.choose k.val : ℂ) * (star ζ₁ * ζ₂) ^ k.val := by
    intro k
    rw [inner_smul_left, inner_sum]
    rw [Finset.sum_eq_single k (fun l _ hlk ↦ by
      rw [inner_smul_right, orthonormal_iff_ite.mp (spinBasis N).orthonormal,
        ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hlk), mul_zero])
      (fun hk ↦ absurd (Finset.mem_univ k) hk)]
    rw [inner_smul_right, orthonormal_iff_ite.mp (spinBasis N).orthonormal,
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), mul_one]
    rw [map_mul, map_pow, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def]
    have hsq : ((Real.sqrt (N.choose k.val : ℝ) : ℝ) : ℂ) *
        ((Real.sqrt (N.choose k.val : ℝ) : ℝ) : ℂ) = (N.choose k.val : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg _)
    rw [mul_pow]
    linear_combination (star ζ₁ ^ k.val * ζ₂ ^ k.val) * hsq
  simp_rw [hterm]
  rw [Fin.sum_univ_eq_sum_range (f := fun m : ℕ ↦ (N.choose m : ℂ) * (star ζ₁ * ζ₂) ^ m) (N + 1)]
  rw [add_comm (1 : ℂ), add_pow]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [one_pow, mul_one, mul_comm]

theorem norm_sq_unnormCoherentState (N : ℕ) (ζ : ℂ) :
    ‖unnormCoherentState N ζ‖ ^ 2 = coherentNormSq N ζ := by
  have hre : (‖unnormCoherentState N ζ‖ : ℂ) ^ 2 =
      ⟪unnormCoherentState N ζ, unnormCoherentState N ζ⟫_ℂ :=
    (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (unnormCoherentState N ζ)).symm
  rw [inner_unnormCoherentState] at hre
  have hnorm : (1 + star ζ * ζ : ℂ) = ((1 + ‖ζ‖ ^ 2 : ℝ) : ℂ) := by
    rw [← starRingEnd_apply, mul_comm, Complex.mul_conj']
    push_cast
    ring
  rw [hnorm] at hre
  rw [coherentNormSq_apply]
  exact_mod_cast hre

/-- Normalized $\mathrm{SU}(2)$ coherent state $|\zeta\rangle$ on `SpinSpace N` (`RESUMBIT.tex`,
lines 102, 106). -/
def coherentState (N : ℕ) (ζ : ℂ) : SpinSpace N :=
  (((1 + ‖ζ‖ ^ 2) ^ (-(N : ℝ) / 2) : ℝ) : ℂ) • unnormCoherentState N ζ

theorem coherentState_def (N : ℕ) (ζ : ℂ) :
    coherentState N ζ =
      (((1 + ‖ζ‖ ^ 2) ^ (-(N : ℝ) / 2) : ℝ) : ℂ) • unnormCoherentState N ζ := by
  unfold coherentState; rfl

/-- $\hat{J}_z$-basis expansion of `coherentState N ζ` (`RESUMBIT.tex`, line 106). -/
theorem coherentState_eq_sum (N : ℕ) (ζ : ℂ) :
    coherentState N ζ =
      (((1 + ‖ζ‖ ^ 2) ^ (-(N : ℝ) / 2) : ℝ) : ℂ) •
        ∑ k : Fin (N + 1),
          (((Real.sqrt (N.choose k.val : ℝ) : ℝ) : ℂ) * ζ ^ k.val) • spinBasis N k := by
  rw [coherentState_def, unnormCoherentState_eq_sum]

@[simp] theorem coherentState_zero (N : ℕ) :
    coherentState N 0 = spinBasis N 0 := by
  rw [coherentState_def, norm_zero, sq, mul_zero, add_zero, Real.one_rpow, Complex.ofReal_one,
    one_smul, unnormCoherentState_zero]

@[simp] theorem norm_coherentState (N : ℕ) (ζ : ℂ) :
    ‖coherentState N ζ‖ = 1 := by
  have hpos : 0 < 1 + ‖ζ‖ ^ 2 := by positivity
  rw [coherentState_def, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hnorm_u : ‖unnormCoherentState N ζ‖ = (1 + ‖ζ‖ ^ 2) ^ ((N : ℝ) / 2) := by
    have hsq := norm_sq_unnormCoherentState N ζ
    rw [coherentNormSq_apply] at hsq
    have h1 : ‖unnormCoherentState N ζ‖ = Real.sqrt ((1 + ‖ζ‖ ^ 2) ^ N) := by
      rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
    rw [h1, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hpos.le, mul_one_div]
  rw [hnorm_u, ← Real.rpow_add hpos, show -(N : ℝ) / 2 + (N : ℝ) / 2 = 0 by ring, Real.rpow_zero]

theorem inner_coherentState_self (N : ℕ) (ζ : ℂ) :
    ⟪coherentState N ζ, coherentState N ζ⟫_ℂ = 1 := by
  rw [inner_self_eq_norm_sq_to_K, norm_coherentState]
  simp

theorem inner_coherentState (N : ℕ) (ζ₁ ζ₂ : ℂ) :
    ⟪coherentState N ζ₁, coherentState N ζ₂⟫_ℂ =
      (((1 + ‖ζ₁‖ ^ 2) ^ (-(N : ℝ) / 2) * (1 + ‖ζ₂‖ ^ 2) ^ (-(N : ℝ) / 2) : ℝ) : ℂ) *
        (1 + star ζ₁ * ζ₂) ^ N := by
  rw [coherentState_def, coherentState_def, inner_smul_left, inner_smul_right,
    inner_unnormCoherentState, Complex.conj_ofReal]
  push_cast
  ring

/-- $\mathrm{SU}(2)$ coherent state $|z, \phi\rangle$ in spherical canonical coordinates
$(z, \phi)$ (`RESUMBIT.tex`, lines 107–108), defined globally for all
`(z φ : ℝ)` via `max 0 (1 ± z)`. -/
def sphereCoherentState (N : ℕ) (z φ : ℝ) : SpinSpace N :=
  (((2 : ℝ) ^ (-(N : ℝ) / 2) : ℝ) : ℂ) •
    ∑ k : Fin (N + 1),
      (((Real.sqrt (N.choose k.val : ℝ) *
          (max 0 (1 + z)) ^ ((N - k.val : ℝ) / 2) *
          (max 0 (1 - z)) ^ ((k.val : ℝ) / 2) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (φ : ℂ) * (k.val : ℂ))) •
      spinBasis N k

theorem sphereCoherentState_def (N : ℕ) (z φ : ℝ) :
    sphereCoherentState N z φ =
      (((2 : ℝ) ^ (-(N : ℝ) / 2) : ℝ) : ℂ) •
        ∑ k : Fin (N + 1),
          (((Real.sqrt (N.choose k.val : ℝ) *
              (max 0 (1 + z)) ^ ((N - k.val : ℝ) / 2) *
              (max 0 (1 - z)) ^ ((k.val : ℝ) / 2) : ℝ) : ℂ) *
            Complex.exp (Complex.I * (φ : ℂ) * (k.val : ℂ))) •
          spinBasis N k := by
  unfold sphereCoherentState; rfl

theorem sphereCoherentState_eq_coherentState (N : ℕ) {z : ℝ} (hz : z ∈ Set.Ioc (-1 : ℝ) 1)
    (φ : ℝ) :
    sphereCoherentState N z φ =
      coherentState N
        (((Real.sqrt ((1 - z) / (1 + z)) : ℝ) : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) := by
  have hz1 : 0 < 1 + z := by linarith [hz.1]
  have hz2 : 0 ≤ 1 - z := by linarith [hz.2]
  have hmax1 : max 0 (1 + z) = 1 + z := max_eq_right hz1.le
  have hmax2 : max 0 (1 - z) = 1 - z := max_eq_right hz2
  let r : ℝ := Real.sqrt ((1 - z) / (1 + z))
  let ζ : ℂ := (r : ℂ) * Complex.exp (Complex.I * (φ : ℂ))
  have hnorm : ‖ζ‖ = r := by
    simp only [ζ, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_exp_I_mul_ofReal, mul_one]
    exact abs_of_nonneg (Real.sqrt_nonneg _)
  have hr_sq : r ^ 2 = (1 - z) / (1 + z) := Real.sq_sqrt (div_nonneg hz2 hz1.le)
  have h1pz : 1 + ‖ζ‖ ^ 2 = 2 / (1 + z) := by
    rw [hnorm, hr_sq]
    field_simp [hz1.ne']
    ring
  have hpref : (1 + ‖ζ‖ ^ 2) ^ (-(N : ℝ) / 2) =
      (2 : ℝ) ^ (-(N : ℝ) / 2) * (1 + z) ^ ((N : ℝ) / 2) := by
    rw [h1pz, Real.div_rpow two_pos.le hz1.le, show -(N : ℝ) / 2 = -((N : ℝ) / 2) by ring,
      Real.rpow_neg two_pos.le, Real.rpow_neg hz1.le, div_eq_mul_inv, inv_inv]
  rw [coherentState_eq_sum, sphereCoherentState_def, hpref]
  push_cast [Complex.ofReal_mul]
  rw [← smul_smul]
  congr 1
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_smul, hmax1, hmax2]
  congr 1
  have hk_le : k.val ≤ N := Nat.le_of_lt_succ k.isLt
  have hpow_exp : Complex.exp (Complex.I * (φ : ℂ)) ^ k.val =
      Complex.exp (Complex.I * (φ : ℂ) * (k.val : ℂ)) := by
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  have hζk : ζ ^ k.val = ((r ^ k.val : ℝ) : ℂ) *
      Complex.exp (Complex.I * (φ : ℂ) * (k.val : ℂ)) := by
    simp only [ζ, mul_pow, Complex.ofReal_pow, hpow_exp]
  rw [hζk]
  have hrk : r ^ k.val = ((1 - z) / (1 + z)) ^ ((k.val : ℝ) / 2) := by
    rw [show r = ((1 - z) / (1 + z)) ^ (1 / 2 : ℝ) from Real.sqrt_eq_rpow _]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg hz2 hz1.le), one_div_mul_eq_div]
  have hreal_k : (1 + z) ^ ((N : ℝ) / 2) * r ^ k.val =
      (1 + z) ^ ((N - k.val : ℝ) / 2) * (1 - z) ^ ((k.val : ℝ) / 2) := by
    rw [hrk, Real.div_rpow hz2 hz1.le]
    have hNk : (N - k.val : ℝ) / 2 + (k.val : ℝ) / 2 = (N : ℝ) / 2 := by ring
    have hpow_split : (1 + z) ^ ((N : ℝ) / 2) =
        (1 + z) ^ ((N - k.val : ℝ) / 2) * (1 + z) ^ ((k.val : ℝ) / 2) := by
      rw [← Real.rpow_add hz1, hNk]
    rw [hpow_split, mul_assoc, mul_div_cancel₀ _ (Real.rpow_pos_of_pos hz1 _).ne']
  have hC := congrArg ((↑) : ℝ → ℂ) hreal_k
  simp only [Complex.ofReal_mul] at hC
  calc
    ((Real.sqrt (N.choose k.val : ℝ) : ℝ) : ℂ) *
        (((1 + z) ^ ((N - k.val : ℝ) / 2) : ℝ) : ℂ) *
        (((1 - z) ^ ((k.val : ℝ) / 2) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (φ : ℂ) * (k.val : ℂ))
      = ((Real.sqrt (N.choose k.val : ℝ) : ℝ) : ℂ) *
          ((((1 + z) ^ ((N - k.val : ℝ) / 2) : ℝ) : ℂ) *
            (((1 - z) ^ ((k.val : ℝ) / 2) : ℝ) : ℂ)) *
          Complex.exp (Complex.I * (φ : ℂ) * (k.val : ℂ)) := by ring
    _ = ((Real.sqrt (N.choose k.val : ℝ) : ℝ) : ℂ) *
          ((((1 + z) ^ ((N : ℝ) / 2) : ℝ) : ℂ) * ((r ^ k.val : ℝ) : ℂ)) *
          Complex.exp (Complex.I * (φ : ℂ) * (k.val : ℂ)) := by rw [← hC]
    _ = (((1 + z) ^ ((N : ℝ) / 2) : ℝ) : ℂ) *
          (((Real.sqrt (N.choose k.val : ℝ) : ℝ) : ℂ) *
            (((r ^ k.val : ℝ) : ℂ) * Complex.exp (Complex.I * (φ : ℂ) * (k.val : ℂ)))) := by
        ring

theorem sphereCoherentState_cos (N : ℕ) {θ : ℝ} (hθ : θ ∈ Set.Ico 0 Real.pi) (φ : ℝ) :
    sphereCoherentState N (Real.cos θ) φ =
      coherentState N (Complex.exp (Complex.I * (φ : ℂ)) * (Real.tan (θ / 2) : ℂ)) := by
  have hθ2_nonneg : 0 ≤ θ / 2 := by linarith [hθ.1]
  have hθ2_lt : θ / 2 < Real.pi / 2 := by linarith [hθ.2]
  have hcos2_pos : 0 < Real.cos (θ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ2_lt⟩
  have hsin2_nonneg : 0 ≤ Real.sin (θ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi hθ2_nonneg (by linarith)
  have htan_nonneg : 0 ≤ Real.tan (θ / 2) := by
    rw [Real.tan_eq_sin_div_cos]
    exact div_nonneg hsin2_nonneg hcos2_pos.le
  have h1pcos : 1 + Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 := by
    have h := Real.cos_two_mul (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at h
    linarith
  have h1mcos : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
    have h := Real.cos_two_mul (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at h
    have hsc := Real.sin_sq_add_cos_sq (θ / 2)
    linarith
  have hz : Real.cos θ ∈ Set.Ioc (-1 : ℝ) 1 := by
    refine ⟨?_, Real.cos_le_one θ⟩
    rw [← sub_pos]
    have : 1 + Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 := h1pcos
    linarith [sq_pos_of_pos hcos2_pos]
  rw [sphereCoherentState_eq_coherentState N hz φ]
  congr 1
  have hsqrt : Real.sqrt ((1 - Real.cos θ) / (1 + Real.cos θ)) = Real.tan (θ / 2) := by
    rw [h1mcos, h1pcos, show 2 * Real.sin (θ / 2) ^ 2 / (2 * Real.cos (θ / 2) ^ 2) =
      Real.tan (θ / 2) ^ 2 by rw [Real.tan_eq_sin_div_cos]; field_simp]
    exact Real.sqrt_sq htan_nonneg
  rw [hsqrt, mul_comm]

theorem sphereCoherentState_neg_one (N : ℕ) (φ : ℝ) :
    sphereCoherentState N (-1) φ =
      Complex.exp (Complex.I * (φ : ℂ) * (N : ℂ)) • spinBasis N ⟨N, Nat.lt_succ_self N⟩ := by
  rw [sphereCoherentState_def]
  have h0 : max (0 : ℝ) (1 + -1) = 0 := by norm_num
  have h2 : max (0 : ℝ) (1 - -1) = 2 := by norm_num
  simp_rw [h0, h2]
  let kN : Fin (N + 1) := ⟨N, Nat.lt_succ_self N⟩
  rw [Finset.sum_eq_single kN]
  · simp only [kN, Nat.choose_self, Nat.cast_one, Real.sqrt_one, one_mul]
    rw [show ((N : ℝ) - (N : ℝ)) / 2 = 0 by ring, Real.rpow_zero, one_mul,
      smul_smul, ← mul_assoc]
    have h2r : (((2 : ℝ) ^ (-(N : ℝ) / 2) : ℝ) : ℂ) *
        (((2 : ℝ) ^ ((N : ℝ) / 2) : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Real.rpow_add two_pos,
        show -(N : ℝ) / 2 + (N : ℝ) / 2 = 0 by ring, Real.rpow_zero, Complex.ofReal_one]
    rw [h2r, one_mul]
  · intro k _ hk
    have hk_lt : k.val < N := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ k.isLt)
      (fun h ↦ hk (Fin.ext h))
    have hexp_ne : ((N : ℝ) - (k.val : ℝ)) / 2 ≠ 0 := by
      have : (k.val : ℝ) < (N : ℝ) := Nat.cast_lt.mpr hk_lt
      linarith
    rw [Real.zero_rpow hexp_ne, mul_zero, zero_mul, Complex.ofReal_zero, zero_mul, zero_smul]
  · intro hk; exact absurd (Finset.mem_univ kN) hk

/-- Exact identification of the two-mode condensed state $|\psi_1, \psi_2\rangle$ with
`sphereCoherentState N z φ` (`RESUMBIT.tex`, Section 2.1 lines 109–112 and Appendix A, lines
560–588). -/
theorem fockSpinEquiv_condensedState_eq_sphereCoherentState (N : ℕ) {z : ℝ}
    (hz : z ∈ Set.Icc (-1 : ℝ) 1) (φ : ℝ) :
    fockSpinEquiv N
        (condensedState N ((Real.sqrt ((1 + z) / 2) : ℝ) : ℂ)
          (((Real.sqrt ((1 - z) / 2) : ℝ) : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))) =
      sphereCoherentState N z φ := by
  have hz1 : 0 ≤ 1 + z := by linarith [hz.1]
  have hz2 : 0 ≤ 1 - z := by linarith [hz.2]
  have hmax1 : max 0 (1 + z) = 1 + z := max_eq_right hz1
  have hmax2 : max 0 (1 - z) = 1 - z := max_eq_right hz2
  have hrepr : ∀ v : SpinSpace N, v = ∑ k : Fin (N + 1), v k • spinBasis N k := fun v ↦ by
    simpa only [spinBasis_repr] using ((spinBasis N).sum_repr v).symm
  rw [hrepr (fockSpinEquiv N _), sphereCoherentState_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [fockSpinEquiv_condensedState, smul_smul]
  congr 1
  have hk_le : k.val ≤ N := Nat.le_of_lt_succ k.isLt
  have hcast_sub : ((N - k.val : ℕ) : ℝ) = (N : ℝ) - (k.val : ℝ) := Nat.cast_sub hk_le
  have hpow1 : Real.sqrt ((1 + z) / 2) ^ (N - k.val) =
      (2 : ℝ) ^ (-((N - k.val : ℝ) / 2)) * (1 + z) ^ ((N - k.val : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), one_div_mul_eq_div,
      Real.div_rpow hz1 two_pos.le, div_eq_mul_inv, hcast_sub, ← Real.rpow_neg two_pos.le, mul_comm]
  have hpow2 : Real.sqrt ((1 - z) / 2) ^ k.val =
      (2 : ℝ) ^ (-((k.val : ℝ) / 2)) * (1 - z) ^ ((k.val : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), one_div_mul_eq_div,
      Real.div_rpow hz2 two_pos.le, div_eq_mul_inv, ← Real.rpow_neg two_pos.le, mul_comm]
  have h2sum : (2 : ℝ) ^ (-((N - k.val : ℝ) / 2)) * (2 : ℝ) ^ (-((k.val : ℝ) / 2)) =
      (2 : ℝ) ^ (-(N : ℝ) / 2) := by
    rw [← Real.rpow_add two_pos]
    congr 1
    ring
  have hexp_k : Complex.exp (Complex.I * (φ : ℂ)) ^ k.val =
      Complex.exp (Complex.I * (φ : ℂ) * (k.val : ℂ)) := by
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  rw [mul_pow, ← Complex.ofReal_pow, ← Complex.ofReal_pow, hmax1, hmax2, hexp_k]
  have hr : Real.sqrt ((1 + z) / 2) ^ (N - k.val) * Real.sqrt ((1 - z) / 2) ^ k.val =
      (2 : ℝ) ^ (-(N : ℝ) / 2) *
        ((1 + z) ^ ((N - k.val : ℝ) / 2) * (1 - z) ^ ((k.val : ℝ) / 2)) := by
    rw [hpow1, hpow2]
    calc (2 : ℝ) ^ (-((N - k.val : ℝ) / 2)) * (1 + z) ^ ((N - k.val : ℝ) / 2) *
          ((2 : ℝ) ^ (-((k.val : ℝ) / 2)) * (1 - z) ^ ((k.val : ℝ) / 2))
        = ((2 : ℝ) ^ (-((N - k.val : ℝ) / 2)) * (2 : ℝ) ^ (-((k.val : ℝ) / 2))) *
            ((1 + z) ^ ((N - k.val : ℝ) / 2) * (1 - z) ^ ((k.val : ℝ) / 2)) := by ring
      _ = (2 : ℝ) ^ (-(N : ℝ) / 2) *
            ((1 + z) ^ ((N - k.val : ℝ) / 2) * (1 - z) ^ ((k.val : ℝ) / 2)) := by rw [h2sum]
  have hC := congrArg ((↑) : ℝ → ℂ) hr
  simp only [Complex.ofReal_mul] at hC
  calc
    ((Real.sqrt (N.choose k.val : ℝ) : ℝ) : ℂ) *
        ((Real.sqrt ((1 + z) / 2) ^ (N - k.val) : ℝ) : ℂ) *
        (((Real.sqrt ((1 - z) / 2) ^ k.val : ℝ) : ℂ) *
          Complex.exp (Complex.I * (φ : ℂ) * (k.val : ℂ)))
      = ((Real.sqrt (N.choose k.val : ℝ) : ℝ) : ℂ) *
          (((Real.sqrt ((1 + z) / 2) ^ (N - k.val) : ℝ) : ℂ) *
            ((Real.sqrt ((1 - z) / 2) ^ k.val : ℝ) : ℂ)) *
          Complex.exp (Complex.I * (φ : ℂ) * (k.val : ℂ)) := by ring
    _ = ((Real.sqrt (N.choose k.val : ℝ) : ℝ) : ℂ) *
          ((((2 : ℝ) ^ (-(N : ℝ) / 2) : ℝ) : ℂ) *
            ((((1 + z) ^ ((N - k.val : ℝ) / 2) : ℝ) : ℂ) *
              (((1 - z) ^ ((k.val : ℝ) / 2) : ℝ) : ℂ))) *
          Complex.exp (Complex.I * (φ : ℂ) * (k.val : ℂ)) := by rw [hC]
    _ = (((2 : ℝ) ^ (-(N : ℝ) / 2) : ℝ) : ℂ) *
          ((((Real.sqrt (N.choose k.val : ℝ) * (1 + z) ^ ((N - k.val : ℝ) / 2) *
            (1 - z) ^ ((k.val : ℝ) / 2) : ℝ) : ℂ)) *
            Complex.exp (Complex.I * (φ : ℂ) * (k.val : ℂ))) := by
        push_cast; ring

@[simp] theorem norm_sphereCoherentState (N : ℕ) {z : ℝ} (hz : z ∈ Set.Icc (-1 : ℝ) 1)
    (φ : ℝ) :
    ‖sphereCoherentState N z φ‖ = 1 := by
  rcases eq_or_lt_of_le hz.1 with rfl | hz_gt
  · rw [sphereCoherentState_neg_one, norm_smul,
      show Complex.I * (φ : ℂ) * (N : ℂ) = ((φ * (N : ℝ) : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul]
    exact (spinBasis N).orthonormal.norm_eq_one _
  · rw [sphereCoherentState_eq_coherentState N ⟨hz_gt, hz.2⟩ φ]
    exact norm_coherentState N _

theorem inner_sphereCoherentState_self (N : ℕ) {z : ℝ} (hz : z ∈ Set.Icc (-1 : ℝ) 1)
    (φ : ℝ) :
    ⟪sphereCoherentState N z φ, sphereCoherentState N z φ⟫_ℂ = 1 := by
  rw [inner_self_eq_norm_sq_to_K, norm_sphereCoherentState N hz φ]
  simp

/-! ### 2. Resolution of the Identity -/

private lemma rankOne_sum_smul {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (s : Finset ι) (a b : ι → ℂ) (e : ι → E) :
    InnerProductSpace.rankOne ℂ (∑ k ∈ s, a k • e k) (∑ l ∈ s, b l • e l) =
      ∑ k ∈ s, ∑ l ∈ s, (a k * star (b l)) • InnerProductSpace.rankOne ℂ (e k) (e l) := by
  ext u
  simp only [InnerProductSpace.rankOne_apply, sum_apply, smul_apply, sum_inner, inner_smul_left,
    Finset.smul_sum, Finset.sum_mul, Finset.sum_smul, smul_smul, Complex.star_def]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  congr 1; ring

/-- Completeness relation $\sum_{k=0}^{N} |j, m_k\rangle\langle j, m_k| = \hat{I}$
for the $\hat{J}_z$-eigenbasis `spinBasis N`. -/
theorem sum_rankOne_spinBasis (N : ℕ) :
    ∑ k : Fin (N + 1), InnerProductSpace.rankOne ℂ (spinBasis N k) (spinBasis N k) =
      ContinuousLinearMap.id ℂ (SpinSpace N) := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp only [sum_apply, InnerProductSpace.rankOne_apply, inner_spinBasis_left,
    ContinuousLinearMap.id_apply]
  simpa only [spinBasis_repr] using (spinBasis N).sum_repr v

private lemma factorial_mul_prod_range_add_one (a b : ℕ) :
    (a.factorial : ℂ) * ∏ j ∈ Finset.range (b + 1), (((a + 1 : ℕ) : ℂ) + (j : ℂ)) =
      ((a + b + 1).factorial : ℂ) := by
  induction b with
  | zero => simp [Nat.factorial_succ]; ring
  | succ b ih =>
    rw [Finset.prod_range_succ, ← mul_assoc, ih,
      show a + (b + 1) + 1 = (a + b + 1) + 1 by omega, Nat.factorial_succ (a + b + 1)]
    push_cast; ring

private lemma integral_unit_pow_mul_one_sub_pow (a b : ℕ) :
    ∫ u in (0 : ℝ)..1, u ^ a * (1 - u) ^ b =
      (a.factorial : ℝ) * (b.factorial : ℝ) / ((a + b + 1).factorial : ℝ) := by
  rw [← Complex.ofReal_inj]
  have hintC : ((∫ u in (0 : ℝ)..1, u ^ a * (1 - u) ^ b : ℝ) : ℂ) =
      Complex.betaIntegral ((a + 1 : ℕ) : ℂ) ((b + 1 : ℕ) : ℂ) := by
    rw [Complex.betaIntegral, ← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    have ha : (((a + 1 : ℕ) : ℂ) - 1) = (a : ℂ) := by push_cast; ring
    have hb : (((b + 1 : ℕ) : ℂ) - 1) = (b : ℂ) := by push_cast; ring
    rw [ha, hb, Complex.cpow_natCast, Complex.cpow_natCast]
    push_cast; ring
  rw [hintC]
  have hu : 0 < (((a + 1 : ℕ) : ℂ)).re := by
    rw [← Complex.ofReal_natCast, Complex.ofReal_re]; positivity
  rw [show ((b + 1 : ℕ) : ℂ) = (b : ℂ) + 1 by push_cast; ring,
    Complex.betaIntegral_eval_nat_add_one_right hu b]
  have hden := factorial_mul_prod_range_add_one a b
  have hne : ((a + b + 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have ha_ne : (a.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hprod_ne : (∏ j ∈ Finset.range (b + 1), (((a + 1 : ℕ) : ℂ) + (j : ℂ))) ≠ 0 := fun hz ↦
    hne (by rw [hz, mul_zero] at hden; exact hden.symm)
  push_cast at hden hprod_ne ⊢
  rw [← hden, div_eq_div_iff hprod_ne (mul_ne_zero ha_ne hprod_ne)]
  ring

private lemma integral_one_add_pow_mul_one_sub_pow (a b : ℕ) :
    ∫ z in (-1 : ℝ)..1, (1 + z) ^ a * (1 - z) ^ b =
      (2 : ℝ) ^ (a + b + 1) * ((a.factorial : ℝ) * (b.factorial : ℝ)) /
        ((a + b + 1).factorial : ℝ) := by
  have hsub := intervalIntegral.integral_comp_mul_add (a := (0 : ℝ)) (b := (1 : ℝ))
    (c := (2 : ℝ)) (d := (-1 : ℝ)) (fun z : ℝ ↦ (1 + z) ^ a * (1 - z) ^ b) two_ne_zero
  rw [show (2 : ℝ) * 0 + -1 = -1 by norm_num, show (2 : ℝ) * 1 + -1 = 1 by norm_num] at hsub
  have h2 : ∫ z in (-1 : ℝ)..1, (1 + z) ^ a * (1 - z) ^ b =
      (2 : ℝ) * ∫ u in (0 : ℝ)..1, (1 + (2 * u + -1)) ^ a * (1 - (2 * u + -1)) ^ b := by
    simpa [smul_eq_mul] using (congrArg ((2 : ℝ) * ·) hsub).symm
  rw [h2]
  have hcongr : ∫ u in (0 : ℝ)..1, (1 + (2 * u + -1)) ^ a * (1 - (2 * u + -1)) ^ b =
      (2 : ℝ) ^ (a + b) * ∫ u in (0 : ℝ)..1, u ^ a * (1 - u) ^ b := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    rw [show 1 + (2 * u + -1) = 2 * u by ring, show 1 - (2 * u + -1) = 2 * (1 - u) by ring,
      mul_pow, mul_pow, pow_add]; ring
  rw [hcongr, integral_unit_pow_mul_one_sub_pow, ← mul_assoc, ← pow_succ']
  ring

private lemma integral_exp_I_mul_sub_nat (a b : ℝ) (hab : b - a = 2 * Real.pi) (k l : ℕ) :
    ∫ φ in a..b, Complex.exp (Complex.I * (φ : ℂ) * ((k : ℂ) - (l : ℂ))) =
      if k = l then ((2 * Real.pi : ℝ) : ℂ) else 0 := by
  by_cases hkl : k = l
  · subst hkl; simp [hab]
  · simp only [hkl, ↓reduceIte]
    let c : ℂ := Complex.I * ((k : ℂ) - (l : ℂ))
    have hc : c ≠ 0 := mul_ne_zero Complex.I_ne_zero
      (fun h0 ↦ hkl (Nat.cast_injective (sub_eq_zero.mp h0)))
    have hcongr : (∫ φ in a..b, Complex.exp (Complex.I * (φ : ℂ) * ((k : ℂ) - (l : ℂ)))) =
        ∫ φ in a..b, Complex.exp (c * (φ : ℂ)) :=
      intervalIntegral.integral_congr fun φ _ ↦ by simp only [c]; ring_nf
    rw [hcongr, integral_exp_mul_complex hc]
    have hb : b = a + 2 * Real.pi := by linarith
    have hexp : Complex.exp (c * (b : ℂ)) = Complex.exp (c * (a : ℂ)) := by
      rw [hb, Complex.ofReal_add, mul_add, Complex.exp_add]
      have hper : c * ((2 * Real.pi : ℝ) : ℂ) =
          (((k : ℤ) - (l : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        simp only [c, Complex.ofReal_mul, Complex.ofReal_ofNat]; push_cast; ring
      rw [hper, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hexp, sub_self, zero_div]

private lemma rpow_half_mul_self {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    x ^ ((n : ℝ) / 2) * x ^ ((n : ℝ) / 2) = x ^ n := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · cases n with
    | zero => simp
    | succ m =>
      rw [Real.zero_rpow (by positivity), mul_zero, zero_pow (Nat.succ_ne_zero m)]
  · rw [← Real.rpow_add hx_pos, add_halves, Real.rpow_natCast]

/-- Resolution of the identity in spherical canonical coordinates $(z, \phi)$ (`RESUMBIT.tex`,
lines 116–117). -/
theorem resolution_of_identity_sphere (N : ℕ) :
    (((N + 1 : ℂ) / (4 * Real.pi)) •
      ∫ φ in (0 : ℝ)..(2 * Real.pi),
        ∫ z in (-1 : ℝ)..1,
          InnerProductSpace.rankOne ℂ (sphereCoherentState N z φ) (sphereCoherentState N z φ)) =
      ContinuousLinearMap.id ℂ (SpinSpace N) := by
  let c : Fin (N + 1) → ℝ → ℝ := fun k z ↦
    ((2 : ℝ) ^ (-(N : ℝ) / 2) : ℝ) * Real.sqrt (N.choose k.val : ℝ) *
      (max 0 (1 + z)) ^ ((N - k.val : ℝ) / 2) * (max 0 (1 - z)) ^ ((k.val : ℝ) / 2)
  have hc_cont : ∀ k : Fin (N + 1), Continuous (fun z ↦ (c k z : ℂ)) := fun k ↦ by
    have hk_le : k.val ≤ N := Nat.le_of_lt_succ k.isLt
    have hp1 : 0 ≤ ((N : ℝ) - (k.val : ℝ)) / 2 := by
      have : (k.val : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hk_le; linarith
    have hc1 : Continuous (fun z : ℝ ↦ (max 0 (1 + z)) ^ ((N - k.val : ℝ) / 2)) :=
      (continuous_const.max (continuous_const.add continuous_id)).rpow_const fun _ ↦ Or.inr hp1
    have hc2 : Continuous (fun z : ℝ ↦ (max 0 (1 - z)) ^ ((k.val : ℝ) / 2)) :=
      (continuous_const.max (continuous_const.sub continuous_id)).rpow_const
        fun _ ↦ Or.inr (by positivity)
    exact Complex.continuous_ofReal.comp ((continuous_const.mul hc1).mul hc2)
  have hexpand : ∀ z φ : ℝ,
      InnerProductSpace.rankOne ℂ (sphereCoherentState N z φ) (sphereCoherentState N z φ) =
        ∑ p : Fin (N + 1) × Fin (N + 1),
          ((c p.1 z : ℂ) * (c p.2 z : ℂ) *
            Complex.exp (Complex.I * (φ : ℂ) * ((p.1.val : ℂ) - (p.2.val : ℂ)))) •
            InnerProductSpace.rankOne ℂ (spinBasis N p.1) (spinBasis N p.2) := by
    intro z φ
    have hterm : sphereCoherentState N z φ =
        ∑ k : Fin (N + 1),
          ((c k z : ℂ) * Complex.exp (Complex.I * (φ : ℂ) * (k.val : ℂ))) •
            spinBasis N k := by
      rw [sphereCoherentState_def, Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [smul_smul]; congr 1; simp only [c, Complex.ofReal_mul]; ring
    rw [hterm, rankOne_sum_smul, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    congr 1
    have hconj : star ((c l z : ℂ) * Complex.exp (Complex.I * (φ : ℂ) * (l.val : ℂ))) =
        (c l z : ℂ) * Complex.exp (-(Complex.I * (φ : ℂ) * (l.val : ℂ))) := by
      rw [star_mul, mul_comm, Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj]
      congr 2; simp [mul_assoc]
    rw [hconj, mul_assoc, mul_left_comm (Complex.exp _), ← mul_assoc, ← Complex.exp_add]
    congr 2; dsimp only; ring
  have hz_int : ∀ φ : ℝ,
      ∫ z in (-1 : ℝ)..1,
          InnerProductSpace.rankOne ℂ (sphereCoherentState N z φ) (sphereCoherentState N z φ) =
        ∑ p : Fin (N + 1) × Fin (N + 1),
          ((∫ z in (-1 : ℝ)..1, (c p.1 z : ℂ) * (c p.2 z : ℂ)) *
            Complex.exp (Complex.I * (φ : ℂ) * ((p.1.val : ℂ) - (p.2.val : ℂ)))) •
            InnerProductSpace.rankOne ℂ (spinBasis N p.1) (spinBasis N p.2) := by
    intro φ
    simp_rw [hexpand]
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [intervalIntegral.integral_smul_const, intervalIntegral.integral_mul_const]
    · intro p _
      exact (((hc_cont p.1).mul (hc_cont p.2)).mul continuous_const).smul
        continuous_const |>.intervalIntegrable (-1) 1
  simp_rw [hz_int]
  rw [intervalIntegral.integral_finsetSum]; swap
  · intro p _
    have hcexp : Continuous (fun φ : ℝ ↦
        Complex.exp (Complex.I * (φ : ℂ) * ((p.1.val : ℂ) - (p.2.val : ℂ)))) :=
      Complex.continuous_exp.comp
        ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)
    exact ((continuous_const.mul hcexp).smul continuous_const).intervalIntegrable 0 (2 * Real.pi)
  simp_rw [intervalIntegral.integral_smul_const, intervalIntegral.integral_const_mul]
  have hdiag : ∀ p : Fin (N + 1) × Fin (N + 1),
      ((∫ z in (-1 : ℝ)..1, (c p.1 z : ℂ) * (c p.2 z : ℂ)) *
        ∫ φ in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (Complex.I * (φ : ℂ) * ((p.1.val : ℂ) - (p.2.val : ℂ)))) •
          InnerProductSpace.rankOne ℂ (spinBasis N p.1) (spinBasis N p.2) =
        if p.1 = p.2 then
          ((4 * Real.pi / (N + 1 : ℝ) : ℝ) : ℂ) •
            InnerProductSpace.rankOne ℂ (spinBasis N p.1) (spinBasis N p.1)
        else 0 := by
    intro ⟨k, l⟩
    rw [integral_exp_I_mul_sub_nat 0 (2 * Real.pi) (sub_zero _) k.val l.val]
    by_cases hkl : k = l
    · subst hkl
      simp only [↓reduceIte]; congr 1
      have hk_le : k.val ≤ N := Nat.le_of_lt_succ k.isLt
      have hreal_int : ∫ z in (-1 : ℝ)..1, c k z * c k z = (2 : ℝ) / (N + 1 : ℝ) := by
        have hcongr : Set.EqOn (fun z ↦ c k z * c k z)
            (fun z ↦ (2 : ℝ) ^ (-(N : ℝ)) * (N.choose k.val : ℝ) *
              ((1 + z) ^ (N - k.val) * (1 - z) ^ k.val)) (Set.uIcc (-1 : ℝ) 1) := by
          intro z hz
          rw [Set.uIcc_of_le (by norm_num)] at hz
          have hz1 : 0 ≤ 1 + z := by linarith [hz.1]
          have hz2 : 0 ≤ 1 - z := by linarith [hz.2]
          have h2 : (2 : ℝ) ^ (-(N : ℝ) / 2) * (2 : ℝ) ^ (-(N : ℝ) / 2) = (2 : ℝ) ^ (-(N : ℝ)) := by
            rw [← Real.rpow_add two_pos]; congr 1; ring
          have hs := Real.mul_self_sqrt (Nat.cast_nonneg (N.choose k.val))
          have h1pz : (1 + z) ^ ((N - k.val : ℝ) / 2) * (1 + z) ^ ((N - k.val : ℝ) / 2) =
              (1 + z) ^ (N - k.val) := by
            rw [← Nat.cast_sub hk_le]; exact rpow_half_mul_self hz1 (N - k.val)
          have h1mz := rpow_half_mul_self hz2 k.val
          simp only [c, max_eq_right hz1, max_eq_right hz2]
          calc (((2 : ℝ) ^ (-(N : ℝ) / 2) * Real.sqrt (N.choose k.val : ℝ) *
                  (1 + z) ^ ((N - k.val : ℝ) / 2) * (1 - z) ^ ((k.val : ℝ) / 2)) *
                ((2 : ℝ) ^ (-(N : ℝ) / 2) * Real.sqrt (N.choose k.val : ℝ) *
                  (1 + z) ^ ((N - k.val : ℝ) / 2) * (1 - z) ^ ((k.val : ℝ) / 2)))
              = ((2 : ℝ) ^ (-(N : ℝ) / 2) * (2 : ℝ) ^ (-(N : ℝ) / 2)) *
                  (Real.sqrt (N.choose k.val : ℝ) * Real.sqrt (N.choose k.val : ℝ)) *
                  (((1 + z) ^ ((N - k.val : ℝ) / 2) * (1 + z) ^ ((N - k.val : ℝ) / 2)) *
                    ((1 - z) ^ ((k.val : ℝ) / 2) * (1 - z) ^ ((k.val : ℝ) / 2))) := by ring
            _ = (2 : ℝ) ^ (-(N : ℝ)) * (N.choose k.val : ℝ) *
                  ((1 + z) ^ (N - k.val) * (1 - z) ^ k.val) := by rw [h2, hs, h1pz, h1mz]
        rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul,
          integral_one_add_pow_mul_one_sub_pow, show N - k.val + k.val + 1 = N + 1 by omega]
        have h2pow : (2 : ℝ) ^ (-(N : ℝ)) * (2 : ℝ) ^ (N + 1) = 2 := by
          rw [← Real.rpow_natCast (2 : ℝ) (N + 1), ← Real.rpow_add two_pos,
            show -(N : ℝ) + ((N + 1 : ℕ) : ℝ) = 1 by push_cast; ring, Real.rpow_one]
        have hchR : (N.choose k.val : ℝ) * ((k.val.factorial : ℝ) *
            ((N - k.val).factorial : ℝ)) = (N.factorial : ℝ) := by
          exact_mod_cast (by rw [← mul_assoc]; exact Nat.choose_mul_factorial_mul_factorial hk_le)
        have hNfac_ne : (N.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        rw [Nat.factorial_succ N]; push_cast
        calc
          (2 : ℝ) ^ (-(N : ℝ)) * (N.choose k.val : ℝ) *
              ((2 : ℝ) ^ (N + 1) * (((N - k.val).factorial : ℝ) * (k.val.factorial : ℝ)) /
                (((N : ℝ) + 1) * (N.factorial : ℝ)))
            = ((2 : ℝ) ^ (-(N : ℝ)) * (2 : ℝ) ^ (N + 1)) *
                ((N.choose k.val : ℝ) * ((k.val.factorial : ℝ) * ((N - k.val).factorial : ℝ))) /
                (((N : ℝ) + 1) * (N.factorial : ℝ)) := by ring
          _ = 2 / ((N : ℝ) + 1) := by rw [h2pow, hchR]; field_simp [hNfac_ne]
      have hC : ∫ z in (-1 : ℝ)..1, ((c k z : ℂ) * (c k z : ℂ)) =
          ((∫ z in (-1 : ℝ)..1, c k z * c k z : ℝ) : ℂ) := by
        rw [← intervalIntegral.integral_ofReal]; simp [Complex.ofReal_mul]
      rw [hC, hreal_int]; push_cast; ring
    · have hne : k.val ≠ l.val := fun h ↦ hkl (Fin.ext h)
      simp [hkl, hne]
  simp_rw [hdiag]
  rw [Fintype.sum_prod_type]
  have hcollapse : (∑ k : Fin (N + 1), ∑ l : Fin (N + 1),
      if k = l then ((4 * Real.pi / (N + 1 : ℝ) : ℝ) : ℂ) •
        InnerProductSpace.rankOne ℂ (spinBasis N k) (spinBasis N k) else 0) =
      ∑ k : Fin (N + 1), ((4 * Real.pi / (N + 1 : ℝ) : ℝ) : ℂ) •
        InnerProductSpace.rankOne ℂ (spinBasis N k) (spinBasis N k) :=
    Finset.sum_congr rfl fun k _ ↦ by rw [Finset.sum_ite_eq Finset.univ k]; simp
  rw [hcollapse, ← Finset.smul_sum, smul_smul]
  have hN1 : (N : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero N
  have hpi : ((Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [show ((N + 1 : ℂ) / (4 * Real.pi)) * ((4 * Real.pi / (N + 1 : ℝ) : ℝ) : ℂ) = 1 by
    push_cast; field_simp [hN1, hpi], one_smul, sum_rankOne_spinBasis]

private lemma norm_polarCoord_symm
    {p : ℝ × ℝ} (hp : p ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi) :
    ‖Complex.polarCoord.symm p‖ = p.1 := by
  rw [Set.mem_prod, Set.mem_Ioi] at hp
  rw [Complex.polarCoord_symm_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hp.1, Complex.ofReal_cos, Complex.ofReal_sin, ← Complex.exp_mul_I,
    Complex.norm_exp_ofReal_mul_I, mul_one]

private lemma integrableOn_radial_inv_sq :
    MeasureTheory.IntegrableOn (fun r : ℝ ↦ r / (1 + r ^ 2) ^ 2) (Set.Ioi 0) := by
  have hden : ∀ x : ℝ, (1 + x ^ 2) ^ 2 ≠ 0 := fun x ↦
    pow_ne_zero 2 (add_pos_of_pos_of_nonneg one_pos (sq_nonneg x)).ne'
  refine MeasureTheory.integrableOn_Ioi_of_intervalIntegral_norm_bounded (1 / 2 : ℝ) 0
    (fun n : ℕ ↦ ((continuous_id.div ((continuous_const.add (continuous_id.pow 2)).pow 2)
      hden).integrableOn_Ioc))
    tendsto_natCast_atTop_atTop (Filter.Eventually.of_forall fun n : ℕ ↦ ?_)
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) n,
      HasDerivAt (fun t : ℝ ↦ -(1 / 2 : ℝ) * (1 + t ^ 2)⁻¹) (x / (1 + x ^ 2) ^ 2) x := fun x _ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (2 * x) x := by
      convert (hasDerivAt_pow 2 x).const_add (1 : ℝ) using 1; ring
    convert (h1.inv (ne_of_gt (by linarith [sq_nonneg x]))).const_mul (-(1 / 2 : ℝ)) using 1; ring
  have hcongr : Set.EqOn (fun x : ℝ ↦ ‖x / (1 + x ^ 2) ^ 2‖)
      (fun x : ℝ ↦ x / (1 + x ^ 2) ^ 2) (Set.uIcc (0 : ℝ) n) := fun x hx ↦ by
    rw [Set.uIcc_of_le (Nat.cast_nonneg n)] at hx
    exact Real.norm_of_nonneg (div_nonneg hx.1 (sq_nonneg _))
  rw [intervalIntegral.integral_congr hcongr,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((continuous_id.div ((continuous_const.add (continuous_id.pow 2)).pow 2)
        hden).intervalIntegrable 0 n)]
  have hpos : (0 : ℝ) ≤ (1 / 2 : ℝ) * (1 + (n : ℝ) ^ 2)⁻¹ :=
    mul_nonneg (by positivity) (inv_nonneg.mpr (by linarith [sq_nonneg (n : ℝ)]))
  linarith [show -(1 / 2 : ℝ) * (1 + (n : ℝ) ^ 2)⁻¹ - -(1 / 2 : ℝ) * (1 + (0 : ℝ) ^ 2)⁻¹ =
    1 / 2 - (1 / 2 : ℝ) * (1 + (n : ℝ) ^ 2)⁻¹ by ring]

private lemma integrable_complex_inv_one_add_norm_sq_sq :
    MeasureTheory.Integrable (fun ζ : ℂ ↦ ((1 + ‖ζ‖ ^ 2) ^ 2)⁻¹) MeasureTheory.volume := by
  have hcont : Continuous (fun ζ : ℂ ↦ ((1 + ‖ζ‖ ^ 2) ^ 2)⁻¹) :=
    ((continuous_const.add (continuous_norm.pow 2)).pow 2).inv₀
      (fun ζ ↦ pow_ne_zero 2 (add_pos_of_pos_of_nonneg one_pos (sq_nonneg ‖ζ‖)).ne')
  refine ⟨hcont.aestronglyMeasurable, ?_⟩
  rw [MeasureTheory.hasFiniteIntegral_iff_norm]
  have hnorm_eq : (fun ζ : ℂ ↦ ENNReal.ofReal ‖((1 + ‖ζ‖ ^ 2) ^ 2)⁻¹‖) =
      fun ζ : ℂ ↦ ENNReal.ofReal ((1 + ‖ζ‖ ^ 2) ^ 2)⁻¹ := by
    ext ζ; rw [Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg _))]
  rw [hnorm_eq, ← Complex.lintegral_comp_polarCoord_symm, polarCoord_target]
  have hmeas_t : MeasurableSet (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi) :=
    measurableSet_Ioi.prod measurableSet_Ioo
  have hcongr : Set.EqOn
      (fun p : ℝ × ℝ ↦
        ENNReal.ofReal p.1 • ENNReal.ofReal ((1 + ‖Complex.polarCoord.symm p‖ ^ 2) ^ 2)⁻¹)
      (fun p : ℝ × ℝ ↦ ENNReal.ofReal (p.1 / (1 + p.1 ^ 2) ^ 2))
      (Set.Ioi 0 ×ˢ Set.Ioo (-Real.pi) Real.pi) := fun p hp ↦ by
    have hn : ‖Complex.polarCoord.symm p‖ = p.1 := norm_polarCoord_symm hp
    rw [Set.mem_prod, Set.mem_Ioi] at hp
    dsimp only
    rw [hn, smul_eq_mul, ← ENNReal.ofReal_mul hp.1.le, div_eq_mul_inv]
  rw [MeasureTheory.setLIntegral_congr_fun hmeas_t (μ := MeasureTheory.volume) hcongr,
    MeasureTheory.Measure.volume_eq_prod ℝ ℝ]
  have hmeas_f : Measurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal (p.1 / (1 + p.1 ^ 2) ^ 2)) :=
    ENNReal.continuous_ofReal.measurable.comp
      ((continuous_fst.div ((continuous_const.add (continuous_fst.pow 2)).pow 2)
        (fun p ↦ pow_ne_zero 2 (add_pos_of_pos_of_nonneg one_pos (sq_nonneg p.1)).ne')).measurable)
  rw [MeasureTheory.setLIntegral_prod _ hmeas_f.aemeasurable]
  have hcongr_in : ∀ r : ℝ,
      (∫⁻ _ in Set.Ioo (-Real.pi) Real.pi, ENNReal.ofReal (r / (1 + r ^ 2) ^ 2)) =
        ENNReal.ofReal (r / (1 + r ^ 2) ^ 2) * MeasureTheory.volume (Set.Ioo (-Real.pi) Real.pi) :=
    fun r ↦ MeasureTheory.setLIntegral_const _ _
  have hmeas_r : Measurable (fun r : ℝ ↦ ENNReal.ofReal (r / (1 + r ^ 2) ^ 2)) :=
    ENNReal.continuous_ofReal.measurable.comp
      ((continuous_id.div ((continuous_const.add (continuous_id.pow 2)).pow 2)
        (fun x ↦ pow_ne_zero 2 (add_pos_of_pos_of_nonneg one_pos (sq_nonneg x)).ne')).measurable)
  simp_rw [hcongr_in]
  rw [MeasureTheory.lintegral_mul_const _ hmeas_r]
  have hr_lt : (∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r / (1 + r ^ 2) ^ 2)) < ⊤ := by
    have hcongr2 : Set.EqOn (fun r : ℝ ↦ ENNReal.ofReal (r / (1 + r ^ 2) ^ 2))
        (fun r : ℝ ↦ ‖r / (1 + r ^ 2) ^ 2‖ₑ) (Set.Ioi 0) := fun r hr ↦ by
      dsimp only
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (div_nonneg hr.le (sq_nonneg _))]
    rw [MeasureTheory.setLIntegral_congr_fun measurableSet_Ioi (μ := MeasureTheory.volume) hcongr2]
    exact integrableOn_radial_inv_sq.hasFiniteIntegral
  exact ENNReal.mul_lt_top hr_lt (by simp [Real.volume_Ioo])

private lemma integrable_radial_pow_div_one_add (N m : ℕ) (hm : m ≤ 2 * N) :
    MeasureTheory.IntegrableOn (fun r : ℝ ↦ r ^ (m + 1) / (1 + r ^ 2) ^ (N + 2))
      (Set.Ioi 0) := by
  refine MeasureTheory.Integrable.mono' integrableOn_radial_inv_sq
    ((continuous_id.pow (m + 1)).div ((continuous_const.add (continuous_id.pow 2)).pow (N + 2))
      (fun r ↦ pow_ne_zero (N + 2)
        (add_pos_of_pos_of_nonneg one_pos (sq_nonneg r)).ne')).aestronglyMeasurable ?_
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with r hr
  have hr0 : 0 ≤ r := hr.le
  have h1r : 0 < 1 + r ^ 2 := by linarith [sq_nonneg r]
  have hbound : r ^ m ≤ (1 + r ^ 2) ^ N := by
    by_cases hr1 : r ≤ 1
    · exact (pow_le_pow_left₀ hr0 hr1 m).trans
        (by rw [one_pow]; exact one_le_pow₀ (by linarith [sq_nonneg r]))
    · calc r ^ m ≤ r ^ (2 * N) := pow_le_pow_right₀ (le_of_not_ge hr1) hm
        _ = (r ^ 2) ^ N := by rw [pow_mul]
        _ ≤ (1 + r ^ 2) ^ N := pow_le_pow_left₀ (sq_nonneg r) (by linarith) N
  have hsplit : r ^ (m + 1) / (1 + r ^ 2) ^ (N + 2) =
      (r ^ m / (1 + r ^ 2) ^ N) * (r / (1 + r ^ 2) ^ 2) := by
    rw [pow_succ, pow_add _ N 2, div_mul_div_comm]
  rw [Real.norm_of_nonneg (div_nonneg (pow_nonneg hr0 _) (pow_nonneg h1r.le _)), hsplit]
  exact (mul_le_mul_of_nonneg_right (div_le_one_of_le₀ hbound (pow_nonneg h1r.le _))
    (div_nonneg hr0 (sq_nonneg _))).trans_eq (one_mul _)

private lemma integral_Ioi_radial_pow_div_one_add (N k : ℕ) (hk : k ≤ N) :
    ∫ r in Set.Ioi (0 : ℝ), r ^ (2 * k + 1) / (1 + r ^ 2) ^ (N + 2) =
      (1 / 2 : ℝ) * (((N - k).factorial : ℝ) * (k.factorial : ℝ) / ((N + 1).factorial : ℝ)) := by
  have hint := integrable_radial_pow_div_one_add N (2 * k) (by omega)
  have htend1 : Filter.Tendsto
      (fun R : ℝ ↦ ∫ r in (0 : ℝ)..R, r ^ (2 * k + 1) / (1 + r ^ 2) ^ (N + 2))
      Filter.atTop (𝓝 (∫ r in Set.Ioi (0 : ℝ), r ^ (2 * k + 1) / (1 + r ^ 2) ^ (N + 2))) :=
    MeasureTheory.intervalIntegral_tendsto_integral_Ioi 0 hint Filter.tendsto_id
  let u : ℝ → ℝ := fun x ↦ (1 + x ^ 2)⁻¹
  let u' : ℝ → ℝ := fun x ↦ -(2 * x) / (1 + x ^ 2) ^ 2
  let g : ℝ → ℝ := fun t ↦ t ^ (N - k) * (1 - t) ^ k
  have hu_deriv : ∀ x : ℝ, HasDerivAt u (u' x) x := fun x ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (2 * x) x := by
      convert (hasDerivAt_pow 2 x).const_add (1 : ℝ) using 1; ring
    exact h1.inv (ne_of_gt (by linarith [sq_nonneg x]))
  have hu'_cont : Continuous u' :=
    (continuous_const.mul continuous_id).neg.div
      ((continuous_const.add (continuous_id.pow 2)).pow 2)
      (fun x ↦ pow_ne_zero 2 (add_pos_of_pos_of_nonneg one_pos (sq_nonneg x)).ne')
  have hg_cont : Continuous g :=
    (continuous_id.pow (N - k)).mul ((continuous_const.sub continuous_id).pow k)
  have hsubst : ∀ R : ℝ,
      ∫ r in (0 : ℝ)..R, r ^ (2 * k + 1) / (1 + r ^ 2) ^ (N + 2) =
        (1 / 2 : ℝ) * ∫ t in (1 + R ^ 2)⁻¹..(1 : ℝ), g t := fun R ↦ by
    have hsub := intervalIntegral.integral_comp_mul_deriv (a := (0 : ℝ)) (b := R)
      (fun x _ ↦ hu_deriv x) hu'_cont.continuousOn hg_cont
    have hcongr : Set.EqOn (fun x : ℝ ↦ (g ∘ u) x * u' x)
        (fun x : ℝ ↦ (-2 : ℝ) * (x ^ (2 * k + 1) / (1 + x ^ 2) ^ (N + 2))) (Set.uIcc 0 R) := by
      intro x _
      have hpos : (1 + x ^ 2) ≠ 0 := ne_of_gt (by linarith [sq_nonneg x])
      have h1mu : 1 - u x = x ^ 2 / (1 + x ^ 2) := by simp only [u]; field_simp [hpos]; ring
      have hNk : N - k + k + 2 = N + 2 := by omega
      simp only [Function.comp_apply, g, u', u, h1mu, div_pow, inv_pow]
      rw [← hNk, pow_add _ (N - k + k) 2, pow_add _ (N - k) k, ← pow_mul x 2 k, pow_succ]
      field_simp [hpos]; ring
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul,
      show u 0 = 1 by simp [u], intervalIntegral.integral_symm (u R) 1] at hsub
    linarith
  have htend_inv : Filter.Tendsto (fun R : ℝ ↦ (1 + R ^ 2)⁻¹) Filter.atTop (𝓝 0) :=
    Filter.Tendsto.inv_tendsto_atTop (by
      simpa [add_comm] using (Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_add
        tendsto_const_nhds)
  have hcont_int : ContinuousAt (fun a : ℝ ↦ ∫ t in a..(1 : ℝ), g t) 0 :=
    (intervalIntegral.integral_hasDerivAt_left (hg_cont.intervalIntegrable 0 1)
      (hg_cont.stronglyMeasurableAtFilter _ _) hg_cont.continuousAt).continuousAt
  have htend2 : Filter.Tendsto
      (fun R : ℝ ↦ ∫ r in (0 : ℝ)..R, r ^ (2 * k + 1) / (1 + r ^ 2) ^ (N + 2))
      Filter.atTop (𝓝 ((1 / 2 : ℝ) * ∫ t in (0 : ℝ)..1, g t)) :=
    ((hcont_int.tendsto.comp htend_inv).const_mul (1 / 2 : ℝ)).congr (fun R ↦ (hsubst R).symm)
  rw [tendsto_nhds_unique htend1 htend2]
  have hbeta := integral_unit_pow_mul_one_sub_pow (N - k) k
  rw [show N - k + k + 1 = N + 1 by omega] at hbeta
  exact congrArg ((1 / 2 : ℝ) * ·) hbeta

/-- Resolution of the identity on the stereographic complex plane $\mathbb{C}$ (`RESUMBIT.tex`,
line 115). -/
theorem resolution_of_identity_plane (N : ℕ) :
    (((N + 1 : ℂ) / Real.pi) •
      ∫ ζ : ℂ,
        (((1 + ‖ζ‖ ^ 2) ^ (-2 : ℝ) : ℝ) : ℂ) •
          InnerProductSpace.rankOne ℂ (coherentState N ζ) (coherentState N ζ)) =
      ContinuousLinearMap.id ℂ (SpinSpace N) := by
  let coeff : Fin (N + 1) → Fin (N + 1) → ℂ → ℂ := fun k l ζ ↦
    ((Real.sqrt (N.choose k.val : ℝ) * Real.sqrt (N.choose l.val : ℝ) *
        ((1 + ‖ζ‖ ^ 2) ^ (N + 2))⁻¹ : ℝ) : ℂ) * ζ ^ k.val * (star ζ) ^ l.val
  have hexpand : ∀ ζ : ℂ,
      (((1 + ‖ζ‖ ^ 2) ^ (-2 : ℝ) : ℝ) : ℂ) •
          InnerProductSpace.rankOne ℂ (coherentState N ζ) (coherentState N ζ) =
        ∑ p : Fin (N + 1) × Fin (N + 1), coeff p.1 p.2 ζ •
          InnerProductSpace.rankOne ℂ (spinBasis N p.1) (spinBasis N p.2) := by
    intro ζ
    have hpos : 0 < 1 + ‖ζ‖ ^ 2 := by positivity
    have hterm : coherentState N ζ =
        ∑ k : Fin (N + 1),
          ((((1 + ‖ζ‖ ^ 2) ^ (-(N : ℝ) / 2) * Real.sqrt (N.choose k.val : ℝ) : ℝ) : ℂ) *
            ζ ^ k.val) • spinBasis N k := by
      rw [coherentState_eq_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [smul_smul]; congr 1; simp only [Complex.ofReal_mul]; ring
    rw [hterm, rankOne_sum_smul, Finset.smul_sum]
    simp_rw [Finset.smul_sum]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    rw [smul_smul]; congr 1
    have hpow_r : (1 + ‖ζ‖ ^ 2) ^ (-2 : ℝ) *
        ((1 + ‖ζ‖ ^ 2) ^ (-(N : ℝ) / 2) * (1 + ‖ζ‖ ^ 2) ^ (-(N : ℝ) / 2)) =
        ((1 + ‖ζ‖ ^ 2) ^ (N + 2))⁻¹ := by
      rw [← Real.rpow_add hpos, ← Real.rpow_add hpos,
        show (-2 : ℝ) + (-(N : ℝ) / 2 + -(N : ℝ) / 2) = -((N + 2 : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_neg hpos.le, Real.rpow_natCast]
    have hpow_C := congrArg ((↑) : ℝ → ℂ) hpow_r
    simp only [Complex.ofReal_mul] at hpow_C
    have hstar : star ((((1 + ‖ζ‖ ^ 2) ^ (-(N : ℝ) / 2) * Real.sqrt (N.choose l.val : ℝ) : ℝ) : ℂ) *
        ζ ^ l.val) =
        (((1 + ‖ζ‖ ^ 2) ^ (-(N : ℝ) / 2) * Real.sqrt (N.choose l.val : ℝ) : ℝ) : ℂ) *
          (star ζ) ^ l.val := by
      rw [star_mul, mul_comm, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, star_pow]
    rw [hstar]; simp only [coeff, Complex.ofReal_mul]
    calc
      (((1 + ‖ζ‖ ^ 2) ^ (-2 : ℝ) : ℝ) : ℂ) *
          ((((1 + ‖ζ‖ ^ 2) ^ (-(N : ℝ) / 2) : ℝ) : ℂ) *
            ((Real.sqrt (N.choose k.val : ℝ) : ℝ) : ℂ) * ζ ^ k.val *
            ((((1 + ‖ζ‖ ^ 2) ^ (-(N : ℝ) / 2) : ℝ) : ℂ) *
              ((Real.sqrt (N.choose l.val : ℝ) : ℝ) : ℂ) * star ζ ^ l.val))
        = ((Real.sqrt (N.choose k.val : ℝ) : ℝ) : ℂ) *
            ((Real.sqrt (N.choose l.val : ℝ) : ℝ) : ℂ) *
            ((((1 + ‖ζ‖ ^ 2) ^ (-2 : ℝ) : ℝ) : ℂ) *
              ((((1 + ‖ζ‖ ^ 2) ^ (-(N : ℝ) / 2) : ℝ) : ℂ) *
                (((1 + ‖ζ‖ ^ 2) ^ (-(N : ℝ) / 2) : ℝ) : ℂ))) *
            ζ ^ k.val * star ζ ^ l.val := by ring
      _ = ((Real.sqrt (N.choose k.val : ℝ) : ℝ) : ℂ) *
            ((Real.sqrt (N.choose l.val : ℝ) : ℝ) : ℂ) *
            ((((1 + ‖ζ‖ ^ 2) ^ (N + 2))⁻¹ : ℝ) : ℂ) * ζ ^ k.val * star ζ ^ l.val := by
          rw [hpow_C]
  have hcoeff_int : ∀ k l : Fin (N + 1),
      MeasureTheory.Integrable (coeff k l) MeasureTheory.volume := fun k l ↦ by
    have hcont : Continuous (coeff k l) :=
      ((Complex.continuous_ofReal.comp (continuous_const.mul
        (((continuous_const.add (continuous_norm.pow 2)).pow (N + 2)).inv₀
          (fun ζ ↦ pow_ne_zero (N + 2)
            (add_pos_of_pos_of_nonneg one_pos (sq_nonneg ‖ζ‖)).ne')))).mul
        (continuous_id.pow k.val)).mul ((continuous_star.comp continuous_id).pow l.val)
    refine MeasureTheory.Integrable.mono'
      (integrable_complex_inv_one_add_norm_sq_sq.const_mul
        (Real.sqrt (N.choose k.val : ℝ) * Real.sqrt (N.choose l.val : ℝ)))
      hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun ζ ↦ ?_)
    have hkl : k.val + l.val ≤ 2 * N := by
      have hk := Nat.le_of_lt_succ k.isLt; have hl := Nat.le_of_lt_succ l.isLt; omega
    have h1z : 0 < 1 + ‖ζ‖ ^ 2 := by positivity
    have hbound : ‖ζ‖ ^ (k.val + l.val) ≤ (1 + ‖ζ‖ ^ 2) ^ N := by
      by_cases h1 : ‖ζ‖ ≤ 1
      · exact (pow_le_pow_left₀ (norm_nonneg _) h1 _).trans
          (by rw [one_pow]; exact one_le_pow₀ (by linarith [sq_nonneg ‖ζ‖]))
      · calc ‖ζ‖ ^ (k.val + l.val) ≤ ‖ζ‖ ^ (2 * N) := pow_le_pow_right₀ (le_of_not_ge h1) hkl
          _ = (‖ζ‖ ^ 2) ^ N := by rw [pow_mul]
          _ ≤ (1 + ‖ζ‖ ^ 2) ^ N := pow_le_pow_left₀ (sq_nonneg _) (by linarith) N
    have hinv_nn : 0 ≤ ((1 + ‖ζ‖ ^ 2) ^ (N + 2))⁻¹ := inv_nonneg.mpr (pow_nonneg h1z.le _)
    have hinv2_nn : 0 ≤ ((1 + ‖ζ‖ ^ 2) ^ 2)⁻¹ := inv_nonneg.mpr (sq_nonneg _)
    simp only [coeff, Complex.ofReal_mul, norm_mul, Complex.norm_real, norm_pow, norm_star,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg hinv_nn]
    have hpow : ((1 + ‖ζ‖ ^ 2) ^ (N + 2))⁻¹ =
        ((1 + ‖ζ‖ ^ 2) ^ N)⁻¹ * ((1 + ‖ζ‖ ^ 2) ^ 2)⁻¹ := by
      rw [pow_add, mul_inv]
    rw [hpow, show Real.sqrt (N.choose k.val : ℝ) * Real.sqrt (N.choose l.val : ℝ) *
        (((1 + ‖ζ‖ ^ 2) ^ N)⁻¹ * ((1 + ‖ζ‖ ^ 2) ^ 2)⁻¹) * ‖ζ‖ ^ k.val * ‖ζ‖ ^ l.val =
        Real.sqrt (N.choose k.val : ℝ) * Real.sqrt (N.choose l.val : ℝ) *
          ((‖ζ‖ ^ (k.val + l.val) / (1 + ‖ζ‖ ^ 2) ^ N) * ((1 + ‖ζ‖ ^ 2) ^ 2)⁻¹) by
      rw [pow_add, div_eq_mul_inv]; ring]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (div_le_one_of_le₀ hbound (pow_nonneg h1z.le _)) hinv2_nn) (by positivity)).trans_eq
      (by ring)
  have hdiag : ∀ k l : Fin (N + 1),
      (∫ ζ : ℂ, coeff k l ζ) =
        if k = l then ((Real.pi / (N + 1 : ℝ) : ℝ) : ℂ) else 0 := fun k l ↦ by
    rw [← Complex.integral_comp_polarCoord_symm, polarCoord_target]
    have hmeas_t : MeasurableSet (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi) :=
      measurableSet_Ioi.prod measurableSet_Ioo
    have hcongr : Set.EqOn
        (fun p : ℝ × ℝ ↦ p.1 • coeff k l (Complex.polarCoord.symm p))
        (fun p : ℝ × ℝ ↦
          (((Real.sqrt (N.choose k.val : ℝ) * Real.sqrt (N.choose l.val : ℝ) : ℝ) : ℂ) *
              ((p.1 ^ (k.val + l.val + 1) / (1 + p.1 ^ 2) ^ (N + 2) : ℝ) : ℂ)) *
            Complex.exp (Complex.I * (p.2 : ℂ) * ((k.val : ℂ) - (l.val : ℂ))))
        (Set.Ioi 0 ×ˢ Set.Ioo (-Real.pi) Real.pi) := fun p hp ↦ by
      have hsymm : Complex.polarCoord.symm p = (p.1 : ℂ) * Complex.exp (Complex.I * (p.2 : ℂ)) := by
        rw [Complex.polarCoord_symm_apply, mul_comm Complex.I (p.2 : ℂ), Complex.exp_mul_I]
        push_cast; ring
      have hconj : star (Complex.polarCoord.symm p) =
          (p.1 : ℂ) * Complex.exp (-(Complex.I * (p.2 : ℂ))) := by
        rw [hsymm, star_mul, mul_comm, Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj]
        congr 2; simp
      have hexp_add : Complex.exp ((k.val : ℂ) * (Complex.I * (p.2 : ℂ))) *
          Complex.exp ((l.val : ℂ) * -(Complex.I * (p.2 : ℂ))) =
          Complex.exp (Complex.I * (p.2 : ℂ) * ((k.val : ℂ) - (l.val : ℂ))) := by
        rw [← Complex.exp_add]; congr 1; ring
      dsimp only [coeff]
      rw [Complex.real_smul, norm_polarCoord_symm hp, hconj, hsymm, mul_pow, mul_pow,
        ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul,
        ← hexp_add]
      simp only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_div, Complex.ofReal_pow]
      rw [div_eq_mul_inv, pow_succ', pow_add]
      push_cast; ring
    rw [MeasureTheory.setIntegral_congr_fun hmeas_t (μ := MeasureTheory.volume) hcongr,
      MeasureTheory.Measure.volume_eq_prod ℝ ℝ,
      MeasureTheory.setIntegral_prod_mul
        (fun r : ℝ ↦ ((Real.sqrt (N.choose k.val : ℝ) * Real.sqrt (N.choose l.val : ℝ) : ℝ) : ℂ) *
          ((r ^ (k.val + l.val + 1) / (1 + r ^ 2) ^ (N + 2) : ℝ) : ℂ))
        (fun φ : ℝ ↦ Complex.exp (Complex.I * (φ : ℂ) * ((k.val : ℂ) - (l.val : ℂ))))]
    have hphi : (∫ φ in Set.Ioo (-Real.pi) Real.pi,
        Complex.exp (Complex.I * (φ : ℂ) * ((k.val : ℂ) - (l.val : ℂ)))) =
        if k.val = l.val then ((2 * Real.pi : ℝ) : ℂ) else 0 := by
      rw [MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc,
        ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
      exact integral_exp_I_mul_sub_nat (-Real.pi) Real.pi (by ring) k.val l.val
    rw [hphi]
    by_cases hkl : k = l
    · subst hkl; simp only [↓reduceIte]
      have hk_le : k.val ≤ N := Nat.le_of_lt_succ k.isLt
      have hr_int : (∫ r in Set.Ioi (0 : ℝ),
          ((Real.sqrt (N.choose k.val : ℝ) * Real.sqrt (N.choose k.val : ℝ) : ℝ) : ℂ) *
            (((r ^ (k.val + k.val + 1) / (1 + r ^ 2) ^ (N + 2) : ℝ) : ℂ))) =
          ((Real.sqrt (N.choose k.val : ℝ) : ℝ) : ℂ) *
            ((Real.sqrt (N.choose k.val : ℝ) : ℝ) : ℂ) *
            ((∫ r in Set.Ioi (0 : ℝ), r ^ (2 * k.val + 1) / (1 + r ^ 2) ^ (N + 2) : ℝ) : ℂ) := by
        rw [MeasureTheory.integral_const_mul, Complex.ofReal_mul]
        congr 1
        simp_rw [← two_mul]
        exact integral_ofReal
      rw [hr_int, integral_Ioi_radial_pow_div_one_add N k.val hk_le]
      have hsq : ((Real.sqrt (N.choose k.val : ℝ) : ℝ) : ℂ) *
          ((Real.sqrt (N.choose k.val : ℝ) : ℝ) : ℂ) = (N.choose k.val : ℂ) := by
        exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg _)
      have hchC : (N.choose k.val : ℂ) * ((k.val.factorial : ℂ) *
          ((N - k.val).factorial : ℂ)) = (N.factorial : ℂ) := by
        exact_mod_cast (by rw [← mul_assoc]; exact Nat.choose_mul_factorial_mul_factorial hk_le)
      have hNfac_ne : (N.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
      have hN1_ne : ((N : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero N
      rw [Nat.factorial_succ N]; push_cast; rw [hsq]
      calc
        (N.choose k.val : ℂ) * ((1 / 2 : ℂ) * (((N - k.val).factorial : ℂ) *
            (k.val.factorial : ℂ) / (((N : ℂ) + 1) * (N.factorial : ℂ)))) *
            (2 * (Real.pi : ℂ))
          = ((N.choose k.val : ℂ) * ((k.val.factorial : ℂ) * ((N - k.val).factorial : ℂ))) *
              (Real.pi : ℂ) / (((N : ℂ) + 1) * (N.factorial : ℂ)) := by ring
        _ = (Real.pi : ℂ) / ((N : ℂ) + 1) := by rw [hchC]; field_simp [hNfac_ne, hN1_ne]
    · have hne : k.val ≠ l.val := fun h ↦ hkl (Fin.ext h)
      simp [hkl, hne]
  have hconv : (∫ ζ : ℂ, (((1 + ‖ζ‖ ^ 2) ^ (-2 : ℝ) : ℝ) : ℂ) •
      InnerProductSpace.rankOne ℂ (coherentState N ζ) (coherentState N ζ)) =
      ∑ p : Fin (N + 1) × Fin (N + 1), (∫ ζ : ℂ, coeff p.1 p.2 ζ) •
        InnerProductSpace.rankOne ℂ (spinBasis N p.1) (spinBasis N p.2) := by
    simp_rw [hexpand]
    rw [MeasureTheory.integral_finsetSum Finset.univ (fun p _ ↦ (hcoeff_int p.1 p.2).smul_const _)]
    exact Finset.sum_congr rfl fun p _ ↦ integral_smul_const _ _
  rw [hconv]
  simp_rw [hdiag]
  rw [Fintype.sum_prod_type]
  have hcollapse : (∑ k : Fin (N + 1), ∑ l : Fin (N + 1),
      (if k = l then ((Real.pi / (N + 1 : ℝ) : ℝ) : ℂ) else 0) •
        InnerProductSpace.rankOne ℂ (spinBasis N k) (spinBasis N l)) =
      ∑ k : Fin (N + 1), ((Real.pi / (N + 1 : ℝ) : ℝ) : ℂ) •
        InnerProductSpace.rankOne ℂ (spinBasis N k) (spinBasis N k) :=
    Finset.sum_congr rfl fun k _ ↦ by
      simp only [ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [hcollapse, ← Finset.smul_sum, smul_smul]
  have hN1 : (N : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero N
  have hpi : ((Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [show ((N + 1 : ℂ) / Real.pi) * ((Real.pi / (N + 1 : ℝ) : ℝ) : ℂ) = 1 by
    push_cast; field_simp [hN1, hpi], one_smul, sum_rankOne_spinBasis]

end Papers.arxiv_2606_30276

end
