module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Li, Qihang Wang, "Convergence of cyclic
   steepest descent for quadratics with two distinct eigenvalues", arXiv:2610.15335 (v2),
   https://arxiv.org/abs/2610.15335. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.SteepestDescent.RootConvergence
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2610_15335.SpectralBlocks

import PaperLib.Analysis.Analytic.ZeroSet
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Exact Convergence Classification and Exceptional Cone for Two-Spectrum CSD

Formalization under standard Lean axioms of the exhaustive initial-condition convergence
classification, equal-norm exceptional spectral cone, Lebesgue nullity, ordinary steepest-descent
cycle-length contrast ($m = 1$), and four-dimensional multiplicity-$(2, 2)$ benchmark witnesses for
cyclic steepest descent (CSD) on strictly convex quadratics with two distinct eigenvalues.

## Main declarations

- **Root-convergence bridges**: `rootConvergenceFactor_csdError`,
  `convergesRSuperlinearlyTo_csdError_iff`, `convergesRLinearlyWithFactor_csdError_iff`,
  `convergesStrictlyRLinearlyTo_csdError_iff`, `rootConvergenceFactor_csdGrad`,
  `convergesRSuperlinearlyTo_csdGrad_iff`.
- **Stationary and single-eigenspace regimes**: `eq_quadMinimizer_of_stationary`,
  `cyclicSteepestDescent_eq_quadMinimizer_of_stationary`, `csdGrad_eq_zero_of_stationary`,
  `csdError_eq_zero_of_stationary`, `convergesRSuperlinearlyTo_of_stationary`,
  `csdStepsize_zero_of_proj_P_eq_zero`, `csdStepsize_zero_of_proj_Q_eq_zero`,
  `cyclicSteepestDescent_eq_quadMinimizer_of_single_block`, `csdGrad_eq_zero_of_single_block`,
  `csdError_eq_zero_of_single_block`, `convergesRSuperlinearlyTo_of_single_block`,
  `convergesRSuperlinearlyTo_csdError_of_single_block`.
- **Equal-norm exceptional orbit**: `equal_orbit_contraction_mem_Ioo`,
  `cyclicSteepestDescent_ne_quadMinimizer_of_mixed`, `csdCycleRatio_eq_one_of_norm_eq`,
  `csdCycleRayleigh_eq_avg_of_norm_eq`, `csdStepsize_eq_of_norm_eq`,
  `norm_proj_csdGrad_eq_of_norm_eq`, `norm_csdError_succ_of_norm_eq`,
  `convergesRLinearlyWithFactor_csdError_of_norm_eq`, `convergesRLinearlyWithFactor_of_norm_eq`,
  `convergesStrictlyRLinearlyTo_of_norm_eq`, `not_convergesRSuperlinearlyTo_of_norm_eq`.
- **Unequal-norm doubly exponential & $R$-superlinear convergence**: `csdSuperexpConst`,
  `csdGrad_cycle_norm_sq_ratio`, `min_inv_eq_exp_neg_abs_log`, `csdGrad_cycle_norm_ratio_le`,
  `csdGrad_cycle_norm_le_superexp`, `norm_csdGrad_succ_le`, `norm_csdGrad_le_cycle_boundary`,
  `convergesRSuperlinearlyTo_csdGrad_of_norm_ne`, `convergesRSuperlinearlyTo_csdError_of_norm_ne`,
  `convergesRSuperlinearlyTo_of_norm_ne`.
- **Exceptional cone, Lebesgue nullity & master classification**: `exceptionalGradCone`,
  `mem_exceptionalGradCone_iff`, `smul_mem_exceptionalGradCone`, `exceptionalGradCone_nonempty`,
  `volume_exceptionalGradCone_eq_zero`, `interior_exceptionalGradCone_eq_empty`,
  `volume_exceptionalErrorSet_eq_zero`, `not_convergesRSuperlinearlyTo_iff_mem_exceptionalGradCone`,
  `nonterminating_and_not_convergesRSuperlinearlyTo_iff`, `volume_nonRSuperlinearInitSet_eq_zero`,
  `ae_convergesRSuperlinearlyTo`, `thm_two_spectrum_classification`,
  `thm_two_spectrum_classification_of_eigenvalues`.
- **Ordinary steepest descent ($m = 1$) & 4D benchmark**: `steepestDescentTwoStepFactor`,
  `csdCycleRatio_one_succ`, `csdError_one_add_two`, `convergesRLinearlyWithFactor_one_of_mixed`,
  `convergesStrictlyRLinearlyTo_one_of_mixed`, `not_convergesRSuperlinearlyTo_one_of_mixed`,
  `bench4InitStationary`, `bench4InitSingle`, `bench4InitExceptional`, `bench4InitMixed`,
  `bench4_classification_witness`.

## Source correspondence

Anchored to `arXiv:2610.15335v2`, Section 3 (`main.tex`):
- Theorem 3.1: `thm_two_spectrum_classification`,
  `thm_two_spectrum_classification_of_eigenvalues`,
  `not_convergesRSuperlinearlyTo_iff_mem_exceptionalGradCone`,
  `nonterminating_and_not_convergesRSuperlinearlyTo_iff`, `exceptionalGradCone`,
  `volume_exceptionalGradCone_eq_zero`, `volume_exceptionalErrorSet_eq_zero`,
  `volume_nonRSuperlinearInitSet_eq_zero`, and `ae_convergesRSuperlinearlyTo`.
- Eq. (8): `csdCycleRatio_eq_one_of_norm_eq`, `csdCycleRayleigh_eq_avg_of_norm_eq`,
  `csdStepsize_eq_of_norm_eq`, `norm_proj_csdGrad_eq_of_norm_eq`,
  `norm_csdError_succ_of_norm_eq`, `convergesRLinearlyWithFactor_of_norm_eq`, and
  `not_convergesRSuperlinearlyTo_of_norm_eq`.
- Eqs. (11)–(13): `csdSuperexpConst`, `csdGrad_cycle_norm_sq_ratio`,
  `min_inv_eq_exp_neg_abs_log`, `csdGrad_cycle_norm_ratio_le`,
  `csdGrad_cycle_norm_le_superexp`, `norm_csdGrad_succ_le`, and
  `convergesRSuperlinearlyTo_of_norm_ne`.
- Remark 3.2 (`m = 1`, `main.tex` lines 310–317): `csdCycleRatio_one_succ`,
  `csdError_one_add_two`, `convergesRLinearlyWithFactor_one_of_mixed`,
  `convergesStrictlyRLinearlyTo_one_of_mixed`, and `not_convergesRSuperlinearlyTo_one_of_mixed`.
-/

@[expose] public section

namespace Papers.arxiv_2610_15335

open Filter MeasureTheory Optimization Set
open scoped ENNReal NNReal Matrix Topology

private theorem self_sub_smul {E : Type*} [AddCommGroup E] [Module ℝ E] (s : ℝ) (v : E) :
    v - s • v = (1 - s) • v := by rw [sub_smul, one_smul]

section RootConvergenceBridges

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem csdError_fun_eq (A : Matrix ι ι ℝ) (c : EuclideanSpace ℝ ι) (m : ℕ)
    (x₀ : EuclideanSpace ℝ ι) :
    csdError A c m x₀ = fun k ↦ cyclicSteepestDescent A c m x₀ k - quadMinimizer A c := by
  ext k; rw [csdError_def, quadError_def]

/-- Equality of root-convergence factors between `csdError` at `0` and `cyclicSteepestDescent` at
`quadMinimizer`. -/
theorem rootConvergenceFactor_csdError (A : Matrix ι ι ℝ) (c : EuclideanSpace ℝ ι) (m : ℕ)
    (x₀ : EuclideanSpace ℝ ι) :
    rootConvergenceFactor (csdError A c m x₀) 0 =
      rootConvergenceFactor (cyclicSteepestDescent A c m x₀) (quadMinimizer A c) := by
  rw [csdError_fun_eq, rootConvergenceFactor_sub_zero]

/-- Equivalence of $R$-superlinear convergence for `csdError` and `cyclicSteepestDescent`. -/
theorem convergesRSuperlinearlyTo_csdError_iff {A : Matrix ι ι ℝ} {c : EuclideanSpace ℝ ι}
    {m : ℕ} {x₀ : EuclideanSpace ℝ ι} :
    ConvergesRSuperlinearlyTo (csdError A c m x₀) 0 ↔
      ConvergesRSuperlinearlyTo (cyclicSteepestDescent A c m x₀) (quadMinimizer A c) := by
  rw [csdError_fun_eq, convergesRSuperlinearlyTo_sub_zero_iff]

/-- Equivalence of $R$-linear convergence with factor `ρ` for `csdError` and
`cyclicSteepestDescent`. -/
theorem convergesRLinearlyWithFactor_csdError_iff {A : Matrix ι ι ℝ} {c : EuclideanSpace ℝ ι}
    {m : ℕ} {x₀ : EuclideanSpace ℝ ι} {ρ : ℝ} :
    ConvergesRLinearlyWithFactor (csdError A c m x₀) 0 ρ ↔
      ConvergesRLinearlyWithFactor (cyclicSteepestDescent A c m x₀) (quadMinimizer A c) ρ := by
  rw [csdError_fun_eq, convergesRLinearlyWithFactor_sub_zero_iff]

/-- Equivalence of strict $R$-linear convergence for `csdError` and `cyclicSteepestDescent`. -/
theorem convergesStrictlyRLinearlyTo_csdError_iff {A : Matrix ι ι ℝ} {c : EuclideanSpace ℝ ι}
    {m : ℕ} {x₀ : EuclideanSpace ℝ ι} :
    ConvergesStrictlyRLinearlyTo (csdError A c m x₀) 0 ↔
      ConvergesStrictlyRLinearlyTo (cyclicSteepestDescent A c m x₀) (quadMinimizer A c) := by
  rw [csdError_fun_eq, convergesStrictlyRLinearlyTo_sub_zero_iff]

private theorem rootConvergenceFactor_le_of_norm_le_mul {E₁ E₂ : Type*}
    [SeminormedAddCommGroup E₁] [SeminormedAddCommGroup E₂]
    {u : ℕ → E₁} {v : ℕ → E₂} {C : ℝ} (hC : 0 < C) (hle : ∀ k, ‖u k‖ ≤ C * ‖v k‖) :
    rootConvergenceFactor u 0 ≤ rootConvergenceFactor v 0 := by
  by_cases htop : rootConvergenceFactor v 0 = ⊤
  · rw [htop]; exact le_top
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    let r : ℝ := (rootConvergenceFactor v 0).toReal
    have hr_nn : 0 ≤ r := ENNReal.toReal_nonneg
    have hε_pos : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.mpr hε
    have hr'_pos : 0 < r + (ε : ℝ) := add_pos_of_nonneg_of_pos hr_nn hε_pos
    have hlt : rootConvergenceFactor v 0 < ENNReal.ofReal (r + (ε : ℝ)) := by
      rw [← ENNReal.ofReal_toReal htop]
      exact (ENNReal.ofReal_lt_ofReal_iff hr'_pos).mpr (lt_add_of_pos_right r hε_pos)
    have hev : ∀ᶠ k in atTop, dist (u k) 0 ≤ C * (r + (ε : ℝ)) ^ k := by
      filter_upwards [eventually_dist_le_pow_of_rootConvergenceFactor_lt hlt] with k hk
      rw [dist_zero_right] at hk ⊢
      exact (hle k).trans (mul_le_mul_of_nonneg_left hk hC.le)
    calc rootConvergenceFactor u 0
        ≤ ENNReal.ofReal (r + (ε : ℝ)) :=
          rootConvergenceFactor_le_of_eventually_le_mul_pow hr'_pos.le hev
      _ = rootConvergenceFactor v 0 + ε := by
          rw [ENNReal.ofReal_add hr_nn hε_pos.le, ENNReal.ofReal_toReal htop,
            ENNReal.ofReal_coe_nnreal]

/-- Equality of root-convergence factors between `csdGrad` at `0` and `cyclicSteepestDescent` at
`quadMinimizer` for any two-spectrum Hessian. -/
theorem rootConvergenceFactor_csdGrad {A P Q : Matrix ι ι ℝ} {a b : ℝ}
    (h : IsTwoSpectrumDecomp A P Q a b) (c : EuclideanSpace ℝ ι) (m : ℕ)
    (x₀ : EuclideanSpace ℝ ι) :
    rootConvergenceFactor (csdGrad A c m x₀) 0 =
      rootConvergenceFactor (cyclicSteepestDescent A c m x₀) (quadMinimizer A c) := by
  rw [← rootConvergenceFactor_csdError]
  exact le_antisymm
    (rootConvergenceFactor_le_of_norm_le_mul h.hb_pos fun k ↦ (h.norm_csdGrad_bounds c m x₀ k).2)
    (rootConvergenceFactor_le_of_norm_le_mul (inv_pos.mpr h.ha_pos) fun k ↦
      (le_inv_mul_iff₀ h.ha_pos).mpr (h.norm_csdGrad_bounds c m x₀ k).1)

/-- Equivalence of $R$-superlinear convergence for `csdGrad` and `cyclicSteepestDescent`. -/
theorem convergesRSuperlinearlyTo_csdGrad_iff {A P Q : Matrix ι ι ℝ} {a b : ℝ}
    (h : IsTwoSpectrumDecomp A P Q a b) {c : EuclideanSpace ℝ ι} {m : ℕ}
    {x₀ : EuclideanSpace ℝ ι} :
    ConvergesRSuperlinearlyTo (csdGrad A c m x₀) 0 ↔
      ConvergesRSuperlinearlyTo (cyclicSteepestDescent A c m x₀) (quadMinimizer A c) := by
  rw [convergesRSuperlinearlyTo_iff, convergesRSuperlinearlyTo_iff, rootConvergenceFactor_csdGrad h]

end RootConvergenceBridges

section StationaryAndSingleEigenspace

/-- Stationary CSD gradient vanishing for all `m k : ℕ`. -/
theorem csdGrad_eq_zero_of_stationary {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ}
    {c x₀ : EuclideanSpace ℝ ι} (hg0 : quadGrad A c x₀ = 0) (m k : ℕ) :
    csdGrad A c m x₀ k = 0 :=
  csdGrad_eq_zero_of_le (by simpa using hg0 : csdGrad A c m x₀ 0 = 0) (Nat.zero_le k)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {A P Q : Matrix ι ι ℝ} {a b : ℝ} {c x₀ : EuclideanSpace ℝ ι}

/-- If `quadGrad A c x₀ = 0`, the initial point `x₀` equals `quadMinimizer A c`. -/
theorem eq_quadMinimizer_of_stationary (h : IsTwoSpectrumDecomp A P Q a b)
    (hg0 : quadGrad A c x₀ = 0) : x₀ = quadMinimizer A c :=
  (quadGrad_eq_zero_iff_of_posDef h.posDef).mp hg0

/-- Stationary CSD invariance: if `quadGrad A c x₀ = 0`, every iterate equals `quadMinimizer`. -/
theorem cyclicSteepestDescent_eq_quadMinimizer_of_stationary (h : IsTwoSpectrumDecomp A P Q a b)
    (hg0 : quadGrad A c x₀ = 0) (m k : ℕ) :
    cyclicSteepestDescent A c m x₀ k = quadMinimizer A c :=
  cyclicSteepestDescent_eq_quadMinimizer_of_csdGrad_eq_zero h.posDef
    (by simpa using hg0 : csdGrad A c m x₀ 0 = 0) (Nat.zero_le k)

/-- Stationary CSD error vanishing for all `m k : ℕ`. -/
theorem csdError_eq_zero_of_stationary (h : IsTwoSpectrumDecomp A P Q a b)
    (hg0 : quadGrad A c x₀ = 0) (m k : ℕ) : csdError A c m x₀ k = 0 :=
  csdError_eq_zero_of_csdGrad_eq_zero h.posDef
    (by simpa using hg0 : csdGrad A c m x₀ 0 = 0) (Nat.zero_le k)

/-- $R$-superlinear convergence from a stationary initial point `quadGrad A c x₀ = 0`. -/
theorem convergesRSuperlinearlyTo_of_stationary (h : IsTwoSpectrumDecomp A P Q a b)
    (hg0 : quadGrad A c x₀ = 0) (m : ℕ) :
    ConvergesRSuperlinearlyTo (cyclicSteepestDescent A c m x₀) (quadMinimizer A c) := by
  rw [funext (cyclicSteepestDescent_eq_quadMinimizer_of_stationary h hg0 m)]
  exact convergesRSuperlinearlyTo_const (quadMinimizer A c)

private theorem eig_high_of_proj_P_eq_zero (h : IsTwoSpectrumDecomp A P Q a b)
    {g : EuclideanSpace ℝ ι} (hu : euclideanLin P g = 0) : euclideanLin A g = b • g := by
  have hg : euclideanLin Q g = g := by simpa [hu] using h.proj_add_proj g
  rw [h.euclideanLin_apply, hu, hg, smul_zero, zero_add]

private theorem eig_low_of_proj_Q_eq_zero (h : IsTwoSpectrumDecomp A P Q a b)
    {g : EuclideanSpace ℝ ι} (hv : euclideanLin Q g = 0) : euclideanLin A g = a • g := by
  have hg : euclideanLin P g = g := by simpa [hv] using h.proj_add_proj g
  rw [h.euclideanLin_apply, hv, hg, smul_zero, add_zero]

/-- When `quadGrad A c x₀ ≠ 0` and `P g₀ = 0`, the initial CSD stepsize is `1 / b`. -/
theorem csdStepsize_zero_of_proj_P_eq_zero (h : IsTwoSpectrumDecomp A P Q a b) (m : ℕ)
    (hg0 : quadGrad A c x₀ ≠ 0) (hu0 : euclideanLin P (quadGrad A c x₀) = 0) :
    csdStepsize A c m x₀ 0 = 1 / b := by
  rw [csdStepsize_zero]
  exact quadExactStepsize_of_eigenvector hg0 h.hb_pos.ne' (eig_high_of_proj_P_eq_zero h hu0)

/-- When `quadGrad A c x₀ ≠ 0` and `Q g₀ = 0`, the initial CSD stepsize is `1 / a`. -/
theorem csdStepsize_zero_of_proj_Q_eq_zero (h : IsTwoSpectrumDecomp A P Q a b) (m : ℕ)
    (hg0 : quadGrad A c x₀ ≠ 0) (hv0 : euclideanLin Q (quadGrad A c x₀) = 0) :
    csdStepsize A c m x₀ 0 = 1 / a := by
  rw [csdStepsize_zero]
  exact quadExactStepsize_of_eigenvector hg0 h.ha_pos.ne' (eig_low_of_proj_Q_eq_zero h hv0)

/-- Single-eigenspace gradient termination (`k ≥ 1`) when `P g₀ = 0` or `Q g₀ = 0`. -/
theorem csdGrad_eq_zero_of_single_block (h : IsTwoSpectrumDecomp A P Q a b) (m : ℕ)
    (hsingle : euclideanLin P (quadGrad A c x₀) = 0 ∨ euclideanLin Q (quadGrad A c x₀) = 0)
    {k : ℕ} (hk : 1 ≤ k) : csdGrad A c m x₀ k = 0 :=
  hsingle.elim
    (fun hu0 ↦ csdGrad_eq_zero_of_eigenvector m h.hb_pos.ne' (eig_high_of_proj_P_eq_zero h hu0) hk)
    (fun hv0 ↦ csdGrad_eq_zero_of_eigenvector m h.ha_pos.ne' (eig_low_of_proj_Q_eq_zero h hv0) hk)

/-- Single-eigenspace one-step iterate termination (`k ≥ 1`) when `P g₀ = 0` or `Q g₀ = 0`. -/
theorem cyclicSteepestDescent_eq_quadMinimizer_of_single_block (h : IsTwoSpectrumDecomp A P Q a b)
    (m : ℕ)
    (hsingle : euclideanLin P (quadGrad A c x₀) = 0 ∨ euclideanLin Q (quadGrad A c x₀) = 0)
    {k : ℕ} (hk : 1 ≤ k) : cyclicSteepestDescent A c m x₀ k = quadMinimizer A c :=
  (quadGrad_eq_zero_iff_of_posDef h.posDef).mp (csdGrad_eq_zero_of_single_block h m hsingle hk)

/-- Single-eigenspace error termination (`k ≥ 1`) when `P g₀ = 0` or `Q g₀ = 0`. -/
theorem csdError_eq_zero_of_single_block (h : IsTwoSpectrumDecomp A P Q a b) (m : ℕ)
    (hsingle : euclideanLin P (quadGrad A c x₀) = 0 ∨ euclideanLin Q (quadGrad A c x₀) = 0)
    {k : ℕ} (hk : 1 ≤ k) : csdError A c m x₀ k = 0 := by
  rw [csdError_eq_euclideanLin_inv_csdGrad h.posDef,
    csdGrad_eq_zero_of_single_block h m hsingle hk, map_zero]

/-- $R$-superlinear convergence of `cyclicSteepestDescent` whenever `P g₀ = 0` or `Q g₀ = 0`. -/
theorem convergesRSuperlinearlyTo_of_single_block (h : IsTwoSpectrumDecomp A P Q a b) (m : ℕ)
    (hsingle : euclideanLin P (quadGrad A c x₀) = 0 ∨ euclideanLin Q (quadGrad A c x₀) = 0) :
    ConvergesRSuperlinearlyTo (cyclicSteepestDescent A c m x₀) (quadMinimizer A c) := by
  refine (convergesRSuperlinearlyTo_congr ?_).mpr (convergesRSuperlinearlyTo_const _)
  filter_upwards [eventually_ge_atTop 1] with k hk
  exact cyclicSteepestDescent_eq_quadMinimizer_of_single_block h m hsingle hk

/-- $R$-superlinear convergence of `csdError` to `0` whenever `P g₀ = 0` or `Q g₀ = 0`. -/
theorem convergesRSuperlinearlyTo_csdError_of_single_block (h : IsTwoSpectrumDecomp A P Q a b)
    (m : ℕ)
    (hsingle : euclideanLin P (quadGrad A c x₀) = 0 ∨ euclideanLin Q (quadGrad A c x₀) = 0) :
    ConvergesRSuperlinearlyTo (csdError A c m x₀) 0 :=
  convergesRSuperlinearlyTo_csdError_iff.mpr (convergesRSuperlinearlyTo_of_single_block h m hsingle)

end StationaryAndSingleEigenspace

section EqualNormExceptionalOrbit

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {A P Q : Matrix ι ι ℝ} {a b : ℝ} {c x₀ : EuclideanSpace ℝ ι} {m : ℕ}

/-- When `0 < a < b`, the equal-norm contraction factor `(b - a) / (b + a)` lies in `(0, 1)`. -/
theorem equal_orbit_contraction_mem_Ioo (h : IsTwoSpectrumDecomp A P Q a b) :
    0 < (b - a) / (b + a) ∧ (b - a) / (b + a) < 1 := by
  have hsum : 0 < b + a := add_pos h.hb_pos h.ha_pos
  exact ⟨div_pos h.hba_pos hsum, (div_lt_one hsum).mpr (by linarith [h.ha_pos])⟩

/-- Nontermination of CSD iterates from any mixed initialization (`P g₀ ≠ 0` and `Q g₀ ≠ 0`). -/
theorem cyclicSteepestDescent_ne_quadMinimizer_of_mixed (h : IsTwoSpectrumDecomp A P Q a b)
    (hm : 1 ≤ m) (hu0 : euclideanLin P (quadGrad A c x₀) ≠ 0)
    (hv0 : euclideanLin Q (quadGrad A c x₀) ≠ 0) (k : ℕ) :
    cyclicSteepestDescent A c m x₀ k ≠ quadMinimizer A c := fun heq ↦
  csdError_ne_zero_of_mixed h hm hu0 hv0 k (by rwa [csdError_def, quadError_eq_zero_iff])

/-- Along an equal-norm mixed initialization (`‖P g₀‖ = ‖Q g₀‖`), every cycle-boundary ratio is
`1`. -/
theorem csdCycleRatio_eq_one_of_norm_eq (h : IsTwoSpectrumDecomp A P Q a b) (hm : 1 ≤ m)
    (hu0 : euclideanLin P (quadGrad A c x₀) ≠ 0) (hv0 : euclideanLin Q (quadGrad A c x₀) ≠ 0)
    (heq : ‖euclideanLin P (quadGrad A c x₀)‖ = ‖euclideanLin Q (quadGrad A c x₀)‖) (ℓ : ℕ) :
    csdCycleRatio P Q A c m x₀ ℓ = 1 := by
  induction ℓ with
  | zero => rw [csdCycleRatio_zero, blockRatio_def, heq, div_self (norm_ne_zero_iff.mpr hv0)]
  | succ ℓ ih => rw [csdCycleRatio_succ h hm hu0 hv0 ℓ, ih, one_zpow]

/-- Along an equal-norm mixed initialization, every cycle-boundary Rayleigh quotient is
`(a + b) / 2`. -/
theorem csdCycleRayleigh_eq_avg_of_norm_eq (h : IsTwoSpectrumDecomp A P Q a b) (hm : 1 ≤ m)
    (hu0 : euclideanLin P (quadGrad A c x₀) ≠ 0) (hv0 : euclideanLin Q (quadGrad A c x₀) ≠ 0)
    (heq : ‖euclideanLin P (quadGrad A c x₀)‖ = ‖euclideanLin Q (quadGrad A c x₀)‖) (ℓ : ℕ) :
    csdCycleRayleigh P Q a b A c m x₀ ℓ = (a + b) / 2 := by
  have hv := csdGrad_proj_Q_ne_zero h hm hu0 hv0 (m * ℓ)
  rw [csdCycleRayleigh_def, blockRayleigh_eq_of_blockRatio a b hv, ← csdCycleRatio_def,
    csdCycleRatio_eq_one_of_norm_eq h hm hu0 hv0 heq ℓ]
  ring

/-- Along an equal-norm mixed initialization, every CSD update uses stepsize `2 / (a + b)`. -/
theorem csdStepsize_eq_of_norm_eq (h : IsTwoSpectrumDecomp A P Q a b) (hm : 1 ≤ m)
    (hu0 : euclideanLin P (quadGrad A c x₀) ≠ 0) (hv0 : euclideanLin Q (quadGrad A c x₀) ≠ 0)
    (heq : ‖euclideanLin P (quadGrad A c x₀)‖ = ‖euclideanLin Q (quadGrad A c x₀)‖) (k : ℕ) :
    csdStepsize A c m x₀ k = 2 / (a + b) := by
  have hg := csdGrad_ne_zero_of_mixed h hm hu0 hv0 (m * (k / m))
  have hab_ne : a + b ≠ 0 := (add_pos h.ha_pos h.hb_pos).ne'
  rw [csdStepsize_def, quadExactStepsize_eq_inv_blockRayleigh h hg, ← csdCycleRayleigh_def,
    csdCycleRayleigh_eq_avg_of_norm_eq h hm hu0 hv0 heq (k / m)]
  field_simp [hab_ne]

private theorem proj_csdGrad_succ_of_norm_eq (h : IsTwoSpectrumDecomp A P Q a b) (hm : 1 ≤ m)
    (hu0 : euclideanLin P (quadGrad A c x₀) ≠ 0) (hv0 : euclideanLin Q (quadGrad A c x₀) ≠ 0)
    (heq : ‖euclideanLin P (quadGrad A c x₀)‖ = ‖euclideanLin Q (quadGrad A c x₀)‖) (k : ℕ) :
    euclideanLin P (csdGrad A c m x₀ (k + 1)) =
        ((b - a) / (b + a)) • euclideanLin P (csdGrad A c m x₀ k) ∧
      euclideanLin Q (csdGrad A c m x₀ (k + 1)) =
        (-((b - a) / (b + a))) • euclideanLin Q (csdGrad A c m x₀ k) := by
  have hab_ne : a + b ≠ 0 := (add_pos h.ha_pos h.hb_pos).ne'
  have hba_ne : b + a ≠ 0 := (add_pos h.hb_pos h.ha_pos).ne'
  constructor
  · rw [csdGrad_succ, csdStepsize_eq_of_norm_eq h hm hu0 hv0 heq k, map_sub, map_smul,
      h.euclideanLin_P_A, smul_smul, self_sub_smul]
    congr 1; field_simp [hab_ne, hba_ne]; ring
  · rw [csdGrad_succ, csdStepsize_eq_of_norm_eq h hm hu0 hv0 heq k, map_sub, map_smul,
      h.euclideanLin_Q_A, smul_smul, self_sub_smul]
    congr 1; field_simp [hab_ne, hba_ne]; ring

/-- Along an equal-norm mixed initialization, both spectral blocks of `csdGrad` retain equal norm
at every iteration `k : ℕ`. -/
theorem norm_proj_csdGrad_eq_of_norm_eq (h : IsTwoSpectrumDecomp A P Q a b) (hm : 1 ≤ m)
    (hu0 : euclideanLin P (quadGrad A c x₀) ≠ 0) (hv0 : euclideanLin Q (quadGrad A c x₀) ≠ 0)
    (heq : ‖euclideanLin P (quadGrad A c x₀)‖ = ‖euclideanLin Q (quadGrad A c x₀)‖) (k : ℕ) :
    ‖euclideanLin P (csdGrad A c m x₀ k)‖ = ‖euclideanLin Q (csdGrad A c m x₀ k)‖ := by
  induction k with
  | zero => simpa using heq
  | succ k ih =>
      obtain ⟨hP_step, hQ_step⟩ := proj_csdGrad_succ_of_norm_eq h hm hu0 hv0 heq k
      have hρ : 0 ≤ (b - a) / (b + a) := (equal_orbit_contraction_mem_Ioo h).1.le
      rw [hP_step, hQ_step, norm_smul, norm_smul, norm_neg, Real.norm_of_nonneg hρ, ih]

/-- Exact one-step error-norm contraction `‖e_{k+1}‖ = ((b - a) / (b + a)) ‖e_k‖` along any
equal-norm mixed orbit. -/
theorem norm_csdError_succ_of_norm_eq (h : IsTwoSpectrumDecomp A P Q a b) (hm : 1 ≤ m)
    (hu0 : euclideanLin P (quadGrad A c x₀) ≠ 0) (hv0 : euclideanLin Q (quadGrad A c x₀) ≠ 0)
    (heq : ‖euclideanLin P (quadGrad A c x₀)‖ = ‖euclideanLin Q (quadGrad A c x₀)‖) (k : ℕ) :
    ‖csdError A c m x₀ (k + 1)‖ = ((b - a) / (b + a)) * ‖csdError A c m x₀ k‖ := by
  set ρ : ℝ := (b - a) / (b + a)
  have hρ_nn : 0 ≤ ρ := (equal_orbit_contraction_mem_Ioo h).1.le
  obtain ⟨hP_step, hQ_step⟩ := proj_csdGrad_succ_of_norm_eq h hm hu0 hv0 heq k
  have hP_norm : ‖euclideanLin P (csdGrad A c m x₀ (k + 1))‖ =
      ρ * ‖euclideanLin P (csdGrad A c m x₀ k)‖ := by
    rw [hP_step, norm_smul, Real.norm_of_nonneg hρ_nn]
  have hQ_norm : ‖euclideanLin Q (csdGrad A c m x₀ (k + 1))‖ =
      ρ * ‖euclideanLin Q (csdGrad A c m x₀ k)‖ := by
    rw [hQ_step, norm_smul, norm_neg, Real.norm_of_nonneg hρ_nn]
  refine (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg hρ_nn (norm_nonneg _))).mp ?_
  rw [h.norm_csdError_sq_eq c m x₀ (k + 1), hP_norm, hQ_norm, mul_pow, mul_pow, mul_pow,
    h.norm_csdError_sq_eq c m x₀ k]
  ring

/-- $R$-linear convergence of `csdError` to `0` with exact factor `(b - a) / (b + a)`. -/
theorem convergesRLinearlyWithFactor_csdError_of_norm_eq (h : IsTwoSpectrumDecomp A P Q a b)
    (hm : 1 ≤ m) (hu0 : euclideanLin P (quadGrad A c x₀) ≠ 0)
    (hv0 : euclideanLin Q (quadGrad A c x₀) ≠ 0)
    (heq : ‖euclideanLin P (quadGrad A c x₀)‖ = ‖euclideanLin Q (quadGrad A c x₀)‖) :
    ConvergesRLinearlyWithFactor (csdError A c m x₀) 0 ((b - a) / (b + a)) := by
  obtain ⟨hρ0, hρ1⟩ := equal_orbit_contraction_mem_Ioo h
  exact convergesRLinearlyWithFactor_zero_of_norm_succ_eq_mul hρ0 hρ1
    (norm_csdError_pos_of_mixed h hm hu0 hv0 0).ne' (norm_csdError_succ_of_norm_eq h hm hu0 hv0 heq)

/-- $R$-linear convergence of `cyclicSteepestDescent` to `quadMinimizer` with exact factor
`(b - a) / (b + a)` along any equal-norm mixed initialization. -/
theorem convergesRLinearlyWithFactor_of_norm_eq (h : IsTwoSpectrumDecomp A P Q a b) (hm : 1 ≤ m)
    (hu0 : euclideanLin P (quadGrad A c x₀) ≠ 0) (hv0 : euclideanLin Q (quadGrad A c x₀) ≠ 0)
    (heq : ‖euclideanLin P (quadGrad A c x₀)‖ = ‖euclideanLin Q (quadGrad A c x₀)‖) :
    ConvergesRLinearlyWithFactor (cyclicSteepestDescent A c m x₀) (quadMinimizer A c)
      ((b - a) / (b + a)) :=
  convergesRLinearlyWithFactor_csdError_iff.mp
    (convergesRLinearlyWithFactor_csdError_of_norm_eq h hm hu0 hv0 heq)

/-- Strict $R$-linear convergence along any equal-norm mixed initialization. -/
theorem convergesStrictlyRLinearlyTo_of_norm_eq (h : IsTwoSpectrumDecomp A P Q a b) (hm : 1 ≤ m)
    (hu0 : euclideanLin P (quadGrad A c x₀) ≠ 0) (hv0 : euclideanLin Q (quadGrad A c x₀) ≠ 0)
    (heq : ‖euclideanLin P (quadGrad A c x₀)‖ = ‖euclideanLin Q (quadGrad A c x₀)‖) :
    ConvergesStrictlyRLinearlyTo (cyclicSteepestDescent A c m x₀) (quadMinimizer A c) :=
  (convergesRLinearlyWithFactor_of_norm_eq h hm hu0 hv0 heq).convergesStrictlyRLinearlyTo

/-- Failure of $R$-superlinear convergence along any equal-norm mixed initialization. -/
theorem not_convergesRSuperlinearlyTo_of_norm_eq (h : IsTwoSpectrumDecomp A P Q a b) (hm : 1 ≤ m)
    (hu0 : euclideanLin P (quadGrad A c x₀) ≠ 0) (hv0 : euclideanLin Q (quadGrad A c x₀) ≠ 0)
    (heq : ‖euclideanLin P (quadGrad A c x₀)‖ = ‖euclideanLin Q (quadGrad A c x₀)‖) :
    ¬ ConvergesRSuperlinearlyTo (cyclicSteepestDescent A c m x₀) (quadMinimizer A c) :=
  (convergesRLinearlyWithFactor_of_norm_eq h hm hu0 hv0 heq).not_convergesRSuperlinearlyTo

end EqualNormExceptionalOrbit

section UnequalNormSuperexponential

/-- Per-cycle prefactor `√2 * ((b - a) / a) ^ m` in the doubly exponential CSD gradient bound. -/
noncomputable def csdSuperexpConst (a b : ℝ) (m : ℕ) : ℝ := Real.sqrt 2 * ((b - a) / a) ^ m
theorem csdSuperexpConst_def (a b : ℝ) (m : ℕ) :
    csdSuperexpConst a b m = Real.sqrt 2 * ((b - a) / a) ^ m := rfl

/-- Strict positivity of `csdSuperexpConst a b m` when `0 < a < b`. -/
theorem csdSuperexpConst_pos {a b : ℝ} (ha : 0 < a) (hab : a < b) (m : ℕ) :
    0 < csdSuperexpConst a b m :=
  mul_pos (Real.sqrt_pos.mpr (by norm_num)) (pow_pos (div_pos (sub_pos.mpr hab) ha) m)

/-- Identity `min r r⁻¹ = exp (-|log r|)` for every positive real `r`. -/
theorem min_inv_eq_exp_neg_abs_log {r : ℝ} (hr : 0 < r) :
    min r r⁻¹ = Real.exp (-|Real.log r|) := by
  rcases le_total r 1 with hr_le | hr_ge
  · rw [min_eq_left (hr_le.trans ((one_le_inv₀ hr).mpr hr_le)),
      abs_of_nonpos (Real.log_nonpos hr.le hr_le), neg_neg, Real.exp_log hr]
  · rw [min_eq_right ((inv_le_one_of_one_le₀ hr_ge).trans hr_ge),
      abs_of_nonneg (Real.log_nonneg hr_ge), Real.exp_neg, Real.exp_log hr]

/-- Strict positivity of `|log r₀|` whenever `P g₀ ≠ 0`, `Q g₀ ≠ 0`, and `‖P g₀‖ ≠ ‖Q g₀‖`. -/
theorem abs_log_csdCycleRatio_zero_pos {ι : Type*} [Fintype ι]
    {A P Q : Matrix ι ι ℝ} {c x₀ : EuclideanSpace ℝ ι} {m : ℕ}
    (hu0 : euclideanLin P (quadGrad A c x₀) ≠ 0) (hv0 : euclideanLin Q (quadGrad A c x₀) ≠ 0)
    (hne : ‖euclideanLin P (quadGrad A c x₀)‖ ≠ ‖euclideanLin Q (quadGrad A c x₀)‖) :
    0 < |Real.log (csdCycleRatio P Q A c m x₀ 0)| := by
  refine abs_pos.mpr fun hlog ↦ hne ?_
  have hr0_pos : 0 < csdCycleRatio P Q A c m x₀ 0 :=
    csdCycleRatio_zero P Q A c m x₀ ▸ blockRatio_pos hu0 hv0
  have hr0_one : csdCycleRatio P Q A c m x₀ 0 = 1 := by
    rw [← Real.exp_log hr0_pos, hlog, Real.exp_zero]
  rwa [csdCycleRatio_zero, blockRatio_def, div_eq_one_iff_eq (norm_ne_zero_iff.mpr hv0)] at hr0_one

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {A P Q : Matrix ι ι ℝ} {a b : ℝ} {c x₀ : EuclideanSpace ℝ ι} {m : ℕ}

/-- Exact cycle-boundary squared gradient-norm ratio formula across cycle `ℓ`. -/
theorem csdGrad_cycle_norm_sq_ratio (h : IsTwoSpectrumDecomp A P Q a b) (hm : 1 ≤ m)
    (hu0 : euclideanLin P (quadGrad A c x₀) ≠ 0) (hv0 : euclideanLin Q (quadGrad A c x₀) ≠ 0)
    (ℓ : ℕ) :
    let r := csdCycleRatio P Q A c m x₀ ℓ
    ‖csdGrad A c m x₀ (m * (ℓ + 1))‖ ^ 2 / ‖csdGrad A c m x₀ (m * ℓ)‖ ^ 2 =
      (b - a) ^ (2 * m) * (r ^ 2 + r ^ (4 * m)) /
        ((a * r ^ 2 + b) ^ (2 * m) * (r ^ 2 + 1)) := by
  intro r
  have hu := csdGrad_proj_P_ne_zero h hm hu0 hv0 (m * ℓ)
  have hv := csdGrad_proj_Q_ne_zero h hm hu0 hv0 (m * ℓ)
  obtain ⟨hupdP, hupdQ⟩ := lem_block_update h hu hv
  set t : ℝ := (b - a) / (a * r ^ 2 + b)
  have harb_pos : 0 < a * r ^ 2 + b :=
    add_pos_of_nonneg_of_pos (mul_nonneg h.ha_pos.le (sq_nonneg r)) h.hb_pos
  have ht_pos : 0 < t := div_pos h.hba_pos harb_pos
  have hmP_eq : (csdCycleRayleigh P Q a b A c m x₀ ℓ - a) /
      csdCycleRayleigh P Q a b A c m x₀ ℓ = t := blockRayleigh_sub_low_div h.ha_pos h.hab hv
  have hmQ_eq : (b - csdCycleRayleigh P Q a b A c m x₀ ℓ) /
      csdCycleRayleigh P Q a b A c m x₀ ℓ = t * r ^ 2 := by
    rw [csdCycleRayleigh_def, high_sub_blockRayleigh_div h.ha_pos h.hab hv, ← csdCycleRatio_def]
    ring
  set vNorm : ℝ := ‖euclideanLin Q (csdGrad A c m x₀ (m * ℓ))‖
  have hv_ne : vNorm ≠ 0 := norm_ne_zero_iff.mpr hv
  have hu_norm : ‖euclideanLin P (csdGrad A c m x₀ (m * ℓ))‖ = r * vNorm :=
    (div_mul_cancel₀ _ hv_ne).symm
  have hnormP : ‖euclideanLin P (csdGrad A c m x₀ (m * (ℓ + 1)))‖ = t ^ m * (r * vNorm) := by
    rw [hupdP, hmP_eq, norm_smul, Real.norm_of_nonneg (pow_nonneg ht_pos.le m), hu_norm]
  have hnormQ : ‖euclideanLin Q (csdGrad A c m x₀ (m * (ℓ + 1)))‖ =
      t ^ m * r ^ (2 * m) * vNorm := by
    rw [hupdQ, hmQ_eq, norm_smul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Real.norm_of_nonneg (pow_nonneg (mul_nonneg ht_pos.le (sq_nonneg r)) m), mul_pow, ← pow_mul]
  have hg_sq : ‖csdGrad A c m x₀ (m * ℓ)‖ ^ 2 = (r ^ 2 + 1) * vNorm ^ 2 := by
    rw [h.norm_sq_eq_add_proj_sq, hu_norm]; ring
  have hg'_sq : ‖csdGrad A c m x₀ (m * (ℓ + 1))‖ ^ 2 =
      t ^ (2 * m) * (r ^ 2 + r ^ (4 * m)) * vNorm ^ 2 := by
    rw [h.norm_sq_eq_add_proj_sq, hnormP, hnormQ]; ring
  have hr1_ne : r ^ 2 + 1 ≠ 0 := (add_pos_of_nonneg_of_pos (sq_nonneg r) zero_lt_one).ne'
  rw [hg'_sq, hg_sq]; dsimp only [t]; rw [div_pow]
  field_simp [hv_ne, harb_pos.ne', hr1_ne]

/-- Per-cycle gradient contraction bound `‖g_{m(ℓ+1)}‖ / ‖g_{mℓ}‖ ≤ C * min r_ℓ r_ℓ⁻¹` and
exponential form `C * exp (-|log r_ℓ|)`. -/
theorem csdGrad_cycle_norm_ratio_le (h : IsTwoSpectrumDecomp A P Q a b) (hm : 1 ≤ m)
    (hu0 : euclideanLin P (quadGrad A c x₀) ≠ 0) (hv0 : euclideanLin Q (quadGrad A c x₀) ≠ 0)
    (ℓ : ℕ) :
    let r := csdCycleRatio P Q A c m x₀ ℓ
    ‖csdGrad A c m x₀ (m * (ℓ + 1))‖ / ‖csdGrad A c m x₀ (m * ℓ)‖ ≤
        csdSuperexpConst a b m * min r r⁻¹ ∧
      csdSuperexpConst a b m * min r r⁻¹ =
        csdSuperexpConst a b m * Real.exp (-|Real.log r|) := by
  intro r
  have hr_pos : 0 < r := csdCycleRatio_pos_of_mixed h hm hu0 hv0 ℓ
  refine ⟨?_, congrArg (csdSuperexpConst a b m * ·) (min_inv_eq_exp_neg_abs_log hr_pos)⟩
  have hmin_pos : 0 < min r r⁻¹ := lt_min hr_pos (inv_pos.mpr hr_pos)
  have hrhs_nn : 0 ≤ csdSuperexpConst a b m * min r r⁻¹ :=
    mul_nonneg (csdSuperexpConst_pos h.ha_pos h.hab m).le hmin_pos.le
  refine (sq_le_sq₀ (div_nonneg (norm_nonneg _) (norm_nonneg _)) hrhs_nn).mp ?_
  rw [div_pow, csdGrad_cycle_norm_sq_ratio h hm hu0 hv0 ℓ, csdSuperexpConst_def, mul_pow,
    mul_pow, Real.sq_sqrt (by norm_num), ← pow_mul, Nat.mul_comm m 2, div_pow]
  have harb_pos : 0 < a * r ^ 2 + b :=
    add_pos_of_nonneg_of_pos (mul_nonneg h.ha_pos.le (sq_nonneg r)) h.hb_pos
  have hden_pos : 0 < (a * r ^ 2 + b) ^ (2 * m) * (r ^ 2 + 1) :=
    mul_pos (pow_pos harb_pos _) (add_pos_of_nonneg_of_pos (sq_nonneg r) zero_lt_one)
  have ha2m_pos : 0 < a ^ (2 * m) := pow_pos h.ha_pos (2 * m)
  rcases le_total r 1 with hr_le | hr_ge
  · rw [min_eq_left (hr_le.trans ((one_le_inv₀ hr_pos).mpr hr_le))]
    have hr_pow : r ^ (4 * m) ≤ r ^ 2 := pow_le_pow_of_le_one hr_pos.le hr_le (by omega)
    have hnum_le : (b - a) ^ (2 * m) * (r ^ 2 + r ^ (4 * m)) ≤ (b - a) ^ (2 * m) * (2 * r ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg h.hba_pos.le _)
    have ha_le : a ^ (2 * m) ≤ (a * r ^ 2 + b) ^ (2 * m) :=
      pow_le_pow_left₀ h.ha_pos.le (by nlinarith [h.hab, sq_nonneg r]) (2 * m)
    have hden_ge : a ^ (2 * m) ≤ (a * r ^ 2 + b) ^ (2 * m) * (r ^ 2 + 1) := by
      nlinarith [sq_nonneg r, ha_le]
    calc (b - a) ^ (2 * m) * (r ^ 2 + r ^ (4 * m)) / ((a * r ^ 2 + b) ^ (2 * m) * (r ^ 2 + 1))
        ≤ (b - a) ^ (2 * m) * (2 * r ^ 2) / a ^ (2 * m) := by
          rw [div_le_div_iff₀ hden_pos ha2m_pos]
          exact (mul_le_mul_of_nonneg_right hnum_le ha2m_pos.le).trans
            (mul_le_mul_of_nonneg_left hden_ge
              (mul_nonneg (pow_nonneg h.hba_pos.le _) (by positivity)))
      _ = 2 * ((b - a) ^ (2 * m) / a ^ (2 * m)) * r ^ 2 := by ring
  · rw [min_eq_right ((inv_le_one_of_one_le₀ hr_ge).trans hr_ge)]
    have hr_pow : r ^ 2 ≤ r ^ (4 * m) := pow_le_pow_right₀ hr_ge (by omega)
    have hnum_le : (b - a) ^ (2 * m) * (r ^ 2 + r ^ (4 * m)) ≤
        (b - a) ^ (2 * m) * (2 * r ^ (4 * m)) :=
      mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg h.hba_pos.le _)
    have ha_le : (a * r ^ 2) ^ (2 * m) ≤ (a * r ^ 2 + b) ^ (2 * m) :=
      pow_le_pow_left₀ (mul_nonneg h.ha_pos.le (sq_nonneg r)) (by linarith [h.hb_pos]) (2 * m)
    have hpow_rw : (a * r ^ 2) ^ (2 * m) = a ^ (2 * m) * r ^ (4 * m) := by
      rw [mul_pow, ← pow_mul]; ring
    have hden_ge : a ^ (2 * m) * r ^ (4 * m) * r ^ 2 ≤
        (a * r ^ 2 + b) ^ (2 * m) * (r ^ 2 + 1) := by
      calc a ^ (2 * m) * r ^ (4 * m) * r ^ 2 = (a * r ^ 2) ^ (2 * m) * r ^ 2 := by rw [hpow_rw]
        _ ≤ (a * r ^ 2 + b) ^ (2 * m) * r ^ 2 := mul_le_mul_of_nonneg_right ha_le (sq_nonneg r)
        _ ≤ (a * r ^ 2 + b) ^ (2 * m) * (r ^ 2 + 1) :=
              mul_le_mul_of_nonneg_left (by linarith) (pow_pos harb_pos _).le
    have hlow_pos : 0 < a ^ (2 * m) * r ^ (4 * m) * r ^ 2 :=
      mul_pos (mul_pos ha2m_pos (pow_pos hr_pos _)) (sq_pos_of_pos hr_pos)
    calc (b - a) ^ (2 * m) * (r ^ 2 + r ^ (4 * m)) / ((a * r ^ 2 + b) ^ (2 * m) * (r ^ 2 + 1))
        ≤ (b - a) ^ (2 * m) * (2 * r ^ (4 * m)) / (a ^ (2 * m) * r ^ (4 * m) * r ^ 2) := by
          rw [div_le_div_iff₀ hden_pos hlow_pos]
          exact (mul_le_mul_of_nonneg_right hnum_le hlow_pos.le).trans
            (mul_le_mul_of_nonneg_left hden_ge
              (mul_nonneg (pow_nonneg h.hba_pos.le _) (by positivity)))
      _ = 2 * ((b - a) ^ (2 * m) / a ^ (2 * m)) * r⁻¹ ^ 2 := by
          field_simp [hr_pos.ne', ha2m_pos.ne']

/-- Doubly exponential cycle-boundary gradient decay bound for `2 ≤ m` and `‖P g₀‖ ≠ ‖Q g₀‖`. -/
theorem csdGrad_cycle_norm_le_superexp (h : IsTwoSpectrumDecomp A P Q a b) (hm : 2 ≤ m)
    (hu0 : euclideanLin P (quadGrad A c x₀) ≠ 0) (hv0 : euclideanLin Q (quadGrad A c x₀) ≠ 0)
    (hne : ‖euclideanLin P (quadGrad A c x₀)‖ ≠ ‖euclideanLin Q (quadGrad A c x₀)‖) :
    let s₀ := |Real.log (csdCycleRatio P Q A c m x₀ 0)|
    let ν := 2 * (m : ℝ) - 1
    0 < s₀ ∧ 3 ≤ ν ∧ ∀ ℓ : ℕ,
      ‖csdGrad A c m x₀ (m * ℓ)‖ ≤
        ‖quadGrad A c x₀‖ * csdSuperexpConst a b m ^ ℓ *
          Real.exp (-s₀ * ((ν ^ ℓ - 1) / (ν - 1))) := by
  intro s₀ ν
  have hm1 : 1 ≤ m := by omega
  have hm_cast : (2 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm
  have hν_ge : 3 ≤ ν := by dsimp [ν]; linarith
  have hν_sub_ne : ν - 1 ≠ 0 := by linarith
  refine ⟨abs_log_csdCycleRatio_zero_pos hu0 hv0 hne, hν_ge, fun ℓ ↦ ?_⟩
  induction ℓ with
  | zero => simp
  | succ ℓ ih =>
      have hg_pos := norm_csdGrad_pos_of_mixed h hm1 hu0 hv0 (m * ℓ)
      obtain ⟨hle_ratio, heq_exp⟩ := csdGrad_cycle_norm_ratio_le h hm1 hu0 hv0 ℓ
      rw [heq_exp, abs_log_csdCycleRatio_eq_pow h hm1 hu0 hv0 ℓ] at hle_ratio
      have hstep : ‖csdGrad A c m x₀ (m * (ℓ + 1))‖ ≤
          ‖csdGrad A c m x₀ (m * ℓ)‖ * (csdSuperexpConst a b m * Real.exp (-(ν ^ ℓ * s₀))) := by
        have h' := (div_le_iff₀ hg_pos).mp hle_ratio; linarith
      have hfac_nn : 0 ≤ csdSuperexpConst a b m * Real.exp (-(ν ^ ℓ * s₀)) :=
        mul_nonneg (csdSuperexpConst_pos h.ha_pos h.hab m).le (Real.exp_pos _).le
      calc ‖csdGrad A c m x₀ (m * (ℓ + 1))‖
          ≤ ‖quadGrad A c x₀‖ * csdSuperexpConst a b m ^ ℓ *
              Real.exp (-s₀ * ((ν ^ ℓ - 1) / (ν - 1))) *
              (csdSuperexpConst a b m * Real.exp (-(ν ^ ℓ * s₀))) :=
            hstep.trans (mul_le_mul_of_nonneg_right ih hfac_nn)
        _ = ‖quadGrad A c x₀‖ * csdSuperexpConst a b m ^ (ℓ + 1) *
              Real.exp (-s₀ * ((ν ^ ℓ - 1) / (ν - 1)) + -(ν ^ ℓ * s₀)) := by
            rw [pow_succ, Real.exp_add]; ring
        _ = ‖quadGrad A c x₀‖ * csdSuperexpConst a b m ^ (ℓ + 1) *
              Real.exp (-s₀ * ((ν ^ (ℓ + 1) - 1) / (ν - 1))) := by
            congr 2; rw [pow_succ']; field_simp [hν_sub_ne]; ring

/-- Universal single-step gradient growth bound `‖g_{k+1}‖ ≤ max 1 ((b - a) / a) * ‖g_k‖`. -/
theorem norm_csdGrad_succ_le (h : IsTwoSpectrumDecomp A P Q a b) (k : ℕ) :
    ‖csdGrad A c m x₀ (k + 1)‖ ≤ max 1 ((b - a) / a) * ‖csdGrad A c m x₀ k‖ := by
  set M : ℝ := max 1 ((b - a) / a)
  have hM_nn : 0 ≤ M := le_trans zero_le_one (le_max_left _ _)
  by_cases hgb : csdGrad A c m x₀ (m * (k / m)) = 0
  · have hα : csdStepsize A c m x₀ k = 0 := by rw [csdStepsize_def, hgb, quadExactStepsize_zero]
    rw [csdGrad_succ, hα, zero_smul, sub_zero]
    simpa using mul_le_mul_of_nonneg_right (le_max_left 1 ((b - a) / a))
      (norm_nonneg (csdGrad A c m x₀ k))
  · obtain ⟨hα_lo, hα_hi⟩ :=
      quadExactStepsize_mem_Icc_of_rayleigh_bounds h.ha_pos h.hb_pos h.rayleigh_bounds hgb
    rw [← csdStepsize_def] at hα_lo hα_hi
    set α : ℝ := csdStepsize A c m x₀ k
    have hα_pos : 0 < α := lt_of_lt_of_le (inv_pos.mpr h.hb_pos) hα_lo
    have hP_step : euclideanLin P (csdGrad A c m x₀ (k + 1)) =
        (1 - α * a) • euclideanLin P (csdGrad A c m x₀ k) := by
      rw [csdGrad_succ, map_sub, map_smul, h.euclideanLin_P_A, smul_smul, self_sub_smul]
    have hQ_step : euclideanLin Q (csdGrad A c m x₀ (k + 1)) =
        (1 - α * b) • euclideanLin Q (csdGrad A c m x₀ k) := by
      rw [csdGrad_succ, map_sub, map_smul, h.euclideanLin_Q_A, smul_smul, self_sub_smul]
    have habsP : |1 - α * a| ≤ M := by
      have h1 : α * a ≤ 1 := (mul_le_mul_of_nonneg_right hα_hi h.ha_pos.le).trans_eq
        (inv_mul_cancel₀ h.ha_pos.ne')
      have h0 : 0 < α * a := mul_pos hα_pos h.ha_pos
      rw [abs_of_nonneg (by linarith)]
      exact (by linarith : 1 - α * a ≤ 1).trans (le_max_left _ _)
    have habsQ : |1 - α * b| ≤ M := by
      have h1 : 1 ≤ α * b := (inv_mul_cancel₀ h.hb_pos.ne').symm.trans_le
        (mul_le_mul_of_nonneg_right hα_lo h.hb_pos.le)
      have h2 : α * b - 1 ≤ (b - a) / a := by
        have hmul : α * b ≤ a⁻¹ * b := mul_le_mul_of_nonneg_right hα_hi h.hb_pos.le
        have hdiv : a⁻¹ * b - 1 = (b - a) / a := by field_simp [h.ha_pos.ne']
        linarith
      rw [abs_of_nonpos (by linarith), neg_sub]
      exact h2.trans (le_max_right _ _)
    have hP_sq : ‖euclideanLin P (csdGrad A c m x₀ (k + 1))‖ ^ 2 ≤
        M ^ 2 * ‖euclideanLin P (csdGrad A c m x₀ k)‖ ^ 2 := by
      rw [hP_step, norm_smul, Real.norm_eq_abs, mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) habsP 2) (sq_nonneg _)
    have hQ_sq : ‖euclideanLin Q (csdGrad A c m x₀ (k + 1))‖ ^ 2 ≤
        M ^ 2 * ‖euclideanLin Q (csdGrad A c m x₀ k)‖ ^ 2 := by
      rw [hQ_step, norm_smul, Real.norm_eq_abs, mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) habsQ 2) (sq_nonneg _)
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM_nn (norm_nonneg _))).mp ?_
    rw [h.norm_sq_eq_add_proj_sq (csdGrad A c m x₀ (k + 1)), mul_pow,
      h.norm_sq_eq_add_proj_sq (csdGrad A c m x₀ k)]
    linarith

private theorem norm_csdGrad_add_le (h : IsTwoSpectrumDecomp A P Q a b) (k i : ℕ) :
    ‖csdGrad A c m x₀ (k + i)‖ ≤ max 1 ((b - a) / a) ^ i * ‖csdGrad A c m x₀ k‖ := by
  induction i with
  | zero => simp
  | succ i ih =>
      have hM_nn : 0 ≤ max 1 ((b - a) / a) := le_trans zero_le_one (le_max_left _ _)
      rw [← Nat.add_assoc, pow_succ', mul_assoc]
      exact (norm_csdGrad_succ_le h (k + i)).trans (mul_le_mul_of_nonneg_left ih hM_nn)

/-- Intra-cycle gradient bound `‖g_k‖ ≤ (max 1 ((b - a) / a)) ^ m * ‖g_{m * (k / m)}‖`. -/
theorem norm_csdGrad_le_cycle_boundary (h : IsTwoSpectrumDecomp A P Q a b) (hm : 1 ≤ m) (k : ℕ) :
    ‖csdGrad A c m x₀ k‖ ≤ max 1 ((b - a) / a) ^ m * ‖csdGrad A c m x₀ (m * (k / m))‖ := by
  have hpow : max 1 ((b - a) / a) ^ (k % m) ≤ max 1 ((b - a) / a) ^ m :=
    pow_le_pow_right₀ (le_max_left 1 _) (Nat.mod_lt k hm).le
  calc ‖csdGrad A c m x₀ k‖ = ‖csdGrad A c m x₀ (m * (k / m) + k % m)‖ := by rw [Nat.div_add_mod]
    _ ≤ max 1 ((b - a) / a) ^ (k % m) * ‖csdGrad A c m x₀ (m * (k / m))‖ :=
          norm_csdGrad_add_le h (m * (k / m)) (k % m)
    _ ≤ max 1 ((b - a) / a) ^ m * ‖csdGrad A c m x₀ (m * (k / m))‖ :=
          mul_le_mul_of_nonneg_right hpow (norm_nonneg _)

private theorem sq_natCast_le_geom_sum {ν : ℝ} (hν : 3 ≤ ν) (ℓ : ℕ) :
    (ℓ : ℝ) ^ 2 ≤ (ν ^ ℓ - 1) / (ν - 1) := by
  have hν1 : 0 < ν - 1 := by linarith
  induction ℓ with
  | zero => simp
  | succ ℓ ih =>
      rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ_pos
      · simp [div_self hν1.ne']
      · have hℓ_ge : (1 : ℝ) ≤ (ℓ : ℝ) := Nat.one_le_cast.mpr hℓ_pos
        have hstep : (ν ^ (ℓ + 1) - 1) / (ν - 1) = ν * ((ν ^ ℓ - 1) / (ν - 1)) + 1 := by
          rw [pow_succ']; field_simp [hν1.ne']; ring
        rw [hstep, Nat.cast_add, Nat.cast_one]
        nlinarith [le_trans (sq_nonneg _) ih]

/-- Full-sequence $R$-superlinear convergence of `csdGrad` to `0` for `2 ≤ m` whenever both initial
spectral blocks are nonzero and unequal in norm. -/
theorem convergesRSuperlinearlyTo_csdGrad_of_norm_ne (h : IsTwoSpectrumDecomp A P Q a b)
    (hm : 2 ≤ m) (hu0 : euclideanLin P (quadGrad A c x₀) ≠ 0)
    (hv0 : euclideanLin Q (quadGrad A c x₀) ≠ 0)
    (hne : ‖euclideanLin P (quadGrad A c x₀)‖ ≠ ‖euclideanLin Q (quadGrad A c x₀)‖) :
    ConvergesRSuperlinearlyTo (csdGrad A c m x₀) 0 := by
  rw [convergesRSuperlinearlyTo_iff_forall_eventually_le_pow]
  intro r hr
  obtain ⟨hs₀, hν, hsuper⟩ := csdGrad_cycle_norm_le_superexp h hm hu0 hv0 hne
  set s₀ : ℝ := |Real.log (csdCycleRatio P Q A c m x₀ 0)|
  set ν : ℝ := 2 * (m : ℝ) - 1
  have hm1 : 1 ≤ m := by omega
  let K : ℝ := max 1 (max 1 ((b - a) / a) ^ m * ‖quadGrad A c x₀‖)
  let C₁ : ℝ := max 1 (csdSuperexpConst a b m)
  let r' : ℝ := min r (1 / 2)
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hK_log_nn : 0 ≤ Real.log K := Real.log_nonneg (le_max_left _ _)
  have hC₁_pos : 0 < C₁ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hr'_pos : 0 < r' := lt_min hr (by norm_num)
  have hr'_log_neg : Real.log r' ≤ 0 :=
    Real.log_nonpos hr'_pos.le (lt_of_le_of_lt (min_le_right _ _) (by norm_num)).le
  let B : ℝ := Real.log C₁ - 2 * (m : ℝ) * Real.log r'
  obtain ⟨L, hL⟩ := exists_nat_gt ((Real.log K + |B|) / s₀ + 1)
  refine eventually_atTop.mpr ⟨m * max L 1, fun k hk ↦ ?_⟩
  let ℓ : ℕ := k / m
  have hℓ_ge_max : max L 1 ≤ ℓ := (Nat.le_div_iff_mul_le hm1).mpr (by rwa [Nat.mul_comm])
  have hℓ1 : 1 ≤ ℓ := (le_max_right L 1).trans hℓ_ge_max
  have hℓ_ge_one : (1 : ℝ) ≤ (ℓ : ℝ) := Nat.one_le_cast.mpr hℓ1
  have hL_lt_ℓ : (Real.log K + |B|) / s₀ + 1 < (ℓ : ℝ) :=
    lt_of_lt_of_le hL (Nat.cast_le.mpr ((le_max_left L 1).trans hℓ_ge_max))
  have hk_le : (k : ℝ) ≤ 2 * (m : ℝ) * (ℓ : ℝ) := by
    have hnat : k ≤ 2 * m * ℓ := by
      calc k = m * ℓ + k % m := (Nat.div_add_mod k m).symm
        _ ≤ m * ℓ + m := Nat.add_le_add_left (Nat.mod_lt k hm1).le _
        _ ≤ m * ℓ + m * ℓ := Nat.add_le_add_left (Nat.le_mul_of_pos_right m hℓ1) _
        _ = 2 * m * ℓ := by ring
    exact_mod_cast hnat
  have hquad_ineq :
      Real.log K + (ℓ : ℝ) * Real.log C₁ - s₀ * (ℓ : ℝ) ^ 2 ≤ (k : ℝ) * Real.log r' := by
    have hmul_s₀ : Real.log K + |B| + s₀ < s₀ * (ℓ : ℝ) := by
      have h' := (div_lt_iff₀ hs₀).mp (by linarith : (Real.log K + |B|) / s₀ < (ℓ : ℝ) - 1)
      linarith
    have hstep1 : Real.log K + (ℓ : ℝ) * B ≤ s₀ * (ℓ : ℝ) ^ 2 := by
      nlinarith [hK_log_nn, le_abs_self B, abs_nonneg B]
    have hstep2 : 2 * (m : ℝ) * (ℓ : ℝ) * Real.log r' ≤ (k : ℝ) * Real.log r' :=
      mul_le_mul_of_nonpos_right hk_le hr'_log_neg
    dsimp [B] at hstep1; linarith
  have hC_pow : csdSuperexpConst a b m ^ ℓ ≤ Real.exp ((ℓ : ℝ) * Real.log C₁) := by
    calc csdSuperexpConst a b m ^ ℓ
        ≤ C₁ ^ ℓ := pow_le_pow_left₀ (csdSuperexpConst_pos h.ha_pos h.hab m).le
          (le_max_right _ _) ℓ
      _ = Real.exp ((ℓ : ℝ) * Real.log C₁) := by symm; rw [Real.exp_nat_mul, Real.exp_log hC₁_pos]
  have hexp_mono :
      Real.exp (-s₀ * ((ν ^ ℓ - 1) / (ν - 1))) ≤ Real.exp (-s₀ * (ℓ : ℝ) ^ 2) :=
    Real.exp_le_exp.mpr (by nlinarith [sq_natCast_le_geom_sum hν ℓ])
  have hexp_comb : K * Real.exp ((ℓ : ℝ) * Real.log C₁) * Real.exp (-s₀ * (ℓ : ℝ) ^ 2) =
      Real.exp (Real.log K + (ℓ : ℝ) * Real.log C₁ - s₀ * (ℓ : ℝ) ^ 2) := by
    rw [sub_eq_add_neg, neg_mul, Real.exp_add, Real.exp_add, Real.exp_log hK_pos]
  rw [dist_zero_right]
  calc ‖csdGrad A c m x₀ k‖
      ≤ max 1 ((b - a) / a) ^ m * ‖csdGrad A c m x₀ (m * ℓ)‖ :=
          norm_csdGrad_le_cycle_boundary h hm1 k
    _ ≤ (max 1 ((b - a) / a) ^ m * ‖quadGrad A c x₀‖) *
          csdSuperexpConst a b m ^ ℓ * Real.exp (-s₀ * ((ν ^ ℓ - 1) / (ν - 1))) :=
          (mul_le_mul_of_nonneg_left (hsuper ℓ)
            (pow_nonneg (le_trans zero_le_one (le_max_left _ _)) _)).trans_eq (by ring)
    _ ≤ K * Real.exp ((ℓ : ℝ) * Real.log C₁) * Real.exp (-s₀ * (ℓ : ℝ) ^ 2) :=
          mul_le_mul
            (mul_le_mul (le_max_right _ _) hC_pow
              (pow_nonneg (csdSuperexpConst_pos h.ha_pos h.hab m).le ℓ) hK_pos.le)
            hexp_mono (Real.exp_pos _).le (mul_pos hK_pos (Real.exp_pos _)).le
    _ = Real.exp (Real.log K + (ℓ : ℝ) * Real.log C₁ - s₀ * (ℓ : ℝ) ^ 2) := hexp_comb
    _ ≤ Real.exp ((k : ℝ) * Real.log r') := Real.exp_le_exp.mpr hquad_ineq
    _ = r' ^ k := by rw [Real.exp_nat_mul, Real.exp_log hr'_pos]
    _ ≤ r ^ k := pow_le_pow_left₀ hr'_pos.le (min_le_left _ _) k

/-- Full-sequence $R$-superlinear convergence of `csdError` to `0` (`2 ≤ m`, `‖P g₀‖ ≠ ‖Q g₀‖`). -/
theorem convergesRSuperlinearlyTo_csdError_of_norm_ne (h : IsTwoSpectrumDecomp A P Q a b)
    (hm : 2 ≤ m) (hu0 : euclideanLin P (quadGrad A c x₀) ≠ 0)
    (hv0 : euclideanLin Q (quadGrad A c x₀) ≠ 0)
    (hne : ‖euclideanLin P (quadGrad A c x₀)‖ ≠ ‖euclideanLin Q (quadGrad A c x₀)‖) :
    ConvergesRSuperlinearlyTo (csdError A c m x₀) 0 :=
  convergesRSuperlinearlyTo_csdError_iff.mpr
    ((convergesRSuperlinearlyTo_csdGrad_iff h).mp
      (convergesRSuperlinearlyTo_csdGrad_of_norm_ne h hm hu0 hv0 hne))

/-- Full-sequence $R$-superlinear convergence of `cyclicSteepestDescent` to `quadMinimizer` for
`2 ≤ m` whenever both initial spectral blocks are nonzero and unequal in norm. -/
theorem convergesRSuperlinearlyTo_of_norm_ne (h : IsTwoSpectrumDecomp A P Q a b) (hm : 2 ≤ m)
    (hu0 : euclideanLin P (quadGrad A c x₀) ≠ 0) (hv0 : euclideanLin Q (quadGrad A c x₀) ≠ 0)
    (hne : ‖euclideanLin P (quadGrad A c x₀)‖ ≠ ‖euclideanLin Q (quadGrad A c x₀)‖) :
    ConvergesRSuperlinearlyTo (cyclicSteepestDescent A c m x₀) (quadMinimizer A c) :=
  (convergesRSuperlinearlyTo_csdGrad_iff h).mp
    (convergesRSuperlinearlyTo_csdGrad_of_norm_ne h hm hu0 hv0 hne)

end UnequalNormSuperexponential

section ExceptionalConeAndClassification

section ConeBasic

variable {ι : Type*} [Fintype ι]

/-- Exceptional cone `{g | ‖P g‖ = ‖Q g‖ ∧ 0 < ‖Q g‖}` of equal-norm nonzero spectral gradients. -/
def exceptionalGradCone (P Q : Matrix ι ι ℝ) : Set (EuclideanSpace ℝ ι) :=
  {g | ‖euclideanLin P g‖ = ‖euclideanLin Q g‖ ∧ 0 < ‖euclideanLin Q g‖}
theorem exceptionalGradCone_def (P Q : Matrix ι ι ℝ) :
    exceptionalGradCone P Q =
      {g | ‖euclideanLin P g‖ = ‖euclideanLin Q g‖ ∧ 0 < ‖euclideanLin Q g‖} := rfl

@[simp, grind =] theorem mem_exceptionalGradCone_iff {P Q : Matrix ι ι ℝ}
    {g : EuclideanSpace ℝ ι} :
    g ∈ exceptionalGradCone P Q ↔
      ‖euclideanLin P g‖ = ‖euclideanLin Q g‖ ∧ 0 < ‖euclideanLin Q g‖ := Iff.rfl

/-- Characterization of `exceptionalGradCone P Q` by equal norm and nonvanishing of both blocks. -/
theorem mem_exceptionalGradCone_iff_ne_zero {P Q : Matrix ι ι ℝ} {g : EuclideanSpace ℝ ι} :
    g ∈ exceptionalGradCone P Q ↔
      ‖euclideanLin P g‖ = ‖euclideanLin Q g‖ ∧
        euclideanLin P g ≠ 0 ∧ euclideanLin Q g ≠ 0 :=
  ⟨fun ⟨heq, hpos⟩ ↦ ⟨heq, norm_pos_iff.mp (heq ▸ hpos), norm_pos_iff.mp hpos⟩,
    fun ⟨heq, _, hv⟩ ↦ ⟨heq, norm_pos_iff.mpr hv⟩⟩

/-- Positive ray invariance of `exceptionalGradCone P Q`. -/
theorem smul_mem_exceptionalGradCone {P Q : Matrix ι ι ℝ} {t : ℝ} (ht : 0 < t)
    {g : EuclideanSpace ℝ ι} (hg : g ∈ exceptionalGradCone P Q) :
    t • g ∈ exceptionalGradCone P Q := by
  obtain ⟨heq, hpos⟩ := hg
  refine ⟨?_, ?_⟩
  · rw [map_smul, map_smul, norm_smul, norm_smul, Real.norm_of_nonneg ht.le, heq]
  · rw [map_smul, norm_smul, Real.norm_of_nonneg ht.le]; exact mul_pos ht hpos

private noncomputable def euclidCoordCLM (i : ι) : EuclideanSpace ℝ ι →L[ℝ] ℝ :=
  ({ toFun := fun v ↦ v.ofLp i
     map_add' := fun _ _ ↦ rfl
     map_smul' := fun _ _ ↦ rfl } : EuclideanSpace ℝ ι →ₗ[ℝ] ℝ).toContinuousLinearMap

private theorem norm_euclideanLin_sq_eq_sum (M : Matrix ι ι ℝ) (g : EuclideanSpace ℝ ι) :
    ‖euclideanLin M g‖ ^ 2 =
      ∑ i : ι, ((euclidCoordCLM i).comp (euclideanLin M).toContinuousLinearMap g) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_dotProduct_ofLp]; simp only [dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change (euclideanLin M g).ofLp i * (euclideanLin M g).ofLp i = ((euclideanLin M g).ofLp i) ^ 2
  ring

private theorem analyticOnNhd_norm_proj_sq_sub (P Q : Matrix ι ι ℝ) :
    AnalyticOnNhd ℝ
      (fun g : EuclideanSpace ℝ ι ↦ ‖euclideanLin P g‖ ^ 2 - ‖euclideanLin Q g‖ ^ 2) Set.univ := by
  intro g _
  have hfun : (fun w : EuclideanSpace ℝ ι ↦ ‖euclideanLin P w‖ ^ 2 - ‖euclideanLin Q w‖ ^ 2) =
      fun w ↦
        (∑ i : ι, ((euclidCoordCLM i).comp (euclideanLin P).toContinuousLinearMap w) ^ 2) -
          (∑ i : ι, ((euclidCoordCLM i).comp (euclideanLin Q).toContinuousLinearMap w) ^ 2) := by
    ext w; rw [norm_euclideanLin_sq_eq_sum P w, norm_euclideanLin_sq_eq_sum Q w]
  rw [hfun]
  exact (Finset.univ.analyticAt_fun_sum fun i _ ↦
      (((euclidCoordCLM i).comp (euclideanLin P).toContinuousLinearMap).analyticAt g).pow 2).sub
    (Finset.univ.analyticAt_fun_sum fun i _ ↦
      (((euclidCoordCLM i).comp (euclideanLin Q).toContinuousLinearMap).analyticAt g).pow 2)

end ConeBasic

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {A P Q : Matrix ι ι ℝ} {a b : ℝ}

/-- Nonemptiness of `exceptionalGradCone P Q` for every two-spectrum Hessian. -/
theorem exceptionalGradCone_nonempty (h : IsTwoSpectrumDecomp A P Q a b) :
    (exceptionalGradCone P Q).Nonempty := by
  obtain ⟨x, hx⟩ :=
    (matrix_rank_ne_zero_iff_exists_euclideanLin_ne_zero (P := P)).mp h.rank_P_ne_zero
  obtain ⟨y, hy⟩ :=
    (matrix_rank_ne_zero_iff_exists_euclideanLin_ne_zero (P := Q)).mp h.rank_Q_ne_zero
  let u : EuclideanSpace ℝ ι := ‖euclideanLin P x‖⁻¹ • euclideanLin P x
  let v : EuclideanSpace ℝ ι := ‖euclideanLin Q y‖⁻¹ • euclideanLin Q y
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  have hv_norm : ‖v‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]
  have hPu : euclideanLin P u = u := by dsimp [u]; rw [map_smul, h.hP.euclideanLin_idem]
  have hPv : euclideanLin P v = 0 := by dsimp [v]; rw [map_smul, h.euclideanLin_P_Q, smul_zero]
  have hQu : euclideanLin Q u = 0 := by dsimp [u]; rw [map_smul, h.euclideanLin_Q_P, smul_zero]
  have hQv : euclideanLin Q v = v := by dsimp [v]; rw [map_smul, h.hQ.euclideanLin_idem]
  refine ⟨u + v, ?_, ?_⟩
  · rw [map_add, map_add, hPu, hPv, hQu, hQv, add_zero, zero_add, hu_norm, hv_norm]
  · rw [map_add, hQu, hQv, zero_add, hv_norm]; exact zero_lt_one

/-- Quadratic-form representation `‖P g‖² - ‖Q g‖² = ⟨g, (P - Q) g⟩`. -/
theorem norm_proj_sq_sub_eq_inner (h : IsTwoSpectrumDecomp A P Q a b) (g : EuclideanSpace ℝ ι) :
    ‖euclideanLin P g‖ ^ 2 - ‖euclideanLin Q g‖ ^ 2 = inner ℝ g (euclideanLin (P - Q) g) := by
  rw [euclideanLin_sub, LinearMap.sub_apply, inner_sub_right, h.hP.inner_euclideanLin_eq_norm_sq,
    h.hQ.inner_euclideanLin_eq_norm_sq]

private theorem exists_norm_proj_sq_sub_ne_zero (h : IsTwoSpectrumDecomp A P Q a b) :
    ∃ v : EuclideanSpace ℝ ι, ‖euclideanLin P v‖ ^ 2 - ‖euclideanLin Q v‖ ^ 2 ≠ 0 := by
  obtain ⟨x, hx⟩ :=
    (matrix_rank_ne_zero_iff_exists_euclideanLin_ne_zero (P := P)).mp h.rank_P_ne_zero
  refine ⟨euclideanLin P x, ?_⟩
  rw [h.hP.euclideanLin_idem, h.euclideanLin_Q_P, norm_zero]
  have hpos : 0 < ‖euclideanLin P x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
  linarith

/-- The exceptional gradient cone `exceptionalGradCone P Q` has Lebesgue measure zero. -/
theorem volume_exceptionalGradCone_eq_zero (h : IsTwoSpectrumDecomp A P Q a b) :
    (volume : Measure (EuclideanSpace ℝ ι)) (exceptionalGradCone P Q) = 0 := by
  let f : EuclideanSpace ℝ ι → ℝ := fun g ↦ ‖euclideanLin P g‖ ^ 2 - ‖euclideanLin Q g‖ ^ 2
  obtain ⟨v, hv⟩ := exists_norm_proj_sq_sub_ne_zero h
  have hnull : (volume : Measure (EuclideanSpace ℝ ι)) {g ∈ Set.univ | f g = 0} = 0 :=
    (analyticOnNhd_norm_proj_sq_sub P Q).measure_setOf_eq_zero isPreconnected_univ
      ⟨v, Set.mem_univ v, hv⟩
  have hsub : exceptionalGradCone P Q ⊆ {g ∈ Set.univ | f g = 0} :=
    fun g hg ↦ And.intro (Set.mem_univ g) (by dsimp [f]; rw [hg.1, sub_self])
  exact measure_mono_null hsub hnull

/-- The exceptional gradient cone `exceptionalGradCone P Q` has empty topological interior. -/
theorem interior_exceptionalGradCone_eq_empty (h : IsTwoSpectrumDecomp A P Q a b) :
    interior (exceptionalGradCone P Q) = ∅ := by
  let f : EuclideanSpace ℝ ι → ℝ := fun g ↦ ‖euclideanLin P g‖ ^ 2 - ‖euclideanLin Q g‖ ^ 2
  obtain ⟨v, hv⟩ := exists_norm_proj_sq_sub_ne_zero h
  have hint : interior {g ∈ Set.univ | f g = 0} = ∅ :=
    (analyticOnNhd_norm_proj_sq_sub P Q).interior_setOf_eq_zero_eq_empty isPreconnected_univ
      ⟨v, Set.mem_univ v, hv⟩
  have hsub : exceptionalGradCone P Q ⊆ {g ∈ Set.univ | f g = 0} :=
    fun g hg ↦ And.intro (Set.mem_univ g) (by dsimp [f]; rw [hg.1, sub_self])
  exact Set.eq_empty_of_subset (interior_mono hsub) hint

/-- The exceptional set `{e₀ | A e₀ ∈ exceptionalGradCone P Q}` of initial error vectors has
Lebesgue measure zero. -/
theorem volume_exceptionalErrorSet_eq_zero (h : IsTwoSpectrumDecomp A P Q a b) :
    (volume : Measure (EuclideanSpace ℝ ι))
      {e₀ : EuclideanSpace ℝ ι | euclideanLin A e₀ ∈ exceptionalGradCone P Q} = 0 := by
  let f : EuclideanSpace ℝ ι → ℝ := fun g ↦ ‖euclideanLin P g‖ ^ 2 - ‖euclideanLin Q g‖ ^ 2
  let φ : EuclideanSpace ℝ ι → ℝ := fun e₀ ↦ f (euclideanLin A e₀)
  have hφ_an : AnalyticOnNhd ℝ φ Set.univ := fun e₀ _ ↦
    (analyticOnNhd_norm_proj_sq_sub P Q (euclideanLin A e₀) (Set.mem_univ _)).comp
      ((euclideanLin A).toContinuousLinearMap.analyticAt e₀)
  obtain ⟨v, hv⟩ := exists_norm_proj_sq_sub_ne_zero h
  have hφ_ne : ∃ e₀ ∈ (Set.univ : Set (EuclideanSpace ℝ ι)), φ e₀ ≠ 0 :=
    ⟨euclideanLin A⁻¹ v, Set.mem_univ _, by
      dsimp [φ]; rwa [euclideanLin_euclideanLin_inv_of_posDef h.posDef v]⟩
  have hnull : (volume : Measure (EuclideanSpace ℝ ι)) {e₀ ∈ Set.univ | φ e₀ = 0} = 0 :=
    hφ_an.measure_setOf_eq_zero isPreconnected_univ hφ_ne
  have hsub : {e₀ : EuclideanSpace ℝ ι | euclideanLin A e₀ ∈ exceptionalGradCone P Q} ⊆
      {e₀ ∈ Set.univ | φ e₀ = 0} :=
    fun e₀ he₀ ↦ And.intro (Set.mem_univ e₀) (by dsimp [φ, f]; rw [he₀.1, sub_self])
  exact measure_mono_null hsub hnull

/-- The set `{x₀ | quadGrad A c x₀ ∈ exceptionalGradCone P Q}` of exceptional initial points has
Lebesgue measure zero. -/
theorem volume_exceptionalInitSet_eq_zero (h : IsTwoSpectrumDecomp A P Q a b)
    (c : EuclideanSpace ℝ ι) :
    (volume : Measure (EuclideanSpace ℝ ι))
      {x₀ : EuclideanSpace ℝ ι | quadGrad A c x₀ ∈ exceptionalGradCone P Q} = 0 := by
  let f : EuclideanSpace ℝ ι → ℝ := fun g ↦ ‖euclideanLin P g‖ ^ 2 - ‖euclideanLin Q g‖ ^ 2
  let ψ : EuclideanSpace ℝ ι → ℝ := fun x₀ ↦ f (quadGrad A c x₀)
  have hψ_an : AnalyticOnNhd ℝ ψ Set.univ := fun x₀ _ ↦ by
    have hfun : quadGrad A c = fun y ↦ (euclideanLin A).toContinuousLinearMap y - c := rfl
    have hg_an : AnalyticAt ℝ (quadGrad A c) x₀ := by
      rw [hfun]; exact ((euclideanLin A).toContinuousLinearMap.analyticAt x₀).sub analyticAt_const
    exact (analyticOnNhd_norm_proj_sq_sub P Q (quadGrad A c x₀) (Set.mem_univ _)).comp hg_an
  obtain ⟨v, hv⟩ := exists_norm_proj_sq_sub_ne_zero h
  have hψ_ne : ∃ x₀ ∈ (Set.univ : Set (EuclideanSpace ℝ ι)), ψ x₀ ≠ 0 :=
    ⟨euclideanLin A⁻¹ (v + c), Set.mem_univ _, by
      dsimp [ψ]
      rwa [quadGrad_def, euclideanLin_euclideanLin_inv_of_posDef h.posDef (v + c),
        add_sub_cancel_right]⟩
  have hnull : (volume : Measure (EuclideanSpace ℝ ι)) {x₀ ∈ Set.univ | ψ x₀ = 0} = 0 :=
    hψ_an.measure_setOf_eq_zero isPreconnected_univ hψ_ne
  have hsub : {x₀ : EuclideanSpace ℝ ι | quadGrad A c x₀ ∈ exceptionalGradCone P Q} ⊆
      {x₀ ∈ Set.univ | ψ x₀ = 0} :=
    fun x₀ hx₀ ↦ And.intro (Set.mem_univ x₀) (by dsimp [ψ, f]; rw [hx₀.1, sub_self])
  exact measure_mono_null hsub hnull

/-- Exact characterization of non-$R$-superlinear initializations for `2 ≤ m`: CSD fails to
converge $R$-superlinearly to `quadMinimizer A c` if and only if `quadGrad A c x₀` lies in
`exceptionalGradCone P Q`. -/
theorem not_convergesRSuperlinearlyTo_iff_mem_exceptionalGradCone
    (h : IsTwoSpectrumDecomp A P Q a b) {c : EuclideanSpace ℝ ι} {m : ℕ} (hm : 2 ≤ m)
    {x₀ : EuclideanSpace ℝ ι} :
    ¬ ConvergesRSuperlinearlyTo (cyclicSteepestDescent A c m x₀) (quadMinimizer A c) ↔
      quadGrad A c x₀ ∈ exceptionalGradCone P Q := by
  rw [mem_exceptionalGradCone_iff_ne_zero]
  refine ⟨fun hnot ↦ ?_, fun ⟨heq, hu0, hv0⟩ ↦
    not_convergesRSuperlinearlyTo_of_norm_eq h (by omega) hu0 hv0 heq⟩
  have hu0 : euclideanLin P (quadGrad A c x₀) ≠ 0 :=
    fun hu ↦ hnot (convergesRSuperlinearlyTo_of_single_block h m (Or.inl hu))
  have hv0 : euclideanLin Q (quadGrad A c x₀) ≠ 0 :=
    fun hv ↦ hnot (convergesRSuperlinearlyTo_of_single_block h m (Or.inr hv))
  refine ⟨?_, hu0, hv0⟩
  by_contra hne
  exact hnot (convergesRSuperlinearlyTo_of_norm_ne h hm hu0 hv0 hne)

/-- Exact characterization of nonterminating non-$R$-superlinear CSD orbits for `2 ≤ m`. -/
theorem nonterminating_and_not_convergesRSuperlinearlyTo_iff
    (h : IsTwoSpectrumDecomp A P Q a b) {c : EuclideanSpace ℝ ι} {m : ℕ} (hm : 2 ≤ m)
    {x₀ : EuclideanSpace ℝ ι} :
    ((∀ k : ℕ, cyclicSteepestDescent A c m x₀ k ≠ quadMinimizer A c) ∧
        ¬ ConvergesRSuperlinearlyTo (cyclicSteepestDescent A c m x₀) (quadMinimizer A c)) ↔
      quadGrad A c x₀ ∈ exceptionalGradCone P Q := by
  refine ⟨fun ⟨_, hnot⟩ ↦ (not_convergesRSuperlinearlyTo_iff_mem_exceptionalGradCone h hm).mp hnot,
    fun hmem ↦ ?_⟩
  obtain ⟨heq, hu0, hv0⟩ := mem_exceptionalGradCone_iff_ne_zero.mp hmem
  exact ⟨cyclicSteepestDescent_ne_quadMinimizer_of_mixed h (by omega) hu0 hv0,
    not_convergesRSuperlinearlyTo_of_norm_eq h (by omega) hu0 hv0 heq⟩

/-- For `2 ≤ m`, the set of initial points `x₀` from which CSD fails to converge $R$-superlinearly
to `quadMinimizer A c` has Lebesgue measure zero. -/
theorem volume_nonRSuperlinearInitSet_eq_zero (h : IsTwoSpectrumDecomp A P Q a b)
    (c : EuclideanSpace ℝ ι) {m : ℕ} (hm : 2 ≤ m) :
    (volume : Measure (EuclideanSpace ℝ ι))
      {x₀ : EuclideanSpace ℝ ι |
        ¬ ConvergesRSuperlinearlyTo (cyclicSteepestDescent A c m x₀) (quadMinimizer A c)} = 0 := by
  have hset : {x₀ : EuclideanSpace ℝ ι |
      ¬ ConvergesRSuperlinearlyTo (cyclicSteepestDescent A c m x₀) (quadMinimizer A c)} =
      {x₀ : EuclideanSpace ℝ ι | quadGrad A c x₀ ∈ exceptionalGradCone P Q} :=
    Set.ext fun _ ↦ not_convergesRSuperlinearlyTo_iff_mem_exceptionalGradCone h hm
  rw [hset]; exact volume_exceptionalInitSet_eq_zero h c

/-- Almost-everywhere $R$-superlinear convergence of CSD (`2 ≤ m`) on any two-spectrum quadratic. -/
theorem ae_convergesRSuperlinearlyTo (h : IsTwoSpectrumDecomp A P Q a b)
    (c : EuclideanSpace ℝ ι) {m : ℕ} (hm : 2 ≤ m) :
    ∀ᵐ x₀ ∂(volume : Measure (EuclideanSpace ℝ ι)),
      ConvergesRSuperlinearlyTo (cyclicSteepestDescent A c m x₀) (quadMinimizer A c) := by
  rw [ae_iff]; simpa using volume_nonRSuperlinearInitSet_eq_zero h c hm

/-- Exhaustive convergence classification for cyclic steepest descent (`2 ≤ m`) on a strictly
convex quadratic with two-spectrum Hessian decomposition `A = a • P + b • Q`. -/
theorem thm_two_spectrum_classification (h : IsTwoSpectrumDecomp A P Q a b)
    (c : EuclideanSpace ℝ ι) {m : ℕ} (hm : 2 ≤ m) :
    (∀ x₀ : EuclideanSpace ℝ ι, quadGrad A c x₀ = 0 →
      x₀ = quadMinimizer A c ∧ ∀ k : ℕ, cyclicSteepestDescent A c m x₀ k = quadMinimizer A c) ∧
    (∀ x₀ : EuclideanSpace ℝ ι, quadGrad A c x₀ ≠ 0 →
      (let g₀ := quadGrad A c x₀
       let C₁ := euclideanLin P g₀ = 0 ∨ euclideanLin Q g₀ = 0
       let C₂ := euclideanLin P g₀ ≠ 0 ∧ euclideanLin Q g₀ ≠ 0 ∧
         ‖euclideanLin P g₀‖ = ‖euclideanLin Q g₀‖
       let C₃ := euclideanLin P g₀ ≠ 0 ∧ euclideanLin Q g₀ ≠ 0 ∧
         ‖euclideanLin P g₀‖ ≠ ‖euclideanLin Q g₀‖
       (C₁ ∨ C₂ ∨ C₃) ∧ ¬ (C₁ ∧ C₂) ∧ ¬ (C₁ ∧ C₃) ∧ ¬ (C₂ ∧ C₃))) ∧
    (∀ x₀ : EuclideanSpace ℝ ι, quadGrad A c x₀ ≠ 0 →
      (euclideanLin P (quadGrad A c x₀) = 0 ∨ euclideanLin Q (quadGrad A c x₀) = 0) →
      x₀ ≠ quadMinimizer A c ∧
        ∀ k : ℕ, 1 ≤ k → cyclicSteepestDescent A c m x₀ k = quadMinimizer A c) ∧
    ((0 < (b - a) / (b + a) ∧ (b - a) / (b + a) < 1) ∧
      ∀ x₀ : EuclideanSpace ℝ ι,
        euclideanLin P (quadGrad A c x₀) ≠ 0 → euclideanLin Q (quadGrad A c x₀) ≠ 0 →
        ‖euclideanLin P (quadGrad A c x₀)‖ = ‖euclideanLin Q (quadGrad A c x₀)‖ →
        (∀ k : ℕ, csdStepsize A c m x₀ k = 2 / (a + b)) ∧
        (∀ k : ℕ, ‖csdError A c m x₀ (k + 1)‖ = ((b - a) / (b + a)) * ‖csdError A c m x₀ k‖) ∧
        (∀ k : ℕ, cyclicSteepestDescent A c m x₀ k ≠ quadMinimizer A c) ∧
        ConvergesRLinearlyWithFactor (cyclicSteepestDescent A c m x₀) (quadMinimizer A c)
          ((b - a) / (b + a)) ∧
        ConvergesStrictlyRLinearlyTo (cyclicSteepestDescent A c m x₀) (quadMinimizer A c) ∧
        ¬ ConvergesRSuperlinearlyTo (cyclicSteepestDescent A c m x₀) (quadMinimizer A c)) ∧
    (∀ x₀ : EuclideanSpace ℝ ι,
      euclideanLin P (quadGrad A c x₀) ≠ 0 → euclideanLin Q (quadGrad A c x₀) ≠ 0 →
      ‖euclideanLin P (quadGrad A c x₀)‖ ≠ ‖euclideanLin Q (quadGrad A c x₀)‖ →
      ConvergesRSuperlinearlyTo (cyclicSteepestDescent A c m x₀) (quadMinimizer A c)) ∧
    (∀ x₀ : EuclideanSpace ℝ ι,
      ((∀ k : ℕ, cyclicSteepestDescent A c m x₀ k ≠ quadMinimizer A c) ∧
        ¬ ConvergesRSuperlinearlyTo (cyclicSteepestDescent A c m x₀) (quadMinimizer A c)) ↔
      quadGrad A c x₀ ∈ exceptionalGradCone P Q) ∧
    (∀ x₀ : EuclideanSpace ℝ ι,
      ¬ ConvergesRSuperlinearlyTo (cyclicSteepestDescent A c m x₀) (quadMinimizer A c) ↔
      quadGrad A c x₀ ∈ exceptionalGradCone P Q) ∧
    (volume : Measure (EuclideanSpace ℝ ι)) (exceptionalGradCone P Q) = 0 ∧
    (volume : Measure (EuclideanSpace ℝ ι))
      {e₀ : EuclideanSpace ℝ ι | euclideanLin A e₀ ∈ exceptionalGradCone P Q} = 0 ∧
    (volume : Measure (EuclideanSpace ℝ ι))
      {x₀ : EuclideanSpace ℝ ι |
        ¬ ConvergesRSuperlinearlyTo (cyclicSteepestDescent A c m x₀) (quadMinimizer A c)} = 0 := by
  have hm1 : 1 ≤ m := by omega
  refine ⟨fun x₀ hg0 ↦ ⟨eq_quadMinimizer_of_stationary h hg0,
      cyclicSteepestDescent_eq_quadMinimizer_of_stationary h hg0 m⟩,
    ?_, fun x₀ hg0 hsingle ↦ ⟨fun hx ↦ hg0 ((quadGrad_eq_zero_iff_of_posDef h.posDef).mpr hx),
      fun k hk ↦ cyclicSteepestDescent_eq_quadMinimizer_of_single_block h m hsingle hk⟩,
    ⟨equal_orbit_contraction_mem_Ioo h, fun x₀ hu0 hv0 heq ↦
      ⟨csdStepsize_eq_of_norm_eq h hm1 hu0 hv0 heq,
        norm_csdError_succ_of_norm_eq h hm1 hu0 hv0 heq,
        cyclicSteepestDescent_ne_quadMinimizer_of_mixed h hm1 hu0 hv0,
        convergesRLinearlyWithFactor_of_norm_eq h hm1 hu0 hv0 heq,
        convergesStrictlyRLinearlyTo_of_norm_eq h hm1 hu0 hv0 heq,
        not_convergesRSuperlinearlyTo_of_norm_eq h hm1 hu0 hv0 heq⟩⟩,
    fun _ hu0 hv0 hne ↦ convergesRSuperlinearlyTo_of_norm_ne h hm hu0 hv0 hne,
    fun _ ↦ nonterminating_and_not_convergesRSuperlinearlyTo_iff h hm,
    fun _ ↦ not_convergesRSuperlinearlyTo_iff_mem_exceptionalGradCone h hm,
    volume_exceptionalGradCone_eq_zero h, volume_exceptionalErrorSet_eq_zero h,
    volume_nonRSuperlinearInitSet_eq_zero h c hm⟩
  intro x₀ _; dsimp only
  refine ⟨?_, ?_, ?_, fun ⟨⟨_, _, heq⟩, _, _, hne⟩ ↦ hne heq⟩
  · by_cases hu : euclideanLin P (quadGrad A c x₀) = 0
    · exact Or.inl (Or.inl hu)
    · by_cases hv : euclideanLin Q (quadGrad A c x₀) = 0
      · exact Or.inl (Or.inr hv)
      · by_cases heq : ‖euclideanLin P (quadGrad A c x₀)‖ = ‖euclideanLin Q (quadGrad A c x₀)‖
        · exact Or.inr (Or.inl ⟨hu, hv, heq⟩)
        · exact Or.inr (Or.inr ⟨hu, hv, heq⟩)
  · rintro ⟨hu | hv, hu', hv', _⟩; exacts [hu' hu, hv' hv]
  · rintro ⟨hu | hv, hu', hv', _⟩; exacts [hu' hu, hv' hv]

/-- Eigenvalue-set formulation of the two-spectrum CSD classification via Lagrange projectors. -/
theorem thm_two_spectrum_classification_of_eigenvalues (hSymm : A.IsSymm) (ha : 0 < a)
    (hab : a < b) (hSpec : {μ : ℝ | Module.End.HasEigenvalue (euclideanLin A) μ} = {a, b})
    (c : EuclideanSpace ℝ ι) {m : ℕ} (hm : 2 ≤ m) :
    let P := lagrangeProjLow A a b
    let Q := lagrangeProjHigh A a b
    IsTwoSpectrumDecomp A P Q a b ∧
    (∀ x₀ : EuclideanSpace ℝ ι,
      ¬ ConvergesRSuperlinearlyTo (cyclicSteepestDescent A c m x₀) (quadMinimizer A c) ↔
        quadGrad A c x₀ ∈ exceptionalGradCone P Q) ∧
    (volume : Measure (EuclideanSpace ℝ ι)) (exceptionalGradCone P Q) = 0 ∧
    (volume : Measure (EuclideanSpace ℝ ι))
      {x₀ : EuclideanSpace ℝ ι |
        ¬ ConvergesRSuperlinearlyTo (cyclicSteepestDescent A c m x₀) (quadMinimizer A c)} = 0 := by
  intro P Q
  have h := isTwoSpectrumDecomp_of_two_eigenvalues hSymm ha hab hSpec
  exact ⟨h, fun _ ↦ not_convergesRSuperlinearlyTo_iff_mem_exceptionalGradCone h hm,
    volume_exceptionalGradCone_eq_zero h, volume_nonRSuperlinearInitSet_eq_zero h c hm⟩

end ExceptionalConeAndClassification

section OrdinarySteepestDescentContrast

/-- Exact two-update scalar contraction factor `(b - a)² r² / ((a r² + b) (b r² + a))` (`m = 1`). -/
noncomputable def steepestDescentTwoStepFactor (a b r : ℝ) : ℝ :=
  (b - a) ^ 2 * r ^ 2 / ((a * r ^ 2 + b) * (b * r ^ 2 + a))
theorem steepestDescentTwoStepFactor_def (a b r : ℝ) :
    steepestDescentTwoStepFactor a b r =
      (b - a) ^ 2 * r ^ 2 / ((a * r ^ 2 + b) * (b * r ^ 2 + a)) := rfl

/-- Invariance of `steepestDescentTwoStepFactor a b` under ratio inversion `r ↦ r⁻¹`. -/
theorem steepestDescentTwoStepFactor_inv (a b : ℝ) {r : ℝ} (hr : r ≠ 0) :
    steepestDescentTwoStepFactor a b r⁻¹ = steepestDescentTwoStepFactor a b r := by
  rw [steepestDescentTwoStepFactor_def, steepestDescentTwoStepFactor_def, inv_pow]
  have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr
  have hden : (a * (r ^ 2)⁻¹ + b) * (b * (r ^ 2)⁻¹ + a) =
      ((a * r ^ 2 + b) * (b * r ^ 2 + a)) / (r ^ 2 * r ^ 2) := by field_simp [hr2]; ring
  rw [hden]
  by_cases hp : (a * r ^ 2 + b) * (b * r ^ 2 + a) = 0
  · simp [hp]
  · field_simp [hr2, hp]

/-- Strict interior bounds `steepestDescentTwoStepFactor a b r ∈ (0, 1)` for `0 < a < b`,
`0 < r`. -/
theorem steepestDescentTwoStepFactor_mem_Ioo {a b r : ℝ} (ha : 0 < a) (hab : a < b) (hr : 0 < r) :
    steepestDescentTwoStepFactor a b r ∈ Set.Ioo 0 1 := by
  have hb : 0 < b := lt_trans ha hab
  have hnum : 0 < (b - a) ^ 2 * r ^ 2 :=
    mul_pos (sq_pos_of_pos (sub_pos.mpr hab)) (sq_pos_of_pos hr)
  have hden : 0 < (a * r ^ 2 + b) * (b * r ^ 2 + a) :=
    mul_pos (add_pos_of_nonneg_of_pos (mul_nonneg ha.le (sq_nonneg r)) hb)
      (add_pos_of_nonneg_of_pos (mul_nonneg hb.le (sq_nonneg r)) ha)
  rw [steepestDescentTwoStepFactor_def, Set.mem_Ioo, div_lt_one hden]
  have hgap : (a * r ^ 2 + b) * (b * r ^ 2 + a) - (b - a) ^ 2 * r ^ 2 =
      a * b * (r ^ 2 + 1) ^ 2 := by ring
  have hpos : 0 < a * b * (r ^ 2 + 1) ^ 2 :=
    mul_pos (mul_pos ha hb) (sq_pos_of_pos (add_pos_of_nonneg_of_pos (sq_nonneg r) zero_lt_one))
  exact ⟨div_pos hnum hden, by linarith⟩

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {A P Q : Matrix ι ι ℝ} {a b : ℝ} {c x₀ : EuclideanSpace ℝ ι}

/-- At cycle length `m = 1`, the spectral block ratio inverts at every step: `r_{ℓ+1} = r_ℓ⁻¹`. -/
theorem csdCycleRatio_one_succ (h : IsTwoSpectrumDecomp A P Q a b)
    (hu0 : euclideanLin P (quadGrad A c x₀) ≠ 0) (hv0 : euclideanLin Q (quadGrad A c x₀) ≠ 0)
    (ℓ : ℕ) :
    csdCycleRatio P Q A c 1 x₀ (ℓ + 1) = (csdCycleRatio P Q A c 1 x₀ ℓ)⁻¹ := by
  have hrec := csdCycleRatio_succ h zero_lt_one hu0 hv0 ℓ
  norm_num at hrec; exact hrec

private theorem steepestDescentTwoStepFactor_csdCycleRatio_one (h : IsTwoSpectrumDecomp A P Q a b)
    (hu0 : euclideanLin P (quadGrad A c x₀) ≠ 0) (hv0 : euclideanLin Q (quadGrad A c x₀) ≠ 0)
    (k : ℕ) :
    steepestDescentTwoStepFactor a b (csdCycleRatio P Q A c 1 x₀ k) =
      steepestDescentTwoStepFactor a b (blockRatio P Q (quadGrad A c x₀)) := by
  induction k with
  | zero => rw [csdCycleRatio_zero]
  | succ k ih =>
      have hr_ne := (csdCycleRatio_pos_of_mixed h zero_lt_one hu0 hv0 k).ne'
      rw [csdCycleRatio_one_succ h hu0 hv0 k, steepestDescentTwoStepFactor_inv a b hr_ne, ih]

/-- Exact two-step vector contraction `g_{k+2} = q • g_k` for ordinary steepest descent (`m = 1`)
from any mixed initialization. -/
theorem csdGrad_one_add_two (h : IsTwoSpectrumDecomp A P Q a b)
    (hu0 : euclideanLin P (quadGrad A c x₀) ≠ 0) (hv0 : euclideanLin Q (quadGrad A c x₀) ≠ 0)
    (k : ℕ) :
    let r₀ := blockRatio P Q (quadGrad A c x₀)
    let q := (b - a) ^ 2 * r₀ ^ 2 / ((a * r₀ ^ 2 + b) * (b * r₀ ^ 2 + a))
    csdGrad A c 1 x₀ (k + 2) = q • csdGrad A c 1 x₀ k := by
  intro r₀ q
  have hq_eq : q = steepestDescentTwoStepFactor a b (csdCycleRatio P Q A c 1 x₀ k) :=
    (steepestDescentTwoStepFactor_csdCycleRatio_one h hu0 hv0 k).symm
  set r := csdCycleRatio P Q A c 1 x₀ k
  have hr2_ne : r ^ 2 ≠ 0 := pow_ne_zero 2 (csdCycleRatio_pos_of_mixed h zero_lt_one hu0 hv0 k).ne'
  have hu_k := csdGrad_proj_P_ne_zero h zero_lt_one hu0 hv0 (1 * k)
  have hv_k := csdGrad_proj_Q_ne_zero h zero_lt_one hu0 hv0 (1 * k)
  have hu_k1 := csdGrad_proj_P_ne_zero h zero_lt_one hu0 hv0 (1 * (k + 1))
  have hv_k1 := csdGrad_proj_Q_ne_zero h zero_lt_one hu0 hv0 (1 * (k + 1))
  obtain ⟨hP1, hQ1⟩ := lem_block_update h (m := 1) (ℓ := k) hu_k hv_k
  obtain ⟨hP2, hQ2⟩ := lem_block_update h (m := 1) (ℓ := k + 1) hu_k1 hv_k1
  have hmP_k : (csdCycleRayleigh P Q a b A c 1 x₀ k - a) /
      csdCycleRayleigh P Q a b A c 1 x₀ k = (b - a) / (a * r ^ 2 + b) :=
    blockRayleigh_sub_low_div h.ha_pos h.hab hv_k
  have hmQ_k : (b - csdCycleRayleigh P Q a b A c 1 x₀ k) /
      csdCycleRayleigh P Q a b A c 1 x₀ k = (b - a) * r ^ 2 / (a * r ^ 2 + b) :=
    high_sub_blockRayleigh_div h.ha_pos h.hab hv_k
  have hr1 : csdCycleRatio P Q A c 1 x₀ (k + 1) = r⁻¹ := csdCycleRatio_one_succ h hu0 hv0 k
  have hden1 : a * (r ^ 2)⁻¹ + b ≠ 0 :=
    (add_pos_of_nonneg_of_pos (mul_nonneg h.ha_pos.le (inv_nonneg.mpr (sq_nonneg r))) h.hb_pos).ne'
  have hden2 : b * r ^ 2 + a ≠ 0 :=
    (add_pos_of_nonneg_of_pos (mul_nonneg h.hb_pos.le (sq_nonneg r)) h.ha_pos).ne'
  have hmP_k1 : (csdCycleRayleigh P Q a b A c 1 x₀ (k + 1) - a) /
      csdCycleRayleigh P Q a b A c 1 x₀ (k + 1) = (b - a) * r ^ 2 / (b * r ^ 2 + a) := by
    rw [csdCycleRayleigh_def, blockRayleigh_sub_low_div h.ha_pos h.hab hv_k1, ← csdCycleRatio_def,
      hr1, inv_pow, div_eq_div_iff hden1 hden2]
    calc (b - a) * (b * r ^ 2 + a)
        = (b - a) * a * (r ^ 2 * (r ^ 2)⁻¹) + (b - a) * b * r ^ 2 := by
          rw [mul_inv_cancel₀ hr2_ne]; ring
      _ = (b - a) * r ^ 2 * (a * (r ^ 2)⁻¹ + b) := by ring
  have hmQ_k1 : (b - csdCycleRayleigh P Q a b A c 1 x₀ (k + 1)) /
      csdCycleRayleigh P Q a b A c 1 x₀ (k + 1) = (b - a) / (b * r ^ 2 + a) := by
    rw [csdCycleRayleigh_def, high_sub_blockRayleigh_div h.ha_pos h.hab hv_k1, ← csdCycleRatio_def,
      hr1, inv_pow, div_eq_div_iff hden1 hden2]
    calc (b - a) * (r ^ 2)⁻¹ * (b * r ^ 2 + a)
        = (b - a) * b * ((r ^ 2)⁻¹ * r ^ 2) + (b - a) * a * (r ^ 2)⁻¹ := by ring
      _ = (b - a) * (a * (r ^ 2)⁻¹ + b) := by rw [inv_mul_cancel₀ hr2_ne]; ring
  simp only [one_mul, pow_one] at hP1 hQ1 hP2 hQ2
  have hP_two : euclideanLin P (csdGrad A c 1 x₀ (k + 2)) =
      q • euclideanLin P (csdGrad A c 1 x₀ k) := by
    rw [hP2, hP1, hmP_k1, hmP_k, smul_smul, div_mul_div_comm, hq_eq,
      steepestDescentTwoStepFactor_def]
    congr 1; ring_nf
  have hQ_two : euclideanLin Q (csdGrad A c 1 x₀ (k + 2)) =
      q • euclideanLin Q (csdGrad A c 1 x₀ k) := by
    rw [hQ2, hQ1, hmQ_k1, hmQ_k, smul_smul, neg_one_mul, neg_one_mul, neg_mul_neg,
      div_mul_div_comm, hq_eq, steepestDescentTwoStepFactor_def]
    congr 1; ring_nf
  rw [← h.proj_add_proj (csdGrad A c 1 x₀ (k + 2)), hP_two, hQ_two, ← smul_add,
    h.proj_add_proj (csdGrad A c 1 x₀ k)]

/-- Exact two-step error contraction `e_{k+2} = q • e_k` with `q ∈ (0, 1)` for ordinary steepest
descent (`m = 1`) from any mixed initialization. -/
theorem csdError_one_add_two (h : IsTwoSpectrumDecomp A P Q a b)
    (hu0 : euclideanLin P (quadGrad A c x₀) ≠ 0) (hv0 : euclideanLin Q (quadGrad A c x₀) ≠ 0) :
    let r₀ := blockRatio P Q (quadGrad A c x₀)
    let q := (b - a) ^ 2 * r₀ ^ 2 / ((a * r₀ ^ 2 + b) * (b * r₀ ^ 2 + a))
    q ∈ Set.Ioo 0 1 ∧ ∀ k : ℕ, csdError A c 1 x₀ (k + 2) = q • csdError A c 1 x₀ k := by
  intro r₀ q
  refine ⟨steepestDescentTwoStepFactor_mem_Ioo h.ha_pos h.hab (blockRatio_pos hu0 hv0), fun k ↦ ?_⟩
  rw [csdError_eq_euclideanLin_inv_csdGrad h.posDef, csdGrad_one_add_two h hu0 hv0 k, map_smul,
    ← csdError_eq_euclideanLin_inv_csdGrad h.posDef]

/-- For ordinary steepest descent (`m = 1`), every mixed initialization converges $R$-linearly to
`quadMinimizer A c` with exact root factor `√q`. -/
theorem convergesRLinearlyWithFactor_one_of_mixed (h : IsTwoSpectrumDecomp A P Q a b)
    (hu0 : euclideanLin P (quadGrad A c x₀) ≠ 0) (hv0 : euclideanLin Q (quadGrad A c x₀) ≠ 0) :
    let r₀ := blockRatio P Q (quadGrad A c x₀)
    let q := (b - a) ^ 2 * r₀ ^ 2 / ((a * r₀ ^ 2 + b) * (b * r₀ ^ 2 + a))
    ConvergesRLinearlyWithFactor (cyclicSteepestDescent A c 1 x₀) (quadMinimizer A c)
      (Real.sqrt q) := by
  intro r₀ q
  obtain ⟨⟨hq0, hq1⟩, hrec⟩ := csdError_one_add_two h hu0 hv0
  have herr := convergesRLinearlyWithFactor_zero_of_periodic_smul (by norm_num : 0 < 2) hq0 hq1
    hrec fun r _ ↦ csdError_ne_zero_of_mixed h zero_lt_one hu0 hv0 r
  rw [Real.sqrt_eq_rpow]
  exact convergesRLinearlyWithFactor_csdError_iff.mp herr

/-- For ordinary steepest descent (`m = 1`), every mixed initialization converges strictly
$R$-linearly to `quadMinimizer A c`. -/
theorem convergesStrictlyRLinearlyTo_one_of_mixed (h : IsTwoSpectrumDecomp A P Q a b)
    (hu0 : euclideanLin P (quadGrad A c x₀) ≠ 0) (hv0 : euclideanLin Q (quadGrad A c x₀) ≠ 0) :
    ConvergesStrictlyRLinearlyTo (cyclicSteepestDescent A c 1 x₀) (quadMinimizer A c) :=
  (convergesRLinearlyWithFactor_one_of_mixed h hu0 hv0).convergesStrictlyRLinearlyTo

/-- For ordinary steepest descent (`m = 1`), no mixed initialization converges $R$-superlinearly. -/
theorem not_convergesRSuperlinearlyTo_one_of_mixed (h : IsTwoSpectrumDecomp A P Q a b)
    (hu0 : euclideanLin P (quadGrad A c x₀) ≠ 0) (hv0 : euclideanLin Q (quadGrad A c x₀) ≠ 0) :
    ¬ ConvergesRSuperlinearlyTo (cyclicSteepestDescent A c 1 x₀) (quadMinimizer A c) :=
  (convergesRLinearlyWithFactor_one_of_mixed h hu0 hv0).not_convergesRSuperlinearlyTo

end OrdinarySteepestDescentContrast

section BenchmarkFin4Classification

/-- Stationary initial point `(7 / 20, 3 / 20, 3 / 20, 7 / 20)` (`x₀ = x_*`) for `bench4Hessian`. -/
noncomputable def bench4InitStationary : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![(7 / 20 : ℝ), 3 / 20, 3 / 20, 7 / 20]
theorem bench4InitStationary_def :
    bench4InitStationary = WithLp.toLp 2 ![(7 / 20 : ℝ), 3 / 20, 3 / 20, 7 / 20] := rfl

/-- Single-eigenspace initial point `(1 / 4, 1 / 4, 1 / 4, 1 / 4)` with `P g₀ = 0` and `g₀ ≠ 0`. -/
noncomputable def bench4InitSingle : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![(1 / 4 : ℝ), 1 / 4, 1 / 4, 1 / 4]
theorem bench4InitSingle_def :
    bench4InitSingle = WithLp.toLp 2 ![(1 / 4 : ℝ), 1 / 4, 1 / 4, 1 / 4] := rfl

/-- Equal-norm exceptional-cone initial point `0 ∈ ℝ⁴` (`‖P g₀‖ = ‖Q g₀‖ = 1`). -/
noncomputable def bench4InitExceptional : EuclideanSpace ℝ (Fin 4) := 0
theorem bench4InitExceptional_def : bench4InitExceptional = 0 := rfl

/-- Unequal-norm mixed initial point `(1, 1, 0, 0) ∈ ℝ⁴` (`‖P g₀‖² = 5`, `‖Q g₀‖² = 1`). -/
noncomputable def bench4InitMixed : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![(1 : ℝ), 1, 0, 0]
theorem bench4InitMixed_def : bench4InitMixed = WithLp.toLp 2 ![(1 : ℝ), 1, 0, 0] := rfl

/-- Exact stationarity `quadGrad bench4Hessian bench4Rhs bench4InitStationary = 0`. -/
theorem bench4_grad_stationary : quadGrad bench4Hessian bench4Rhs bench4InitStationary = 0 := by
  apply WithLp.ofLp_injective 2; ext i; fin_cases i <;>
    norm_num [quadGrad_def, euclideanLin_ofLp, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      bench4Hessian_def, bench4ProjHigh_def, bench4ProjLow_def, bench4Rhs_def,
      bench4InitStationary_def]

/-- Explicit closed form of `quadMinimizer bench4Hessian bench4Rhs`. -/
theorem bench4_quadMinimizer_eq : quadMinimizer bench4Hessian bench4Rhs = bench4InitStationary :=
  (eq_quadMinimizer_of_stationary isTwoSpectrumDecomp_bench4 bench4_grad_stationary).symm

/-- Nonzero initial gradient and vanishing lower block `P g₀ = 0` at `bench4InitSingle`. -/
theorem bench4_single_grad_props :
    quadGrad bench4Hessian bench4Rhs bench4InitSingle ≠ 0 ∧
      euclideanLin bench4ProjLow (quadGrad bench4Hessian bench4Rhs bench4InitSingle) = 0 := by
  refine ⟨fun h0 ↦ ?_, ?_⟩
  · have hcoord : (quadGrad bench4Hessian bench4Rhs bench4InitSingle).ofLp 0 = 0 := by
      rw [h0]; rfl
    norm_num [quadGrad_def, euclideanLin_ofLp, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      bench4Hessian_def, bench4ProjHigh_def, bench4ProjLow_def, bench4Rhs_def,
      bench4InitSingle_def] at hcoord
  · apply WithLp.ofLp_injective 2; ext i; fin_cases i <;>
      norm_num [quadGrad_def, euclideanLin_ofLp, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
        bench4Hessian_def, bench4ProjHigh_def, bench4ProjLow_def, bench4Rhs_def,
        bench4InitSingle_def]

/-- Membership of `quadGrad bench4Hessian bench4Rhs bench4InitExceptional` in
`exceptionalGradCone bench4ProjLow bench4ProjHigh`. -/
theorem bench4_exceptional_mem_cone :
    quadGrad bench4Hessian bench4Rhs bench4InitExceptional ∈
      exceptionalGradCone bench4ProjLow bench4ProjHigh := by
  rw [bench4InitExceptional_def, mem_exceptionalGradCone_iff_ne_zero]
  refine ⟨(sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_,
    bench4_projLow_grad_zero_ne_zero, bench4_projHigh_grad_zero_ne_zero⟩
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    inner_eq_dotProduct_ofLp, inner_eq_dotProduct_ofLp]
  norm_num [quadGrad_zero, euclideanLin_ofLp, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
    bench4ProjHigh_def, bench4ProjLow_def, bench4Rhs_def]

/-- Exact squared block norms `‖P g₀‖² = 5` and `‖Q g₀‖² = 1` at `bench4InitMixed`. -/
theorem bench4_mixed_block_norm_sq :
    ‖euclideanLin bench4ProjLow (quadGrad bench4Hessian bench4Rhs bench4InitMixed)‖ ^ 2 = 5 ∧
      ‖euclideanLin bench4ProjHigh (quadGrad bench4Hessian bench4Rhs bench4InitMixed)‖ ^ 2 = 1 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    inner_eq_dotProduct_ofLp, inner_eq_dotProduct_ofLp]
  constructor <;>
    norm_num [quadGrad_def, euclideanLin_ofLp, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      bench4Hessian_def, bench4ProjHigh_def, bench4ProjLow_def, bench4Rhs_def, bench4InitMixed_def]

/-- Nonvanishing and unequal norms of both spectral blocks at `bench4InitMixed`. -/
theorem bench4_mixed_grad_props :
    euclideanLin bench4ProjLow (quadGrad bench4Hessian bench4Rhs bench4InitMixed) ≠ 0 ∧
      euclideanLin bench4ProjHigh (quadGrad bench4Hessian bench4Rhs bench4InitMixed) ≠ 0 ∧
      ‖euclideanLin bench4ProjLow (quadGrad bench4Hessian bench4Rhs bench4InitMixed)‖ ≠
        ‖euclideanLin bench4ProjHigh (quadGrad bench4Hessian bench4Rhs bench4InitMixed)‖ := by
  obtain ⟨hP, hQ⟩ := bench4_mixed_block_norm_sq
  refine ⟨fun h0 ↦ by simp [h0] at hP, fun h0 ↦ by simp [h0] at hQ, fun heq ↦ ?_⟩
  have h51 : (5 : ℝ) = 1 := by rw [← hP, heq, hQ]
  norm_num at h51

/-- Packaged intended-domain benchmark witness on `EuclideanSpace ℝ (Fin 4)` for the non-diagonal
multiplicity-$(2, 2)$ two-spectrum matrix `bench4Hessian` (`a = 2`, `b = 5`), simultaneously
verifying all four CSD regimes (`2 ≤ m`), Lebesgue nullity of the nonempty exceptional cone, and
the `m = 1` vs `m ≥ 2` dichotomy on `bench4InitMixed`. -/
theorem bench4_classification_witness {m : ℕ} (hm : 2 ≤ m) :
    IsTwoSpectrumDecomp bench4Hessian bench4ProjLow bench4ProjHigh 2 5 ∧
    bench4Hessian 0 1 ≠ 0 ∧ bench4ProjLow.rank = 2 ∧ bench4ProjHigh.rank = 2 ∧
    (∀ k : ℕ, cyclicSteepestDescent bench4Hessian bench4Rhs m bench4InitStationary k =
        quadMinimizer bench4Hessian bench4Rhs) ∧
    (csdStepsize bench4Hessian bench4Rhs m bench4InitSingle 0 = 1 / 5 ∧
      bench4InitSingle ≠ quadMinimizer bench4Hessian bench4Rhs ∧
      ∀ k : ℕ, 1 ≤ k → cyclicSteepestDescent bench4Hessian bench4Rhs m bench4InitSingle k =
          quadMinimizer bench4Hessian bench4Rhs) ∧
    ((∀ k : ℕ, csdStepsize bench4Hessian bench4Rhs m bench4InitExceptional k = 2 / 7) ∧
      (∀ k : ℕ, ‖csdError bench4Hessian bench4Rhs m bench4InitExceptional (k + 1)‖ =
          (3 / 7 : ℝ) * ‖csdError bench4Hessian bench4Rhs m bench4InitExceptional k‖) ∧
      ConvergesRLinearlyWithFactor
        (cyclicSteepestDescent bench4Hessian bench4Rhs m bench4InitExceptional)
        (quadMinimizer bench4Hessian bench4Rhs) (3 / 7) ∧
      ¬ ConvergesRSuperlinearlyTo
        (cyclicSteepestDescent bench4Hessian bench4Rhs m bench4InitExceptional)
        (quadMinimizer bench4Hessian bench4Rhs)) ∧
    ((∀ k : ℕ, cyclicSteepestDescent bench4Hessian bench4Rhs m bench4InitMixed k ≠
          quadMinimizer bench4Hessian bench4Rhs) ∧
      ConvergesRSuperlinearlyTo (cyclicSteepestDescent bench4Hessian bench4Rhs m bench4InitMixed)
        (quadMinimizer bench4Hessian bench4Rhs) ∧
      ConvergesRLinearlyWithFactor
        (cyclicSteepestDescent bench4Hessian bench4Rhs 1 bench4InitMixed)
        (quadMinimizer bench4Hessian bench4Rhs) (1 / 3) ∧
      ¬ ConvergesRSuperlinearlyTo
        (cyclicSteepestDescent bench4Hessian bench4Rhs 1 bench4InitMixed)
        (quadMinimizer bench4Hessian bench4Rhs)) ∧
    (exceptionalGradCone bench4ProjLow bench4ProjHigh).Nonempty ∧
    (volume : Measure (EuclideanSpace ℝ (Fin 4)))
      (exceptionalGradCone bench4ProjLow bench4ProjHigh) = 0 := by
  have h := isTwoSpectrumDecomp_bench4
  have hm1 : 1 ≤ m := by omega
  obtain ⟨hg_single, hu_single⟩ := bench4_single_grad_props
  obtain ⟨heq_exc, hu_exc, hv_exc⟩ :=
    mem_exceptionalGradCone_iff_ne_zero.mp bench4_exceptional_mem_cone
  obtain ⟨hu_mix, hv_mix, hne_mix⟩ := bench4_mixed_grad_props
  refine ⟨h, bench4Hessian_offDiag_ne_zero, bench4ProjLow_rank, bench4ProjHigh_rank,
    cyclicSteepestDescent_eq_quadMinimizer_of_stationary h bench4_grad_stationary m,
    ⟨csdStepsize_zero_of_proj_P_eq_zero h m hg_single hu_single,
      fun hx ↦ hg_single ((quadGrad_eq_zero_iff_of_posDef h.posDef).mpr hx),
      fun k hk ↦ cyclicSteepestDescent_eq_quadMinimizer_of_single_block h m (Or.inl hu_single) hk⟩,
    ?_, ?_, exceptionalGradCone_nonempty h, volume_exceptionalGradCone_eq_zero h⟩
  · have h27 : (2 : ℝ) / (2 + 5) = 2 / 7 := by norm_num
    have h37 : ((5 : ℝ) - 2) / (5 + 2) = 3 / 7 := by norm_num
    exact ⟨fun k ↦ h27 ▸ csdStepsize_eq_of_norm_eq h hm1 hu_exc hv_exc heq_exc k,
      fun k ↦ h37 ▸ norm_csdError_succ_of_norm_eq h hm1 hu_exc hv_exc heq_exc k,
      h37 ▸ convergesRLinearlyWithFactor_of_norm_eq h hm1 hu_exc hv_exc heq_exc,
      not_convergesRSuperlinearlyTo_of_norm_eq h hm1 hu_exc hv_exc heq_exc⟩
  · have hfac1 := convergesRLinearlyWithFactor_one_of_mixed h hu_mix hv_mix
    dsimp only at hfac1
    obtain ⟨hP5, hQ1⟩ := bench4_mixed_block_norm_sq
    have hr0_sq : blockRatio bench4ProjLow bench4ProjHigh
        (quadGrad bench4Hessian bench4Rhs bench4InitMixed) ^ 2 = 5 := by
      rw [blockRatio_def, div_pow, hP5, hQ1, div_one]
    have hsqrt : Real.sqrt (((5 : ℝ) - 2) ^ 2 *
        blockRatio bench4ProjLow bench4ProjHigh
          (quadGrad bench4Hessian bench4Rhs bench4InitMixed) ^ 2 /
        ((2 * blockRatio bench4ProjLow bench4ProjHigh
            (quadGrad bench4Hessian bench4Rhs bench4InitMixed) ^ 2 + 5) *
          (5 * blockRatio bench4ProjLow bench4ProjHigh
            (quadGrad bench4Hessian bench4Rhs bench4InitMixed) ^ 2 + 2))) = 1 / 3 := by
      rw [hr0_sq, show ((5 : ℝ) - 2) ^ 2 * 5 / ((2 * 5 + 5) * (5 * 5 + 2)) = (1 / 3 : ℝ) ^ 2 by
        norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsqrt] at hfac1
    exact ⟨cyclicSteepestDescent_ne_quadMinimizer_of_mixed h hm1 hu_mix hv_mix,
      convergesRSuperlinearlyTo_of_norm_ne h hm hu_mix hv_mix hne_mix,
      hfac1, hfac1.not_convergesRSuperlinearlyTo⟩

end BenchmarkFin4Classification

end Papers.arxiv_2610_15335
