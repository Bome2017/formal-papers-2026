module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Ruzhansky, Sergo A. Episkoposian,
   Rafik Yeghoyan, "Compactness and Spectral Properties of Multiplier Operators in the Walsh
   System", arXiv:2602.22844, https://arxiv.org/abs/2602.22844. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.HarmonicAnalysis.WalshRademacher
public import PaperLib.MeasureTheory.Function.Lp.Dual
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Basic.Real.Sign

import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.Analysis.Normed.Module.Dual
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Analysis.Normed.Module.Annihilator
import TauCeti.Analysis.Normed.Operator.Compact.Adjoint

/-!
# Walsh System in Complex `L^p[0, 1]` and Walsh Multiplier Operators

This module sets up the complex `L^p[0, 1]` framework (`Lp ℂ p unitIntervalVolume`) for the
Rademacher and Walsh–Paley systems, verifies equivalence almost everywhere with the paper's
trigonometric sign definition, develops Walsh–Fourier coefficients, the complex Walsh Hilbert
basis of `L^2[0, 1]`, `L^1`-uniqueness, `L^p`-density (`1 ≤ p < ∞`), infinite-dimensionality,
Walsh multiplier operators (`IsWalshMultiplier`), finite-rank truncations (`walshMultiplierTrunc`),
Banach-space duality of multipliers, and the `L^p` norm of differences of Walsh functions.

## Main declarations

* `Papers.«arxiv-2602.22844».rademacherSinSign`, `Papers.«arxiv-2602.22844».walshPaleySin`:
  the paper's pointwise definitions `sign(sin(2^{k+1} π x))` and dyadic products, together with
  almost-everywhere equality to `MeasureTheory.rademacherFun (k + 1)` and
  `MeasureTheory.walshFun`.
* `Papers.«arxiv-2602.22844».walshLp`, `Papers.«arxiv-2602.22844».walshCoeff`,
  `Papers.«arxiv-2602.22844».walshCoeffCLM`, `Papers.«arxiv-2602.22844».walshHilbertBasisC`:
  complex `L^p` Walsh functions, Walsh–Fourier coefficients, and the complex Hilbert basis of
  `L^2[0, 1]`.
* `Papers.«arxiv-2602.22844».ae_eq_zero_of_forall_walshCoeff_eq_zero`,
  `Papers.«arxiv-2602.22844».dense_walshSpan`: `L^1`-uniqueness and `L^p`-density (`1 ≤ p < ∞`)
  of finite Walsh linear combinations.
* `Papers.«arxiv-2602.22844».IsWalshMultiplier`,
  `Papers.«arxiv-2602.22844».walshMultiplierTrunc`,
  `Papers.«arxiv-2602.22844».walshMultiplierTranspose`: bounded Walsh multipliers, finite-rank
  truncations, and Banach-space duality transfer.
* `Papers.«arxiv-2602.22844».norm_walshLp_sub_walshLp`,
  `Papers.«arxiv-2602.22844».norm_walshLp_sub_walshLp_top`: exact `L^p[0, 1]` and `L^∞[0, 1]`
  norms of `W_n - W_m` (`n ≠ m`), plus the weighted difference identity for `|a| W_n - |b| W_m`.

## Source correspondence

Formalizes Section 2 (`\label{sec:prelim}`, Definitions 2.1–2.2,
Lemma 2.7 `\label{lem:WalshDistance}`, and Remark 2.8) of
`Compactness_Walsh_System.tex` (`arXiv:2602.22844`).
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2602_22844

section MeasureEquivalence

/-- `unitIntervalVolume` coincides with Lebesgue measure restricted to `[0, 1]`. -/
theorem unitIntervalVolume_eq_restrict_Icc :
    unitIntervalVolume = volume.restrict (Set.Icc (0 : ℝ) 1) := by
  rw [unitIntervalVolume_def]
  exact Measure.restrict_congr_set Ioo_ae_eq_Icc

/-- `unitIntervalVolume` coincides with Lebesgue measure restricted to `[0, 1)`. -/
theorem unitIntervalVolume_eq_restrict_Ico :
    unitIntervalVolume = volume.restrict (Set.Ico (0 : ℝ) 1) := by
  rw [unitIntervalVolume_def]
  exact Measure.restrict_congr_set Ioo_ae_eq_Ico

end MeasureEquivalence

section PaperRademacherWalsh

/-- Pointwise Rademacher function from the paper: `r_k(x) = sign(sin(2^{k+1} π x))`. -/
noncomputable def rademacherSinSign (k : ℕ) (x : ℝ) : ℝ :=
  Real.sign (Real.sin ((2 : ℝ) ^ (k + 1) * Real.pi * x))

/-- Unfolding lemma for `rademacherSinSign`. -/
theorem rademacherSinSign_def (k : ℕ) (x : ℝ) :
    rademacherSinSign k x = Real.sign (Real.sin ((2 : ℝ) ^ (k + 1) * Real.pi * x)) := by
  rw [rademacherSinSign]

/-- Pointwise Walsh–Paley function from the paper: `W_n(x) = ∏_{k} r_k(x)^{b_k}`. -/
noncomputable def walshPaleySin (n : ℕ) (x : ℝ) : ℝ :=
  ∏ k ∈ Finset.range (Nat.log 2 n + 1), rademacherSinSign k x ^ ((n / 2 ^ k) % 2)

/-- Unfolding lemma for `walshPaleySin`. -/
theorem walshPaleySin_def (n : ℕ) (x : ℝ) :
    walshPaleySin n x =
      ∏ k ∈ Finset.range (Nat.log 2 n + 1), rademacherSinSign k x ^ ((n / 2 ^ k) % 2) := by
  rw [walshPaleySin]

private theorem ae_not_dyadic_unitIntervalVolume (k : ℕ) :
    ∀ᵐ x ∂unitIntervalVolume,
      x ∈ Set.Ioo (0 : ℝ) 1 ∧ ∀ m : ℕ, x ≠ (m : ℝ) / (2 : ℝ) ^ (k + 1) := by
  have hIoo : ∀ᵐ x ∂unitIntervalVolume, x ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [unitIntervalVolume_def]
    exact ae_restrict_mem measurableSet_Ioo
  let S : Set ℝ := Set.image (fun m : ℕ ↦ (m : ℝ) / (2 : ℝ) ^ (k + 1))
    (Finset.range (2 ^ (k + 1) + 1) : Set ℕ)
  have hfin : S.Finite := (Finset.finite_toSet _).image _
  have hvol : volume S = 0 := hfin.measure_zero volume
  have hnull : unitIntervalVolume S = 0 := by
    rw [unitIntervalVolume_def]
    exact le_antisymm ((Measure.restrict_apply_le _ _).trans_eq hvol) bot_le
  have hnot_ae : ∀ᵐ x ∂unitIntervalVolume, x ∉ S := by
    rw [ae_iff]
    simpa using hnull
  filter_upwards [hIoo, hnot_ae] with x hx hnot
  refine ⟨hx, fun m hm ↦ ?_⟩
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
  have hm_lt : (m : ℝ) < (2 : ℝ) ^ (k + 1) := by
    have hlt1 : x < 1 := hx.2
    rw [hm, div_lt_one hpos] at hlt1
    exact hlt1
  have hm_nat : m < 2 ^ (k + 1) + 1 := by
    have : (m : ℝ) < ((2 ^ (k + 1) + 1 : ℕ) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast this
  exact hnot ⟨m, Finset.mem_range.mpr hm_nat, hm.symm⟩

/-- The paper's `rademacherSinSign k` agrees almost everywhere on `(0, 1)` with the canonical
`MeasureTheory.rademacherFun (k + 1)`. -/
theorem rademacherSinSign_ae_eq_rademacherFun (k : ℕ) :
    rademacherSinSign k =ᵐ[unitIntervalVolume] rademacherFun (k + 1) := by
  filter_upwards [ae_not_dyadic_unitIntervalVolume k] with x ⟨hx, hnd⟩
  rw [rademacherSinSign_def, rademacherFun_def]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
  set j : ℤ := ⌊(2 : ℝ) ^ (k + 1) * x⌋
  have hj0 : 0 ≤ j := Int.floor_nonneg.mpr (mul_nonneg hpos.le hx.1.le)
  have hjle : (j : ℝ) ≤ (2 : ℝ) ^ (k + 1) * x := Int.floor_le _
  have hjlt : (2 : ℝ) ^ (k + 1) * x < (j : ℝ) + 1 := Int.lt_floor_add_one _
  have hjne : (j : ℝ) ≠ (2 : ℝ) ^ (k + 1) * x := by
    intro h
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hj0
    rw [hm, mul_comm] at h
    exact hnd m ((eq_div_iff hpos.ne').mpr h.symm)
  have hj_strict : (j : ℝ) < (2 : ℝ) ^ (k + 1) * x := lt_of_le_of_ne hjle hjne
  set u : ℝ := (2 : ℝ) ^ (k + 1) * x - (j : ℝ)
  have hu0 : 0 < u := sub_pos.mpr hj_strict
  have hu1 : u < 1 := by linarith
  have harg : (2 : ℝ) ^ (k + 1) * Real.pi * x = u * Real.pi + (j : ℝ) * Real.pi := by
    dsimp only [u]
    ring
  rw [harg, Real.sin_add_int_mul_pi]
  have hsin_pos : 0 < Real.sin (u * Real.pi) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos hu0 Real.pi_pos) (by nlinarith [Real.pi_pos])
  rcases Int.even_or_odd' j with ⟨q, hq | hq⟩
  · have hpow : (-1 : ℝ) ^ j = 1 := by
      rw [hq, zpow_mul]
      norm_num
    rw [hpow, one_mul, Real.sign_of_pos hsin_pos]
  · have hpow : (-1 : ℝ) ^ j = -1 := by
      rw [hq, zpow_add₀ (by norm_num), zpow_mul]
      norm_num
    rw [hpow, neg_one_mul, Real.sign_of_neg (neg_lt_zero.mpr hsin_pos)]

/-- The paper's `walshPaleySin n` agrees almost everywhere on `(0, 1)` with the canonical
`MeasureTheory.walshFun n`. -/
theorem walshPaleySin_ae_eq_walshFun (n : ℕ) :
    walshPaleySin n =ᵐ[unitIntervalVolume] walshFun n := by
  have hae : ∀ k ∈ Finset.range (Nat.log 2 n + 1),
      rademacherSinSign k =ᵐ[unitIntervalVolume] rademacherFun (k + 1) :=
    fun k _ ↦ rademacherSinSign_ae_eq_rademacherFun k
  have hall : ∀ᵐ x ∂unitIntervalVolume, ∀ k ∈ Finset.range (Nat.log 2 n + 1),
      rademacherSinSign k x = rademacherFun (k + 1) x :=
    (ae_ball_iff (Finset.countable_toSet _)).mpr hae
  filter_upwards [hall] with x hx
  rw [walshPaleySin_def, walshFun_def]
  refine Finset.prod_congr rfl fun k hk ↦ ?_
  rw [hx k hk]

end PaperRademacherWalsh

section ComplexWalshLp

/-- Complex-valued `n`-th Walsh function on `ℝ`. -/
noncomputable def walshC (n : ℕ) (x : ℝ) : ℂ :=
  (walshFun n x : ℂ)

/-- Unfolding lemma for `walshC`. -/
theorem walshC_def (n : ℕ) (x : ℝ) : walshC n x = (walshFun n x : ℂ) := by
  rw [walshC]

@[simp]
theorem norm_walshC (n : ℕ) (x : ℝ) : ‖walshC n x‖ = 1 := by
  rw [walshC_def, Complex.norm_real, Real.norm_eq_abs, abs_walshFun]

@[simp]
theorem enorm_walshC (n : ℕ) (x : ℝ) : ‖walshC n x‖ₑ = 1 := by
  rw [← ofReal_norm, norm_walshC, ENNReal.ofReal_one]

@[simp]
theorem star_walshC (n : ℕ) (x : ℝ) : star (walshC n x) = walshC n x := by
  simp [walshC_def]

theorem measurable_walshC (n : ℕ) : Measurable (walshC n) :=
  Complex.continuous_ofReal.measurable.comp (measurable_walshFun n)

theorem memLp_walshC (p : ℝ≥0∞) (n : ℕ) : MemLp (walshC n) p unitIntervalVolume := by
  refine MemLp.of_bound (measurable_walshC n).aestronglyMeasurable 1 ?_
  filter_upwards with x
  rw [norm_walshC]

/-- The `n`-th Walsh function as an element of `Lp ℂ p unitIntervalVolume`. -/
noncomputable def walshLp (p : ℝ≥0∞) (n : ℕ) : Lp ℂ p unitIntervalVolume :=
  (memLp_walshC p n).toLp (walshC n)

/-- Unfolding lemma for `walshLp`. -/
theorem walshLp_def (p : ℝ≥0∞) (n : ℕ) :
    walshLp p n = (memLp_walshC p n).toLp (walshC n) := by
  rw [walshLp]

/-- Almost-everywhere evaluation of `walshLp`. -/
theorem coeFn_walshLp (p : ℝ≥0∞) (n : ℕ) :
    (⇑(walshLp p n) : ℝ → ℂ) =ᵐ[unitIntervalVolume] walshC n :=
  (memLp_walshC p n).coeFn_toLp

/-- Every Walsh function has norm `1` in `Lp ℂ p unitIntervalVolume` for `1 ≤ p ≤ ∞`. -/
@[simp]
theorem norm_walshLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (n : ℕ) : ‖walshLp p n‖ = 1 := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  rw [Lp.norm_def, walshLp_def, eLpNorm_congr_ae (memLp_walshC p n).coeFn_toLp]
  have hconst : eLpNorm (walshC n) p unitIntervalVolume = 1 := by
    calc eLpNorm (walshC n) p unitIntervalVolume
        = eLpNorm (fun _ : ℝ ↦ (1 : ℝ)) p unitIntervalVolume :=
          eLpNorm_congr_norm_ae (measurable_walshC n).aestronglyMeasurable
            aestronglyMeasurable_const
            (Filter.Eventually.of_forall fun x ↦ by rw [norm_walshC, norm_one])
      _ = 1 := by
          rw [eLpNorm_const (c := (1 : ℝ)) hp0 (NeZero.ne unitIntervalVolume)]
          simp
  rw [hconst]
  simp

theorem walshLp_ne_zero (p : ℝ≥0∞) [Fact (1 ≤ p)] (n : ℕ) : walshLp p n ≠ 0 := by
  intro h
  have h1 := norm_walshLp p n
  rw [h, norm_zero] at h1
  norm_num at h1

/-- The `n`-th Walsh–Fourier coefficient `∫ x, f x * W_n(x) dx` of `f : ℝ → ℂ`. -/
noncomputable def walshCoeff (f : ℝ → ℂ) (n : ℕ) : ℂ :=
  ∫ x, f x * walshC n x ∂unitIntervalVolume

/-- Unfolding lemma for `walshCoeff`. -/
theorem walshCoeff_def (f : ℝ → ℂ) (n : ℕ) :
    walshCoeff f n = ∫ x, f x * walshC n x ∂unitIntervalVolume := by
  rw [walshCoeff]

theorem walshCoeff_congr_ae {f g : ℝ → ℂ} (h : f =ᵐ[unitIntervalVolume] g) (n : ℕ) :
    walshCoeff f n = walshCoeff g n :=
  integral_congr_ae (h.mono fun _ hx ↦ by dsimp only; rw [hx])

theorem integrable_mul_walshC {f : ℝ → ℂ} (hf : Integrable f unitIntervalVolume) (n : ℕ) :
    Integrable (fun x ↦ f x * walshC n x) unitIntervalVolume := by
  simpa [mul_comm] using hf.bdd_mul (c := 1) (measurable_walshC n).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ by rw [norm_walshC])

theorem norm_walshCoeff_le_integral_norm {f : ℝ → ℂ} (_hf : Integrable f unitIntervalVolume)
    (n : ℕ) : ‖walshCoeff f n‖ ≤ ∫ x, ‖f x‖ ∂unitIntervalVolume := by
  rw [walshCoeff_def]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [norm_mul, norm_walshC, mul_one]

/-- Orthogonality of `walshC` in `L^2[0, 1]`. -/
theorem integral_walshC_mul_walshC (n m : ℕ) :
    ∫ x, walshC n x * walshC m x ∂unitIntervalVolume = if n = m then 1 else 0 := by
  have hreal : (fun x ↦ walshC n x * walshC m x) =
      fun x ↦ ((walshFun n x * walshFun m x : ℝ) : ℂ) := by
    ext x
    simp [walshC_def]
  rw [hreal, integral_complex_ofReal]
  have hL2 : ∫ x, walshFun n x * walshFun m x ∂unitIntervalVolume = ⟪walshL2 n, walshL2 m⟫_ℝ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_walshL2 n, coeFn_walshL2 m] with x hn hm
    simp [hn, hm, RCLike.inner_apply, mul_comm]
  rw [hL2, inner_walshL2]
  split_ifs <;> simp

@[simp]
theorem walshCoeff_walshC (n m : ℕ) : walshCoeff (walshC n) m = if n = m then 1 else 0 :=
  integral_walshC_mul_walshC n m

@[simp]
theorem walshCoeff_walshLp (p : ℝ≥0∞) (n m : ℕ) :
    walshCoeff (walshLp p n) m = if n = m then 1 else 0 := by
  rw [walshCoeff_congr_ae (coeFn_walshLp p n), walshCoeff_walshC]

/-- The `n`-th Walsh–Fourier coefficient functional `Lp ℂ p unitIntervalVolume →L[ℂ] ℂ`. -/
noncomputable def walshCoeffCLM (p : ℝ≥0∞) [Fact (1 ≤ p)] (n : ℕ) :
    Lp ℂ p unitIntervalVolume →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ walshCoeff f n
      map_add' := fun f g ↦ by
        simp only [walshCoeff_def]
        have hf : Integrable (f : ℝ → ℂ) unitIntervalVolume := (Lp.memLp f).integrable Fact.out
        have hg : Integrable (g : ℝ → ℂ) unitIntervalVolume := (Lp.memLp g).integrable Fact.out
        rw [← integral_add (integrable_mul_walshC hf n) (integrable_mul_walshC hg n)]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add f g] with x hx
        rw [hx, Pi.add_apply, add_mul]
      map_smul' := fun c f ↦ by
        simp only [walshCoeff_def, RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c f] with x hx
        rw [hx, Pi.smul_apply, smul_eq_mul, mul_assoc] }
    1 fun f ↦ by
      rw [one_mul]
      have hf : Integrable (f : ℝ → ℂ) unitIntervalVolume := (Lp.memLp f).integrable Fact.out
      refine (norm_walshCoeff_le_integral_norm hf n).trans ?_
      have hle : eLpNorm (f : ℝ → ℂ) 1 unitIntervalVolume ≤
          eLpNorm (f : ℝ → ℂ) p unitIntervalVolume :=
        eLpNorm_le_eLpNorm_of_exponent_le Fact.out
      calc ∫ x, ‖(f : ℝ → ℂ) x‖ ∂unitIntervalVolume
          = (∫⁻ x, ‖(f : ℝ → ℂ) x‖ₑ ∂unitIntervalVolume).toReal :=
            integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable f)
        _ = (eLpNorm (f : ℝ → ℂ) 1 unitIntervalVolume).toReal := by
            rw [eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable f)]
        _ ≤ (eLpNorm (f : ℝ → ℂ) p unitIntervalVolume).toReal :=
            ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) hle
        _ = ‖f‖ := (Lp.norm_def f).symm

@[simp]
theorem walshCoeffCLM_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (n : ℕ) (f : Lp ℂ p unitIntervalVolume) :
    walshCoeffCLM p n f = walshCoeff f n := by
  rw [walshCoeffCLM]
  rfl

theorem norm_walshCoeffCLM_le (p : ℝ≥0∞) [Fact (1 ≤ p)] (n : ℕ) :
    ‖walshCoeffCLM p n‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Inner product in `L^2[0, 1]` with `walshLp 2 n` equals the `n`-th Walsh–Fourier coefficient. -/
theorem inner_walshLp_eq_walshCoeff (n : ℕ) (f : Lp ℂ 2 unitIntervalVolume) :
    ⟪walshLp 2 n, f⟫_ℂ = walshCoeff f n := by
  rw [L2.inner_def, walshCoeff_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_walshLp 2 n] with x hx
  simp [hx, RCLike.inner_apply, walshC_def]

theorem inner_walshLp_two (n m : ℕ) :
    ⟪walshLp 2 n, walshLp 2 m⟫_ℂ = if n = m then 1 else 0 := by
  rw [inner_walshLp_eq_walshCoeff, walshCoeff_walshLp]
  split_ifs <;> simp_all

theorem orthonormal_walshLp_two : Orthonormal ℂ (walshLp 2) :=
  orthonormal_iff_ite.mpr inner_walshLp_two

end ComplexWalshLp

section UniquenessAndDensity

private theorem setIntegral_dyadicIco_real_eq_zero {g : ℝ → ℝ}
    (hg : Integrable g unitIntervalVolume)
    (hcoeff : ∀ n : ℕ, ∫ x, walshFun n x * g x ∂unitIntervalVolume = 0)
    (m k : ℕ) (hk : k < 2 ^ m) :
    ∫ x in dyadicIco m k, g x ∂unitIntervalVolume = 0 := by
  classical
  have hint_mul : ∀ n : ℕ, Integrable (fun x ↦ walshFun n x * g x) unitIntervalVolume :=
    fun n ↦ by
      simpa [mul_comm] using hg.bdd_mul (c := 1) (measurable_walshFun n).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs, abs_walshFun])
  have hIoo : ∀ᵐ x ∂unitIntervalVolume, x ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [unitIntervalVolume_def]; exact ae_restrict_mem measurableSet_Ioo
  have hmeas_dyadic : MeasurableSet (dyadicIco m k) := by
    rw [dyadicIco_def]; exact measurableSet_Ico
  rw [← integral_indicator hmeas_dyadic]
  have hae : (dyadicIco m k).indicator g =ᵐ[unitIntervalVolume]
      fun x ↦ (∑ n ∈ Finset.range (2 ^ m), walshSign m k n * (walshFun n x * g x)) /
        (2 : ℝ) ^ m := by
    filter_upwards [hIoo] with x hx
    simp_rw [← mul_assoc, ← Finset.sum_mul, sum_walshSign_mul_walshFun hk (Ioo_subset_Ico_self hx)]
    by_cases hmem : x ∈ dyadicIco m k
    · have hne : (2 : ℝ) ^ m ≠ 0 := pow_ne_zero m two_ne_zero
      rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem, mul_div_cancel_left₀ _ hne]
    · simp [Set.indicator_of_notMem hmem]
  rw [integral_congr_ae hae, integral_div, integral_finsetSum]
  · simp_rw [integral_const_mul, hcoeff, mul_zero, Finset.sum_const_zero, zero_div]
  · intro n _; exact (hint_mul n).const_mul _

private theorem setIntegral_Ico_dyadic_real_eq_zero {g : ℝ → ℝ}
    (hg : Integrable g unitIntervalVolume)
    (hcoeff : ∀ n : ℕ, ∫ x, walshFun n x * g x ∂unitIntervalVolume = 0)
    (m K : ℕ) (hK : K ≤ 2 ^ m) :
    ∫ x in Set.Ico (0 : ℝ) ((K : ℝ) / 2 ^ m), g x ∂unitIntervalVolume = 0 := by
  induction K with
  | zero => simp
  | succ K ih =>
    push_cast
    have hle1 : (0 : ℝ) ≤ (K : ℝ) / 2 ^ m := by positivity
    have hle2 : (K : ℝ) / 2 ^ m ≤ (K + 1 : ℝ) / 2 ^ m := by gcongr; linarith
    have hunion : Set.Ico (0 : ℝ) ((K + 1 : ℝ) / 2 ^ m) =
        Set.Ico (0 : ℝ) ((K : ℝ) / 2 ^ m) ∪ Set.Ico ((K : ℝ) / 2 ^ m) ((K + 1 : ℝ) / 2 ^ m) :=
      (Set.Ico_union_Ico_eq_Ico hle1 hle2).symm
    rw [hunion, setIntegral_union Set.Ico_disjoint_Ico_same measurableSet_Ico
      hg.integrableOn hg.integrableOn, ih (by omega), ← dyadicIco_def,
      setIntegral_dyadicIco_real_eq_zero hg hcoeff m K (by omega), add_zero]

private theorem setIntegral_Iio_real_eq_zero {g : ℝ → ℝ}
    (hg : Integrable g unitIntervalVolume)
    (hcoeff : ∀ n : ℕ, ∫ x, walshFun n x * g x ∂unitIntervalVolume = 0) (a : ℝ) :
    ∫ x in Set.Iio a, g x ∂unitIntervalVolume = 0 := by
  have restrict_eq : ∀ {s t : Set ℝ}, MeasurableSet s → MeasurableSet t →
      s ∩ Set.Ioo (0 : ℝ) 1 = t ∩ Set.Ioo (0 : ℝ) 1 →
      unitIntervalVolume.restrict s = unitIntervalVolume.restrict t := fun hs ht h ↦ by
    rw [unitIntervalVolume_def, Measure.restrict_restrict hs, Measure.restrict_restrict ht, h]
  rcases le_or_gt a 0 with ha0 | ha0
  · have hzero : unitIntervalVolume.restrict (Set.Iio a) = 0 := by
      rw [unitIntervalVolume_def, Measure.restrict_restrict measurableSet_Iio]
      have : Set.Iio a ∩ Set.Ioo (0 : ℝ) 1 = ∅ := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioo, Set.mem_empty_iff_false,
          iff_false]; rintro ⟨h1, h2, _⟩; linarith
      rw [this, Measure.restrict_empty]
    rw [hzero, integral_zero_measure]
  · rcases le_or_gt 1 a with ha1 | ha1
    · have h1 := setIntegral_Ico_dyadic_real_eq_zero hg hcoeff 0 1 le_rfl
      have heq : Set.Iio a ∩ Set.Ioo (0 : ℝ) 1 =
          Set.Ico (0 : ℝ) ((1 : ℕ) / 2 ^ 0) ∩ Set.Ioo (0 : ℝ) 1 := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioo, Set.mem_Ico,
          Nat.cast_one, pow_zero, div_one]
        exact ⟨fun ⟨_, h0, h1⟩ ↦ ⟨⟨h0.le, h1⟩, h0, h1⟩,
          fun ⟨⟨_, h1⟩, h0, _⟩ ↦ ⟨by linarith, h0, h1⟩⟩
      rw [restrict_eq measurableSet_Iio measurableSet_Ico heq, h1]
    · let K : ℕ → ℕ := fun m ↦ (⌊(2 : ℝ) ^ m * a⌋).toNat
      let a_seq : ℕ → ℝ := fun m ↦ (K m : ℝ) / 2 ^ m
      have hK_eq : ∀ m, (K m : ℝ) = (⌊(2 : ℝ) ^ m * a⌋ : ℝ) := fun m ↦ by
        change (((⌊(2 : ℝ) ^ m * a⌋.toNat : ℤ) : ℝ)) = (⌊(2 : ℝ) ^ m * a⌋ : ℝ)
        rw [Int.toNat_of_nonneg (Int.floor_nonneg.mpr (by positivity))]
      have hK_le : ∀ m, K m ≤ 2 ^ m := fun m ↦ by
        have hf0 : 0 ≤ ⌊(2 : ℝ) ^ m * a⌋ := Int.floor_nonneg.mpr (by positivity)
        have hf1 : ⌊(2 : ℝ) ^ m * a⌋ < (2 ^ m : ℕ) := by
          rw [Int.floor_lt]; push_cast
          linarith [mul_lt_of_lt_one_right (by positivity : (0 : ℝ) < (2 : ℝ) ^ m) ha1]
        exact le_of_lt ((Int.toNat_lt hf0).mpr hf1)
      have hzero : ∀ m, ∫ x in Set.Iio (a_seq m), g x ∂unitIntervalVolume = 0 := fun m ↦ by
        have heq : Set.Iio (a_seq m) ∩ Set.Ioo (0 : ℝ) 1 =
            Set.Ico (0 : ℝ) (a_seq m) ∩ Set.Ioo (0 : ℝ) 1 := by
          ext x; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioo, Set.mem_Ico]
          exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h2.le, h1⟩, h2, h3⟩,
            fun ⟨⟨_, h1⟩, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩
        rw [restrict_eq measurableSet_Iio measurableSet_Ico heq]
        exact setIntegral_Ico_dyadic_real_eq_zero hg hcoeff m (K m) (hK_le m)
      have hmono_a : Monotone a_seq := monotone_nat_of_le_succ fun m ↦ by
        have hfl : (K m : ℝ) ≤ (2 : ℝ) ^ m * a := hK_eq m ▸ Int.floor_le _
        have h2K : ((2 * K m : ℕ) : ℝ) ≤ (2 : ℝ) ^ (m + 1) * a := by
          push_cast; rw [pow_succ']; linarith
        have hle : 2 * (K m : ℝ) ≤ (K (m + 1) : ℝ) := by
          rw [hK_eq (m + 1)]; exact_mod_cast Int.le_floor.mpr (by exact_mod_cast h2K)
        have hpos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
        dsimp only [a_seq]
        rw [pow_succ, div_le_div_iff₀ hpos (mul_pos hpos zero_lt_two)]
        nlinarith
      have hiUnion : (⋃ m, Set.Iio (a_seq m)) = Set.Iio a := by
        ext t; simp only [Set.mem_iUnion, Set.mem_Iio]
        refine ⟨fun ⟨m, htm⟩ ↦ ?_, fun hta ↦ ?_⟩
        · have hpos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
          have hle : a_seq m ≤ a := by
            dsimp only [a_seq]; rw [div_le_iff₀ hpos, hK_eq m, mul_comm]; exact Int.floor_le _
          linarith
        · obtain ⟨m, hm⟩ := exists_nat_gt (1 / (a - t))
          refine ⟨m, ?_⟩
          have hpos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
          have hm2 : (m : ℝ) < (2 : ℝ) ^ m := by exact_mod_cast Nat.lt_two_pow_self
          have h2 : 1 < (2 : ℝ) ^ m * (a - t) :=
            (div_lt_iff₀ (sub_pos.mpr hta)).mp (lt_trans hm hm2)
          have h3 : (2 : ℝ) ^ m * a - 1 < (K m : ℝ) := hK_eq m ▸ Int.sub_one_lt_floor _
          dsimp only [a_seq]; rw [lt_div_iff₀ hpos]; linarith
      have hlim := tendsto_setIntegral_of_monotone (fun _ ↦ measurableSet_Iio)
        (fun _ _ hmn ↦ Set.Iio_subset_Iio (hmono_a hmn)) hg.integrableOn
      rw [hiUnion] at hlim
      simp_rw [hzero, tendsto_const_nhds_iff] at hlim
      exact hlim.symm

private theorem ae_eq_zero_real_of_forall_walsh {g : ℝ → ℝ}
    (hg : Integrable g unitIntervalVolume)
    (hcoeff : ∀ n : ℕ, ∫ x, walshFun n x * g x ∂unitIntervalVolume = 0) :
    g =ᵐ[unitIntervalVolume] 0 := by
  refine Integrable.ae_eq_zero_of_forall_setIntegral_eq_zero hg fun s hs _ ↦ ?_
  induction s, hs using MeasurableSpace.induction_on_inter
      (borel_eq_generateFrom_Iio ℝ) isPiSystem_Iio with
  | empty => simp
  | basic s hs => rcases hs with ⟨a, rfl⟩; exact setIntegral_Iio_real_eq_zero hg hcoeff a
  | compl t ht iht =>
    have hzero : ∫ x, g x ∂unitIntervalVolume = 0 := by simpa using hcoeff 0
    linarith [integral_add_compl ht hg, hzero, iht (measure_lt_top unitIntervalVolume t)]
  | iUnion f hdisj hmeas ih =>
    rw [integral_iUnion hmeas hdisj hg.integrableOn]
    simp [ih]

/-- **Uniqueness of Walsh–Fourier coefficients in `L^1[0, 1]`**: any integrable complex function on
`(0, 1)` whose Walsh–Fourier coefficients all vanish is zero almost everywhere. -/
theorem ae_eq_zero_of_forall_walshCoeff_eq_zero {f : ℝ → ℂ}
    (hf : Integrable f unitIntervalVolume) (hcoeff : ∀ n : ℕ, walshCoeff f n = 0) :
    f =ᵐ[unitIntervalVolume] 0 := by
  have hre : (fun x ↦ (f x).re) =ᵐ[unitIntervalVolume] 0 := by
    refine ae_eq_zero_real_of_forall_walsh hf.re fun n ↦ ?_
    have hint : Integrable (fun x ↦ f x * walshC n x) unitIntervalVolume :=
      integrable_mul_walshC hf n
    have h0 := congrArg Complex.re (hcoeff n)
    rw [walshCoeff_def, ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint] at h0
    simpa [walshC_def, mul_comm] using h0
  have him : (fun x ↦ (f x).im) =ᵐ[unitIntervalVolume] 0 := by
    refine ae_eq_zero_real_of_forall_walsh hf.im fun n ↦ ?_
    have hint : Integrable (fun x ↦ f x * walshC n x) unitIntervalVolume :=
      integrable_mul_walshC hf n
    have h0 := congrArg Complex.im (hcoeff n)
    rw [walshCoeff_def, ← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hint] at h0
    simpa [walshC_def, mul_comm] using h0
  filter_upwards [hre, him] with x hrx hix
  exact Complex.ext hrx hix

/-- The orthogonal complement of the span of `walshLp 2` in `Lp ℂ 2 unitIntervalVolume` is
trivial. -/
theorem orthogonal_span_range_walshLp_eq_bot :
    (Submodule.span ℂ (Set.range (walshLp 2)))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro f hf
  have hcoeff : ∀ n : ℕ, walshCoeff f n = 0 := fun n ↦ by
    rw [← inner_walshLp_eq_walshCoeff]
    exact hf (walshLp 2 n) (Submodule.subset_span ⟨n, rfl⟩)
  rw [Lp.ext_iff]
  exact (ae_eq_zero_of_forall_walshCoeff_eq_zero ((Lp.memLp f).integrable one_le_two) hcoeff).trans
    (Lp.coeFn_zero ℂ 2 unitIntervalVolume).symm

/-- **The complex Walsh Hilbert basis** of `L^2[0, 1]`. -/
noncomputable def walshHilbertBasisC : HilbertBasis ℕ ℂ (Lp ℂ 2 unitIntervalVolume) :=
  HilbertBasis.mkOfOrthogonalEqBot orthonormal_walshLp_two orthogonal_span_range_walshLp_eq_bot

@[simp]
theorem coe_walshHilbertBasisC : ⇑walshHilbertBasisC = walshLp 2 :=
  HilbertBasis.coe_mkOfOrthogonalEqBot orthonormal_walshLp_two orthogonal_span_range_walshLp_eq_bot

@[simp]
theorem walshHilbertBasisC_repr_apply (f : Lp ℂ 2 unitIntervalVolume) (n : ℕ) :
    walshHilbertBasisC.repr f n = walshCoeff f n := by
  rw [HilbertBasis.repr_apply_apply, coe_walshHilbertBasisC, inner_walshLp_eq_walshCoeff]

/-- Parseval identity in complex `L^2[0, 1]` for the Walsh system. -/
theorem tsum_norm_sq_walshCoeff (f : Lp ℂ 2 unitIntervalVolume) :
    ∑' n : ℕ, ‖walshCoeff f n‖ ^ 2 = ‖f‖ ^ 2 := by
  have hnorm : ‖walshHilbertBasisC.repr f‖ = ‖f‖ :=
    walshHilbertBasisC.repr.norm_map f
  have htsum : ‖walshHilbertBasisC.repr f‖ ^ 2 = ∑' n : ℕ, ‖walshCoeff f n‖ ^ 2 := by
    have hpos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
    rw [lp.norm_eq_tsum_rpow hpos]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, one_div]
    rw [← Real.rpow_two, ← Real.rpow_mul (tsum_nonneg fun _ ↦ sq_nonneg _)]
    norm_num [walshHilbertBasisC_repr_apply]
  exact htsum.symm.trans (by rw [hnorm])

/-- Submodule of finite linear combinations of Walsh functions in `Lp ℂ p unitIntervalVolume`. -/
noncomputable def walshSpan (p : ℝ≥0∞) : Submodule ℂ (Lp ℂ p unitIntervalVolume) :=
  Submodule.span ℂ (Set.range (walshLp p))

theorem walshSpan_def (p : ℝ≥0∞) :
    walshSpan p = Submodule.span ℂ (Set.range (walshLp p)) := by
  rw [walshSpan]

theorem walshLp_mem_walshSpan (p : ℝ≥0∞) (n : ℕ) :
    walshLp p n ∈ walshSpan p :=
  Submodule.subset_span ⟨n, rfl⟩

/-- **Density of finite Walsh linear combinations in `L^p[0, 1]`** for all `1 ≤ p < ∞`. -/
theorem dense_walshSpan (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    (walshSpan p).topologicalClosure = ⊤ := by
  rw [eq_top_iff]
  intro f _
  rw [(walshSpan p).mem_topologicalClosure_iff_forall_dual_eq_zero]
  intro φ hφ
  let q := p.conjExponent
  have hq_conj : p.HolderConjugate q := ENNReal.HolderConjugate.conjExponent Fact.out
  have hqp : q.HolderConjugate p := hq_conj.symm
  have hq_fact : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  let g : Lp ℂ q unitIntervalVolume :=
    (MeasureTheory.Lp.dualEquivOfHolderConjugate ℂ unitIntervalVolume q p hp).symm φ
  have hg_int : Integrable (g : ℝ → ℂ) unitIntervalVolume := (Lp.memLp g).integrable Fact.out
  have hg_coeff : ∀ n : ℕ, walshCoeff g n = 0 := fun n ↦ by
    have h0 := hφ (walshLp p n) (walshLp_mem_walshSpan p n)
    have hpair := MeasureTheory.Lp.integral_dualEquivOfHolderConjugate_symm_mul
      (𝕜 := ℂ) (μ := unitIntervalVolume) (p := q) (q := p) hp φ (walshLp p n)
    rw [h0] at hpair
    rw [walshCoeff_def, ← hpair]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_walshLp p n] with x hx
    dsimp only [g]
    simp [hx]
  have hg_zero : g = 0 := by
    rw [Lp.ext_iff]
    exact (ae_eq_zero_of_forall_walshCoeff_eq_zero hg_int hg_coeff).trans
      (Lp.coeFn_zero ℂ q unitIntervalVolume).symm
  have hφ_zero : φ = 0 := by
    have := MeasureTheory.Lp.toDual_dualEquivOfHolderConjugate_symm
      (𝕜 := ℂ) (μ := unitIntervalVolume) (p := q) (q := p) hp φ
    change MeasureTheory.Lp.toDual ℂ unitIntervalVolume q p g = φ at this
    rw [← this, hg_zero, map_zero]
  simp [hφ_zero]

/-- `Lp ℂ p unitIntervalVolume` is infinite-dimensional for every `p : ℝ≥0∞`. -/
theorem not_finiteDimensional_Lp_unitIntervalVolume (p : ℝ≥0∞) :
    ¬ FiniteDimensional ℂ (Lp ℂ p unitIntervalVolume) := by
  intro hfin
  have hli : LinearIndependent ℂ (walshLp p) := by
    rw [linearIndependent_iff']
    intro s c hc n hn
    have hcoeff : walshCoeff (⇑(∑ i ∈ s, c i • walshLp p i)) n = 0 := by
      rw [hc]
      simp [walshCoeff_def]
    have hsum : (⇑(∑ i ∈ s, c i • walshLp p i) : ℝ → ℂ) =ᵐ[unitIntervalVolume]
        fun x ↦ ∑ i ∈ s, c i * walshC i x := by
      have h1 := Lp.coeFn_fun_finsetSum s (fun i ↦ c i • walshLp p i)
      have h2 : ∀ i ∈ s, (⇑(c i • walshLp p i) : ℝ → ℂ) =ᵐ[unitIntervalVolume]
          fun x ↦ c i * walshC i x := fun i _ ↦ by
        filter_upwards [Lp.coeFn_smul (c i) (walshLp p i), coeFn_walshLp p i] with x hx1 hx2
        rw [hx1, Pi.smul_apply, hx2, smul_eq_mul]
      filter_upwards [h1, (ae_ball_iff (Finset.countable_toSet s)).mpr h2] with x hx1 hx2
      rw [hx1]
      exact Finset.sum_congr rfl fun i hi ↦ hx2 i hi
    rw [walshCoeff_congr_ae hsum n, walshCoeff_def] at hcoeff
    have hint : ∀ i ∈ s, Integrable (fun x ↦ c i * walshC i x * walshC n x) unitIntervalVolume :=
      fun i _ ↦ by
        have hb := (((memLp_walshC (1 : ℝ≥0∞) i).integrable le_rfl).const_mul (c i)).bdd_mul
          (measurable_walshC n).aestronglyMeasurable
          (Filter.Eventually.of_forall fun _ ↦ by rw [norm_walshC])
        exact hb.congr (Filter.Eventually.of_forall fun x ↦ by dsimp only; ring)
    simp_rw [Finset.sum_mul] at hcoeff
    rw [integral_finsetSum s hint] at hcoeff
    have heval : ∑ i ∈ s, ∫ x, c i * walshC i x * walshC n x ∂unitIntervalVolume = c n := by
      have hterm : ∀ i ∈ s,
          ∫ x, c i * walshC i x * walshC n x ∂unitIntervalVolume = if i = n then c i else 0 :=
        fun i _ ↦ by
          simp_rw [mul_assoc, integral_const_mul, integral_walshC_mul_walshC]
          split_ifs <;> simp
      rw [Finset.sum_congr rfl hterm]
      simp [hn]
    rwa [heval] at hcoeff
  have := hli.finite
  exact not_finite ℕ

end UniquenessAndDensity

section Multipliers

/-- A bounded operator `T : Lp ℂ p →L[ℂ] Lp ℂ q` is a **Walsh multiplier** with symbol
`a : ℕ → ℂ` if `T (walshLp p n) = a n • walshLp q n` for every `n : ℕ`. -/
def IsWalshMultiplier {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (a : ℕ → ℂ)
    (T : Lp ℂ p unitIntervalVolume →L[ℂ] Lp ℂ q unitIntervalVolume) : Prop :=
  ∀ n : ℕ, T (walshLp p n) = a n • walshLp q n

theorem isWalshMultiplier_def {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (a : ℕ → ℂ)
    (T : Lp ℂ p unitIntervalVolume →L[ℂ] Lp ℂ q unitIntervalVolume) :
    IsWalshMultiplier a T = ∀ n : ℕ, T (walshLp p n) = a n • walshLp q n := by
  rw [IsWalshMultiplier]

@[simp]
theorem isWalshMultiplier_iff {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] {a : ℕ → ℂ}
    {T : Lp ℂ p unitIntervalVolume →L[ℂ] Lp ℂ q unitIntervalVolume} :
    IsWalshMultiplier a T ↔ ∀ n : ℕ, T (walshLp p n) = a n • walshLp q n := by
  rw [isWalshMultiplier_def]

theorem IsWalshMultiplier.apply_walshLp {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] {a : ℕ → ℂ}
    {T : Lp ℂ p unitIntervalVolume →L[ℂ] Lp ℂ q unitIntervalVolume}
    (hT : IsWalshMultiplier a T) (n : ℕ) : T (walshLp p n) = a n • walshLp q n :=
  (isWalshMultiplier_iff.mp hT) n

theorem IsWalshMultiplier.norm_symbol_le {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    {a : ℕ → ℂ} {T : Lp ℂ p unitIntervalVolume →L[ℂ] Lp ℂ q unitIntervalVolume}
    (hT : IsWalshMultiplier a T) (n : ℕ) : ‖a n‖ ≤ ‖T‖ := by
  have h := T.le_opNorm (walshLp p n)
  rw [hT.apply_walshLp n, norm_smul, norm_walshLp, norm_walshLp, mul_one, mul_one] at h
  exact h

/-- For `1 ≤ p < ∞` and `1 ≤ q`, a bounded Walsh multiplier multiplies every Walsh–Fourier
coefficient by `a m`. -/
theorem IsWalshMultiplier.walshCoeff_apply {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hp : p ≠ ∞) {a : ℕ → ℂ} {T : Lp ℂ p unitIntervalVolume →L[ℂ] Lp ℂ q unitIntervalVolume}
    (hT : IsWalshMultiplier a T) (f : Lp ℂ p unitIntervalVolume) (m : ℕ) :
    walshCoeff (T f) m = a m * walshCoeff f m := by
  let L₁ : Lp ℂ p unitIntervalVolume →L[ℂ] ℂ := (walshCoeffCLM q m).comp T
  let L₂ : Lp ℂ p unitIntervalVolume →L[ℂ] ℂ := a m • walshCoeffCLM p m
  have hdense : Dense (Submodule.span ℂ (Set.range (walshLp p)) :
      Set (Lp ℂ p unitIntervalVolume)) := by
    rw [← walshSpan_def]
    exact Submodule.dense_iff_topologicalClosure_eq_top.mpr (dense_walshSpan p hp)
  have hEq : L₁ = L₂ := by
    refine ContinuousLinearMap.ext_on hdense fun y hy ↦ ?_
    rcases hy with ⟨n, rfl⟩
    simp only [L₁, L₂, ContinuousLinearMap.comp_apply, smul_apply,
      walshCoeffCLM_apply, hT.apply_walshLp n, smul_eq_mul]
    have hmap : walshCoeff (⇑(a n • walshLp q n)) m = a n * walshCoeff (walshLp q n) m := by
      change walshCoeffCLM q m (a n • walshLp q n) = a n * walshCoeffCLM q m (walshLp q n)
      rw [map_smul, smul_eq_mul, walshCoeffCLM_apply]
    rw [hmap, walshCoeff_walshLp, walshCoeff_walshLp]
    split_ifs with hnm
    · subst hnm; ring
    · simp
  exact congrArg (fun L ↦ L f) hEq

/-- For `1 ≤ p < ∞`, a bounded Walsh multiplier is uniquely determined by its symbol. -/
theorem IsWalshMultiplier.eq_of_isWalshMultiplier {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hp : p ≠ ∞) {a : ℕ → ℂ} {T₁ T₂ : Lp ℂ p unitIntervalVolume →L[ℂ] Lp ℂ q unitIntervalVolume}
    (h₁ : IsWalshMultiplier a T₁) (h₂ : IsWalshMultiplier a T₂) : T₁ = T₂ := by
  have hdense : Dense (Submodule.span ℂ (Set.range (walshLp p)) :
      Set (Lp ℂ p unitIntervalVolume)) := by
    rw [← walshSpan_def]
    exact Submodule.dense_iff_topologicalClosure_eq_top.mpr (dense_walshSpan p hp)
  refine ContinuousLinearMap.ext_on hdense fun y hy ↦ ?_
  rcases hy with ⟨n, rfl⟩
  rw [h₁.apply_walshLp n, h₂.apply_walshLp n]

theorem IsWalshMultiplier.sub_scalar {p : ℝ≥0∞} [Fact (1 ≤ p)] {a : ℕ → ℂ}
    {T : Lp ℂ p unitIntervalVolume →L[ℂ] Lp ℂ p unitIntervalVolume}
    (hT : IsWalshMultiplier a T) (μ : ℂ) :
    IsWalshMultiplier (fun n ↦ a n - μ) (T - μ • ContinuousLinearMap.id ℂ _) := by
  rw [isWalshMultiplier_iff]
  intro n
  simp [hT.apply_walshLp n, sub_smul]

/-- Finite-rank Walsh multiplier truncation `T_a^{(N)} f = ∑_{n ≤ N} a_n \hat f(n) W_n`. -/
noncomputable def walshMultiplierTrunc (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (a : ℕ → ℂ) (N : ℕ) :
    Lp ℂ p unitIntervalVolume →L[ℂ] Lp ℂ q unitIntervalVolume :=
  ∑ n ∈ Finset.range (N + 1), (a n • walshCoeffCLM p n).smulRight (walshLp q n)

theorem walshMultiplierTrunc_def (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (a : ℕ → ℂ) (N : ℕ) :
    walshMultiplierTrunc p q a N =
      ∑ n ∈ Finset.range (N + 1), (a n • walshCoeffCLM p n).smulRight (walshLp q n) := by
  rw [walshMultiplierTrunc]

@[simp]
theorem walshMultiplierTrunc_apply (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (a : ℕ → ℂ) (N : ℕ) (f : Lp ℂ p unitIntervalVolume) :
    walshMultiplierTrunc p q a N f =
      ∑ n ∈ Finset.range (N + 1), (a n * walshCoeff f n) • walshLp q n := by
  rw [walshMultiplierTrunc_def, sum_apply]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  simp [ContinuousLinearMap.smulRight_apply]

theorem isCompactOperator_walshMultiplierTrunc (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (a : ℕ → ℂ) (N : ℕ) :
    IsCompactOperator (walshMultiplierTrunc p q a N) := by
  rw [walshMultiplierTrunc_def]
  induction Finset.range (N + 1) using Finset.induction_on with
  | empty => simpa using isCompactOperator_zero
  | @insert k s hks ih =>
    rw [Finset.sum_insert hks]
    refine IsCompactOperator.add ?_ ih
    have hcomp : ((a k • walshCoeffCLM p k).smulRight (walshLp q k) :
        Lp ℂ p unitIntervalVolume →L[ℂ] Lp ℂ q unitIntervalVolume) =
        (ContinuousLinearMap.toSpanSingleton ℂ (walshLp q k)).comp
          (a k • walshCoeffCLM p k) := by
      ext f
      simp [ContinuousLinearMap.toSpanSingleton_apply, smul_smul]
    rw [hcomp]
    exact (isCompactOperator_of_locallyCompactSpace_rng
      (ContinuousLinearMap.toSpanSingleton ℂ (walshLp q k))).comp_clm _

/-- Banach-space transpose of a Walsh multiplier `T : L^p → L^p` (`1 ≤ p < ∞`), realized on
`L^q` (`p.HolderConjugate q`) via `MeasureTheory.Lp.dualEquivOfHolderConjugate`. -/
noncomputable def walshMultiplierTranspose (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [hpq : p.HolderConjugate q] (hp : p ≠ ∞)
    (T : Lp ℂ p unitIntervalVolume →L[ℂ] Lp ℂ p unitIntervalVolume) :
    Lp ℂ q unitIntervalVolume →L[ℂ] Lp ℂ q unitIntervalVolume :=
  let _ : q.HolderConjugate p := hpq.symm
  let e := MeasureTheory.Lp.dualEquivOfHolderConjugate ℂ unitIntervalVolume q p hp
  (e.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp (ContinuousLinearMap.precomp ℂ T)).comp
    e.toContinuousLinearEquiv.toContinuousLinearMap

theorem isCompactOperator_walshMultiplierTranspose_iff (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [hpq : p.HolderConjugate q] (hp : p ≠ ∞)
    (T : Lp ℂ p unitIntervalVolume →L[ℂ] Lp ℂ p unitIntervalVolume) :
    IsCompactOperator (walshMultiplierTranspose p q hp T) ↔ IsCompactOperator T := by
  let _ : q.HolderConjugate p := hpq.symm
  let e := MeasureTheory.Lp.dualEquivOfHolderConjugate ℂ unitIntervalVolume q p hp
  have hpre : IsCompactOperator (ContinuousLinearMap.precomp ℂ T) ↔ IsCompactOperator T :=
    ContinuousLinearMap.isCompactOperator_precomp_iff
  constructor
  · intro h
    rw [← hpre]
    have hrec : (ContinuousLinearMap.precomp ℂ T :
          StrongDual ℂ (Lp ℂ p unitIntervalVolume) →
          StrongDual ℂ (Lp ℂ p unitIntervalVolume)) =
        (e.toContinuousLinearEquiv.toContinuousLinearMap) ∘
          (walshMultiplierTranspose p q hp T) ∘
          (e.symm.toContinuousLinearEquiv.toContinuousLinearMap) := by
      ext1 φ
      simp [walshMultiplierTranspose, e]
    rw [hrec]
    exact (h.comp_clm _).clm_comp _
  · intro h
    have hpreT : IsCompactOperator (ContinuousLinearMap.precomp ℂ T) := hpre.mpr h
    exact (hpreT.comp_clm e.toContinuousLinearEquiv.toContinuousLinearMap).clm_comp
      e.symm.toContinuousLinearEquiv.toContinuousLinearMap

theorem IsWalshMultiplier.isWalshMultiplier_transpose (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [hpq : p.HolderConjugate q] (hp : p ≠ ∞) {a : ℕ → ℂ}
    {T : Lp ℂ p unitIntervalVolume →L[ℂ] Lp ℂ p unitIntervalVolume}
    (hT : IsWalshMultiplier a T) :
    IsWalshMultiplier a (walshMultiplierTranspose p q hp T) := by
  let _ : q.HolderConjugate p := hpq.symm
  let e := MeasureTheory.Lp.dualEquivOfHolderConjugate ℂ unitIntervalVolume q p hp
  rw [isWalshMultiplier_iff]
  intro n
  apply e.injective
  ext f
  change e (walshMultiplierTranspose p q hp T (walshLp q n)) f =
    e (a n • walshLp q n) f
  have hcomp : e (walshMultiplierTranspose p q hp T (walshLp q n)) f =
      e (walshLp q n) (T f) := by
    simp [walshMultiplierTranspose, e]
  rw [hcomp, MeasureTheory.Lp.dualEquivOfHolderConjugate_apply, map_smul,
    smul_apply, MeasureTheory.Lp.dualEquivOfHolderConjugate_apply,
    smul_eq_mul, ← integral_const_mul]
  have h1 : ∫ x, (walshLp q n : ℝ → ℂ) x * (T f : ℝ → ℂ) x ∂unitIntervalVolume =
      walshCoeff (T f) n := by
    rw [walshCoeff_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_walshLp q n] with x hx
    rw [hx, mul_comm]
  have h2 : ∫ x, a n * ((walshLp q n : ℝ → ℂ) x * (f : ℝ → ℂ) x) ∂unitIntervalVolume =
      a n * walshCoeff f n := by
    rw [walshCoeff_def, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_walshLp q n] with x hx
    rw [hx]
    ring
  rw [h1, h2, hT.walshCoeff_apply hp f n]

end Multipliers

section WalshDistance

private theorem measure_walshFun_eq_and_ne {n m : ℕ} (hnm : n ≠ m) :
    unitIntervalVolume {x : ℝ | walshFun n x = walshFun m x} = 1 / 2 ∧
    unitIntervalVolume {x : ℝ | walshFun n x ≠ walshFun m x} = 1 / 2 := by
  let E : Set ℝ := {x : ℝ | walshFun n x = walshFun m x}
  let F : Set ℝ := {x : ℝ | walshFun n x ≠ walshFun m x}
  have hEm : MeasurableSet E := measurableSet_eq_fun (measurable_walshFun n) (measurable_walshFun m)
  have hFm : MeasurableSet F := hEm.compl
  have hEF_univ : E ∪ F = Set.univ := Set.union_compl_self E
  have hEF_disj : Disjoint E F := disjoint_compl_right
  have hsum_meas : unitIntervalVolume.real E + unitIntervalVolume.real F = 1 := by
    have h1 := measureReal_union hEF_disj hFm
      (measure_ne_top unitIntervalVolume E) (measure_ne_top unitIntervalVolume F)
    rw [hEF_univ, measureReal_def, measure_univ] at h1
    simpa using h1.symm
  have hint : ∫ x, walshFun n x * walshFun m x ∂unitIntervalVolume = 0 := by
    have hL2 : ∫ x, walshFun n x * walshFun m x ∂unitIntervalVolume = ⟪walshL2 n, walshL2 m⟫_ℝ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_walshL2 n, coeFn_walshL2 m] with x hn hm
      simp [hn, hm, RCLike.inner_apply, mul_comm]
    rw [hL2, inner_walshL2]
    simp [hnm]
  have hsplit : ∫ x, walshFun n x * walshFun m x ∂unitIntervalVolume =
      unitIntervalVolume.real E - unitIntervalVolume.real F := by
    have hprod_E : ∀ x ∈ E, walshFun n x * walshFun m x = 1 := fun x hx ↦ by
      change walshFun n x = walshFun m x at hx
      rw [hx, ← sq, walshFun_sq]
    have hprod_F : ∀ x ∈ F, walshFun n x * walshFun m x = -1 := fun x hx ↦ by
      change walshFun n x ≠ walshFun m x at hx
      have h1 : walshFun n x = 1 ∨ walshFun n x = -1 := sq_eq_one_iff.mp (walshFun_sq n x)
      have h2 : walshFun m x = 1 ∨ walshFun m x = -1 := sq_eq_one_iff.mp (walshFun_sq m x)
      rcases h1 with hn1 | hn1 <;> rcases h2 with hm1 | hm1 <;> simp_all
    have hint_on : Integrable (fun x ↦ walshFun n x * walshFun m x) unitIntervalVolume :=
      Integrable.of_mem_Icc (-1) 1
        ((measurable_walshFun n).mul (measurable_walshFun m)).aemeasurable
        (Filter.Eventually.of_forall fun x ↦ by
          have : |walshFun n x * walshFun m x| = 1 := by
            rw [abs_mul, abs_walshFun, abs_walshFun, mul_one]
          exact abs_le.mp (le_of_eq this))
    rw [← setIntegral_univ, ← hEF_univ, setIntegral_union hEF_disj hFm hint_on.integrableOn
      hint_on.integrableOn, setIntegral_congr_fun hEm hprod_E,
      setIntegral_congr_fun hFm hprod_F]
    simp [smul_eq_mul, sub_eq_add_neg]
  have hsub : unitIntervalVolume.real E - unitIntervalVolume.real F = 0 := hsplit.symm.trans hint
  have hEr : unitIntervalVolume.real E = 1 / 2 := by linarith
  have hFr : unitIntervalVolume.real F = 1 / 2 := by linarith
  refine ⟨?_, ?_⟩
  · rw [← ofReal_measureReal (s := E), hEr, ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  · rw [← ofReal_measureReal (s := F), hFr, ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num

/-- **Norm of weighted difference of distinct Walsh functions**: for `1 ≤ p < ∞`, `n ≠ m`, and
`α β ≥ 0`, `‖(α : ℂ) • walshLp p n - (β : ℂ) • walshLp p m‖ ^ p =
(1 / 2) * |α - β| ^ p + (1 / 2) * (α + β) ^ p`. -/
theorem norm_rpow_smul_walshLp_sub {p : ℝ} (hp : 1 ≤ p) {n m : ℕ} (hnm : n ≠ m)
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    ‖(α : ℂ) • walshLp (ENNReal.ofReal p) n - (β : ℂ) • walshLp (ENNReal.ofReal p) m‖ ^ p =
      (1 / 2 : ℝ) * |α - β| ^ p + (1 / 2 : ℝ) * (α + β) ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hp_fact : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal hp⟩
  let q := ENNReal.ofReal p
  have hq0 : q ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hq_top : q ≠ ∞ := ENNReal.ofReal_ne_top
  have hq_real : q.toReal = p := ENNReal.toReal_ofReal hp0.le
  have hae : (⇑((α : ℂ) • walshLp q n - (β : ℂ) • walshLp q m) : ℝ → ℂ) =ᵐ[unitIntervalVolume]
      fun x ↦ ((α * walshFun n x - β * walshFun m x : ℝ) : ℂ) := by
    filter_upwards [Lp.coeFn_sub ((α : ℂ) • walshLp q n) ((β : ℂ) • walshLp q m),
      Lp.coeFn_smul (α : ℂ) (walshLp q n), Lp.coeFn_smul (β : ℂ) (walshLp q m),
      coeFn_walshLp q n, coeFn_walshLp q m] with x hsub hsm1 hsm2 hn hm
    rw [hsub, Pi.sub_apply, hsm1, hsm2, Pi.smul_apply, Pi.smul_apply, hn, hm, walshC_def,
      walshC_def, smul_eq_mul, smul_eq_mul]
    push_cast
    rfl
  have hmeas : AEStronglyMeasurable
      (fun x ↦ ((α * walshFun n x - β * walshFun m x : ℝ) : ℂ)) unitIntervalVolume :=
    (Complex.continuous_ofReal.measurable.comp
      ((measurable_const.mul (measurable_walshFun n)).sub
        (measurable_const.mul (measurable_walshFun m)))).aestronglyMeasurable
  rw [Lp.norm_def, eLpNorm_congr_ae hae, eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq_top hmeas,
    hq_real, ENNReal.toReal_rpow, ← ENNReal.rpow_mul, one_div,
    inv_mul_cancel₀ hp0.ne', ENNReal.rpow_one]
  let E : Set ℝ := {x : ℝ | walshFun n x = walshFun m x}
  let F : Set ℝ := {x : ℝ | walshFun n x ≠ walshFun m x}
  have hEm : MeasurableSet E := measurableSet_eq_fun (measurable_walshFun n) (measurable_walshFun m)
  have hFm : MeasurableSet F := hEm.compl
  obtain ⟨hmE, hmF⟩ := measure_walshFun_eq_and_ne hnm
  have hl_E : ∫⁻ x in E, ‖((α * walshFun n x - β * walshFun m x : ℝ) : ℂ)‖ₑ ^ p
      ∂unitIntervalVolume = ENNReal.ofReal (|α - β| ^ p) * (1 / 2 : ℝ≥0∞) := by
    have hfun : ∀ x ∈ E, ‖((α * walshFun n x - β * walshFun m x : ℝ) : ℂ)‖ₑ ^ p =
        ENNReal.ofReal (|α - β| ^ p) := fun x hx ↦ by
      change walshFun n x = walshFun m x at hx
      rw [hx, ← sub_mul, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_walshFun,
        mul_one, ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le]
    rw [setLIntegral_congr_fun hEm hfun, setLIntegral_const, hmE]
  have hl_F : ∫⁻ x in F, ‖((α * walshFun n x - β * walshFun m x : ℝ) : ℂ)‖ₑ ^ p
      ∂unitIntervalVolume = ENNReal.ofReal ((α + β) ^ p) * (1 / 2 : ℝ≥0∞) := by
    have hfun : ∀ x ∈ F, ‖((α * walshFun n x - β * walshFun m x : ℝ) : ℂ)‖ₑ ^ p =
        ENNReal.ofReal ((α + β) ^ p) := fun x hx ↦ by
      change walshFun n x ≠ walshFun m x at hx
      have h1 : walshFun n x = 1 ∨ walshFun n x = -1 := sq_eq_one_iff.mp (walshFun_sq n x)
      have h2 : walshFun m x = 1 ∨ walshFun m x = -1 := sq_eq_one_iff.mp (walshFun_sq m x)
      have hval : |α * walshFun n x - β * walshFun m x| = α + β := by
        rcases h1 with hn1 | hn1 <;> rcases h2 with hm1 | hm1
        · exact absurd (hn1.trans hm1.symm) hx
        · rw [hn1, hm1]; simp [abs_of_nonneg (add_nonneg hα hβ)]
        · rw [hn1, hm1]
          rw [show α * -1 - β * 1 = -(α + β) by ring, abs_neg,
            abs_of_nonneg (add_nonneg hα hβ)]
        · exact absurd (hn1.trans hm1.symm) hx
      rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, hval,
        ← ENNReal.ofReal_rpow_of_nonneg (add_nonneg hα hβ) hp0.le]
    rw [setLIntegral_congr_fun hFm hfun, setLIntegral_const, hmF]
  have hadd : ∫⁻ x, ‖((α * walshFun n x - β * walshFun m x : ℝ) : ℂ)‖ₑ ^ p ∂unitIntervalVolume =
      (∫⁻ x in E, ‖((α * walshFun n x - β * walshFun m x : ℝ) : ℂ)‖ₑ ^ p ∂unitIntervalVolume) +
      (∫⁻ x in F, ‖((α * walshFun n x - β * walshFun m x : ℝ) : ℂ)‖ₑ ^ p ∂unitIntervalVolume) := by
    have hEF : E ∪ F = Set.univ := Set.union_compl_self E
    have hdisj : Disjoint E F := disjoint_compl_right
    rw [← setLIntegral_univ, ← hEF, lintegral_union hFm hdisj]
  rw [hadd, hl_E, hl_F, ENNReal.toReal_add
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by norm_num))
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by norm_num))]
  have h12 : ((1 / 2 : ℝ≥0∞)).toReal = (1 / 2 : ℝ) := by norm_num
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, h12,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)]
  ring

/-- **Lemma 2.7 (`\label{lem:WalshDistance}`)**: For `1 ≤ p < ∞` and `n ≠ m`,
`‖W_n - W_m‖_{L^p[0,1]} = 2^{1 - 1/p}`. -/
theorem norm_walshLp_sub_walshLp {p : ℝ} (hp : 1 ≤ p) {n m : ℕ} (hnm : n ≠ m) :
    ‖walshLp (ENNReal.ofReal p) n - walshLp (ENNReal.ofReal p) m‖ = (2 : ℝ) ^ (1 - 1 / p) := by
  have _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal hp⟩
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have h := norm_rpow_smul_walshLp_sub hp hnm zero_le_one zero_le_one
  simp only [Complex.ofReal_one, one_smul, sub_self, abs_zero, Real.zero_rpow hp0.ne',
    mul_zero, zero_add] at h
  have hpow : ‖walshLp (ENNReal.ofReal p) n - walshLp (ENNReal.ofReal p) m‖ ^ p =
      (2 : ℝ) ^ (p - 1) := by
    rw [h]
    have h2 : (1 + 1 : ℝ) = 2 := by norm_num
    rw [h2, one_div, mul_comm, Real.rpow_sub two_pos, Real.rpow_one, div_eq_mul_inv]
  have hnn : 0 ≤ ‖walshLp (ENNReal.ofReal p) n - walshLp (ENNReal.ofReal p) m‖ := norm_nonneg _
  calc ‖walshLp (ENNReal.ofReal p) n - walshLp (ENNReal.ofReal p) m‖
      = (‖walshLp (ENNReal.ofReal p) n - walshLp (ENNReal.ofReal p) m‖ ^ p) ^ (1 / p) := by
        rw [← Real.rpow_mul hnn, mul_one_div_cancel hp0.ne', Real.rpow_one]
    _ = ((2 : ℝ) ^ (p - 1)) ^ (1 / p) := by rw [hpow]
    _ = (2 : ℝ) ^ (1 - 1 / p) := by
        rw [← Real.rpow_mul zero_le_two]
        congr 1
        field_simp [hp0.ne']

/-- **Remark 2.8 (`p = ∞`)**: For `n ≠ m`, `‖W_n - W_m‖_{L^∞[0,1]} = 2`. -/
theorem norm_walshLp_sub_walshLp_top {n m : ℕ} (hnm : n ≠ m) :
    ‖walshLp ∞ n - walshLp ∞ m‖ = 2 := by
  have hae : (⇑(walshLp ∞ n - walshLp ∞ m) : ℝ → ℂ) =ᵐ[unitIntervalVolume]
      fun x ↦ walshC n x - walshC m x := by
    filter_upwards [Lp.coeFn_sub (walshLp ∞ n) (walshLp ∞ m), coeFn_walshLp ∞ n,
      coeFn_walshLp ∞ m] with x hsub hn hm
    rw [hsub, Pi.sub_apply, hn, hm]
  have hmeas : AEStronglyMeasurable (fun x ↦ walshC n x - walshC m x) unitIntervalVolume :=
    ((measurable_walshC n).sub (measurable_walshC m)).aestronglyMeasurable
  rw [Lp.norm_def, eLpNorm_congr_ae hae, eLpNorm_exponent_top hmeas]
  apply le_antisymm
  · refine ENNReal.toReal_le_of_le_ofReal (by norm_num) ?_
    refine eLpNormEssSup_le_of_ae_eNorm_bound (Filter.Eventually.of_forall fun x ↦ ?_)
    have hle : ‖walshC n x - walshC m x‖ ≤ 2 := by
      calc ‖walshC n x - walshC m x‖ ≤ ‖walshC n x‖ + ‖walshC m x‖ := norm_sub_le _ _
        _ = 2 := by rw [norm_walshC, norm_walshC]; norm_num
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal hle
  · have hmF : unitIntervalVolume {x : ℝ | walshFun n x ≠ walshFun m x} = 1 / 2 :=
      (measure_walshFun_eq_and_ne hnm).2
    have hpos_meas : unitIntervalVolume {x : ℝ | walshFun n x ≠ walshFun m x} ≠ 0 := by
      rw [hmF]; norm_num
    have hle_ess : (2 : ℝ≥0∞) ≤ eLpNormEssSup (fun x ↦ walshC n x - walshC m x)
        unitIntervalVolume := by
      by_contra! hlt
      have hae_lt : ∀ᵐ x ∂unitIntervalVolume, ‖walshC n x - walshC m x‖ₑ < 2 :=
        (ae_le_essSup (μ := unitIntervalVolume)
          (f := fun x ↦ ‖walshC n x - walshC m x‖ₑ)).mono fun _ hx ↦ hx.trans_lt hlt
      have hsub : {x : ℝ | walshFun n x ≠ walshFun m x} ⊆
          {x : ℝ | ¬ ‖walshC n x - walshC m x‖ₑ < 2} := by
        intro x hx
        change walshFun n x ≠ walshFun m x at hx
        have h1 : walshFun n x = 1 ∨ walshFun n x = -1 := sq_eq_one_iff.mp (walshFun_sq n x)
        have h2 : walshFun m x = 1 ∨ walshFun m x = -1 := sq_eq_one_iff.mp (walshFun_sq m x)
        have hnorm : ‖walshC n x - walshC m x‖ = 2 := by
          rw [walshC_def, walshC_def, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
          rcases h1 with hn1 | hn1 <;> rcases h2 with hm1 | hm1 <;> simp_all <;> norm_num
        rw [Set.mem_ofPred_eq, ← ofReal_norm, hnorm]
        norm_num
      exact hpos_meas (measure_mono_null hsub (ae_iff.mp hae_lt))
    have hne_top : eLpNormEssSup (fun x ↦ walshC n x - walshC m x) unitIntervalVolume ≠ ∞ := by
      refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := 2))
        (eLpNormEssSup_le_of_ae_eNorm_bound (Filter.Eventually.of_forall fun x ↦ ?_))
      have hle : ‖walshC n x - walshC m x‖ ≤ 2 :=
        (norm_sub_le _ _).trans (by rw [norm_walshC, norm_walshC]; norm_num)
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal hle
    have hle_real : (2 : ℝ) ≤ (eLpNormEssSup (fun x ↦ walshC n x - walshC m x)
        unitIntervalVolume).toReal := by
      simpa using ENNReal.toReal_mono hne_top hle_ess
    simpa using hle_real

end WalshDistance

end Papers.arxiv_2602_22844

end
