/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elias Zikkos, "Hardy Subspaces with Sparse
   Fourier Spectrum and Muntz Space", arXiv:2606.01105, https://arxiv.org/abs/2606.01105.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_01105.Defs
public import Papers.arxiv_2606_01105.RadialAndClarksonErdos
public import Papers.arxiv_2606_01105.SparseAndLacunary
public import Papers.arxiv_2606_01105.MuntzBiorthogonal

import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Equivalence of Sparse Hardy Subspaces and Müntz–Hardy Spaces (Theorem 1.2)

This module formalizes Theorem 1.2 (`\label{HS}`, Section 4) of `arXiv:2606.01105` (*Hardy
Subspaces with Sparse Fourier Spectrum and Müntz Spaces* by Elias Zikkos), proving that under the
Müntz condition $\sum_{n=0}^\infty 1 / \lambda_n < \infty$:

* `fourierCoeff_apply_eq_inner_biorthogonal`: for $f \in H^2(\mathbb{D}, \Lambda)$,
  $c_{\lambda_n} = \langle f|_{(0,1)}, r_n \rangle_{L^2(0, 1)}$.
* `diskFunction_mem_muntzHardyAnalyticSpace`,
  `exists_unique_hardySubspaceLambdaSeq_of_mem_muntzHardyAnalyticSpace`,
  `hardySubspaceLambdaSeq_eq_muntzHardyAnalyticSpace`: the identity
  $H^2(\mathbb{D}, \Lambda) = \overline{M^2_\Lambda}(\mathbb{D})$ (`\eqref{equivalence}`).
* `norm_sq_eq_tsum_inner_biorthogonal`: the Hardy norm identity
  $\|f\|_{H^2}^2 = \sum_{n=0}^\infty |\langle f|_{(0,1)}, r_n \rangle_{L^2(0,1)}|^2$
  (`\eqref{norms}`).
* `fourierCoeff_eq_radial_biorthogonal_inner`, `fourierCoeff_eq_radial_biorthogonal_integral`,
  `fourierCoeff_eq_radial_biorthogonal_intervalIntegral`: the radial biorthogonal coefficient
  formula
  $$
    c_{\lambda_n} = \left(\int_0^1 f(t e^{i\theta}) \overline{r_n(t)} \, dt\right)
      e^{-i\theta \lambda_n}
  $$
  for every $\theta \in \mathbb{R}$ (in particular $\theta \in [0, 2\pi]$) (`\eqref{coeff}`).
* `theorem_1_2_hardy_muntz_equivalence`: bundled statement of Theorem 1.2.

## Source correspondence

In `EliasZikkos2026HardyMuntzMay31.tex`:

* Section 1 (`\label{HS}`,
  lines 159–175) and Section 4 (lines 433–488): all main results in this module.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_01105

open Filter Finset MeasureTheory Metric Set Submodule Topology
open scoped ENNReal InnerProductSpace Real

/-! ### 1. Biorthogonal Representation of $H^2(\mathbb{D}, \Lambda)$ Coefficients and Norms -/

private lemma toLp_eq_of_ae_eq {f g : ℝ → ℂ} (hf : MemLp f 2 unitIntervalMeasure)
    (hg : MemLp g 2 unitIntervalMeasure) (hae : f =ᵐ[unitIntervalMeasure] g) :
    hf.toLp f = hg.toLp g := by
  refine Lp.ext ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp, hae] with t ht1 ht2 ht3
  rw [ht1, ht3, ht2]

/-- For any $f \in H^2(\mathbb{D}, \Lambda)$ and any `MemLp` witness for its restriction to
`(0, 1)`, the Fourier coefficient $c_{\lambda_n}$ equals $\langle f|_{(0,1)}, r_n \rangle$. -/
theorem fourierCoeff_apply_eq_inner_biorthogonal_memLp {Λ : ℕ → ℕ} (hΛ : IsMuntzSequence Λ)
    {r : ℕ → UnitIntervalL2} (hr : IsBiorthogonalInMuntzSpan Λ r)
    {f : TauCeti.HardySpace} (hf : f ∈ hardySubspaceLambdaSeq Λ)
    (hf_lp : MemLp (fun t : ℝ ↦ f.diskFunction (t : ℂ)) 2 unitIntervalMeasure) (n : ℕ) :
    fourierCoeff (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) (Λ n : ℤ) =
      @inner ℂ UnitIntervalL2 _ (r n) (hf_lp.toLp (fun t : ℝ ↦ f.diskFunction (t : ℂ))) := by
  let f_lp : UnitIntervalL2 := hf_lp.toLp (fun t : ℝ ↦ f.diskFunction (t : ℂ))
  have hmem_span : f_lp ∈ muntzClosedSpanSeq Λ := by
    have h_lp_eq : f_lp =
        (diskFunction_memLp f).toLp (fun t : ℝ ↦ f.diskFunction (t : ℂ)) :=
      toLp_eq_of_ae_eq hf_lp (diskFunction_memLp f) EventuallyEq.rfl
    rw [h_lp_eq]
    exact restrict_mem_muntzClosedSpanSeq_of_mem_hardySubspaceLambdaSeq hf
  have h_eq : Set.EqOn f.diskFunction (muntzExtension Λ r f_lp) (Metric.ball (0 : ℂ) 1) :=
    eqOn_ball_of_toLp_eq f.analyticOnNhd_diskFunction (analyticOnNhd_muntzExtension hΛ hr f_lp)
      hf_lp (muntzExtension_memLp hΛ hr hmem_span)
      (muntzExtension_toLp_eq hΛ hr hmem_span).symm
  have hev : f.diskFunction =ᶠ[𝓝 (0 : ℂ)] muntzExtension Λ r f_lp :=
    eventually_of_mem (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one) fun _ hz ↦ h_eq hz
  have hps_f := f.hasFPowerSeriesOnBall_diskFunction.hasFPowerSeriesAt
  have hps_m := (hasFPowerSeriesOnBall_muntzExtension hΛ hr f_lp).hasFPowerSeriesAt
  have hser := hps_f.eq_formalMultilinearSeries_of_eventually hps_m hev
  have hcoeff := FormalMultilinearSeries.ofScalars_series_injective ℂ ℂ hser
  have h_at := congrArg (fun g : ℕ → ℂ ↦ g (Λ n)) hcoeff
  simpa [muntzPowerCoeff_apply hΛ.1] using h_at

/-- Specialization of `fourierCoeff_apply_eq_inner_biorthogonal_memLp` using the canonical
`diskFunction_memLp f` witness. -/
theorem fourierCoeff_apply_eq_inner_biorthogonal {Λ : ℕ → ℕ} (hΛ : IsMuntzSequence Λ)
    {r : ℕ → UnitIntervalL2} (hr : IsBiorthogonalInMuntzSpan Λ r)
    {f : TauCeti.HardySpace} (hf : f ∈ hardySubspaceLambdaSeq Λ) (n : ℕ) :
    fourierCoeff (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) (Λ n : ℤ) =
      @inner ℂ UnitIntervalL2 _ (r n)
        ((diskFunction_memLp f).toLp (fun t : ℝ ↦ f.diskFunction (t : ℂ))) :=
  fourierCoeff_apply_eq_inner_biorthogonal_memLp hΛ hr hf (diskFunction_memLp f) n

/-- **Theorem 1.2, Forward Inclusion** (`\label{HS}`, `\eqref{equivalence}`):
Every $f \in H^2(\mathbb{D}, \Lambda)$ satisfies $f \in \overline{M^2_\Lambda}(\mathbb{D})$. -/
theorem diskFunction_mem_muntzHardyAnalyticSpace {Λ : ℕ → ℕ} (hΛ : IsMuntzSequence Λ)
    {r : ℕ → UnitIntervalL2} (hr : IsBiorthogonalInMuntzSpan Λ r)
    {f : TauCeti.HardySpace} (hf : f ∈ hardySubspaceLambdaSeq Λ) :
    f.diskFunction ∈ muntzHardyAnalyticSpace Λ r := by
  refine ⟨f.analyticOnNhd_diskFunction, diskFunction_memLp f,
    restrict_mem_muntzClosedSpanSeq_of_mem_hardySubspaceLambdaSeq hf, ?_⟩
  obtain ⟨hsumm, _⟩ := hardySpace_summable_and_norm_sq f
  have hsumm_n : Summable fun n : ℕ ↦
      ‖fourierCoeff (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) (Λ n : ℤ)‖ ^ 2 :=
    (hΛ.1.injective.summable_iff fun m hm ↦ by
      simp only [mem_hardySubspaceLambdaSeq_iff] at hf
      simp [hf m hm]).mpr hsumm
  refine hsumm_n.congr fun n ↦ ?_
  rw [fourierCoeff_apply_eq_inner_biorthogonal hΛ hr hf n]

/-- **Theorem 1.2, Norm Identity** (`\label{HS}`, `\eqref{norms}`):
For every $f \in H^2(\mathbb{D}, \Lambda)$ and any `MemLp` witness for $t \mapsto f(t)$,
$$
  \|f\|_{H^2}^2 = \sum_{n=0}^\infty \left|\langle f|_{(0, 1)}, r_n \rangle_{L^2(0, 1)}\right|^2.
$$ -/
theorem norm_sq_eq_tsum_inner_biorthogonal_memLp {Λ : ℕ → ℕ} (hΛ : IsMuntzSequence Λ)
    {r : ℕ → UnitIntervalL2} (hr : IsBiorthogonalInMuntzSpan Λ r)
    {f : TauCeti.HardySpace} (hf : f ∈ hardySubspaceLambdaSeq Λ)
    (hf_lp : MemLp (fun t : ℝ ↦ f.diskFunction (t : ℂ)) 2 unitIntervalMeasure) :
    ‖f‖ ^ 2 = ∑' n : ℕ,
      ‖@inner ℂ UnitIntervalL2 _ (r n) (hf_lp.toLp (fun t : ℝ ↦ f.diskFunction (t : ℂ)))‖ ^ 2 := by
  obtain ⟨_, hnorm⟩ := hardySpace_summable_and_norm_sq f
  rw [hnorm, ← hΛ.1.injective.tsum_eq (f := fun m : ℕ ↦
      ‖fourierCoeff (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) (m : ℤ)‖ ^ 2) fun m hm ↦ by
    by_contra hm_range
    simp only [mem_hardySubspaceLambdaSeq_iff] at hf
    simp [hf m hm_range] at hm]
  refine tsum_congr fun n ↦ ?_
  rw [fourierCoeff_apply_eq_inner_biorthogonal_memLp hΛ hr hf hf_lp n]

/-- Specialization of `\eqref{norms}` using `diskFunction_memLp f`. -/
theorem norm_sq_eq_tsum_inner_biorthogonal {Λ : ℕ → ℕ} (hΛ : IsMuntzSequence Λ)
    {r : ℕ → UnitIntervalL2} (hr : IsBiorthogonalInMuntzSpan Λ r)
    {f : TauCeti.HardySpace} (hf : f ∈ hardySubspaceLambdaSeq Λ) :
    ‖f‖ ^ 2 = ∑' n : ℕ, ‖@inner ℂ UnitIntervalL2 _ (r n)
      ((diskFunction_memLp f).toLp (fun t : ℝ ↦ f.diskFunction (t : ℂ)))‖ ^ 2 :=
  norm_sq_eq_tsum_inner_biorthogonal_memLp hΛ hr hf (diskFunction_memLp f)

/-! ### 2. Converse Inclusion and Space Equivalence -/

/-- **Theorem 1.2, Converse Inclusion** (`\label{HS}`, `\eqref{equivalence}`):
Every $g \in \overline{M^2_\Lambda}(\mathbb{D})$ coincides on $\mathbb{D}$ with the disk
function of a unique element $f \in H^2(\mathbb{D}, \Lambda)$. -/
theorem exists_unique_hardySubspaceLambdaSeq_of_mem_muntzHardyAnalyticSpace
    {Λ : ℕ → ℕ} (hΛ : IsMuntzSequence Λ) {r : ℕ → UnitIntervalL2}
    (hr : IsBiorthogonalInMuntzSpan Λ r) {g : ℂ → ℂ}
    (hg : g ∈ muntzHardyAnalyticSpace Λ r) :
    ∃! f : TauCeti.HardySpace,
      f ∈ hardySubspaceLambdaSeq Λ ∧ Set.EqOn f.diskFunction g (Metric.ball (0 : ℂ) 1) := by
  obtain ⟨hg_ana, hg_lp, hg_span, hg_summ⟩ := hg
  let G : UnitIntervalL2 := hg_lp.toLp (fun t : ℝ ↦ g (t : ℂ))
  let a : ℕ → ℂ := muntzPowerCoeff Λ r G
  have ha_summ : Summable fun m : ℕ ↦ ‖a m‖ ^ 2 := by
    rw [← hΛ.1.injective.summable_iff]
    · refine hg_summ.congr fun n ↦ ?_
      dsimp only [Function.comp_apply, a]
      rw [muntzPowerCoeff_apply hΛ.1]
    · intro m hm
      dsimp only [a]
      rw [muntzPowerCoeff_eq_zero_of_notMem _ _ _ hm, norm_zero, sq, mul_zero]
  have ha_memℓp : Memℓp a 2 := by
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    simpa [ENNReal.toReal_ofNat, Real.rpow_two] using ha_summ
  let v : lp (fun _ : ℕ ↦ ℂ) 2 := ⟨a, ha_memℓp⟩
  let f : TauCeti.HardySpace := TauCeti.hardyBasis.repr.symm v
  have hf_coeff : ∀ m : ℕ,
      fourierCoeff (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) (m : ℤ) = a m := fun m ↦ by
    rw [← TauCeti.hardyBasis_repr f m]
    change (TauCeti.hardyBasis.repr (TauCeti.hardyBasis.repr.symm v)) m = v m
    rw [LinearIsometryEquiv.apply_symm_apply]
  have hf_mem : f ∈ hardySubspaceLambdaSeq Λ := fun m hm ↦ by
    rw [hf_coeff m]
    exact muntzPowerCoeff_eq_zero_of_notMem _ _ _ hm
  have hg_ext : Set.EqOn g (muntzExtension Λ r G) (Metric.ball (0 : ℂ) 1) :=
    eqOn_ball_of_toLp_eq hg_ana (analyticOnNhd_muntzExtension hΛ hr G)
      hg_lp (muntzExtension_memLp hΛ hr hg_span)
      (muntzExtension_toLp_eq hΛ hr hg_span).symm
  have hf_eq : Set.EqOn f.diskFunction g (Metric.ball (0 : ℂ) 1) := by
    intro z hz
    rw [hg_ext hz, TauCeti.HardySpace.diskFunction_def, muntzExtension_def]
    have heq_f : (fun m : ℕ ↦
        fourierCoeff (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) (m : ℤ) * z ^ m) =
        fun m : ℕ ↦ a m * z ^ m := by
      funext m
      rw [hf_coeff m]
    rw [heq_f, ← hΛ.1.injective.tsum_eq (f := fun m : ℕ ↦ a m * z ^ m) fun m hm ↦ by
      by_contra hm_range
      simp only [a, Function.mem_support] at hm
      simp [muntzPowerCoeff_eq_zero_of_notMem _ _ _ hm_range] at hm]
    refine tsum_congr fun n ↦ ?_
    dsimp only [Function.comp_apply, a]
    rw [muntzPowerCoeff_apply hΛ.1]
  refine ⟨f, ⟨hf_mem, hf_eq⟩, ?_⟩
  rintro f' ⟨_, hf'_eq⟩
  have hzero : Set.EqOn (f' - f).diskFunction 0 (Metric.ball (0 : ℂ) 1) := by
    intro z hz
    have hzn : ‖z‖ < 1 := by rwa [Metric.mem_ball, dist_zero_right] at hz
    have hsub : (f' - f).diskFunction z = f'.diskFunction z - f.diskFunction z := by
      rw [sub_eq_add_neg, ← neg_one_smul ℂ f, TauCeti.HardySpace.diskFunction_add _ _ hzn,
        TauCeti.HardySpace.diskFunction_smul]
      ring
    rw [hsub, hf'_eq hz, hf_eq hz, sub_self, Pi.zero_apply]
  exact sub_eq_zero.mp ((TauCeti.HardySpace.eqOn_diskFunction_zero_iff (f' - f)).mp hzero)

/-- **Theorem 1.2, Space Equality** (`\label{HS}`, `\eqref{equivalence}`):
$$
  H^2(\mathbb{D}, \Lambda) = \overline{M^2_\Lambda}(\mathbb{D})
$$
as subsets of functions on the open unit disk $\mathbb{D}$. -/
theorem hardySubspaceLambdaSeq_eq_muntzHardyAnalyticSpace {Λ : ℕ → ℕ} (hΛ : IsMuntzSequence Λ)
    {r : ℕ → UnitIntervalL2} (hr : IsBiorthogonalInMuntzSpan Λ r) :
    {g : ℂ → ℂ | ∃ f ∈ hardySubspaceLambdaSeq Λ,
        Set.EqOn f.diskFunction g (Metric.ball (0 : ℂ) 1)} =
      muntzHardyAnalyticSpace Λ r := by
  ext g
  constructor
  · rintro ⟨f, hf, hEq⟩
    have hf_mem := diskFunction_mem_muntzHardyAnalyticSpace hΛ hr hf
    obtain ⟨_, hf_lp, hf_span, hf_summ⟩ := hf_mem
    have hae : (fun t : ℝ ↦ f.diskFunction (t : ℂ)) =ᵐ[unitIntervalMeasure]
        fun t : ℝ ↦ g (t : ℂ) := by
      rw [unitIntervalMeasure_def]
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      refine hEq ?_
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1]
      exact ht.2
    have hg_lp : MemLp (fun t : ℝ ↦ g (t : ℂ)) 2 unitIntervalMeasure := hf_lp.ae_eq hae
    have hlp_eq : hg_lp.toLp (fun t : ℝ ↦ g (t : ℂ)) =
        hf_lp.toLp (fun t : ℝ ↦ f.diskFunction (t : ℂ)) :=
      toLp_eq_of_ae_eq hg_lp hf_lp hae.symm
    refine ⟨f.analyticOnNhd_diskFunction.congr Metric.isOpen_ball hEq, hg_lp, ?_, ?_⟩
    · rwa [hlp_eq]
    · simpa only [hlp_eq] using hf_summ
  · intro hg
    obtain ⟨f, ⟨hf_mem, hf_eq⟩, _⟩ :=
      exists_unique_hardySubspaceLambdaSeq_of_mem_muntzHardyAnalyticSpace hΛ hr hg
    exact ⟨f, hf_mem, hf_eq⟩

/-! ### 3. Radial Biorthogonal Integral Formula for Fourier Coefficients (`\eqref{coeff}`) -/

private lemma radialSlice_partialSum_tendstoLocallyUniformlyOn {Λ : ℕ → ℕ}
    (hΛ : IsMuntzSequence Λ) {f : TauCeti.HardySpace} (hf : f ∈ hardySubspaceLambdaSeq Λ)
    (θ : ℝ) :
    TendstoLocallyUniformlyOn
      (fun N : ℕ ↦ fun t : ℝ ↦ ∑ n ∈ Finset.range N,
        (fourierCoeff (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) (Λ n : ℤ) *
          Complex.exp ((θ : ℂ) * Complex.I) ^ Λ n) * (t : ℂ) ^ Λ n)
      (radialSlice f θ) atTop (Set.Ico (0 : ℝ) 1) := by
  let c : ℕ → ℂ := fun m ↦
    fourierCoeff (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) (m : ℤ)
  let w₀ : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  have hw₀ : ‖w₀‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε x hx
  let ρ : ℝ := (x + 1) / 2
  have hρ0 : 0 < ρ := by dsimp [ρ]; linarith [hx.1]
  have hρ1 : ρ < 1 := by dsimp [ρ]; linarith [hx.2]
  have hM_summ : Summable fun n : ℕ ↦ ‖f‖ * ρ ^ n :=
    (summable_geometric_of_lt_one hρ0.le hρ1).mul_left ‖f‖
  have hunif := tendstoUniformlyOn_tsum hM_summ
    (f := fun n : ℕ ↦ fun t : ℝ ↦ (c (Λ n) * w₀ ^ Λ n) * (t : ℂ) ^ Λ n)
    fun n t (ht : t ∈ Set.Icc 0 ρ) ↦ by
      have hn1 : ‖c (Λ n) * w₀ ^ Λ n‖ ≤ ‖f‖ := by
        rw [norm_mul, norm_pow, hw₀, one_pow, mul_one]
        exact f.norm_fourierCoeff_le (Λ n)
      have hn2 : ‖(t : ℂ) ^ Λ n‖ ≤ ρ ^ n := by
        rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
        calc t ^ Λ n ≤ ρ ^ Λ n := pow_le_pow_left₀ ht.1 ht.2 (Λ n)
          _ ≤ ρ ^ n := pow_le_pow_of_le_one hρ0.le hρ1.le (hΛ.1.id_le n)
      rw [norm_mul]
      exact mul_le_mul hn1 hn2 (norm_nonneg _) (norm_nonneg f)
  have hunif_eq : TendstoUniformlyOn
      (fun s : Finset ℕ ↦ fun t : ℝ ↦ ∑ n ∈ s, (c (Λ n) * w₀ ^ Λ n) * (t : ℂ) ^ Λ n)
      (radialSlice f θ) atTop (Set.Icc 0 ρ) := by
    refine hunif.congr_right fun t ht ↦ ?_
    have hz : ‖(t : ℂ) * w₀‖ < 1 := by
      rw [norm_mul, hw₀, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact ht.2.trans_lt hρ1
    have hdf : (∑' m : ℕ, c m * ((t : ℂ) * w₀) ^ m) = radialSlice f θ t := by
      rw [radialSlice_def]
      exact (f.hasSum_diskFunction hz).tsum_eq
    have hdf' : (∑' m : ℕ, (c m * w₀ ^ m) * (t : ℂ) ^ m) = radialSlice f θ t := by
      rw [← hdf]
      refine tsum_congr fun m ↦ ?_
      rw [mul_pow]; ring
    rw [← hdf']
    refine hΛ.1.injective.tsum_eq (f := fun m : ℕ ↦ (c m * w₀ ^ m) * (t : ℂ) ^ m) fun m hm ↦ ?_
    by_contra hm_range
    simp only [mem_hardySubspaceLambdaSeq_iff] at hf
    have hcm : c m = 0 := hf m hm_range
    simp [hcm] at hm
  rw [Metric.tendstoUniformlyOn_iff] at hunif_eq
  have hxρ : x < ρ := by change x < (x + 1) / 2; linarith [hx.2]
  refine ⟨Set.Ico 0 1 ∩ Set.Iio ρ, inter_mem_nhdsWithin (Set.Ico 0 1) (Iio_mem_nhds hxρ), ?_⟩
  obtain ⟨s₀, hs₀⟩ := Filter.eventually_atTop.mp (hunif_eq ε hε)
  refine Filter.eventually_atTop.mpr ⟨s₀.sup id + 1, fun N hN t ht ↦ ?_⟩
  refine hs₀ (Finset.range N) (fun k hk ↦ ?_) t ⟨ht.1.1, ht.2.le⟩
  have hle : k ≤ s₀.sup id := Finset.le_sup (f := id) hk
  rw [Finset.mem_range]
  omega

/-- For $f \in H^2(\mathbb{D}, \Lambda)$ and every $\theta \in \mathbb{R}$, the radial slice
$t \mapsto f(t e^{i\theta})$ belongs to $\overline{M_\Lambda}$ in $L^2(0, 1)$. -/
theorem radialSlice_mem_muntzClosedSpanSeq {Λ : ℕ → ℕ} (hΛ : IsMuntzSequence Λ)
    {f : TauCeti.HardySpace} (hf : f ∈ hardySubspaceLambdaSeq Λ) (θ : ℝ) :
    (radial_memLp f θ).toLp (radialSlice f θ) ∈ muntzClosedSpanSeq Λ :=
  mem_muntzClosedSpanSeq_of_tendstoLocallyUniformlyOn (radial_memLp f θ)
    (radialSlice_partialSum_tendstoLocallyUniformlyOn hΛ hf θ)

/-- **Theorem 1.2, Coefficient Formula (Inner-Product Form)** (`\label{HS}`, `\eqref{coeff}`):
For $f \in H^2(\mathbb{D}, \Lambda)$, any $\theta \in \mathbb{R}$, and every $n \in \mathbb{N}$,
$$
  c_{\lambda_n} = \langle t \mapsto f(t e^{i\theta}), r_n \rangle_{L^2(0, 1)}
    \cdot e^{-i \theta \lambda_n}.
$$ -/
theorem fourierCoeff_eq_radial_biorthogonal_inner {Λ : ℕ → ℕ} (hΛ : IsMuntzSequence Λ)
    {r : ℕ → UnitIntervalL2} (hr : IsBiorthogonalInMuntzSpan Λ r)
    {f : TauCeti.HardySpace} (hf : f ∈ hardySubspaceLambdaSeq Λ) (θ : ℝ) (n : ℕ) :
    fourierCoeff (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) (Λ n : ℤ) =
      (@inner ℂ UnitIntervalL2 _ (r n) ((radial_memLp f θ).toLp (radialSlice f θ))) *
        Complex.exp (-(θ : ℂ) * (Λ n : ℂ) * Complex.I) := by
  let w₀ : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  have hw₀ : ‖w₀‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  let rotDisk : ℂ → ℂ := fun z ↦ f.diskFunction (z * w₀)
  have hrot_ana : AnalyticOnNhd ℂ rotDisk (Metric.ball (0 : ℂ) 1) := by
    intro z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    have hzw : z * w₀ ∈ Metric.ball (0 : ℂ) 1 := by
      rw [Metric.mem_ball, dist_zero_right, norm_mul, hw₀, mul_one]
      exact hz
    have hmul : AnalyticAt ℂ (fun x : ℂ ↦ x * w₀) z :=
      (analyticAt_id (𝕜 := ℂ) (z := z)).mul analyticAt_const
    exact (f.analyticOnNhd_diskFunction (z * w₀) hzw).comp_of_eq hmul rfl
  let c : ℕ → ℂ := fun m ↦
    fourierCoeff (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) (m : ℤ)
  have hrot_ps : HasFPowerSeriesOnBall rotDisk
      (FormalMultilinearSeries.ofScalars ℂ fun m : ℕ ↦ c m * w₀ ^ m) 0 1 :=
    { r_le := by
        refine (f.hasFPowerSeriesOnBall_diskFunction.r_le).trans
          (FormalMultilinearSeries.radius_le_of_le fun m ↦ ?_)
        rw [FormalMultilinearSeries.ofScalars_norm, FormalMultilinearSeries.ofScalars_norm,
          norm_mul, norm_pow, hw₀, one_pow, mul_one]
      r_pos := zero_lt_one
      hasSum := fun {z} hz ↦ by
        rw [Metric.mem_eball, edist_dist, ← ENNReal.ofReal_one,
          ENNReal.ofReal_lt_ofReal_iff zero_lt_one, dist_zero_right] at hz
        have hzw : ‖z * w₀‖ < 1 := by
          rw [norm_mul, hw₀, mul_one]
          exact hz
        rw [zero_add]
        simp only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
        have hs := f.hasSum_diskFunction hzw
        refine hs.congr_fun fun m ↦ ?_
        dsimp only [c]
        rw [mul_pow]; ring }
  let rad_lp : UnitIntervalL2 := (radial_memLp f θ).toLp (radialSlice f θ)
  have hrad_mem : rad_lp ∈ muntzClosedSpanSeq Λ := radialSlice_mem_muntzClosedSpanSeq hΛ hf θ
  have hrot_memLp : MemLp (fun t : ℝ ↦ rotDisk (t : ℂ)) 2 unitIntervalMeasure := by
    have hfn : (fun t : ℝ ↦ rotDisk (t : ℂ)) = radialSlice f θ := by
      ext t; simp [rotDisk, radialSlice_def, w₀]
    rw [hfn]
    exact radial_memLp f θ
  have hrot_toLp : hrot_memLp.toLp (fun t : ℝ ↦ rotDisk (t : ℂ)) = rad_lp :=
    toLp_eq_of_ae_eq hrot_memLp (radial_memLp f θ) (EventuallyEq.of_eq (by
      ext t; simp [rotDisk, radialSlice_def, w₀]))
  have h_eq : Set.EqOn rotDisk (muntzExtension Λ r rad_lp) (Metric.ball (0 : ℂ) 1) :=
    eqOn_ball_of_toLp_eq hrot_ana (analyticOnNhd_muntzExtension hΛ hr rad_lp)
      hrot_memLp (muntzExtension_memLp hΛ hr hrad_mem)
      (hrot_toLp.trans (muntzExtension_toLp_eq hΛ hr hrad_mem).symm)
  have hev : rotDisk =ᶠ[𝓝 (0 : ℂ)] muntzExtension Λ r rad_lp :=
    eventually_of_mem (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one) fun _ hz ↦ h_eq hz
  have hser := hrot_ps.hasFPowerSeriesAt.eq_formalMultilinearSeries_of_eventually
    (hasFPowerSeriesOnBall_muntzExtension hΛ hr rad_lp).hasFPowerSeriesAt hev
  have hcoeff := FormalMultilinearSeries.ofScalars_series_injective ℂ ℂ hser
  have h_at := congrArg (fun g : ℕ → ℂ ↦ g (Λ n)) hcoeff
  rw [muntzPowerCoeff_apply hΛ.1] at h_at
  have hexp_cancel :
      w₀ ^ Λ n * Complex.exp (-(θ : ℂ) * (Λ n : ℂ) * Complex.I) = 1 := by
    dsimp only [w₀]
    rw [← Complex.exp_nat_mul, ← Complex.exp_add]
    have hzero : (Λ n : ℂ) * ((θ : ℂ) * Complex.I) +
        (-(θ : ℂ) * (Λ n : ℂ) * Complex.I) = 0 := by ring
    rw [hzero, Complex.exp_zero]
  calc c (Λ n)
      = (c (Λ n) * w₀ ^ Λ n) * Complex.exp (-(θ : ℂ) * (Λ n : ℂ) * Complex.I) := by
          rw [mul_assoc, hexp_cancel, mul_one]
    _ = (@inner ℂ UnitIntervalL2 _ (r n) rad_lp) *
          Complex.exp (-(θ : ℂ) * (Λ n : ℂ) * Complex.I) := by rw [h_at]

/-- **Theorem 1.2, Coefficient Formula (Lebesgue Integral Form)** (`\label{HS}`, `\eqref{coeff}`):
For $f \in H^2(\mathbb{D}, \Lambda)$ and any $\theta \in \mathbb{R}$,
$$
  c_{\lambda_n} = \left(\int_0^1 f(t e^{i\theta}) \overline{r_n(t)} \, dt\right)
    e^{-i\theta \lambda_n}.
$$ -/
theorem fourierCoeff_eq_radial_biorthogonal_integral {Λ : ℕ → ℕ} (hΛ : IsMuntzSequence Λ)
    {r : ℕ → UnitIntervalL2} (hr : IsBiorthogonalInMuntzSpan Λ r)
    {f : TauCeti.HardySpace} (hf : f ∈ hardySubspaceLambdaSeq Λ) (θ : ℝ) (n : ℕ) :
    fourierCoeff (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) (Λ n : ℤ) =
      (∫ t : ℝ, f.diskFunction ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
        starRingEnd ℂ ((r n : ℝ → ℂ) t) ∂unitIntervalMeasure) *
        Complex.exp (-(θ : ℂ) * (Λ n : ℂ) * Complex.I) := by
  rw [fourierCoeff_eq_radial_biorthogonal_inner hΛ hr hf θ n, L2.inner_def]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [(radial_memLp f θ).coeFn_toLp] with t ht
  rw [RCLike.inner_apply, ht, radialSlice_def]

/-- Interval-integral version of `\eqref{coeff}` on `0..1` for all $\theta \in \mathbb{R}$
(in particular $\theta \in [0, 2\pi]$). -/
theorem fourierCoeff_eq_radial_biorthogonal_intervalIntegral {Λ : ℕ → ℕ}
    (hΛ : IsMuntzSequence Λ) {r : ℕ → UnitIntervalL2} (hr : IsBiorthogonalInMuntzSpan Λ r)
    {f : TauCeti.HardySpace} (hf : f ∈ hardySubspaceLambdaSeq Λ) (θ : ℝ) (n : ℕ) :
    fourierCoeff (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) (Λ n : ℤ) =
      (∫ t in (0 : ℝ)..1, f.diskFunction ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
        starRingEnd ℂ ((r n : ℝ → ℂ) t)) *
        Complex.exp (-(θ : ℂ) * (Λ n : ℂ) * Complex.I) := by
  rw [fourierCoeff_eq_radial_biorthogonal_integral hΛ hr hf θ n,
    intervalIntegral.integral_of_le zero_le_one,
    ← Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← unitIntervalMeasure_def]

/-! ### 4. Bundled Statement of Theorem 1.2 -/

/-- **Theorem 1.2** (`\label{HS}`, `\eqref{equivalence}`, `\eqref{norms}`, `\eqref{coeff}`):
Let $\Lambda = \{\lambda_n\}_{n=0}^\infty \subset \mathbb{N}$ satisfy the Müntz condition
$\sum_{n=0}^\infty \frac{1}{\lambda_n} < \infty$ and let $r_\Lambda = \{r_n\}_{n \in \mathbb{N}}$
be the unique biorthogonal family to $M_\Lambda$ in $\overline{M_\Lambda}$ (`biorthogonalSeq Λ`).
Then:
1. $H^2(\mathbb{D}, \Lambda) = \overline{M^2_\Lambda}(\mathbb{D})$ (`\eqref{equivalence}`),
2. for every $f \in H^2(\mathbb{D}, \Lambda)$,
   $\|f\|_{H^2}^2 = \sum_{n=0}^\infty |\langle f|_{(0,1)}, r_n \rangle_{L^2(0, 1)}|^2$
   (`\eqref{norms}`), and
3. for every $f \in H^2(\mathbb{D}, \Lambda)$, every $\theta \in [0, 2\pi]$ (indeed every
   $\theta \in \mathbb{R}$), and every $n \in \mathbb{N}$,
   $c_{\lambda_n} = \left(\int_0^1 f(t e^{i\theta}) \overline{r_n(t)}\,dt\right)
   e^{-i\theta \lambda_n}$ (`\eqref{coeff}`). -/
theorem theorem_1_2_hardy_muntz_equivalence {Λ : ℕ → ℕ} (hΛ : IsMuntzSequence Λ) :
    let r := biorthogonalSeq Λ
    ({g : ℂ → ℂ | ∃ f ∈ hardySubspaceLambdaSeq Λ,
        Set.EqOn f.diskFunction g (Metric.ball (0 : ℂ) 1)} =
      muntzHardyAnalyticSpace Λ r) ∧
    (∀ f ∈ hardySubspaceLambdaSeq Λ,
      ‖f‖ ^ 2 = ∑' n : ℕ, ‖@inner ℂ UnitIntervalL2 _ (r n)
        ((diskFunction_memLp f).toLp (fun t : ℝ ↦ f.diskFunction (t : ℂ)))‖ ^ 2) ∧
    (∀ f ∈ hardySubspaceLambdaSeq Λ, ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), ∀ n : ℕ,
      fourierCoeff (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) (Λ n : ℤ) =
        (∫ t in (0 : ℝ)..1, f.diskFunction ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
          starRingEnd ℂ ((r n : ℝ → ℂ) t)) *
          Complex.exp (-(θ : ℂ) * (Λ n : ℂ) * Complex.I)) := by
  have hr := biorthogonalSeq_isBiorthogonal hΛ
  refine ⟨hardySubspaceLambdaSeq_eq_muntzHardyAnalyticSpace hΛ hr,
    fun f hf ↦ norm_sq_eq_tsum_inner_biorthogonal hΛ hr hf,
    fun f hf θ _ n ↦ fourierCoeff_eq_radial_biorthogonal_intervalIntegral hΛ hr hf θ n⟩

/-! ### 5. Joint Non-Vacuity Witness -/

/-- The dyadic sequence `Λ n = 2 ^ n` is lacunary (with `q = 3 / 2`) and hence Müntz. -/
theorem isLacunaryNatSeq_two_pow : IsLacunaryNatSeq (fun n : ℕ ↦ 2 ^ n) := by
  refine ⟨by norm_num, 3 / 2, by norm_num, fun n ↦ ?_⟩
  push_cast
  rw [pow_succ']
  nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) n]

/-- The basis function `TauCeti.hardyBasis (Λ k)` belongs to `hardySubspaceLambdaSeq Λ`. -/
theorem hardyBasis_mem_hardySubspaceLambdaSeq (Λ : ℕ → ℕ) (k : ℕ) :
    TauCeti.hardyBasis (Λ k) ∈ hardySubspaceLambdaSeq Λ := by
  intro n hn
  have hne : n ≠ Λ k := fun h ↦ hn ⟨k, h.symm⟩
  rw [← TauCeti.hardyBasis_repr, TauCeti.hardyBasis.repr_self, lp.single_apply,
    Pi.single_eq_of_ne hne]

/-- Concrete nontrivial joint witness for `IsLacunaryNatSeq`, `IsMuntzSequence`,
`hardySubspaceLambdaSeq`, and `muntzHardyAnalyticSpace`: $f(z) = z^2 + 2 z^4$ for
$\Lambda = \{2^n\}_{n=0}^\infty$. -/
theorem joint_nonvacuity_hardy_muntz_witness :
    let Λ : ℕ → ℕ := fun n ↦ 2 ^ n
    let f : TauCeti.HardySpace := TauCeti.hardyBasis (Λ 1) + (2 : ℂ) • TauCeti.hardyBasis (Λ 2)
    IsLacunaryNatSeq Λ ∧ IsMuntzSequence Λ ∧ f ≠ 0 ∧
      f ∈ hardySubspaceLambdaSeq Λ ∧
      f.diskFunction ∈ muntzHardyAnalyticSpace Λ (biorthogonalSeq Λ) := by
  intro Λ f
  have hLac : IsLacunaryNatSeq Λ := isLacunaryNatSeq_two_pow
  have hMuntz : IsMuntzSequence Λ := hLac.isMuntzSequence
  have hf_mem : f ∈ hardySubspaceLambdaSeq Λ :=
    (hardySubspaceLambdaSeq Λ).add_mem
      (hardyBasis_mem_hardySubspaceLambdaSeq Λ 1)
      ((hardySubspaceLambdaSeq Λ).smul_mem (2 : ℂ) (hardyBasis_mem_hardySubspaceLambdaSeq Λ 2))
  have hf_ne : f ≠ 0 := by
    intro h0
    have hcoeff : TauCeti.hardyBasis.repr f (Λ 1) = 0 := by rw [h0, map_zero, lp.coeFn_zero]; rfl
    have hne : Λ 1 ≠ Λ 2 := by dsimp only [Λ]; norm_num
    rw [map_add, map_smul, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply,
      TauCeti.hardyBasis.repr_self, TauCeti.hardyBasis.repr_self, lp.single_apply, lp.single_apply,
      Pi.single_eq_same, Pi.single_eq_of_ne hne, smul_zero, add_zero] at hcoeff
    exact one_ne_zero hcoeff
  have hMuntz_mem := diskFunction_mem_muntzHardyAnalyticSpace hMuntz
    (biorthogonalSeq_isBiorthogonal hMuntz) hf_mem
  exact ⟨hLac, hMuntz, hf_ne, hf_mem, hMuntz_mem⟩

end Papers.arxiv_2606_01105

end
