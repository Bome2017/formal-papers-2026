module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandra V. Antoniouk, Anatoly N.
   Kochubei, "Monotonicity Property of Non-Archimedean Heat Equation", arXiv:2606.20567,
   https://arxiv.org/abs/2606.20567. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_20567.CoefficientMonotonicity
public import Papers.arxiv_2606_20567.HeatKernel

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Diagonal Strict Anti-Monotonicity of Non-Archimedean Dirichlet Heat Kernels

This module formalizes the main monotonicity theorems from Section 4 of Antoniouk--Kochubei
(`arXiv:2606.20567v3`) for both the one-dimensional and multi-dimensional non-Archimedean
Dirichlet heat kernels, proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2606.20567».strictMonoOn_kozyrevEigenvalue`: strict monotonicity of
  $\alpha \mapsto \rho_{k, \alpha}$ on $(0, \infty)$ for all integers $N \le 0$ and
  $k \in \mathbb{N}$.
* `Papers.«arxiv-2606.20567».strictAntiOn_heatKernelLocal_diag`: strict anti-monotonicity of the
  one-dimensional regional heat kernel diagonal $\alpha \mapsto \mathrm{Re} H_\alpha(t, x, x)$ on
  $(0, \infty)$ for all integers $N \le 0$, $t > 0$, and $x \in \Omega = B_K(-N)$.
* `Papers.«arxiv-2606.20567».dirichletHeatKernelOne_diag_strictAnti`,
  `Papers.«arxiv-2606.20567».dirichletHeatKernelOne_diag_strictAnti_of_one_lt`: strict
  anti-monotonicity $\mathrm{Re} G_{\alpha_1}(t, x, x) < \mathrm{Re} G_{\alpha_0}(t, x, x)$ of
  the one-dimensional Dirichlet heat kernel diagonal for $N \le -1$, $0 < \alpha_0 < \alpha_1$
  (and in particular $1 < \alpha_0 < \alpha_1$), $t > 0$, and $x \in B_K(-N)$.
* `Papers.«arxiv-2606.20567».dirichletHeatKernel_diag_strictAnti`,
  `Papers.«arxiv-2606.20567».dirichletHeatKernel_diag_strictAnti_of_one_lt`,
  `Papers.«arxiv-2606.20567».exists_dirichletHeatKernel_strictAnti_witness`: main theorem of
  Section 4 establishing strict anti-monotonicity
  $\mathrm{Re} G_{\alpha_1, n}(t, x, x) < \mathrm{Re} G_{\alpha_0, n}(t, x, x)$ of the
  multi-dimensional Dirichlet heat kernel diagonal on $\Omega = \{x \in K^n \mid \|x\|_{K^n} \le
  q^N\}$ for $n \ge 1$, $N \le -1$, $0 < \alpha_0 < \alpha_1$ (and $1 < \alpha_0 < \alpha_1$),
  $t > 0$, and $x \in \Omega$, together with a concrete non-vacuity witness on $\mathbb{Q}_2^2$.

## Source correspondence

* Section 4 (`monotone-4.tex`, proof of the unnumbered Theorem):
  `strictMonoOn_kozyrevEigenvalue`, `strictAntiOn_heatKernelLocal_diag`.
* Section 4 (`monotone-4.tex`, unnumbered Theorem and proof):
  `dirichletHeatKernelOne_diag_strictAnti`,
  `dirichletHeatKernelOne_diag_strictAnti_of_one_lt`, `dirichletHeatKernel_diag_strictAnti`,
  `dirichletHeatKernel_diag_strictAnti_of_one_lt`.
-/

public section

namespace Papers.arxiv_2606_20567

open Filter MeasureTheory Measure Set Topology ValuativeRel
open scoped ENNReal NNReal Pointwise WithZero Papers.arxiv_2606_20567

section EigenvalueAndRegionalMonotonicity

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

private lemma measurableSet_valuationBall' [MeasurableSpace K] [BorelSpace K] (m : ℤ) :
    MeasurableSet (TauCeti.valuationBall K m) := by
  obtain ⟨ϖ, hϖ⟩ := TauCeti.normalizedValuation_surjective (K := K) (.ofAdd 1)
  rw [TauCeti.valuationBall_eq_smul_integer hϖ m]
  exact (Valuation.isOpen_integer.smul₀ ((ϖ ^ m : Kˣ).ne_zero)).measurableSet

private lemma measurableSet_valuationSphere' [MeasurableSpace K] [BorelSpace K] (m : ℤ) :
    MeasurableSet (TauCeti.valuationSphere K m) := by
  rw [TauCeti.valuationSphere_eq_sdiff]
  exact (measurableSet_valuationBall' K m).diff (measurableSet_valuationBall' K (m + 1))

private lemma sdiff_valuationBall_eq_biUnion_sphere' (N : ℤ) (k : ℕ) :
    TauCeti.valuationBall K (-N) \ TauCeti.valuationBall K (-N + (k : ℤ)) =
      ⋃ j ∈ Finset.range k, TauCeti.valuationSphere K (-N + (j : ℤ)) := by
  ext y
  simp only [Set.mem_sdiff, Finset.mem_range, mem_iUnion, exists_prop]
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  · simp only [TauCeti.mem_valuationBall_iff, hy, false_or, TauCeti.mem_valuationSphere_iff]
    have hval : TauCeti.normalizedValuationWithZero K y =
        WithZero.exp (TauCeti.normalizedValuation K (Units.mk0 y hy)).toAdd := by
      have h := TauCeti.normalizedValuationWithZero_coe (Units.mk0 y hy)
      rw [Units.val_mk0] at h
      rw [h, WithZero.exp_eq_coe_ofAdd, ofAdd_toAdd]
    rw [hval]
    simp only [WithZero.exp_le_exp, WithZero.exp_inj]
    set v : ℤ := (TauCeti.normalizedValuation K (Units.mk0 y hy)).toAdd
    refine ⟨fun ⟨hlo, hhi⟩ ↦ ?_, fun ⟨j, hj, hv⟩ ↦ by omega⟩
    refine ⟨(v + N).toNat, ?_, ?_⟩
    · have hnonneg : 0 ≤ v + N := by omega
      have hcast : ((v + N).toNat : ℤ) = v + N := Int.toNat_of_nonneg hnonneg
      omega
    · have hnonneg : 0 ≤ v + N := by omega
      have hcast : ((v + N).toNat : ℤ) = v + N := Int.toNat_of_nonneg hnonneg
      omega

private lemma integrableOn_rpow_sdiff_valuationBall [MeasurableSpace K] [BorelSpace K]
    (N : ℤ) (α : ℝ) (k : ℕ) :
    IntegrableOn
      (fun y : K ↦ (TauCeti.normalizedAbsoluteValue K y : ℝ) ^ (-α - 1))
      (TauCeti.valuationBall K (-N) \ TauCeti.valuationBall K (-N + (k : ℤ)))
      (TauCeti.localAddHaar K) := by
  rw [sdiff_valuationBall_eq_biUnion_sphere']
  refine integrableOn_finset_iUnion.mpr fun j _ ↦ ?_
  have hfin : TauCeti.localAddHaar K (TauCeti.valuationSphere K (-N + (j : ℤ))) ≠ ⊤ := by
    rw [TauCeti.localAddHaar_valuationSphere]
    exact ENNReal.mul_ne_top (ENNReal.sub_ne_top ENNReal.one_ne_top)
      (ENNReal.zpow_ne_top (Nat.cast_ne_zero.mpr Nat.card_pos.ne') (ENNReal.natCast_ne_top _) _)
  have hconst_on : EqOn (fun y : K ↦ (TauCeti.normalizedAbsoluteValue K y : ℝ) ^ (-α - 1))
      (fun _ : K ↦ ((residueCard K : ℝ) ^ (N - (j : ℤ))) ^ (-α - 1))
      (TauCeti.valuationSphere K (-N + (j : ℤ))) := by
    intro y hy
    rw [TauCeti.mem_valuationSphere_iff_normalizedAbsoluteValue_eq] at hy
    have hcast : (TauCeti.normalizedAbsoluteValue K y : ℝ) =
        (residueCard K : ℝ) ^ (N - (j : ℤ)) := by
      rw [hy, show -(-N + (j : ℤ)) = N - (j : ℤ) by ring,
        NNRat.cast_zpow, NNRat.cast_natCast, ← residueCard_def]
    dsimp only
    rw [hcast]
  exact (integrableOn_const hfin).congr_fun hconst_on.symm (measurableSet_valuationSphere' K _)

/-- **Strict monotonicity of Kozyrev eigenvalues $\rho_{k, \alpha}$ for $N \le 0$**
(Section 4, line 300): for every integer $N \le 0$ and scale $k \in \mathbb{N}$, the map
$\alpha \mapsto \rho_{k, \alpha}$ is strictly increasing on $(0, \infty)$. -/
theorem strictMonoOn_kozyrevEigenvalue [MeasurableSpace K] [BorelSpace K]
    {N : ℤ} (hN : N ≤ 0) (k : ℕ) :
    StrictMonoOn (fun α ↦ kozyrevEigenvalue K N α k) (Set.Ioi 0) := by
  intro α₀ hα₀_mem α₁ hα₁_mem hα
  dsimp only
  have hα₀ : 0 < α₀ := Set.mem_Ioi.mp hα₀_mem
  have hα₁ : 0 < α₁ := Set.mem_Ioi.mp hα₁_mem
  have hq : (1 : ℝ) < (residueCard K : ℝ) := one_lt_residueCard_real K
  have hq_pos : (0 : ℝ) < (residueCard K : ℝ) := zero_lt_one.trans hq
  rw [kozyrevEigenvalue_def, kozyrevEigenvalue_def]
  set S : Set K := TauCeti.valuationBall K (-N) \ TauCeti.valuationBall K (-N + (k : ℤ))
  have hS_meas : MeasurableSet S :=
    (measurableSet_valuationBall' K (-N)).diff (measurableSet_valuationBall' K (-N + (k : ℤ)))
  set I₀ : ℝ :=
    ∫ y in S, (TauCeti.normalizedAbsoluteValue K y : ℝ) ^ (-α₀ - 1) ∂(TauCeti.localAddHaar K)
  set I₁ : ℝ :=
    ∫ y in S, (TauCeti.normalizedAbsoluteValue K y : ℝ) ^ (-α₁ - 1) ∂(TauCeti.localAddHaar K)
  have hI₀_nonneg : 0 ≤ I₀ :=
    setIntegral_nonneg hS_meas fun y _ ↦ Real.rpow_nonneg (NNRat.cast_nonneg _) _
  have hI_le : I₀ ≤ I₁ := by
    refine setIntegral_mono_on (integrableOn_rpow_sdiff_valuationBall K N α₀ k)
      (integrableOn_rpow_sdiff_valuationBall K N α₁ k) hS_meas fun y hy ↦ ?_
    have hy_ne : y ≠ 0 := by
      rintro rfl
      exact hy.2 (TauCeti.zero_mem_valuationBall (-N + (k : ℤ)))
    have hy_pos : (0 : ℝ) < (TauCeti.normalizedAbsoluteValue K y : ℝ) := by
      exact_mod_cast (TauCeti.normalizedAbsoluteValue K).pos hy_ne
    have hy_le_qN : (TauCeti.normalizedAbsoluteValue K y : ℝ) ≤ (residueCard K : ℝ) ^ N := by
      have hball := (TauCeti.mem_valuationBall_iff_normalizedAbsoluteValue_le).mp hy.1
      rw [neg_neg] at hball
      have hcast : (((Nat.card 𝓀[K] : ℚ≥0) ^ N : ℚ≥0) : ℝ) = (residueCard K : ℝ) ^ N := by
        rw [NNRat.cast_zpow, NNRat.cast_natCast, ← residueCard_def]
      rw [← hcast]
      exact NNRat.cast_le.mpr hball
    have hy_le_one : (TauCeti.normalizedAbsoluteValue K y : ℝ) ≤ 1 :=
      hy_le_qN.trans (zpow_le_one_of_nonpos₀ hq.le hN)
    exact Real.rpow_le_rpow_of_exponent_ge hy_pos hy_le_one (by linarith)
  set μB : ℝ := (TauCeti.localAddHaar K).real (TauCeti.valuationBall K (-N + (k : ℤ)))
  have hμB_eq : μB = (residueCard K : ℝ) ^ (N - (k : ℤ)) := by
    dsimp only [μB]
    rw [Measure.real, TauCeti.localAddHaar_valuationBall,
      show -(-N + (k : ℤ)) = N - (k : ℤ) by ring]
    have hq_nn : (Nat.card 𝓀[K] : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    rw [← ENNReal.coe_natCast, ← ENNReal.coe_zpow hq_nn, ENNReal.coe_toReal,
      NNReal.coe_zpow, NNReal.coe_natCast, ← residueCard_def]
  have hμB_pos : 0 < μB := by
    rw [hμB_eq]
    exact zpow_pos hq_pos _
  have hμB_le_one : μB ≤ 1 := by
    rw [hμB_eq]
    exact zpow_le_one_of_nonpos₀ hq.le (by omega)
  have hB₀_pos : 0 < μB ^ (-α₀) := Real.rpow_pos_of_pos hμB_pos _
  have hB_le : μB ^ (-α₀) ≤ μB ^ (-α₁) :=
    Real.rpow_le_rpow_of_exponent_ge hμB_pos hμB_le_one (by linarith)
  have hc_lt : vtConst K 1 α₀ < vtConst K 1 α₁ :=
    strictMonoOn_vtConst_one K hα₀_mem hα₁_mem hα
  calc vtConst K 1 α₀ * (I₀ + μB ^ (-α₀))
    _ < vtConst K 1 α₁ * (I₀ + μB ^ (-α₀)) :=
        mul_lt_mul_of_pos_right hc_lt (add_pos_of_nonneg_of_pos hI₀_nonneg hB₀_pos)
    _ ≤ vtConst K 1 α₁ * (I₁ + μB ^ (-α₁)) :=
        mul_le_mul_of_nonneg_left (add_le_add hI_le hB_le) (vtConst_pos K le_rfl hα₁).le

private lemma summable_heatKernelLocal_diag_term [MeasurableSpace K] [BorelSpace K]
    (N : ℤ) {α t : ℝ} (hα : 0 < α) (ht : 0 < t)
    {x : K} (hx : x ∈ TauCeti.valuationBall K (-N)) :
    Summable (fun k : ℕ ↦
      Real.exp (-t * kozyrevEigenvalue K N α k) *
        (((residueCard K : ℝ) - 1) * (residueCard K : ℝ) ^ ((-N : ℝ) + (k : ℝ)))) := by
  let _ : Fintype 𝓀[K] := Fintype.ofFinite 𝓀[K]
  let _ : DecidableEq 𝓀[K] := Classical.decEq 𝓀[K]
  have hterm (k : ℕ) :
      (heatKernelLocalLevel K N α t k x x).re =
        Real.exp (-t * kozyrevEigenvalue K N α k) *
          (((residueCard K : ℝ) - 1) * (residueCard K : ℝ) ^ ((-N : ℝ) + (k : ℝ))) := by
    rw [heatKernelLocalLevel_def]
    dsimp only
    have hsum :
        (∑ b : ballCosetReps K N k, ∑ a : {a : 𝓀[K] // a ≠ 0},
          kozyrevWavelet K N ⟨k, b, a⟩ x * star (kozyrevWavelet K N ⟨k, b, a⟩ x)) =
        ((((residueCard K : ℝ) - 1) * (residueCard K : ℝ) ^ ((-N : ℝ) + (k : ℝ)) : ℝ) : ℂ) := by
      have hterm_eq (b : ballCosetReps K N k) (a : {a : 𝓀[K] // a ≠ 0}) :
          kozyrevWavelet K N ⟨k, b, a⟩ x * star (kozyrevWavelet K N ⟨k, b, a⟩ x) =
            ((Complex.normSq (kozyrevWavelet K N ⟨k, b, a⟩ x) : ℝ) : ℂ) := by
        rw [RCLike.star_def, Complex.mul_conj]
      simp_rw [hterm_eq, ← Complex.ofReal_sum, sum_normSq_kozyrevWavelet_level K N k hx]
    rw [hsum, ← Complex.ofReal_mul, Complex.ofReal_re]
  simp_rw [← hterm]
  exact Complex.reCLM.summable (summable_heatKernelLocalLevel K N hα ht hx hx)

/-- **Strict anti-monotonicity of the 1D regional heat kernel diagonal $H_\alpha(t, x, x)$ for
$N \le 0$** (Section 4, line 300): for every integer $N \le 0$, $t > 0$, and
$x \in \Omega = B_K(-N)$, the map $\alpha \mapsto \mathrm{Re} H_\alpha(t, x, x)$ is strictly
decreasing on $(0, \infty)$. -/
theorem strictAntiOn_heatKernelLocal_diag [MeasurableSpace K] [BorelSpace K]
    {N : ℤ} (hN : N ≤ 0) {t : ℝ} (ht : 0 < t)
    {x : K} (hx : x ∈ TauCeti.valuationBall K (-N)) :
    StrictAntiOn (fun α ↦ (heatKernelLocal K N α t x x).re) (Set.Ioi 0) := by
  intro α₀ hα₀_mem α₁ hα₁_mem hα
  dsimp only
  have hα₀ : 0 < α₀ := Set.mem_Ioi.mp hα₀_mem
  have hα₁ : 0 < α₁ := Set.mem_Ioi.mp hα₁_mem
  have hq : (1 : ℝ) < (residueCard K : ℝ) := one_lt_residueCard_real K
  have hq_pos : (0 : ℝ) < (residueCard K : ℝ) := zero_lt_one.trans hq
  rw [heatKernelLocal_diag_eq K N α₁ t hx, heatKernelLocal_diag_eq K N α₀ t hx,
    Complex.ofReal_re, Complex.ofReal_re]
  have hterm_lt (k : ℕ) :
      Real.exp (-t * kozyrevEigenvalue K N α₁ k) *
          (((residueCard K : ℝ) - 1) * (residueCard K : ℝ) ^ ((-N : ℝ) + (k : ℝ))) <
        Real.exp (-t * kozyrevEigenvalue K N α₀ k) *
          (((residueCard K : ℝ) - 1) * (residueCard K : ℝ) ^ ((-N : ℝ) + (k : ℝ))) := by
    have heig_lt : kozyrevEigenvalue K N α₀ k < kozyrevEigenvalue K N α₁ k :=
      strictMonoOn_kozyrevEigenvalue K hN k hα₀_mem hα₁_mem hα
    have hexp_lt :
        Real.exp (-t * kozyrevEigenvalue K N α₁ k) <
          Real.exp (-t * kozyrevEigenvalue K N α₀ k) :=
      Real.exp_lt_exp.mpr (by nlinarith)
    have hw_pos :
        0 < ((residueCard K : ℝ) - 1) * (residueCard K : ℝ) ^ ((-N : ℝ) + (k : ℝ)) :=
      mul_pos (sub_pos.mpr hq) (Real.rpow_pos_of_pos hq_pos _)
    exact mul_lt_mul_of_pos_right hexp_lt hw_pos
  have htsum_lt :=
    (summable_heatKernelLocal_diag_term K N hα₁ ht hx).tsum_lt_tsum
      (fun k ↦ (hterm_lt k).le) (hterm_lt 0)
      (summable_heatKernelLocal_diag_term K N hα₀ ht hx)
  linarith

end EigenvalueAndRegionalMonotonicity

/-! ### 1D and Multi-Dimensional Dirichlet Heat Kernel Monotonicity (Section 4, unnumbered
Theorem) -/

section DirichletHeatKernelMonotonicity

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- **Strict anti-monotonicity of the 1D Dirichlet heat kernel diagonal $G_\alpha(t, x, x)$ for
$N \le -1$** (Section 4): for any integer $N \le -1$, $0 < \alpha_0 < \alpha_1$, $t > 0$, and
$x \in \Omega = B_K(-N)$,
$$\mathrm{Re}\,G_{\alpha_1}(t, x, x) < \mathrm{Re}\,G_{\alpha_0}(t, x, x).$$ -/
theorem dirichletHeatKernelOne_diag_strictAnti [MeasurableSpace K] [BorelSpace K]
    {N : ℤ} (hN : N ≤ -1) {α₀ α₁ t : ℝ} (hα₀ : 0 < α₀) (hα : α₀ < α₁) (ht : 0 < t)
    {x : K} (hx : x ∈ TauCeti.valuationBall K (-N)) :
    (dirichletHeatKernelOne K N α₁ t x x).re < (dirichletHeatKernelOne K N α₀ t x x).re := by
  have hα₁ : 0 < α₁ := hα₀.trans hα
  have hN₀ : N ≤ 0 := by omega
  rw [dirichletHeatKernelOne_def, dirichletHeatKernelOne_def,
    Complex.mul_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.ofReal_im,
    heatKernelLocal_diag_im K N hα₁ ht hx, heatKernelLocal_diag_im K N hα₀ ht hx,
    mul_zero, sub_zero, sub_zero]
  have hlam_lt : dirichletBoundaryEigenvalue K N α₀ < dirichletBoundaryEigenvalue K N α₁ :=
    strictMonoOn_dirichletBoundaryEigenvalue K hN hα₀ hα₁ hα
  have hexp_lt :
      Real.exp (-dirichletBoundaryEigenvalue K N α₁ * t) <
        Real.exp (-dirichletBoundaryEigenvalue K N α₀ * t) :=
    Real.exp_lt_exp.mpr (by nlinarith)
  have hH_lt :
      (heatKernelLocal K N α₁ t x x).re < (heatKernelLocal K N α₀ t x x).re :=
    strictAntiOn_heatKernelLocal_diag K hN₀ ht hx hα₀ hα₁ hα
  have hH₁_pos : 0 < (heatKernelLocal K N α₁ t x x).re :=
    zero_lt_one.trans (heatKernelLocal_diag_re_gt_one K N hα₁ ht hx)
  calc Real.exp (-dirichletBoundaryEigenvalue K N α₁ * t) *
        (heatKernelLocal K N α₁ t x x).re
    _ < Real.exp (-dirichletBoundaryEigenvalue K N α₀ * t) *
          (heatKernelLocal K N α₁ t x x).re :=
        mul_lt_mul_of_pos_right hexp_lt hH₁_pos
    _ < Real.exp (-dirichletBoundaryEigenvalue K N α₀ * t) *
          (heatKernelLocal K N α₀ t x x).re :=
        mul_lt_mul_of_pos_left hH_lt (Real.exp_pos _)

/-- Specialization of `dirichletHeatKernelOne_diag_strictAnti` to orders
$1 < \alpha_0 < \alpha_1$. -/
theorem dirichletHeatKernelOne_diag_strictAnti_of_one_lt [MeasurableSpace K] [BorelSpace K]
    {N : ℤ} (hN : N ≤ -1) {α₀ α₁ t : ℝ} (hα₀ : 1 < α₀) (hα : α₀ < α₁) (ht : 0 < t)
    {x : K} (hx : x ∈ TauCeti.valuationBall K (-N)) :
    (dirichletHeatKernelOne K N α₁ t x x).re < (dirichletHeatKernelOne K N α₀ t x x).re :=
  dirichletHeatKernelOne_diag_strictAnti K hN (zero_lt_one.trans hα₀) hα ht hx

private lemma symm_mem_valuationBall_unramified' {n : ℕ} [NeZero n] {N : ℤ}
    {x : Fin n → K} (hx : x ∈ ultrametricBall K n N) :
    (unramifiedCoordEquiv K n).symm x ∈
      TauCeti.valuationBall (UnramifiedExtension K n) (-N) := by
  rw [mem_valuationBall_unramified_iff_supAbs_le, LinearEquiv.apply_symm_apply,
    supAbs_eq_coe_finset_sup, ← supAbsNorm_def]
  exact (mem_ultrametricBall_iff K).mp hx

/-- **Main Theorem (Section 4, unnumbered Theorem)**: for any dimension $n \ge 1$,
integer $N \le -1$, orders $0 < \alpha_0 < \alpha_1$, time $t > 0$, and point
$x \in \Omega = \{x \in K^n \mid \|x\|_{K^n} \le q^N\}$, the multi-dimensional Dirichlet heat
kernel diagonal satisfies
$$\mathrm{Re}\,G_{\alpha_1, n}(t, x, x) < \mathrm{Re}\,G_{\alpha_0, n}(t, x, x).$$
This generalizes the hypothesis $n < \alpha_0 < \alpha_1$ in Section 4 of `monotone-4.tex` to
all $0 < \alpha_0 < \alpha_1$. The proof reduces via the isometric coordinate isomorphism
$U : L \simeq_K K^n$ to the one-dimensional result over the unramified extension $L / K$ of
degree $n$ with fractional orders $\alpha_0 / n < \alpha_1 / n$. -/
theorem dirichletHeatKernel_diag_strictAnti
    (n : ℕ) [NeZero n] {N : ℤ} (hN : N ≤ -1) {α₀ α₁ t : ℝ} (hα₀ : 0 < α₀) (hα : α₀ < α₁)
    (ht : 0 < t) {x : Fin n → K} (hx : x ∈ ultrametricBall K n N) :
    (dirichletHeatKernel K n N α₁ t x x).re < (dirichletHeatKernel K n N α₀ t x x).re := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  rw [dirichletHeatKernel_def, dirichletHeatKernel_def]
  exact dirichletHeatKernelOne_diag_strictAnti (UnramifiedExtension K n) hN
    (div_pos hα₀ hn_pos) (div_lt_div_of_pos_right hα hn_pos) ht
    (symm_mem_valuationBall_unramified' K hx)

/-- Specialization of `dirichletHeatKernel_diag_strictAnti` to orders $1 < \alpha_0 < \alpha_1$,
implied by the order hypothesis $n < \alpha_0 < \alpha_1$ of the unnumbered Theorem in Section 4
of Antoniouk--Kochubei (`monotone-4.tex`). -/
theorem dirichletHeatKernel_diag_strictAnti_of_one_lt
    (n : ℕ) [NeZero n] {N : ℤ} (hN : N ≤ -1) {α₀ α₁ t : ℝ} (hα₀ : 1 < α₀) (hα : α₀ < α₁)
    (ht : 0 < t) {x : Fin n → K} (hx : x ∈ ultrametricBall K n N) :
    (dirichletHeatKernel K n N α₁ t x x).re < (dirichletHeatKernel K n N α₀ t x x).re :=
  dirichletHeatKernel_diag_strictAnti K n hN (zero_lt_one.trans hα₀) hα ht hx

end DirichletHeatKernelMonotonicity

/-! ### Concrete Non-Vacuity Witness on $\mathbb{Q}_2^2$ -/

section NonVacuityWitness

/-- Concrete non-vacuity witness on $\mathbb{Q}_2^2$: for $n = 2$, $N = -1$,
$\alpha_0 = 2 < 3 = \alpha_1$, $t = 1$, and $x = 0 \in \Omega = B_{\mathbb{Q}_2^2}(-1)$, we have
$0 < \mathrm{Re}\,G_{3, 2}(1, 0, 0) < \mathrm{Re}\,G_{2, 2}(1, 0, 0)$. -/
theorem exists_dirichletHeatKernel_strictAnti_witness :
    ∃ (n : ℕ) (_ : NeZero n) (N : ℤ) (α₀ α₁ t : ℝ) (x : Fin n → ℚ_[2]),
      N ≤ -1 ∧ 1 < α₀ ∧ α₀ < α₁ ∧ 0 < t ∧ x ∈ ultrametricBall ℚ_[2] n N ∧
      0 < (dirichletHeatKernel ℚ_[2] n N α₁ t x x).re ∧
      (dirichletHeatKernel ℚ_[2] n N α₁ t x x).re <
        (dirichletHeatKernel ℚ_[2] n N α₀ t x x).re := by
  have hx0 : (0 : Fin 2 → ℚ_[2]) ∈ ultrametricBall ℚ_[2] 2 (-1) := by
    rw [mem_ultrametricBall_iff, supAbsNorm_zero]
    positivity
  refine ⟨2, inferInstance, -1, 2, 3, 1, 0, le_rfl, by norm_num, by norm_num, zero_lt_one,
    hx0, ?_, ?_⟩
  · exact dirichletHeatKernel_diag_re_pos ℚ_[2] 2 (-1) (by norm_num) zero_lt_one hx0
  · exact dirichletHeatKernel_diag_strictAnti_of_one_lt ℚ_[2] 2 le_rfl (by norm_num)
      (by norm_num) zero_lt_one hx0

end NonVacuityWitness

end Papers.arxiv_2606_20567
