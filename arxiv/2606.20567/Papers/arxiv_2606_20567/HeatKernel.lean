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

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Papers.arxiv_2606_20567.KozyrevWavelets
public import Papers.arxiv_2606_20567.UnramifiedIso

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Non-Archimedean Regional and Dirichlet Heat Kernels

This module formalizes the Cauchy problem reduction and the wavelet-series representations of
the regional and Dirichlet heat kernels from Sections 2, 3, and 4 of Antoniouk--Kochubei
(`arXiv:2606.20567v3`), proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2606.20567».dirichletReducedSolution`,
  `Papers.«arxiv-2606.20567».hasDerivAt_dirichletReducedSolution`: exponential rescaling
  $u(t, x) = e^{-\lambda_N^{(\alpha)} t} v(t, x)$ reducing the homogeneous Dirichlet heat equation
  $\partial_t u + \Delta_\Omega^\alpha u + \lambda_N^{(\alpha)} u = 0$ (Equation (5)) to the
  regional Cauchy problem $\partial_t v + \Delta_\Omega^\alpha v = 0$ (Equation (6)).
* `Papers.«arxiv-2606.20567».heatKernelLocalLevel`,
  `Papers.«arxiv-2606.20567».heatKernelLocal`,
  `Papers.«arxiv-2606.20567».summable_heatKernelLocalLevel`,
  `Papers.«arxiv-2606.20567».heatKernelLocal_diag_eq`,
  `Papers.«arxiv-2606.20567».heatKernelLocal_diag_im`,
  `Papers.«arxiv-2606.20567».heatKernelLocal_diag_re_gt_one`: the one-dimensional regional heat
  kernel $H_\alpha(t, x, y) = 1 + \sum_{k=0}^\infty e^{-t \rho_{k, \alpha}} \sum_{b, a}
  \psi_{k, b, a}(x)\,\overline{\psi_{k, b, a}(y)}$ (Equation (8)), absolute convergence for all
  $\alpha > 0$, $t > 0$, $x, y \in \Omega = B_K(-N)$, and strict diagonal positivity
  $H_\alpha(t, x, x) > 1$.
* `Papers.«arxiv-2606.20567».dirichletHeatKernelOne`,
  `Papers.«arxiv-2606.20567».dirichletHeatKernelOne_diag_im`,
  `Papers.«arxiv-2606.20567».dirichletHeatKernelOne_diag_re_pos`: the one-dimensional Dirichlet
  heat kernel $G_\alpha(t, x, y) = e^{-\lambda_N^{(\alpha)} t} H_\alpha(t, x, y)$ (Equation (9))
  and its diagonal positivity $G_\alpha(t, x, x) > 0$.
* `Papers.«arxiv-2606.20567».dirichletHeatKernel`,
  `Papers.«arxiv-2606.20567».dirichletHeatKernel_eq_unramified`,
  `Papers.«arxiv-2606.20567».dirichletHeatKernel_diag_im`,
  `Papers.«arxiv-2606.20567».dirichletHeatKernel_diag_re_pos`: the multi-dimensional Dirichlet
  heat kernel $G_{\alpha, n}(t, x, y)$ on $\Omega = \{x \in K^n \mid \|x\|_{K^n} \le q^N\}$
  defined via the unramified extension $L / K$ of degree $n$ with order $\gamma = \alpha / n$
  (Section 2, Section 3 lines 268--272, and Section 4 lines 302--303).

## Source correspondence

* Section 3 (`monotone-4.tex`, Equations (5)--(6)):
  `dirichletReducedSolution`, `hasDerivAt_dirichletReducedSolution`.
* Section 3 (`monotone-4.tex`, Equation (8)):
  `heatKernelLocalLevel`, `heatKernelLocal`, `summable_heatKernelLocalLevel`,
  `heatKernelLocal_diag_eq`, `heatKernelLocal_diag_im`, `heatKernelLocal_diag_re_gt_one`.
* Section 3 (`monotone-4.tex`, Equation (9)):
  `dirichletHeatKernelOne`, `dirichletHeatKernelOne_diag_im`,
  `dirichletHeatKernelOne_diag_re_pos`.
* Section 2 & Section 4 (`monotone-4.tex`):
  `dirichletHeatKernel`, `dirichletHeatKernel_eq_unramified`,
  `dirichletHeatKernel_diag_im`, `dirichletHeatKernel_diag_re_pos`.
-/

public section

open Filter MeasureTheory Measure Set Topology ValuativeRel
open scoped ENNReal NNReal Pointwise

namespace Papers.arxiv_2606_20567

open scoped Papers.arxiv_2606_20567

/-! ### Cauchy Problem Reduction (Section 3, Equations (5)--(6)) -/

section CauchyReduction

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- Exponential rescaling $u(t, x) = e^{-\lambda_N^{(\alpha)} t} v(t, x)$ transforming a
solution $v$ of the regional Cauchy problem (Equation (6)) into a solution $u$ of the
Dirichlet-reduced Cauchy problem (Equation (5)). -/
noncomputable def dirichletReducedSolution (N : ℤ) (α : ℝ) (v : ℝ → K → ℂ) (t : ℝ) (x : K) : ℂ :=
  ((Real.exp (-dirichletBoundaryEigenvalue K N α * t) : ℝ) : ℂ) * v t x

/-- Defining formula for `dirichletReducedSolution`. -/
theorem dirichletReducedSolution_def (N : ℤ) (α : ℝ) (v : ℝ → K → ℂ) :
    dirichletReducedSolution K N α v = fun t x ↦
      ((Real.exp (-dirichletBoundaryEigenvalue K N α * t) : ℝ) : ℂ) * v t x := by
  unfold dirichletReducedSolution
  rfl

/-- Pointwise evaluation of `dirichletReducedSolution`. -/
@[simp, grind =]
theorem dirichletReducedSolution_apply (N : ℤ) (α : ℝ) (v : ℝ → K → ℂ) (t : ℝ) (x : K) :
    dirichletReducedSolution K N α v t x =
      ((Real.exp (-dirichletBoundaryEigenvalue K N α * t) : ℝ) : ℂ) * v t x := by
  unfold dirichletReducedSolution
  rfl

private lemma localVladimirovTaibleson_const_mul [MeasurableSpace K] [BorelSpace K]
    (N : ℤ) (α : ℝ) (c : ℂ) (w : K → ℂ) (x : K) :
    localVladimirovTaibleson K N α (fun y ↦ c * w y) x =
      c * localVladimirovTaibleson K N α w x := by
  rw [localVladimirovTaibleson_def, localVladimirovTaibleson_def]
  obtain ⟨ϖ, hϖ⟩ := TauCeti.normalizedValuation_surjective (K := K) (.ofAdd 1)
  have hB_meas : MeasurableSet (TauCeti.valuationBall K (-N)) := by
    rw [TauCeti.valuationBall_eq_smul_integer hϖ (-N)]
    exact (Valuation.isOpen_integer.smul₀ ((ϖ ^ (-N) : Kˣ).ne_zero)).measurableSet
  have hcongr :
      (∫ y in TauCeti.valuationBall K (-N),
        ((c * w x - c * w y) /
          ((TauCeti.normalizedAbsoluteValue K (x - y) : ℂ) ^ ((α : ℂ) + 1)))
        ∂(TauCeti.localAddHaar K)) =
      c * ∫ y in TauCeti.valuationBall K (-N),
        ((w x - w y) /
          ((TauCeti.normalizedAbsoluteValue K (x - y) : ℂ) ^ ((α : ℂ) + 1)))
        ∂(TauCeti.localAddHaar K) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun hB_meas fun y _ ↦ ?_
    rw [← mul_sub, mul_div_assoc]
  rw [hcongr]
  ring

/-- **Cauchy problem reduction (Section 3, Equations (5)--(6))**: if $t \mapsto v(t, x)$
satisfies $\partial_t v(t, x) = -(\Delta_\Omega^\alpha v(t, \cdot))(x)$ at time $t$, then
$u(t, x) = e^{-\lambda_N^{(\alpha)} t} v(t, x)$ satisfies
$$\partial_t u(t, x) = -\bigl((\Delta_\Omega^\alpha u(t, \cdot))(x) +
  \lambda_N^{(\alpha)} u(t, x)\bigr).$$ -/
theorem hasDerivAt_dirichletReducedSolution [MeasurableSpace K] [BorelSpace K]
    (N : ℤ) (α : ℝ) (v : ℝ → K → ℂ) (t : ℝ) (x : K)
    (hv : HasDerivAt (fun s ↦ v s x) (-(localVladimirovTaibleson K N α (v t) x)) t) :
    HasDerivAt (fun s ↦ dirichletReducedSolution K N α v s x)
      (-(localVladimirovTaibleson K N α (dirichletReducedSolution K N α v t) x +
        (dirichletBoundaryEigenvalue K N α : ℂ) * dirichletReducedSolution K N α v t x)) t := by
  set lam : ℝ := dirichletBoundaryEigenvalue K N α
  have hexp_real :
      HasDerivAt (fun s : ℝ ↦ Real.exp (-lam * s)) (Real.exp (-lam * t) * (-lam)) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ -lam * s) (-lam) t := by
      simpa using (hasDerivAt_id t).const_mul (-lam)
    exact (Real.hasDerivAt_exp (-lam * t)).comp t hlin
  have hexp_cplx :
      HasDerivAt (fun s : ℝ ↦ ((Real.exp (-lam * s) : ℝ) : ℂ))
        (((Real.exp (-lam * t) * (-lam) : ℝ) : ℂ)) t :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hexp_real
  have hprod :
      HasDerivAt (fun s : ℝ ↦ dirichletReducedSolution K N α v s x)
        (((Real.exp (-lam * t) * (-lam) : ℝ) : ℂ) * v t x +
          ((Real.exp (-lam * t) : ℝ) : ℂ) * (-(localVladimirovTaibleson K N α (v t) x))) t :=
    hexp_cplx.mul hv
  convert hprod using 1
  have hvt :
      localVladimirovTaibleson K N α (dirichletReducedSolution K N α v t) x =
        ((Real.exp (-lam * t) : ℝ) : ℂ) * localVladimirovTaibleson K N α (v t) x := by
    have heq : dirichletReducedSolution K N α v t =
        fun y ↦ ((Real.exp (-lam * t) : ℝ) : ℂ) * v t y :=
      funext fun y ↦ dirichletReducedSolution_apply K N α v t y
    rw [heq, localVladimirovTaibleson_const_mul]
  rw [dirichletReducedSolution_apply, hvt]
  dsimp only [lam]
  push_cast
  ring

end CauchyReduction

/-! ### One-Dimensional Regional Heat Kernel $H_\alpha(t, x, y)$ (Section 3, Equation (8)) -/

section RegionalHeatKernel

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

private lemma card_residue_ne_zero [Fintype 𝓀[K]] [DecidableEq 𝓀[K]] :
    Fintype.card {a : 𝓀[K] // a ≠ 0} = residueCard K - 1 := by
  rw [Fintype.card_congr (Equiv.subtypeEquivRight
        (p := fun a : 𝓀[K] ↦ a ≠ 0)
        (q := fun a : 𝓀[K] ↦ a ∈ Finset.univ.erase (0 : 𝓀[K]))
        (fun a ↦ by simp)),
    Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    residueCard_def, Nat.card_eq_fintype_card]

private lemma norm_kozyrevWavelet_le (N : ℤ) (idx : KozyrevIndex K N) (z : K) :
    ‖kozyrevWavelet K N idx z‖ ≤
      (residueCard K : ℝ) ^ (((-N : ℝ) + (idx.1 : ℝ)) / 2) := by
  have hq_pos : (0 : ℝ) < (residueCard K : ℝ) := zero_lt_one.trans (one_lt_residueCard_real K)
  by_cases hz : z ∈ (idx.2.1.1 : K) +ᵥ TauCeti.valuationBall K (-N + (idx.1 : ℤ))
  · rw [kozyrevWavelet_apply_of_mem K hz, norm_mul, Complex.norm_real, norm_residueAddChar,
      mul_one, Real.norm_of_nonneg (Real.rpow_nonneg hq_pos.le _)]
    apply le_of_eq
    congr 1
    push_cast
    ring
  · rw [kozyrevWavelet_apply_of_notMem K hz, norm_zero]
    exact Real.rpow_nonneg hq_pos.le _

/-- Scale-$k$ wavelet contribution to the one-dimensional regional heat kernel $H_\alpha(t, x, y)$:
$$H_{\alpha, k}(t, x, y) = e^{-t \rho_{k, \alpha}} \sum_{b} \sum_{a \in \kappa_K^\times}
  \psi_{k, b, a}(x)\,\overline{\psi_{k, b, a}(y)}.$$ -/
noncomputable def heatKernelLocalLevel [MeasurableSpace K] [BorelSpace K]
    (N : ℤ) (α t : ℝ) (k : ℕ) (x y : K) : ℂ :=
  let _ : Fintype 𝓀[K] := Fintype.ofFinite 𝓀[K]
  let _ : DecidableEq 𝓀[K] := Classical.decEq 𝓀[K]
  ((Real.exp (-t * kozyrevEigenvalue K N α k) : ℝ) : ℂ) *
    ∑ b : ballCosetReps K N k, ∑ a : {a : 𝓀[K] // a ≠ 0},
      kozyrevWavelet K N ⟨k, b, a⟩ x * star (kozyrevWavelet K N ⟨k, b, a⟩ y)

/-- Defining formula for `heatKernelLocalLevel`. -/
theorem heatKernelLocalLevel_def [MeasurableSpace K] [BorelSpace K]
    (N : ℤ) (α t : ℝ) (k : ℕ) (x y : K) :
    heatKernelLocalLevel K N α t k x y =
      let _ : Fintype 𝓀[K] := Fintype.ofFinite 𝓀[K]
      let _ : DecidableEq 𝓀[K] := Classical.decEq 𝓀[K]
      ((Real.exp (-t * kozyrevEigenvalue K N α k) : ℝ) : ℂ) *
        ∑ b : ballCosetReps K N k, ∑ a : {a : 𝓀[K] // a ≠ 0},
          kozyrevWavelet K N ⟨k, b, a⟩ x * star (kozyrevWavelet K N ⟨k, b, a⟩ y) := by
  unfold heatKernelLocalLevel
  rfl

/-- One-dimensional regional heat kernel $H_\alpha(t, x, y)$ on $\Omega = B_K(-N)$
(Section 3, Equation (8)):
$$H_\alpha(t, x, y) = 1 + \sum_{k=0}^\infty e^{-t \rho_{k, \alpha}}
  \sum_{b} \sum_{a \in \kappa_K^\times}
  \psi_{k, b, a}(x)\,\overline{\psi_{k, b, a}(y)}.$$ -/
noncomputable def heatKernelLocal [MeasurableSpace K] [BorelSpace K]
    (N : ℤ) (α t : ℝ) (x y : K) : ℂ :=
  1 + ∑' k : ℕ, heatKernelLocalLevel K N α t k x y

/-- Defining formula for `heatKernelLocal`. -/
theorem heatKernelLocal_def [MeasurableSpace K] [BorelSpace K]
    (N : ℤ) (α t : ℝ) (x y : K) :
    heatKernelLocal K N α t x y =
      1 + ∑' k : ℕ, heatKernelLocalLevel K N α t k x y := by
  unfold heatKernelLocal
  rfl

/-- Pointwise evaluation of `heatKernelLocal`. -/
@[simp, grind =]
theorem heatKernelLocal_apply [MeasurableSpace K] [BorelSpace K]
    (N : ℤ) (α t : ℝ) (x y : K) :
    heatKernelLocal K N α t x y =
      1 + ∑' k : ℕ, heatKernelLocalLevel K N α t k x y := by
  unfold heatKernelLocal
  rfl

private lemma norm_heatKernelLocalLevel_le [MeasurableSpace K] [BorelSpace K]
    (N : ℤ) (α t : ℝ) (k : ℕ) {x : K} (hx : x ∈ TauCeti.valuationBall K (-N)) (y : K) :
    ‖heatKernelLocalLevel K N α t k x y‖ ≤
      Real.exp (-t * kozyrevEigenvalue K N α k) *
        (((residueCard K : ℝ) - 1) * (residueCard K : ℝ) ^ ((-N : ℝ) + (k : ℝ))) := by
  let _ : Fintype 𝓀[K] := Fintype.ofFinite 𝓀[K]
  let _ : DecidableEq 𝓀[K] := Classical.decEq 𝓀[K]
  rw [heatKernelLocalLevel_def, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  obtain ⟨b₀, _, hb₀_uniq⟩ := existsUnique_ballCosetReps_mem K N k hx
  have hsum_b :
      (∑ b : ballCosetReps K N k, ∑ a : {a : 𝓀[K] // a ≠ 0},
        kozyrevWavelet K N ⟨k, b, a⟩ x * star (kozyrevWavelet K N ⟨k, b, a⟩ y)) =
      ∑ a : {a : 𝓀[K] // a ≠ 0},
        kozyrevWavelet K N ⟨k, b₀, a⟩ x * star (kozyrevWavelet K N ⟨k, b₀, a⟩ y) := by
    refine Finset.sum_eq_single b₀ (fun b _ hne ↦ ?_)
      (fun hnot ↦ (hnot (Finset.mem_univ _)).elim)
    have hnot_mem : x ∉ (b.1 : K) +ᵥ TauCeti.valuationBall K (-N + (k : ℤ)) :=
      fun hmem ↦ hne (hb₀_uniq b hmem)
    simp [kozyrevWavelet_apply_of_notMem K (idx := ⟨k, b, _⟩) hnot_mem]
  rw [hsum_b]
  have hq_pos : (0 : ℝ) < (residueCard K : ℝ) := zero_lt_one.trans (one_lt_residueCard_real K)
  have hterm (a : {a : 𝓀[K] // a ≠ 0}) (_ : a ∈ Finset.univ) :
      ‖kozyrevWavelet K N ⟨k, b₀, a⟩ x * star (kozyrevWavelet K N ⟨k, b₀, a⟩ y)‖ ≤
        (residueCard K : ℝ) ^ ((-N : ℝ) + (k : ℝ)) := by
    rw [norm_mul, norm_star]
    calc ‖kozyrevWavelet K N ⟨k, b₀, a⟩ x‖ * ‖kozyrevWavelet K N ⟨k, b₀, a⟩ y‖
      _ ≤ (residueCard K : ℝ) ^ (((-N : ℝ) + (k : ℝ)) / 2) *
            (residueCard K : ℝ) ^ (((-N : ℝ) + (k : ℝ)) / 2) :=
          mul_le_mul (norm_kozyrevWavelet_le K N ⟨k, b₀, a⟩ x)
            (norm_kozyrevWavelet_le K N ⟨k, b₀, a⟩ y) (norm_nonneg _)
            (Real.rpow_nonneg hq_pos.le _)
      _ = (residueCard K : ℝ) ^ ((-N : ℝ) + (k : ℝ)) := by
          rw [← Real.rpow_add hq_pos, add_halves]
  have hsum_le := (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
  rw [Finset.sum_const, Finset.card_univ, card_residue_ne_zero K, nsmul_eq_mul] at hsum_le
  have htwo : 1 ≤ residueCard K := le_trans (by norm_num) (two_le_residueCard K)
  rwa [Nat.cast_sub htwo, Nat.cast_one] at hsum_le

private lemma kozyrevEigenvalue_ge_leading [MeasurableSpace K] [BorelSpace K]
    (N : ℤ) {α : ℝ} (hα : 0 < α) (k : ℕ) :
    vtConst K 1 α * (residueCard K : ℝ) ^ (α * ((-N : ℝ) + (k : ℝ))) ≤
      kozyrevEigenvalue K N α k := by
  have hq : (1 : ℝ) < (residueCard K : ℝ) := one_lt_residueCard_real K
  rw [kozyrevEigenvalue_eq K N hα k]
  refine mul_le_mul_of_nonneg_left (le_add_of_nonneg_left ?_) (vtConst_pos K le_rfl hα).le
  have hnum : 0 < 1 - (residueCard K : ℝ)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hq)
  have hden : 0 < (residueCard K : ℝ) ^ α - 1 := sub_pos.mpr (Real.one_lt_rpow hq hα)
  have hexp : -α * (N : ℝ) ≤ α * ((-N : ℝ) + (k : ℝ)) := by
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    nlinarith
  exact mul_nonneg (div_pos hnum hden).le
    (sub_nonneg.mpr (Real.rpow_le_rpow_of_exponent_le hq.le hexp))

private lemma summable_heatKernelLocal_majorant [MeasurableSpace K] [BorelSpace K]
    (N : ℤ) {α t : ℝ} (hα : 0 < α) (ht : 0 < t) :
    Summable (fun k : ℕ ↦
      Real.exp (-t * kozyrevEigenvalue K N α k) *
        (((residueCard K : ℝ) - 1) * (residueCard K : ℝ) ^ ((-N : ℝ) + (k : ℝ)))) := by
  have hq : (1 : ℝ) < (residueCard K : ℝ) := one_lt_residueCard_real K
  have hq_pos : (0 : ℝ) < (residueCard K : ℝ) := zero_lt_one.trans hq
  set q : ℝ := (residueCard K : ℝ)
  set r : ℝ := q ^ α
  have hr : 1 < r := Real.one_lt_rpow hq hα
  set c₀ : ℝ := t * vtConst K 1 α * q ^ (-α * (N : ℝ))
  have hc₀_pos : 0 < c₀ :=
    mul_pos (mul_pos ht (vtConst_pos K le_rfl hα)) (Real.rpow_pos_of_pos hq_pos _)
  set C₁ : ℝ := (q - 1) * q ^ (-N : ℝ)
  have hC₁_pos : 0 < C₁ := mul_pos (sub_pos.mpr hq) (Real.rpow_pos_of_pos hq_pos _)
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (2 * q) hr
  have hfact_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hc₀m_pos : 0 < c₀ ^ m := pow_pos hc₀_pos m
  set M_const : ℝ := C₁ * (m.factorial : ℝ) / c₀ ^ m
  refine Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (Real.exp_pos _).le
      (mul_nonneg (sub_nonneg.mpr hq.le) (Real.rpow_nonneg hq_pos.le _)))
    (fun k ↦ ?_)
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left
      M_const)
  have heig : c₀ * r ^ k ≤ t * kozyrevEigenvalue K N α k := by
    calc c₀ * r ^ k
      _ = t * (vtConst K 1 α * (q ^ (-α * (N : ℝ)) * q ^ (α * (k : ℝ)))) := by
          dsimp only [c₀, r]
          rw [← Real.rpow_natCast, ← Real.rpow_mul hq_pos.le]
          ring
      _ = t * (vtConst K 1 α * q ^ (α * ((-N : ℝ) + (k : ℝ)))) := by
          rw [← Real.rpow_add hq_pos]
          congr 3
          ring
      _ ≤ t * kozyrevEigenvalue K N α k :=
          mul_le_mul_of_nonneg_left (kozyrevEigenvalue_ge_leading K N hα k) ht.le
  set u : ℝ := c₀ * r ^ k
  have hu_pos : 0 < u := mul_pos hc₀_pos (pow_pos (zero_lt_one.trans hr) k)
  have hpoly_le_exp : u ^ m / (m.factorial : ℝ) ≤ Real.exp u := by
    have hsum := Real.sum_le_exp_of_nonneg hu_pos.le (m + 1)
    exact (Finset.single_le_sum (f := fun i ↦ u ^ i / (i.factorial : ℝ))
      (fun i _ ↦ div_nonneg (pow_nonneg hu_pos.le i) (by positivity))
      (Finset.mem_range.mpr (Nat.lt_succ_self m))).trans hsum
  have h2q_le_rm : (2 * q) ^ k ≤ (r ^ k) ^ m := by
    calc (2 * q) ^ k
      _ ≤ (r ^ m) ^ k := pow_le_pow_left₀ (by positivity) hm.le k
      _ = (r ^ k) ^ m := by rw [← pow_mul, mul_comm m k, pow_mul]
  have hlower : (c₀ ^ m / (m.factorial : ℝ)) * (2 * q) ^ k ≤ Real.exp u := by
    calc (c₀ ^ m / (m.factorial : ℝ)) * (2 * q) ^ k
      _ ≤ (c₀ ^ m / (m.factorial : ℝ)) * (r ^ k) ^ m :=
          mul_le_mul_of_nonneg_left h2q_le_rm (div_nonneg hc₀m_pos.le hfact_pos.le)
      _ = u ^ m / (m.factorial : ℝ) := by
          dsimp only [u]
          rw [mul_pow]
          ring
      _ ≤ Real.exp u := hpoly_le_exp
  have hexp_neg_le : Real.exp (-u) ≤ ((m.factorial : ℝ) / c₀ ^ m) * ((2 * q) ^ k)⁻¹ := by
    have h2qk_pos : (0 : ℝ) < (2 * q) ^ k := pow_pos (by positivity) k
    have h1 : Real.exp (-u) * ((c₀ ^ m / (m.factorial : ℝ)) * (2 * q) ^ k) ≤ 1 := by
      calc Real.exp (-u) * ((c₀ ^ m / (m.factorial : ℝ)) * (2 * q) ^ k)
        _ ≤ Real.exp (-u) * Real.exp u :=
            mul_le_mul_of_nonneg_left hlower (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hpos_fac : 0 < (c₀ ^ m / (m.factorial : ℝ)) * (2 * q) ^ k :=
      mul_pos (div_pos hc₀m_pos hfact_pos) h2qk_pos
    rw [← le_div_iff₀ hpos_fac] at h1
    calc Real.exp (-u)
      _ ≤ 1 / ((c₀ ^ m / (m.factorial : ℝ)) * (2 * q) ^ k) := h1
      _ = ((m.factorial : ℝ) / c₀ ^ m) * ((2 * q) ^ k)⁻¹ := by field_simp
  have hweight : ((q - 1) * q ^ ((-N : ℝ) + (k : ℝ))) = C₁ * q ^ k := by
    dsimp only [C₁]
    rw [Real.rpow_add hq_pos, Real.rpow_natCast]
    ring
  calc Real.exp (-t * kozyrevEigenvalue K N α k) * ((q - 1) * q ^ ((-N : ℝ) + (k : ℝ)))
    _ ≤ Real.exp (-u) * (C₁ * q ^ k) := by
        rw [hweight]
        exact mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.mpr (by linarith)) (mul_nonneg hC₁_pos.le (pow_nonneg hq_pos.le k))
    _ ≤ (((m.factorial : ℝ) / c₀ ^ m) * ((2 * q) ^ k)⁻¹) * (C₁ * q ^ k) :=
        mul_le_mul_of_nonneg_right hexp_neg_le (mul_nonneg hC₁_pos.le (pow_nonneg hq_pos.le k))
    _ = M_const * (1 / 2 : ℝ) ^ k := by
        dsimp only [M_const]
        rw [mul_pow, one_div, inv_pow]
        have hqk_ne : q ^ k ≠ 0 := pow_ne_zero k hq_pos.ne'
        have h2k_ne : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
        field_simp [hqk_ne, h2k_ne]
        ring

/-- **Absolute convergence of the regional heat kernel series (Section 3, Equation (8))**:
for all $\alpha > 0$, $t > 0$, and $x, y \in \Omega = B_K(-N)$, the levelwise wavelet series
defining $H_\alpha(t, x, y)$ is summable. -/
theorem summable_heatKernelLocalLevel [MeasurableSpace K] [BorelSpace K]
    (N : ℤ) {α t : ℝ} (hα : 0 < α) (ht : 0 < t)
    {x y : K} (hx : x ∈ TauCeti.valuationBall K (-N))
    (_hy : y ∈ TauCeti.valuationBall K (-N)) :
    Summable (fun k : ℕ ↦ heatKernelLocalLevel K N α t k x y) :=
  Summable.of_norm_bounded (summable_heatKernelLocal_majorant K N hα ht)
    (fun k ↦ norm_heatKernelLocalLevel_le K N α t k hx y)

/-- Exact real-valued diagonal formula for $H_\alpha(t, x, x)$ when $x \in \Omega = B_K(-N)$:
$$H_\alpha(t, x, x) = 1 + \sum_{k=0}^\infty e^{-t \rho_{k, \alpha}} (q - 1)\,q^{-N + k}.$$ -/
theorem heatKernelLocal_diag_eq [MeasurableSpace K] [BorelSpace K]
    (N : ℤ) (α t : ℝ) {x : K} (hx : x ∈ TauCeti.valuationBall K (-N)) :
    heatKernelLocal K N α t x x =
      ((1 + ∑' k : ℕ, Real.exp (-t * kozyrevEigenvalue K N α k) *
        (((residueCard K : ℝ) - 1) * (residueCard K : ℝ) ^ ((-N : ℝ) + (k : ℝ))) : ℝ) : ℂ) := by
  let _ : Fintype 𝓀[K] := Fintype.ofFinite 𝓀[K]
  let _ : DecidableEq 𝓀[K] := Classical.decEq 𝓀[K]
  have hlevel (k : ℕ) :
      heatKernelLocalLevel K N α t k x x =
        ((Real.exp (-t * kozyrevEigenvalue K N α k) *
          (((residueCard K : ℝ) - 1) * (residueCard K : ℝ) ^ ((-N : ℝ) + (k : ℝ))) : ℝ) : ℂ) := by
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
    rw [hsum, ← Complex.ofReal_mul]
  rw [heatKernelLocal_def]
  simp_rw [hlevel]
  rw [← Complex.ofReal_tsum, Complex.ofReal_add, Complex.ofReal_one]

/-- On the diagonal $y = x \in \Omega = B_K(-N)$, $H_\alpha(t, x, x)$ has zero imaginary
part. -/
theorem heatKernelLocal_diag_im [MeasurableSpace K] [BorelSpace K]
    (N : ℤ) {α t : ℝ} (_hα : 0 < α) (_ht : 0 < t)
    {x : K} (hx : x ∈ TauCeti.valuationBall K (-N)) :
    (heatKernelLocal K N α t x x).im = 0 := by
  rw [heatKernelLocal_diag_eq K N α t hx, Complex.ofReal_im]

/-- On the diagonal $y = x \in \Omega = B_K(-N)$, for all $\alpha > 0$ and $t > 0$,
$\mathrm{Re} H_\alpha(t, x, x) > 1$. -/
theorem heatKernelLocal_diag_re_gt_one [MeasurableSpace K] [BorelSpace K]
    (N : ℤ) {α t : ℝ} (hα : 0 < α) (ht : 0 < t)
    {x : K} (hx : x ∈ TauCeti.valuationBall K (-N)) :
    1 < (heatKernelLocal K N α t x x).re := by
  rw [heatKernelLocal_diag_eq K N α t hx, Complex.ofReal_re]
  have hq : (1 : ℝ) < (residueCard K : ℝ) := one_lt_residueCard_real K
  have hq_pos : (0 : ℝ) < (residueCard K : ℝ) := zero_lt_one.trans hq
  have hsum_pos : 0 < ∑' k : ℕ, Real.exp (-t * kozyrevEigenvalue K N α k) *
      (((residueCard K : ℝ) - 1) * (residueCard K : ℝ) ^ ((-N : ℝ) + (k : ℝ))) :=
    (summable_heatKernelLocal_majorant K N hα ht).tsum_pos
      (fun k ↦ mul_nonneg (Real.exp_pos _).le
        (mul_nonneg (sub_nonneg.mpr hq.le) (Real.rpow_nonneg hq_pos.le _)))
      0
      (mul_pos (Real.exp_pos _)
        (mul_pos (sub_pos.mpr hq) (Real.rpow_pos_of_pos hq_pos _)))
  linarith

end RegionalHeatKernel

/-! ### 1D and Multi-Dimensional Dirichlet Heat Kernels (Section 3 Eq. (9) & Section 4) -/

section DirichletHeatKernel

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- One-dimensional Dirichlet heat kernel on $\Omega = B_K(-N)$ (Section 3, Equation (9)):
$$G_\alpha(t, x, y) = e^{-\lambda_N^{(\alpha)} t}\,H_\alpha(t, x, y).$$ -/
noncomputable def dirichletHeatKernelOne [MeasurableSpace K] [BorelSpace K]
    (N : ℤ) (α t : ℝ) (x y : K) : ℂ :=
  ((Real.exp (-dirichletBoundaryEigenvalue K N α * t) : ℝ) : ℂ) *
    heatKernelLocal K N α t x y

/-- Defining formula for `dirichletHeatKernelOne`. -/
theorem dirichletHeatKernelOne_def [MeasurableSpace K] [BorelSpace K]
    (N : ℤ) (α t : ℝ) (x y : K) :
    dirichletHeatKernelOne K N α t x y =
      ((Real.exp (-dirichletBoundaryEigenvalue K N α * t) : ℝ) : ℂ) *
        heatKernelLocal K N α t x y := by
  unfold dirichletHeatKernelOne
  rfl

/-- Pointwise evaluation of `dirichletHeatKernelOne`. -/
@[simp, grind =]
theorem dirichletHeatKernelOne_apply [MeasurableSpace K] [BorelSpace K]
    (N : ℤ) (α t : ℝ) (x y : K) :
    dirichletHeatKernelOne K N α t x y =
      ((Real.exp (-dirichletBoundaryEigenvalue K N α * t) : ℝ) : ℂ) *
        heatKernelLocal K N α t x y := by
  unfold dirichletHeatKernelOne
  rfl

/-- On the diagonal $y = x \in B_K(-N)$, $G_\alpha(t, x, x)$ has zero imaginary part. -/
theorem dirichletHeatKernelOne_diag_im [MeasurableSpace K] [BorelSpace K]
    (N : ℤ) {α t : ℝ} (hα : 0 < α) (ht : 0 < t)
    {x : K} (hx : x ∈ TauCeti.valuationBall K (-N)) :
    (dirichletHeatKernelOne K N α t x x).im = 0 := by
  rw [dirichletHeatKernelOne_def, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    heatKernelLocal_diag_im K N hα ht hx, mul_zero, zero_mul, add_zero]

/-- On the diagonal $y = x \in B_K(-N)$, for all $\alpha > 0$ and $t > 0$,
$\mathrm{Re} G_\alpha(t, x, x) > 0$. -/
theorem dirichletHeatKernelOne_diag_re_pos [MeasurableSpace K] [BorelSpace K]
    (N : ℤ) {α t : ℝ} (hα : 0 < α) (ht : 0 < t)
    {x : K} (hx : x ∈ TauCeti.valuationBall K (-N)) :
    0 < (dirichletHeatKernelOne K N α t x x).re := by
  rw [dirichletHeatKernelOne_def, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    heatKernelLocal_diag_im K N hα ht hx, mul_zero, sub_zero]
  exact mul_pos (Real.exp_pos _)
    (zero_lt_one.trans (heatKernelLocal_diag_re_gt_one K N hα ht hx))

/-- Multi-dimensional Dirichlet heat kernel $G_{\alpha, n}(t, x, y)$ on
$\Omega = \{x \in K^n \mid \|x\|_{K^n} \le q^N\}$, obtained via the coordinate isomorphism
$U : L \simeq_K K^n$ from the one-dimensional Dirichlet heat kernel of order $\gamma = \alpha / n$
on the unramified extension $L / K$ of degree $n$ (Section 2 & Section 4, lines 302--303). -/
noncomputable def dirichletHeatKernel (n : ℕ) [NeZero n] (N : ℤ) (α t : ℝ)
    (x y : Fin n → K) : ℂ :=
  dirichletHeatKernelOne (UnramifiedExtension K n) N (α / (n : ℝ)) t
    ((unramifiedCoordEquiv K n).symm x) ((unramifiedCoordEquiv K n).symm y)

/-- Defining formula for `dirichletHeatKernel`. -/
theorem dirichletHeatKernel_def (n : ℕ) [NeZero n] (N : ℤ) (α t : ℝ)
    (x y : Fin n → K) :
    dirichletHeatKernel K n N α t x y =
      dirichletHeatKernelOne (UnramifiedExtension K n) N (α / (n : ℝ)) t
        ((unramifiedCoordEquiv K n).symm x) ((unramifiedCoordEquiv K n).symm y) := by
  unfold dirichletHeatKernel
  rfl

/-- Pointwise evaluation of `dirichletHeatKernel`. -/
@[simp, grind =]
theorem dirichletHeatKernel_apply (n : ℕ) [NeZero n] (N : ℤ) (α t : ℝ)
    (x y : Fin n → K) :
    dirichletHeatKernel K n N α t x y =
      dirichletHeatKernelOne (UnramifiedExtension K n) N (α / (n : ℝ)) t
        ((unramifiedCoordEquiv K n).symm x) ((unramifiedCoordEquiv K n).symm y) := by
  unfold dirichletHeatKernel
  rfl

/-- Under $U = \mathrm{unramifiedCoordEquiv}\ K\ n : L \simeq_K K^n$, the multi-dimensional
Dirichlet heat kernel $G_{\alpha, n}(t, U z, U w)$ coincides with the one-dimensional Dirichlet
heat kernel of order $\alpha / n$ on $L = \mathrm{UnramifiedExtension}\ K\ n$. -/
theorem dirichletHeatKernel_eq_unramified (n : ℕ) [NeZero n] (N : ℤ) (α t : ℝ)
    (z w : UnramifiedExtension K n) :
    dirichletHeatKernel K n N α t
        (unramifiedCoordEquiv K n z) (unramifiedCoordEquiv K n w) =
      dirichletHeatKernelOne (UnramifiedExtension K n) N (α / (n : ℝ)) t z w := by
  rw [dirichletHeatKernel_def, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]

private lemma symm_mem_valuationBall_unramified {n : ℕ} [NeZero n] {N : ℤ}
    {x : Fin n → K} (hx : x ∈ ultrametricBall K n N) :
    (unramifiedCoordEquiv K n).symm x ∈
      TauCeti.valuationBall (UnramifiedExtension K n) (-N) := by
  rw [mem_valuationBall_unramified_iff_supAbs_le, LinearEquiv.apply_symm_apply,
    supAbs_eq_coe_finset_sup, ← supAbsNorm_def]
  exact (mem_ultrametricBall_iff K).mp hx

/-- On the diagonal $y = x \in \Omega = \{x \in K^n \mid \|x\|_{K^n} \le q^N\}$,
$G_{\alpha, n}(t, x, x)$ has zero imaginary part. -/
theorem dirichletHeatKernel_diag_im (n : ℕ) [NeZero n] (N : ℤ) {α t : ℝ}
    (hα : 0 < α) (ht : 0 < t) {x : Fin n → K} (hx : x ∈ ultrametricBall K n N) :
    (dirichletHeatKernel K n N α t x x).im = 0 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  exact dirichletHeatKernelOne_diag_im (UnramifiedExtension K n) N (div_pos hα hn_pos) ht
    (symm_mem_valuationBall_unramified K hx)

/-- On the diagonal $y = x \in \Omega = \{x \in K^n \mid \|x\|_{K^n} \le q^N\}$, for all
$\alpha > 0$ and $t > 0$, $\mathrm{Re} G_{\alpha, n}(t, x, x) > 0$. -/
theorem dirichletHeatKernel_diag_re_pos (n : ℕ) [NeZero n] (N : ℤ) {α t : ℝ}
    (hα : 0 < α) (ht : 0 < t) {x : Fin n → K} (hx : x ∈ ultrametricBall K n N) :
    0 < (dirichletHeatKernel K n N α t x x).re := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  exact dirichletHeatKernelOne_diag_re_pos (UnramifiedExtension K n) N (div_pos hα hn_pos) ht
    (symm_mem_valuationBall_unramified K hx)

end DirichletHeatKernel

end Papers.arxiv_2606_20567
