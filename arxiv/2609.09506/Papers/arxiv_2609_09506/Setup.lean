module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Filip Bělík, Akil Narayan, John Turnage,
   "Constructive Tchakaloff results and well-conditioned quadrature through randomized least
   squares", arXiv:2609.09506, https://arxiv.org/abs/2609.09506. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.EssSup
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity

import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Ambient Setup, Orthonormal Subspaces, Christoffel Function, and Sampling Measures

This module formalizes the ambient setup of Section 2 (`sec:preliminaries`, through
`ssec:notation-sampling`) of Filip Bělík, Akil Narayan, and John Turnage, *"Constructive
Tchakaloff results and well-conditioned quadrature through randomized least squares"*
(`arXiv:2609.09506`).

## Main declarations

- `trialSubmodule`, `basis_mem_trialSubmodule`, `christoffel`, `inducedDensity`.
- `IsL2Orthonormal`, `isL2Orthonormal_orthonormal_toLp`, `linearIndependent_of_isL2Orthonormal`,
  `finrank_trialSubmodule`, `integral_norm_sq_eq_sum_sq`,
  `eq_zero_of_integral_norm_sq_eq_zero`.
- `norm_eval_sq_le_christoffel_mul_integral`, `christoffel_eq_sSup_ratio`,
  `integrable_christoffel`, `integral_christoffel`, `christoffelEssSup`.
- `IsSamplingDensity`, `samplingMeasure`, `isProbabilityMeasure_samplingMeasure`,
  `samplingMeasure_density_zero`, `ae_samplingMeasure_density_pos`, `integral_samplingMeasure`,
  `samplingParamQ`, `samplingParamQ_ge_dim`, `inducedMeasure`,
  `isSamplingDensity_inducedDensity`, `samplingParamQ_inducedDensity`.

## Source correspondence

- `preliminaries.tex` (`\label{sec:preliminaries}`,
  `\label{eq:U-def}`–`\label{eq:induced_measure}`).

## Formalization Notes

None for the declarations in this file.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_09506

open MeasureTheory Complex
open scoped ENNReal InnerProductSpace BigOperators

/-! ### 1. Pointwise Subspace, Christoffel Function, and Induced Density -/

section PointwiseDefs

variable {D : Type*}

/-- Pointwise realization `V = span {φ_n}` inside `D → ℂ`. -/
def trialSubmodule {N : ℕ} (φ : Fin N → D → ℂ) : Submodule ℂ (D → ℂ) :=
  Submodule.span ℂ (Set.range φ)

lemma trialSubmodule_def {N : ℕ} (φ : Fin N → D → ℂ) :
    trialSubmodule φ = Submodule.span ℂ (Set.range φ) := by rfl

lemma basis_mem_trialSubmodule {N : ℕ} (φ : Fin N → D → ℂ) (n : Fin N) :
    φ n ∈ trialSubmodule φ :=
  Submodule.subset_span ⟨n, rfl⟩

private lemma sum_smul_eval {N : ℕ} (c : Fin N → ℂ) (φ : Fin N → D → ℂ) (x : D) :
    (∑ n : Fin N, c n • φ n) x = ∑ n : Fin N, c n * φ n x := by
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-- The Christoffel function `k(x) = ∑_{n=1}^N |φ_n(x)|^2`. -/
def christoffel {N : ℕ} (φ : Fin N → D → ℂ) (x : D) : ℝ :=
  ∑ n : Fin N, ‖φ n x‖ ^ 2

lemma christoffel_def {N : ℕ} (φ : Fin N → D → ℂ) (x : D) :
    christoffel φ x = ∑ n : Fin N, ‖φ n x‖ ^ 2 := by rfl

lemma christoffel_nonneg {N : ℕ} (φ : Fin N → D → ℂ) (x : D) : 0 ≤ christoffel φ x :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Induced sampling density `τ_ind²(x) = k(x) / N`. -/
def inducedDensity {N : ℕ} (φ : Fin N → D → ℂ) (x : D) : ℝ :=
  christoffel φ x / (N : ℝ)

lemma inducedDensity_def {N : ℕ} (φ : Fin N → D → ℂ) (x : D) :
    inducedDensity φ x = christoffel φ x / (N : ℝ) := by rfl

end PointwiseDefs

/-! ### 2. Orthonormal Subspace `V`, Christoffel Function, and Sampling Measure -/

section SubspaceAndSampling

variable {D : Type*} [MeasurableSpace D]

/-- Measurability, $L^2_\mu$ membership, and $L^2_\mu$-orthonormality of a finite pointwise
function family `φ : Fin N → D → ℂ`. -/
def IsL2Orthonormal (μ : Measure D) {N : ℕ} (φ : Fin N → D → ℂ) : Prop :=
  (∀ n, Measurable (φ n)) ∧
    (∀ n, MemLp (φ n) 2 μ) ∧
    (∀ i j : Fin N, ∫ x, star (φ i x) * φ j x ∂μ = if i = j then 1 else 0)

lemma isL2Orthonormal_def (μ : Measure D) {N : ℕ} (φ : Fin N → D → ℂ) :
    IsL2Orthonormal μ φ =
      ((∀ n, Measurable (φ n)) ∧ (∀ n, MemLp (φ n) 2 μ) ∧
        (∀ i j : Fin N, ∫ x, star (φ i x) * φ j x ∂μ = if i = j then 1 else 0)) := by rfl

lemma IsL2Orthonormal.measurable {μ : Measure D} {N : ℕ} {φ : Fin N → D → ℂ}
    (h : IsL2Orthonormal μ φ) (n : Fin N) : Measurable (φ n) := h.1 n

lemma IsL2Orthonormal.memLp {μ : Measure D} {N : ℕ} {φ : Fin N → D → ℂ}
    (h : IsL2Orthonormal μ φ) (n : Fin N) : MemLp (φ n) 2 μ := h.2.1 n

lemma IsL2Orthonormal.integral_conj_mul {μ : Measure D} {N : ℕ} {φ : Fin N → D → ℂ}
    (h : IsL2Orthonormal μ φ) (i j : Fin N) :
    ∫ x, star (φ i x) * φ j x ∂μ = if i = j then 1 else 0 := h.2.2 i j

/-- The `Lp ℂ 2 μ` orthonormal family corresponding to an `IsL2Orthonormal` basis `φ`. -/
theorem isL2Orthonormal_orthonormal_toLp {μ : Measure D} {N : ℕ} {φ : Fin N → D → ℂ}
    (hφ : IsL2Orthonormal μ φ) :
    Orthonormal ℂ (fun n : Fin N ↦ (hφ.memLp n).toLp (φ n)) := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [L2.inner_def]
  have hae : (fun x ↦ inner ℂ ((hφ.memLp i).toLp (φ i) x) ((hφ.memLp j).toLp (φ j) x)) =ᵐ[μ]
      fun x ↦ star (φ i x) * φ j x := by
    filter_upwards [(hφ.memLp i).coeFn_toLp, (hφ.memLp j).coeFn_toLp] with x hi hj
    rw [hi, hj, RCLike.inner_apply, mul_comm, Complex.star_def]
  rw [integral_congr_ae hae, hφ.integral_conj_mul i j]

lemma trialSubmodule_measurable {μ : Measure D} {N : ℕ} {φ : Fin N → D → ℂ}
    (hφ : IsL2Orthonormal μ φ) {v : D → ℂ} (hv : v ∈ trialSubmodule φ) : Measurable v := by
  rw [trialSubmodule_def, Submodule.mem_span_range_iff_exists_fun] at hv
  obtain ⟨c, rfl⟩ := hv
  have hsum : (∑ n : Fin N, c n • φ n) = fun x ↦ ∑ n : Fin N, c n * φ n x :=
    funext fun x ↦ sum_smul_eval _ _ x
  rw [hsum]
  exact Finset.measurable_fun_sum _ fun n _ ↦ measurable_const.mul (hφ.measurable n)

lemma trialSubmodule_memLp {μ : Measure D} {N : ℕ} {φ : Fin N → D → ℂ}
    (hφ : IsL2Orthonormal μ φ) {v : D → ℂ} (hv : v ∈ trialSubmodule φ) : MemLp v 2 μ := by
  rw [trialSubmodule_def, Submodule.mem_span_range_iff_exists_fun] at hv
  obtain ⟨c, rfl⟩ := hv
  exact memLp_finsetSum' _ fun n _ ↦ (hφ.memLp n).const_smul (c n)

lemma trialSubmodule_integrable_conj_mul {μ : Measure D} {N : ℕ} {φ : Fin N → D → ℂ}
    (hφ : IsL2Orthonormal μ φ) {u v : D → ℂ} (hu : u ∈ trialSubmodule φ)
    (hv : v ∈ trialSubmodule φ) : Integrable (fun x ↦ star (u x) * v x) μ := by
  have hu2 := (trialSubmodule_memLp hφ hu).star
  have hv2 := trialSubmodule_memLp hφ hv
  exact (hu2.integrable_mul hv2).congr (ae_of_all _ fun _ ↦ rfl)

lemma trialSubmodule_integrable_norm_sq {μ : Measure D} {N : ℕ} {φ : Fin N → D → ℂ}
    (hφ : IsL2Orthonormal μ φ) {v : D → ℂ} (hv : v ∈ trialSubmodule φ) :
    Integrable (fun x ↦ ‖v x‖ ^ 2) μ := by
  simpa only [Real.norm_eq_abs, sq_abs] using (trialSubmodule_memLp hφ hv).norm.integrable_sq

private lemma integral_conj_basis_sum {μ : Measure D} {N : ℕ} {φ : Fin N → D → ℂ}
    (hφ : IsL2Orthonormal μ φ) (c : Fin N → ℂ) (n : Fin N) :
    ∫ x, star (φ n x) * (∑ k : Fin N, c k • φ k) x ∂μ = c n := by
  have hint : ∀ k : Fin N, Integrable (fun x ↦ c k * (star (φ n x) * φ k x)) μ := fun k ↦
    (trialSubmodule_integrable_conj_mul hφ (basis_mem_trialSubmodule φ n)
      (basis_mem_trialSubmodule φ k)).const_mul (c k)
  have hfun : (fun x ↦ star (φ n x) * (∑ k : Fin N, c k • φ k) x) =
      fun x ↦ ∑ k : Fin N, c k * (star (φ n x) * φ k x) := by
    ext x; rw [sum_smul_eval, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hfun, integral_finsetSum _ fun k _ ↦ hint k]
  have hterm : ∀ k : Fin N, ∫ x, c k * (star (φ n x) * φ k x) ∂μ =
      if n = k then c n else 0 := fun k ↦ by
    rw [integral_const_mul, hφ.integral_conj_mul n k]
    split_ifs with h <;> simp [h]
  simp_rw [hterm]
  simp

/-- Fourier expansion identity in `trialSubmodule φ` with coefficients `∫ star (φ n) * v ∂μ`. -/
theorem eq_sum_integral_conj_mul_of_mem {μ : Measure D} {N : ℕ} {φ : Fin N → D → ℂ}
    (hφ : IsL2Orthonormal μ φ) {v : D → ℂ} (hv : v ∈ trialSubmodule φ) :
    v = ∑ n : Fin N, (∫ x, star (φ n x) * v x ∂μ) • φ n := by
  rw [trialSubmodule_def, Submodule.mem_span_range_iff_exists_fun] at hv
  obtain ⟨c, rfl⟩ := hv
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [integral_conj_basis_sum hφ c n]

/-- Uniqueness of coordinates in `trialSubmodule φ` for an `L²_μ`-orthonormal family `φ`,
hence linear independence of `{φ_n}` pointwise in `D → ℂ`. -/
theorem linearIndependent_of_isL2Orthonormal {μ : Measure D} {N : ℕ} {φ : Fin N → D → ℂ}
    (hφ : IsL2Orthonormal μ φ) : LinearIndependent ℂ φ := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hcoeff := integral_conj_basis_sum hφ c i
  rw [hc] at hcoeff
  simpa using hcoeff.symm

/-- Dimension of `trialSubmodule φ` equals `N` for an `IsL2Orthonormal` basis
`φ : Fin N → D → ℂ`. -/
theorem finrank_trialSubmodule {μ : Measure D} {N : ℕ} {φ : Fin N → D → ℂ}
    (hφ : IsL2Orthonormal μ φ) : Module.finrank ℂ (trialSubmodule φ) = N := by
  have hb := Module.Basis.span (linearIndependent_of_isL2Orthonormal hφ)
  have hcard := Module.finrank_eq_card_basis hb
  rw [trialSubmodule_def]
  simpa using hcard

/-- Parseval identity for `v = ∑ c_n φ_n`: `∫ ‖v‖^2 ∂μ = ∑ ‖c_n‖^2`. -/
theorem integral_norm_sq_eq_sum_sq {μ : Measure D} {N : ℕ} {φ : Fin N → D → ℂ}
    (hφ : IsL2Orthonormal μ φ) (c : Fin N → ℂ) :
    ∫ x, ‖(∑ n : Fin N, c n • φ n) x‖ ^ 2 ∂μ = ∑ n : Fin N, ‖c n‖ ^ 2 := by
  have hfun : (fun x ↦ ((‖(∑ n : Fin N, c n • φ n) x‖ ^ 2 : ℝ) : ℂ)) =
      fun x ↦ ∑ i : Fin N, ∑ j : Fin N,
        (star (c i) * c j) * (star (φ i x) * φ j x) := by
    ext x
    push_cast
    rw [← Complex.conj_mul', Complex.star_def, sum_smul_eval, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hint : ∀ i j : Fin N,
      Integrable (fun x ↦ (star (c i) * c j) * (star (φ i x) * φ j x)) μ := fun i j ↦
    (trialSubmodule_integrable_conj_mul hφ (basis_mem_trialSubmodule φ i)
      (basis_mem_trialSubmodule φ j)).const_mul _
  have hC : ((∫ x, ‖(∑ n : Fin N, c n • φ n) x‖ ^ 2 ∂μ : ℝ) : ℂ) =
      ((∑ n : Fin N, ‖c n‖ ^ 2 : ℝ) : ℂ) := by
    rw [show ((∫ x, ‖(∑ n : Fin N, c n • φ n) x‖ ^ 2 ∂μ : ℝ) : ℂ) =
        ∫ x, ((‖(∑ n : Fin N, c n • φ n) x‖ ^ 2 : ℝ) : ℂ) ∂μ from
      (integral_ofReal (𝕜 := ℂ) (μ := μ)
        (f := fun x ↦ ‖(∑ n : Fin N, c n • φ n) x‖ ^ 2)).symm]
    simp only [hfun]
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j]
    trans ∑ i : Fin N, ∑ j : Fin N, (if i = j then ((‖c i‖ ^ 2 : ℝ) : ℂ) else 0)
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_finsetSum _ fun j _ ↦ hint i j]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_const_mul, hφ.integral_conj_mul i j]
      split_ifs with hij
      · subst hij; rw [mul_one, push_cast_tac_eq]
      · simp
    · push_cast
      simp
  exact Complex.ofReal_injective hC
where
  push_cast_tac_eq (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    push_cast; rw [← Complex.conj_mul', Complex.star_def]

/-- Every `v ∈ trialSubmodule φ` with `∫ ‖v‖^2 ∂μ = 0` vanishes everywhere pointwise. -/
theorem eq_zero_of_integral_norm_sq_eq_zero {μ : Measure D} {N : ℕ} {φ : Fin N → D → ℂ}
    (hφ : IsL2Orthonormal μ φ) {v : D → ℂ} (hv : v ∈ trialSubmodule φ)
    (h0 : ∫ x, ‖v x‖ ^ 2 ∂μ = 0) : v = 0 := by
  have heq := eq_sum_integral_conj_mul_of_mem hφ hv
  set c : Fin N → ℂ := fun n ↦ ∫ x, star (φ n x) * v x ∂μ
  have hsum := integral_norm_sq_eq_sum_sq hφ c
  rw [← heq, h0] at hsum
  have hcz : ∀ n : Fin N, c n = 0 := fun n ↦ by
    have hle : ‖c n‖ ^ 2 ≤ 0 := by
      rw [hsum]
      exact Finset.single_le_sum (f := fun k : Fin N ↦ ‖c k‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ n)
    have hsq : ‖c n‖ ^ 2 = 0 := le_antisymm hle (sq_nonneg _)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  rw [heq]
  exact Finset.sum_eq_zero fun n _ ↦ by
    change c n • φ n = 0
    rw [hcz n, zero_smul]

lemma measurable_christoffel {μ : Measure D} {N : ℕ} {φ : Fin N → D → ℂ}
    (hφ : IsL2Orthonormal μ φ) : Measurable (christoffel φ) :=
  Finset.measurable_sum _ fun n _ ↦ (hφ.measurable n).norm.pow_const 2

/-- Pointwise evaluation bound `‖v x‖^2 ≤ k(x) * ∫ ‖v‖^2 ∂μ` for `v ∈ trialSubmodule φ`. -/
theorem norm_eval_sq_le_christoffel_mul_integral {μ : Measure D} {N : ℕ} {φ : Fin N → D → ℂ}
    (hφ : IsL2Orthonormal μ φ) {v : D → ℂ} (hv : v ∈ trialSubmodule φ) (x : D) :
    ‖v x‖ ^ 2 ≤ christoffel φ x * ∫ y, ‖v y‖ ^ 2 ∂μ := by
  have heq := eq_sum_integral_conj_mul_of_mem hφ hv
  set c : Fin N → ℂ := fun n ↦ ∫ y, star (φ n y) * v y ∂μ
  have hvx : v x = ∑ n : Fin N, c n * φ n x := by rw [heq, sum_smul_eval]
  rw [heq, integral_norm_sq_eq_sum_sq hφ c, ← heq, hvx, christoffel_def]
  calc
    ‖∑ n : Fin N, c n * φ n x‖ ^ 2
        ≤ (∑ n : Fin N, ‖c n‖ * ‖φ n x‖) ^ 2 := by
          gcongr
          simpa only [norm_mul] using norm_sum_le Finset.univ (fun n : Fin N ↦ c n * φ n x)
    _ ≤ (∑ n : Fin N, ‖c n‖ ^ 2) * (∑ n : Fin N, ‖φ n x‖ ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ = (∑ n : Fin N, ‖φ n x‖ ^ 2) * (∑ n : Fin N, ‖c n‖ ^ 2) := mul_comm _ _

/-- Variational formula for the Christoffel function when `k(x) > 0` (or `v ∈ V \ {0}`). -/
theorem christoffel_eq_sSup_ratio {μ : Measure D} {N : ℕ} {φ : Fin N → D → ℂ}
    (hφ : IsL2Orthonormal μ φ) (x : D) (hx : 0 < christoffel φ x) :
    christoffel φ x =
      sSup { r : ℝ | ∃ v ∈ trialSubmodule φ, v ≠ 0 ∧ r = ‖v x‖ ^ 2 / ∫ y, ‖v y‖ ^ 2 ∂μ } := by
  set S : Set ℝ := { r : ℝ | ∃ v ∈ trialSubmodule φ, v ≠ 0 ∧ r = ‖v x‖ ^ 2 / ∫ y, ‖v y‖ ^ 2 ∂μ }
  refine le_antisymm ?_ ?_
  · set c : Fin N → ℂ := fun n ↦ star (φ n x)
    set w : D → ℂ := ∑ n : Fin N, c n • φ n
    have hw_mem : w ∈ trialSubmodule φ :=
      Submodule.sum_mem _ fun n _ ↦ Submodule.smul_mem _ _ (basis_mem_trialSubmodule φ n)
    have hint_w : ∫ y, ‖w y‖ ^ 2 ∂μ = christoffel φ x := by
      rw [integral_norm_sq_eq_sum_sq hφ c, christoffel_def]
      exact Finset.sum_congr rfl fun n _ ↦ by simp [c]
    have hw_ne : w ≠ 0 := fun h0 ↦ by
      rw [h0] at hint_w
      simp only [Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, integral_zero] at hint_w
      linarith
    have hwx : ‖w x‖ = christoffel φ x := by
      have hval : w x = ((christoffel φ x : ℝ) : ℂ) := by
        dsimp only [w, c]
        rw [sum_smul_eval, christoffel_def]
        push_cast
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [← Complex.conj_mul', Complex.star_def]
      rw [hval, Complex.norm_real, Real.norm_of_nonneg (christoffel_nonneg φ x)]
    have hmem : christoffel φ x ∈ S := ⟨w, hw_mem, hw_ne, by
      rw [hwx, hint_w, sq, mul_div_cancel_right₀ _ hx.ne']⟩
    refine le_csSup ⟨christoffel φ x, ?_⟩ hmem
    rintro _ ⟨v, hv, hv_ne, rfl⟩
    have hv_int_pos : 0 < ∫ y, ‖v y‖ ^ 2 ∂μ := by
      refine lt_of_le_of_ne (integral_nonneg fun _ ↦ sq_nonneg _) fun h0 ↦ ?_
      exact hv_ne (eq_zero_of_integral_norm_sq_eq_zero hφ hv h0.symm)
    exact (div_le_iff₀ hv_int_pos).mpr (norm_eval_sq_le_christoffel_mul_integral hφ hv x)
  · refine csSup_le ?_ ?_
    · obtain ⟨n, hn⟩ : ∃ n : Fin N, φ n x ≠ 0 := by
        by_contra h
        push Not at h
        have hk0 : christoffel φ x = 0 := by simp [christoffel_def, h]
        linarith
      have hne : φ n ≠ 0 := fun h0 ↦ hn (congrFun h0 x)
      exact ⟨_, ⟨φ n, basis_mem_trialSubmodule φ n, hne, rfl⟩⟩
    · rintro _ ⟨v, hv, hv_ne, rfl⟩
      have hv_int_pos : 0 < ∫ y, ‖v y‖ ^ 2 ∂μ := by
        refine lt_of_le_of_ne (integral_nonneg fun _ ↦ sq_nonneg _) fun h0 ↦ ?_
        exact hv_ne (eq_zero_of_integral_norm_sq_eq_zero hφ hv h0.symm)
      exact (div_le_iff₀ hv_int_pos).mpr (norm_eval_sq_le_christoffel_mul_integral hφ hv x)

/-- Integrability and exact integral `∫ k(x) dμ(x) = N` of the Christoffel function. -/
theorem integrable_christoffel {μ : Measure D} {N : ℕ} {φ : Fin N → D → ℂ}
    (hφ : IsL2Orthonormal μ φ) : Integrable (christoffel φ) μ :=
  integrable_finsetSum _ fun n _ ↦
    trialSubmodule_integrable_norm_sq hφ (basis_mem_trialSubmodule φ n)

theorem integral_christoffel {μ : Measure D} {N : ℕ} {φ : Fin N → D → ℂ}
    (hφ : IsL2Orthonormal μ φ) : ∫ x, christoffel φ x ∂μ = (N : ℝ) := by
  have hint : ∀ n : Fin N, Integrable (fun x ↦ ‖φ n x‖ ^ 2) μ := fun n ↦
    trialSubmodule_integrable_norm_sq hφ (basis_mem_trialSubmodule φ n)
  simp only [christoffel_def]
  rw [integral_finsetSum _ fun n _ ↦ hint n]
  trans ∑ _n : Fin N, (1 : ℝ)
  · refine Finset.sum_congr rfl fun n _ ↦ ?_
    let e : Fin N → ℂ := Pi.single (M := fun _ : Fin N ↦ ℂ) n 1
    have h1 := integral_norm_sq_eq_sum_sq hφ e
    have hL : (∑ m : Fin N, e m • φ m) = φ n := by
      ext x; rw [sum_smul_eval]
      simp [e, Pi.single_apply]
    have hR : (∑ m : Fin N, ‖e m‖ ^ 2) = 1 := by
      simp [e, Pi.single_apply, apply_ite]
    rw [hL, hR] at h1
    exact h1
  · simp

/-- Essential supremum `K = essSup_{x ~ μ} k(x)`. -/
def christoffelEssSup (μ : Measure D) {N : ℕ} (φ : Fin N → D → ℂ) : ℝ≥0∞ :=
  essSup (fun x ↦ ENNReal.ofReal (christoffel φ x)) μ

lemma christoffelEssSup_def (μ : Measure D) {N : ℕ} (φ : Fin N → D → ℂ) :
    christoffelEssSup μ φ = essSup (fun x ↦ ENNReal.ofReal (christoffel φ x)) μ := by rfl

lemma ae_christoffel_le_toReal {μ : Measure D} {N : ℕ} {φ : Fin N → D → ℂ}
    (hK : christoffelEssSup μ φ ≠ ⊤) :
    ∀ᵐ x ∂μ, christoffel φ x ≤ (christoffelEssSup μ φ).toReal := by
  filter_upwards [ae_le_essSup (μ := μ) (f := fun x ↦ ENNReal.ofReal (christoffel φ x))]
    with x hx
  exact (ENNReal.ofReal_le_iff_le_toReal hK).mp hx

/-- Standing conditions for a sampling density `τ² : D → [0, ∞)` with respect to `(μ, φ)`. -/
def IsSamplingDensity (μ : Measure D) {N : ℕ} (φ : Fin N → D → ℂ) (τsq : D → ℝ) : Prop :=
  Measurable τsq ∧ (∀ x, 0 ≤ τsq x) ∧ Integrable τsq μ ∧ ∫ x, τsq x ∂μ = 1 ∧
    (∀ᵐ x ∂μ, τsq x = 0 → christoffel φ x = 0)

lemma isSamplingDensity_def (μ : Measure D) {N : ℕ} (φ : Fin N → D → ℂ) (τsq : D → ℝ) :
    IsSamplingDensity μ φ τsq =
      (Measurable τsq ∧ (∀ x, 0 ≤ τsq x) ∧ Integrable τsq μ ∧ ∫ x, τsq x ∂μ = 1 ∧
        (∀ᵐ x ∂μ, τsq x = 0 → christoffel φ x = 0)) := by rfl

lemma IsSamplingDensity.measurable {μ : Measure D} {N : ℕ} {φ : Fin N → D → ℂ} {τsq : D → ℝ}
    (h : IsSamplingDensity μ φ τsq) : Measurable τsq := h.1

lemma IsSamplingDensity.nonneg {μ : Measure D} {N : ℕ} {φ : Fin N → D → ℂ} {τsq : D → ℝ}
    (h : IsSamplingDensity μ φ τsq) (x : D) : 0 ≤ τsq x := h.2.1 x

lemma IsSamplingDensity.integrable {μ : Measure D} {N : ℕ} {φ : Fin N → D → ℂ} {τsq : D → ℝ}
    (h : IsSamplingDensity μ φ τsq) : Integrable τsq μ := h.2.2.1

lemma IsSamplingDensity.integral_eq_one {μ : Measure D} {N : ℕ} {φ : Fin N → D → ℂ} {τsq : D → ℝ}
    (h : IsSamplingDensity μ φ τsq) : ∫ x, τsq x ∂μ = 1 := h.2.2.2.1

lemma IsSamplingDensity.ae_coverage {μ : Measure D} {N : ℕ} {φ : Fin N → D → ℂ} {τsq : D → ℝ}
    (h : IsSamplingDensity μ φ τsq) : ∀ᵐ x ∂μ, τsq x = 0 → christoffel φ x = 0 := h.2.2.2.2

/-- The sampling probability measure `dρ = τ² dμ`. -/
def samplingMeasure (μ : Measure D) (τsq : D → ℝ) : Measure D :=
  μ.withDensity (fun x ↦ ENNReal.ofReal (τsq x))

lemma samplingMeasure_def (μ : Measure D) (τsq : D → ℝ) :
    samplingMeasure μ τsq = μ.withDensity (fun x ↦ ENNReal.ofReal (τsq x)) := by rfl

lemma samplingMeasure_absolutelyContinuous (μ : Measure D) (τsq : D → ℝ) :
    samplingMeasure μ τsq ≪ μ :=
  withDensity_absolutelyContinuous _ _

/-- When `IsSamplingDensity μ φ τsq`, `samplingMeasure μ τsq` is a probability measure. -/
theorem isProbabilityMeasure_samplingMeasure {μ : Measure D} {N : ℕ} {φ : Fin N → D → ℂ}
    {τsq : D → ℝ} (hτ : IsSamplingDensity μ φ τsq) :
    IsProbabilityMeasure (samplingMeasure μ τsq) := by
  refine ⟨?_⟩
  rw [samplingMeasure_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  have hle := ofReal_integral_eq_lintegral_ofReal hτ.integrable (ae_of_all _ hτ.nonneg)
  rw [← hle, hτ.integral_eq_one, ENNReal.ofReal_one]

/-- The zero locus `{τ² = 0}` has `ρ`-measure zero. -/
theorem samplingMeasure_density_zero {μ : Measure D} {N : ℕ} {φ : Fin N → D → ℂ} {τsq : D → ℝ}
    (hτ : IsSamplingDensity μ φ τsq) : samplingMeasure μ τsq {x | τsq x = 0} = 0 := by
  have hs : MeasurableSet {x : D | τsq x = 0} := hτ.measurable (measurableSet_singleton 0)
  rw [samplingMeasure_def, withDensity_apply _ hs, setLIntegral_eq_zero_iff hs
    hτ.measurable.ennreal_ofReal]
  filter_upwards with x hx
  simp [hx]

/-- `τ²(x) > 0` holds `ρ`-almost everywhere. -/
theorem ae_samplingMeasure_density_pos {μ : Measure D} {N : ℕ} {φ : Fin N → D → ℂ} {τsq : D → ℝ}
    (hτ : IsSamplingDensity μ φ τsq) : ∀ᵐ x ∂samplingMeasure μ τsq, 0 < τsq x := by
  have hs : samplingMeasure μ τsq {x | τsq x = 0} = 0 := samplingMeasure_density_zero hτ
  rw [ae_iff]
  refine measure_mono_null (fun x hx ↦ ?_) hs
  exact le_antisymm (not_lt.mp hx) (hτ.nonneg x)

/-- Integration against `samplingMeasure μ τsq` equals `μ`-integration against `τ² • ·`. -/
theorem integral_samplingMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure D} {N : ℕ} {φ : Fin N → D → ℂ} {τsq : D → ℝ}
    (hτ : IsSamplingDensity μ φ τsq) (f : D → E) :
    ∫ x, f x ∂samplingMeasure μ τsq = ∫ x, τsq x • f x ∂μ := by
  have hme : AEMeasurable (fun x ↦ ENNReal.ofReal (τsq x)) μ :=
    hτ.measurable.ennreal_ofReal.aemeasurable
  have htop : ∀ᵐ x ∂μ, ENNReal.ofReal (τsq x) < ∞ := ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  rw [samplingMeasure_def, integral_withDensity_eq_integral_toReal_smul₀ hme htop f]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (hτ.nonneg x)]

/-- Integrability bridge between `samplingMeasure μ τsq` and `τ² • ·` under `μ`. -/
theorem integrable_samplingMeasure_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure D} {N : ℕ} {φ : Fin N → D → ℂ} {τsq : D → ℝ}
    (hτ : IsSamplingDensity μ φ τsq) (f : D → E) :
    Integrable f (samplingMeasure μ τsq) ↔ Integrable (fun x ↦ τsq x • f x) μ := by
  rw [samplingMeasure_def,
    integrable_withDensity_iff_integrable_smul₀' hτ.measurable.ennreal_ofReal.aemeasurable
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integrable_congr (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (hτ.nonneg x)]

/-- The sampling parameter `Q = essSup_{x ~ ρ} (k(x) / τ²(x))`, using `ℝ≥0∞` so `0/0 = 0` and
`a/0 = ∞` for `a > 0`. -/
def samplingParamQ (μ : Measure D) {N : ℕ} (φ : Fin N → D → ℂ) (τsq : D → ℝ) : ℝ≥0∞ :=
  essSup (fun x ↦ ENNReal.ofReal (christoffel φ x) / ENNReal.ofReal (τsq x))
    (samplingMeasure μ τsq)

lemma samplingParamQ_def (μ : Measure D) {N : ℕ} (φ : Fin N → D → ℂ) (τsq : D → ℝ) :
    samplingParamQ μ φ τsq =
      essSup (fun x ↦ ENNReal.ofReal (christoffel φ x) / ENNReal.ofReal (τsq x))
        (samplingMeasure μ τsq) := by rfl

lemma ae_christoffel_div_density_le_Q {μ : Measure D} {N : ℕ} {φ : Fin N → D → ℂ}
    {τsq : D → ℝ} (hτ : IsSamplingDensity μ φ τsq) (hQ : samplingParamQ μ φ τsq ≠ ⊤) :
    ∀ᵐ x ∂samplingMeasure μ τsq,
      christoffel φ x / τsq x ≤ (samplingParamQ μ φ τsq).toReal := by
  filter_upwards [ae_samplingMeasure_density_pos hτ,
    ae_le_essSup (μ := samplingMeasure μ τsq)
      (f := fun x ↦ ENNReal.ofReal (christoffel φ x) / ENNReal.ofReal (τsq x))] with x hxτ hxQ
  rw [← ENNReal.ofReal_div_of_pos hxτ] at hxQ
  exact (ENNReal.ofReal_le_iff_le_toReal hQ).mp hxQ

/-- Lower bound `N ≤ Q` (`eq:Q-lower-bound`). -/
theorem samplingParamQ_ge_dim {μ : Measure D} {N : ℕ} {φ : Fin N → D → ℂ} {τsq : D → ℝ}
    (hφ : IsL2Orthonormal μ φ) (hτ : IsSamplingDensity μ φ τsq) :
    (N : ℝ≥0∞) ≤ samplingParamQ μ φ τsq := by
  by_cases hQ : samplingParamQ μ φ τsq = ⊤
  · rw [hQ]; exact le_top
  · have : IsProbabilityMeasure (samplingMeasure μ τsq) := isProbabilityMeasure_samplingMeasure hτ
    have hae_le : ∀ᵐ x ∂samplingMeasure μ τsq,
        christoffel φ x / τsq x ≤ (samplingParamQ μ φ τsq).toReal :=
      ae_christoffel_div_density_le_Q hτ hQ
    have hint_div : Integrable (fun x ↦ christoffel φ x / τsq x) (samplingMeasure μ τsq) := by
      rw [integrable_samplingMeasure_iff hτ (fun x ↦ christoffel φ x / τsq x)]
      refine (integrable_christoffel hφ).congr ?_
      filter_upwards [hτ.ae_coverage] with x hx
      by_cases h0 : τsq x = 0
      · simp [h0, hx h0]
      · simp [smul_eq_mul, mul_div_cancel₀ _ h0]
    have hN : (N : ℝ) ≤ (samplingParamQ μ φ τsq).toReal := by
      calc
        (N : ℝ) = ∫ x, christoffel φ x ∂μ := (integral_christoffel hφ).symm
        _ = ∫ x, τsq x • (christoffel φ x / τsq x) ∂μ := by
            refine integral_congr_ae ?_
            filter_upwards [hτ.ae_coverage] with x hx
            by_cases h0 : τsq x = 0
            · simp [h0, hx h0]
            · simp [smul_eq_mul, mul_div_cancel₀ _ h0]
        _ = ∫ x, christoffel φ x / τsq x ∂samplingMeasure μ τsq :=
            (integral_samplingMeasure hτ (fun x ↦ christoffel φ x / τsq x)).symm
        _ ≤ ∫ _x, (samplingParamQ μ φ τsq).toReal ∂samplingMeasure μ τsq :=
            integral_mono_ae hint_div (integrable_const _) hae_le
        _ = (samplingParamQ μ φ τsq).toReal := by simp
    rw [← ENNReal.ofReal_natCast]
    exact (ENNReal.ofReal_le_iff_le_toReal hQ).mpr hN

/-- The induced sampling measure `dρ_ind = (k / N) dμ`. -/
def inducedMeasure (μ : Measure D) {N : ℕ} (φ : Fin N → D → ℂ) : Measure D :=
  samplingMeasure μ (inducedDensity φ)

lemma inducedMeasure_def (μ : Measure D) {N : ℕ} (φ : Fin N → D → ℂ) :
    inducedMeasure μ φ = samplingMeasure μ (inducedDensity φ) := by rfl

/-- For `N ≥ 1`, `inducedDensity φ` satisfies all sampling-density and coverage conditions. -/
theorem isSamplingDensity_inducedDensity {μ : Measure D} {N : ℕ} (hN : 0 < N)
    {φ : Fin N → D → ℂ} (hφ : IsL2Orthonormal μ φ) :
    IsSamplingDensity μ φ (inducedDensity φ) := by
  refine ⟨(measurable_christoffel hφ).div_const _, fun x ↦ div_nonneg (christoffel_nonneg φ x)
    (Nat.cast_nonneg N), (integrable_christoffel hφ).div_const _, ?_, ?_⟩
  · have hfn : (fun x ↦ inducedDensity φ x) = fun x ↦ christoffel φ x / (N : ℝ) :=
      funext (inducedDensity_def φ)
    rw [hfn, integral_div, integral_christoffel hφ, div_self (Nat.cast_ne_zero.mpr hN.ne')]
  · filter_upwards with x hx
    rw [inducedDensity_def, div_eq_zero_iff] at hx
    exact hx.resolve_right (Nat.cast_ne_zero.mpr hN.ne')

/-- The induced sampling measure attains the optimal parameter `Q = N`. -/
theorem samplingParamQ_inducedDensity {μ : Measure D} {N : ℕ} (hN : 0 < N)
    {φ : Fin N → D → ℂ} (hφ : IsL2Orthonormal μ φ) :
    samplingParamQ μ φ (inducedDensity φ) = (N : ℝ≥0∞) := by
  have hτ := isSamplingDensity_inducedDensity hN hφ
  refine le_antisymm ?_ (samplingParamQ_ge_dim hφ hτ)
  rw [samplingParamQ_def]
  refine essSup_le_of_ae_le (N : ℝ≥0∞) ?_
  filter_upwards [ae_samplingMeasure_density_pos hτ] with x hx
  have hx' : 0 < christoffel φ x / (N : ℝ) := by simpa [inducedDensity_def] using hx
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hk_pos : 0 < christoffel φ x := (div_pos_iff_of_pos_right hN_pos).mp hx'
  rw [inducedDensity_def, ← ENNReal.ofReal_div_of_pos hx',
    show christoffel φ x / (christoffel φ x / (N : ℝ)) = (N : ℝ) by
      field_simp [hk_pos.ne', hN_pos.ne']]
  simp

end SubspaceAndSampling

end Papers.arxiv_2609_09506

end
