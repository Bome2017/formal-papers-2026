module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shihan Kanungo, "Sobolev Spaces and Their
   Applications to Partial Differential Equations", arXiv:2606.14994 (v1),
   https://arxiv.org/abs/2606.14994v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.LocalBesselPotential
public import Mathlib.Analysis.Distribution.FourierMultiplier
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty

import PaperLib.Analysis.Distribution.Leibniz
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Operator.Basic
import TauCeti.Analysis.Distribution.LineDeriv
import TauCeti.Analysis.Distribution.SchwartzSpace.Deriv
import TauCeti.Analysis.Distribution.Sobolev
import TauCeti.Analysis.Distribution.TemperedDistribution.Deriv
import TauCeti.Analysis.Distribution.TemperedDistribution.SmulLeft
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv

/-!
# Shared Definitions for Sobolev Spaces and PDE Regularity (`arXiv:2606.14994v1`)

This module establishes the shared multi-index, differential operator, vanishing-at-infinity
smoothness space $C_0^k(\mathbb{R}^n, \mathbb{C})$, and precompact local Sobolev definitions used
throughout the formalization of Shihan Kanungo's *Sobolev Spaces and Their Applications to Partial
Differential Equations* (`arXiv:2606.14994v1`).

## Main declarations

* `MultiIndex`, `multiIndexAbs`, `multiIndexFinset`, `multiIndexPow`, `multiIndexOp`: multi-index
  arithmetic and commuting monoid products.
* `stdBasis`: standard orthonormal basis vector $e_i \in \mathbb{R}^n$ (`EuclideanSpace ℝ (Fin n)`).
* `partialDerivTestCLM`, `partialDerivDistrCLM`, `partialDerivTemperedCLM`: multi-index partial
  derivative operators $\partial^\alpha$ on $\mathcal{D}(\Omega)$, $\mathcal{D}'(\Omega)$, and
  $\mathcal{S}'(\mathbb{R}^n)$, together with their Fourier multiplier identity
  `fourier_partialDerivTemperedCLM`.
* `ConstCoeffPDO`, `ConstCoeffPDO.HasExactOrder`, `ConstCoeffPDO.symbol`,
  `ConstCoeffPDO.principalSymbol`, `ConstCoeffPDO.IsElliptic`, `ConstCoeffPDO.applyDistr`,
  `ConstCoeffPDO.applyTempered`: constant-coefficient partial differential operators of order
  $\le m$ and concrete instances `laplacianPDO`, `heatPDO`, `wavePDO`, `cauchyRiemannPDO`.
* `C0kSpace`: the normed complex vector space $C_0^k(\mathbb{R}^n, \mathbb{C})$ of $C^k$ functions
  whose derivatives up to order $k$ vanish at infinity.
* `MemPrecompactLocalSobolev`: the paper's precompact-open-set definition of
  $H^m_{\mathrm{loc}}(U)$.

## Source correspondence

* `main.tex` (`arXiv:2606.14994v1`):
  * Section 2 (line 200): `MultiIndex`, `multiIndexAbs`, `partialDerivDistrCLM`,
    `partialDerivTemperedCLM`, `multiIndexPow`.
  * Section 3 (lines 290–292): `C0kSpace`.
  * Section 4 (line 345): `MemPrecompactLocalSobolev`.
  * Section 6 (lines 459–468, 522–525): `ConstCoeffPDO`, `ConstCoeffPDO.HasExactOrder`,
    `ConstCoeffPDO.symbol`, `ConstCoeffPDO.principalSymbol`, `ConstCoeffPDO.IsElliptic`,
    `laplacianPDO`, `heatPDO`, `wavePDO`, `cauchyRiemannPDO`.
  * Section 7 (line 529): `heatSymbol`, `heatPDO`.

## Formalization Notes

None in this definitions module; see `README.md#formalization-notes`.
-/

public section

noncomputable section

open Complex Filter FourierTransform LineDeriv MeasureTheory Set TopologicalSpace
open scoped BesselPotentialSpace ContDiff Distributions ENNReal NNReal Real SchwartzMap Topology
  ZeroAtInfty

namespace Papers.arxiv_2606_14994

/-! ### Section 1: Multi-indices and Commuting Monoid Products -/

/-- A multi-index $\alpha = (\alpha_1, \dots, \alpha_n) \in \mathbb{N}^n$. -/
abbrev MultiIndex (n : ℕ) := Fin n → ℕ

/-- The degree $|\alpha| = \alpha_1 + \dots + \alpha_n$ of a multi-index. -/
def multiIndexAbs {n : ℕ} (α : MultiIndex n) : ℕ :=
  ∑ i : Fin n, α i

/-- Definitional unfolding of `multiIndexAbs`. -/
theorem multiIndexAbs_def {n : ℕ} (α : MultiIndex n) :
    multiIndexAbs α = ∑ i : Fin n, α i := by rfl

@[simp]
theorem multiIndexAbs_zero (n : ℕ) : multiIndexAbs (0 : MultiIndex n) = 0 := by
  simp [multiIndexAbs]

@[simp]
theorem multiIndexAbs_add {n : ℕ} (α β : MultiIndex n) :
    multiIndexAbs (α + β) = multiIndexAbs α + multiIndexAbs β := by
  simp [multiIndexAbs, Finset.sum_add_distrib]

@[simp]
theorem multiIndexAbs_single {n : ℕ} (i : Fin n) (k : ℕ) :
    multiIndexAbs (Pi.single i k : MultiIndex n) = k := by
  simp [multiIndexAbs]

theorem multiIndexAbs_le_of_le {n : ℕ} {α β : MultiIndex n} (h : α ≤ β) :
    multiIndexAbs α ≤ multiIndexAbs β :=
  Finset.sum_le_sum fun i _ ↦ h i

theorem apply_le_multiIndexAbs {n : ℕ} (α : MultiIndex n) (i : Fin n) :
    α i ≤ multiIndexAbs α :=
  Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)

/-- The finite set of all multi-indices $\alpha \in \mathbb{N}^n$ with $|\alpha| \le m$. -/
def multiIndexFinset (n m : ℕ) : Finset (MultiIndex n) :=
  (Fintype.piFinset fun _ : Fin n ↦ Finset.range (m + 1)).filter fun α ↦ multiIndexAbs α ≤ m

/-- Definitional unfolding of `multiIndexFinset`. -/
theorem multiIndexFinset_def (n m : ℕ) :
    multiIndexFinset n m =
      (Fintype.piFinset fun _ : Fin n ↦ Finset.range (m + 1)).filter fun α ↦
        multiIndexAbs α ≤ m := by rfl

@[simp]
theorem mem_multiIndexFinset {n m : ℕ} {α : MultiIndex n} :
    α ∈ multiIndexFinset n m ↔ multiIndexAbs α ≤ m := by
  simp only [multiIndexFinset, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro h i
  exact Nat.lt_succ_of_le ((apply_le_multiIndexAbs α i).trans h)

/-- The standard $i$-th basis vector $e_i \in \mathbb{R}^n$. -/
def stdBasis (n : ℕ) (i : Fin n) : EuclideanSpace ℝ (Fin n) :=
  EuclideanSpace.single i (1 : ℝ)

/-- Definitional unfolding of `stdBasis`. -/
theorem stdBasis_def (n : ℕ) (i : Fin n) :
    stdBasis n i = EuclideanSpace.single i (1 : ℝ) := by rfl

@[simp]
theorem norm_stdBasis (n : ℕ) (i : Fin n) : ‖stdBasis n i‖ = 1 := by
  simp [stdBasis]

@[simp]
theorem inner_stdBasis_right {n : ℕ} (ξ : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    inner ℝ ξ (stdBasis n i) = ξ i := by
  rw [stdBasis, EuclideanSpace.inner_single_right]
  simp

@[simp]
theorem inner_stdBasis_left {n : ℕ} (i : Fin n) (ξ : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (stdBasis n i) ξ = ξ i := by
  rw [real_inner_comm, inner_stdBasis_right]

/-- The monomial $\xi^\alpha = \prod_{j=1}^n \xi_j^{\alpha_j}$ for $\xi \in \mathbb{R}^n$. -/
def multiIndexPow {n : ℕ} (ξ : EuclideanSpace ℝ (Fin n)) (α : MultiIndex n) : ℝ :=
  ∏ i : Fin n, (ξ i) ^ (α i)

/-- Definitional unfolding of `multiIndexPow`. -/
theorem multiIndexPow_def {n : ℕ} (ξ : EuclideanSpace ℝ (Fin n)) (α : MultiIndex n) :
    multiIndexPow ξ α = ∏ i : Fin n, (ξ i) ^ (α i) := by rfl

@[simp]
theorem multiIndexPow_zero {n : ℕ} (ξ : EuclideanSpace ℝ (Fin n)) :
    multiIndexPow ξ (0 : MultiIndex n) = 1 := by
  simp [multiIndexPow]

@[simp]
theorem multiIndexPow_add {n : ℕ} (ξ : EuclideanSpace ℝ (Fin n)) (α β : MultiIndex n) :
    multiIndexPow ξ (α + β) = multiIndexPow ξ α * multiIndexPow ξ β := by
  simp [multiIndexPow, pow_add, Finset.prod_mul_distrib]

@[simp]
theorem multiIndexPow_single {n : ℕ} (ξ : EuclideanSpace ℝ (Fin n)) (i : Fin n) (k : ℕ) :
    multiIndexPow ξ (Pi.single i k) = (ξ i) ^ k := by
  rw [multiIndexPow, Finset.prod_eq_single i]
  · simp
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

theorem multiIndexPow_smul {n : ℕ} (c : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) (α : MultiIndex n) :
    multiIndexPow (c • ξ) α = c ^ multiIndexAbs α * multiIndexPow ξ α := by
  simp only [multiIndexPow, multiIndexAbs, PiLp.smul_apply, smul_eq_mul, mul_pow,
    Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

/-- The complex Fourier monomial $(i \xi)^\alpha = \prod_{j=1}^n (i \xi_j)^{\alpha_j}$. -/
def complexSymbolMonomial {n : ℕ} (ξ : EuclideanSpace ℝ (Fin n)) (α : MultiIndex n) : ℂ :=
  ∏ i : Fin n, (Complex.I * (ξ i : ℂ)) ^ (α i)

/-- Definitional unfolding of `complexSymbolMonomial`. -/
theorem complexSymbolMonomial_def {n : ℕ} (ξ : EuclideanSpace ℝ (Fin n)) (α : MultiIndex n) :
    complexSymbolMonomial ξ α = ∏ i : Fin n, (Complex.I * (ξ i : ℂ)) ^ (α i) := by rfl

theorem complexSymbolMonomial_eq_pow_I_mul {n : ℕ} (ξ : EuclideanSpace ℝ (Fin n))
    (α : MultiIndex n) :
    complexSymbolMonomial ξ α = Complex.I ^ multiIndexAbs α * (multiIndexPow ξ α : ℂ) := by
  simp only [complexSymbolMonomial, multiIndexAbs, multiIndexPow, mul_pow,
    Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Complex.ofReal_prod, Complex.ofReal_pow]

@[simp]
theorem complexSymbolMonomial_zero {n : ℕ} (ξ : EuclideanSpace ℝ (Fin n)) :
    complexSymbolMonomial ξ (0 : MultiIndex n) = 1 := by
  simp [complexSymbolMonomial]

@[simp]
theorem complexSymbolMonomial_add {n : ℕ} (ξ : EuclideanSpace ℝ (Fin n)) (α β : MultiIndex n) :
    complexSymbolMonomial ξ (α + β) =
      complexSymbolMonomial ξ α * complexSymbolMonomial ξ β := by
  simp [complexSymbolMonomial, pow_add, Finset.prod_mul_distrib]

theorem complexSymbolMonomial_smul {n : ℕ} (c : ℝ) (ξ : EuclideanSpace ℝ (Fin n))
    (α : MultiIndex n) :
    complexSymbolMonomial (c • ξ) α = (c : ℂ) ^ multiIndexAbs α * complexSymbolMonomial ξ α := by
  rw [complexSymbolMonomial_eq_pow_I_mul, complexSymbolMonomial_eq_pow_I_mul, multiIndexPow_smul]
  push_cast
  ring

theorem norm_complexSymbolMonomial {n : ℕ} (ξ : EuclideanSpace ℝ (Fin n)) (α : MultiIndex n) :
    ‖complexSymbolMonomial ξ α‖ = |multiIndexPow ξ α| := by
  rw [complexSymbolMonomial_eq_pow_I_mul, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul,
    Complex.norm_real, Real.norm_eq_abs]

theorem abs_multiIndexPow_le_norm_pow {n : ℕ} (ξ : EuclideanSpace ℝ (Fin n)) (α : MultiIndex n) :
    |multiIndexPow ξ α| ≤ ‖ξ‖ ^ multiIndexAbs α := by
  rw [multiIndexPow, multiIndexAbs, ← Finset.prod_pow_eq_pow_sum, Finset.abs_prod]
  suffices h : ∀ s : Finset (Fin n), ∏ i ∈ s, |(ξ i) ^ (α i)| ≤ ∏ i ∈ s, ‖ξ‖ ^ (α i) from
    h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    refine mul_le_mul ?_ ih (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
      (pow_nonneg (norm_nonneg _) _)
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (PiLp.norm_apply_le ξ a) (α a)

/-- The ordered product $\prod_{i=0}^{n-1} D_i^{\alpha_i}$ in any monoid `M`. -/
def multiIndexOp {n : ℕ} {M : Type*} [Monoid M] (D : Fin n → M) (α : MultiIndex n) : M :=
  ((List.finRange n).map fun i ↦ D i ^ α i).prod

/-- Definitional unfolding of `multiIndexOp`. -/
theorem multiIndexOp_def {n : ℕ} {M : Type*} [Monoid M] (D : Fin n → M) (α : MultiIndex n) :
    multiIndexOp D α = ((List.finRange n).map fun i ↦ D i ^ α i).prod := by rfl

private theorem list_prod_map_pow_one {ι M : Type*} [Monoid M] (l : List ι) (f : ι → M)
    (h : ∀ i ∈ l, f i = 1) : (l.map f).prod = 1 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp [h a List.mem_cons_self, ih (fun i hi ↦ h i (List.mem_cons_of_mem a hi))]

private theorem commute_list_prod_right {M : Type*} [Monoid M] {a : M} (l : List M)
    (h : ∀ x ∈ l, Commute a x) : Commute a l.prod := by
  induction l with
  | nil => exact Commute.one_right a
  | cons x t ih =>
    rw [List.prod_cons]
    exact (h x List.mem_cons_self).mul_right (ih fun y hy ↦ h y (List.mem_cons_of_mem x hy))

private theorem list_prod_map_comm_mul {ι M : Type*} [Monoid M] (l : List ι) (f g : ι → M)
    (hcomm : ∀ i j, Commute (f i) (g j)) :
    (l.map fun i ↦ f i * g i).prod = (l.map f).prod * (l.map g).prod := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.prod_cons, ih]
    have hga : Commute (g a) (t.map f).prod :=
      commute_list_prod_right _ fun x hx ↦ by
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
        exact (hcomm j a).symm
    calc f a * g a * ((t.map f).prod * (t.map g).prod)
        = f a * (g a * (t.map f).prod) * (t.map g).prod := by simp only [mul_assoc]
      _ = f a * ((t.map f).prod * g a) * (t.map g).prod := by rw [hga.eq]
      _ = f a * (t.map f).prod * (g a * (t.map g).prod) := by simp only [mul_assoc]

private theorem list_prod_map_single {ι M : Type*} [Monoid M] (l : List ι)
    (hl : l.Nodup) {i : ι} (hi : i ∈ l) (f : ι → M) (h0 : ∀ j, j ≠ i → f j = 1) :
    (l.map f).prod = f i := by
  classical
  induction l with
  | nil => simp at hi
  | cons a t ih =>
    rw [List.nodup_cons] at hl
    simp only [List.map_cons, List.prod_cons]
    by_cases hai : a = i
    · subst hai
      have ht : (t.map f).prod = 1 :=
        list_prod_map_pow_one t f fun j hj ↦ h0 j fun hja ↦ hl.1 (hja ▸ hj)
      rw [ht, mul_one]
    · have hi' : i ∈ t := (List.mem_cons.mp hi).resolve_left (Ne.symm hai)
      rw [h0 a hai, one_mul, ih hl.2 hi']

@[simp]
theorem multiIndexOp_zero {n : ℕ} {M : Type*} [Monoid M] (D : Fin n → M) :
    multiIndexOp D (0 : MultiIndex n) = 1 :=
  list_prod_map_pow_one _ _ fun _ _ ↦ pow_zero _

theorem multiIndexOp_single {n : ℕ} {M : Type*} [Monoid M] (D : Fin n → M) (i : Fin n) (k : ℕ) :
    multiIndexOp D (Pi.single i k) = D i ^ k := by
  refine (list_prod_map_single (List.finRange n) (List.nodup_finRange n)
    (List.mem_finRange i) (fun j ↦ D j ^ (Pi.single i k : MultiIndex n) j) ?_).trans (by simp)
  intro j hji
  simp [Pi.single_eq_of_ne hji]

theorem multiIndexOp_add {n : ℕ} {M : Type*} [Monoid M] (D : Fin n → M)
    (hcomm : ∀ i j, Commute (D i) (D j)) (α β : MultiIndex n) :
    multiIndexOp D (α + β) = multiIndexOp D α * multiIndexOp D β := by
  simpa only [multiIndexOp, Pi.add_apply, pow_add] using
    list_prod_map_comm_mul (List.finRange n) (fun i ↦ D i ^ α i) (fun i ↦ D i ^ β i)
      fun i j ↦ (hcomm i j).pow_pow (α i) (β j)

theorem map_multiIndexOp {n : ℕ} {M N : Type*} [Monoid M] [Monoid N] (φ : M →* N)
    (D : Fin n → M) (α : MultiIndex n) :
    φ (multiIndexOp D α) = multiIndexOp (φ ∘ D) α := by
  simp [multiIndexOp, map_list_prod, List.map_map, Function.comp_def]

/-! ### Section 2: Multi-index Partial Derivatives on Test Functions and Distributions -/

section PartialDeriv

variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Multi-index partial derivative $\partial^\alpha$ on test functions
$\mathcal{D}(\Omega, F)$. -/
def partialDerivTestCLM (Ω : Opens (EuclideanSpace ℝ (Fin n))) (α : MultiIndex n) :
    𝓓(Ω, F) →L[ℝ] 𝓓(Ω, F) :=
  multiIndexOp (fun i : Fin n ↦ (TestFunction.lineDerivCLM ℝ (stdBasis n i) :
    𝓓(Ω, F) →L[ℝ] 𝓓(Ω, F))) α

/-- Definitional unfolding of `partialDerivTestCLM`. -/
theorem partialDerivTestCLM_def (Ω : Opens (EuclideanSpace ℝ (Fin n))) (α : MultiIndex n) :
    partialDerivTestCLM (F := F) Ω α =
      multiIndexOp (fun i : Fin n ↦ (TestFunction.lineDerivCLM ℝ (stdBasis n i) :
        𝓓(Ω, F) →L[ℝ] 𝓓(Ω, F))) α := by rfl

private theorem commute_test_lineDerivCLM (Ω : Opens (EuclideanSpace ℝ (Fin n))) (i j : Fin n) :
    Commute (TestFunction.lineDerivCLM ℝ (stdBasis n i) : 𝓓(Ω, F) →L[ℝ] 𝓓(Ω, F))
      (TestFunction.lineDerivCLM ℝ (stdBasis n j)) := by
  ext φ x
  change ∂_{stdBasis n i} (∂_{stdBasis n j} φ) x = ∂_{stdBasis n j} (∂_{stdBasis n i} φ) x
  rw [TestFunction.lineDerivOp_comm]

@[simp]
theorem partialDerivTestCLM_zero (Ω : Opens (EuclideanSpace ℝ (Fin n))) :
    partialDerivTestCLM (F := F) Ω (0 : MultiIndex n) = ContinuousLinearMap.id ℝ _ := by
  simp [partialDerivTestCLM, ContinuousLinearMap.one_def]

theorem partialDerivTestCLM_single_one (Ω : Opens (EuclideanSpace ℝ (Fin n))) (i : Fin n)
    (φ : 𝓓(Ω, F)) :
    partialDerivTestCLM Ω (Pi.single i 1) φ = ∂_{stdBasis n i} φ := by
  simp only [partialDerivTestCLM, multiIndexOp_single, pow_one]
  rfl

theorem partialDerivTestCLM_add (Ω : Opens (EuclideanSpace ℝ (Fin n))) (α β : MultiIndex n)
    (φ : 𝓓(Ω, F)) :
    partialDerivTestCLM Ω (α + β) φ =
      partialDerivTestCLM Ω α (partialDerivTestCLM Ω β φ) := by
  have h := multiIndexOp_add
    (fun i : Fin n ↦ (TestFunction.lineDerivCLM ℝ (stdBasis n i) : 𝓓(Ω, F) →L[ℝ] 𝓓(Ω, F)))
    (commute_test_lineDerivCLM Ω) α β
  exact DFunLike.congr_fun h φ

/-- Multi-index partial derivative $\partial^\alpha$ on distributions
$\mathcal{D}'(\Omega, F)$. -/
def partialDerivDistrCLM (Ω : Opens (EuclideanSpace ℝ (Fin n))) (α : MultiIndex n) :
    𝓓'(Ω, F) →L[ℝ] 𝓓'(Ω, F) :=
  multiIndexOp (fun i : Fin n ↦ (Distribution.lineDerivCLM (stdBasis n i) :
    𝓓'(Ω, F) →L[ℝ] 𝓓'(Ω, F))) α

/-- Definitional unfolding of `partialDerivDistrCLM`. -/
theorem partialDerivDistrCLM_def (Ω : Opens (EuclideanSpace ℝ (Fin n))) (α : MultiIndex n) :
    partialDerivDistrCLM (F := F) Ω α =
      multiIndexOp (fun i : Fin n ↦ (Distribution.lineDerivCLM (stdBasis n i) :
        𝓓'(Ω, F) →L[ℝ] 𝓓'(Ω, F))) α := by rfl

private theorem commute_distr_lineDerivCLM (Ω : Opens (EuclideanSpace ℝ (Fin n))) (i j : Fin n) :
    Commute (Distribution.lineDerivCLM (stdBasis n i) : 𝓓'(Ω, F) →L[ℝ] 𝓓'(Ω, F))
      (Distribution.lineDerivCLM (stdBasis n j)) := by
  ext T φ
  change (∂_{stdBasis n i} (∂_{stdBasis n j} T)) φ = (∂_{stdBasis n j} (∂_{stdBasis n i} T)) φ
  rw [Distribution.lineDerivOp_comm]

@[simp]
theorem partialDerivDistrCLM_zero (Ω : Opens (EuclideanSpace ℝ (Fin n))) :
    partialDerivDistrCLM (F := F) Ω (0 : MultiIndex n) = ContinuousLinearMap.id ℝ _ := by
  simp [partialDerivDistrCLM, ContinuousLinearMap.one_def]

theorem partialDerivDistrCLM_single_one (Ω : Opens (EuclideanSpace ℝ (Fin n))) (i : Fin n)
    (T : 𝓓'(Ω, F)) :
    partialDerivDistrCLM Ω (Pi.single i 1) T = ∂_{stdBasis n i} T := by
  simp only [partialDerivDistrCLM, multiIndexOp_single, pow_one]
  rfl

theorem partialDerivDistrCLM_add (Ω : Opens (EuclideanSpace ℝ (Fin n))) (α β : MultiIndex n)
    (T : 𝓓'(Ω, F)) :
    partialDerivDistrCLM Ω (α + β) T =
      partialDerivDistrCLM Ω α (partialDerivDistrCLM Ω β T) := by
  have h := multiIndexOp_add
    (fun i : Fin n ↦ (Distribution.lineDerivCLM (stdBasis n i) : 𝓓'(Ω, F) →L[ℝ] 𝓓'(Ω, F)))
    (commute_distr_lineDerivCLM Ω) α β
  exact DFunLike.congr_fun h T

private theorem iterate_distr_lineDerivCLM_apply (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (v : EuclideanSpace ℝ (Fin n)) (k : ℕ) (T : 𝓓'(Ω, F)) (φ : 𝓓(Ω, ℝ)) :
    ((Distribution.lineDerivCLM v : 𝓓'(Ω, F) →L[ℝ] 𝓓'(Ω, F)) ^ k) T φ =
      (-1 : ℝ) ^ k • T (((TestFunction.lineDerivCLM ℝ v : 𝓓(Ω, ℝ) →L[ℝ] 𝓓(Ω, ℝ)) ^ k) φ) := by
  induction k generalizing T φ with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      Distribution.lineDerivCLM_apply, ih, pow_succ', neg_one_mul, neg_smul, pow_succ,
      ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]

/-- Evaluation of a distributional multi-index derivative on a test function:
$\langle \partial^\alpha T, \phi \rangle = (-1)^{|\alpha|} \langle T, \partial^\alpha \phi \rangle$.
-/
theorem partialDerivDistrCLM_apply (Ω : Opens (EuclideanSpace ℝ (Fin n))) (α : MultiIndex n)
    (T : 𝓓'(Ω, F)) (φ : 𝓓(Ω, ℝ)) :
    partialDerivDistrCLM Ω α T φ =
      (-1 : ℝ) ^ multiIndexAbs α • T (partialDerivTestCLM Ω α φ) := by
  suffices h : ∀ (l : List (Fin n)) (T : 𝓓'(Ω, F)) (φ : 𝓓(Ω, ℝ)),
      ((l.map fun i ↦ (Distribution.lineDerivCLM (stdBasis n i) :
          𝓓'(Ω, F) →L[ℝ] 𝓓'(Ω, F)) ^ α i).prod) T φ =
        (-1 : ℝ) ^ (l.map α).sum •
          T (((l.map fun i ↦ (TestFunction.lineDerivCLM ℝ (stdBasis n i) :
            𝓓(Ω, ℝ) →L[ℝ] 𝓓(Ω, ℝ)) ^ α i).prod) φ) by
    have hsum : ((List.finRange n).map α).sum = multiIndexAbs α :=
      (Fin.sum_univ_def α).symm
    simpa only [partialDerivDistrCLM, partialDerivTestCLM, multiIndexOp, hsum] using
      h (List.finRange n) T φ
  intro l
  induction l with
  | nil => intro T φ; simp
  | cons i t ih =>
    intro T φ
    simp only [List.map_cons, List.prod_cons, List.sum_cons, pow_add,
      ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
    rw [iterate_distr_lineDerivCLM_apply, ih, smul_smul]
    congr 1
    have hcomm : Commute ((TestFunction.lineDerivCLM ℝ (stdBasis n i) :
        𝓓(Ω, ℝ) →L[ℝ] 𝓓(Ω, ℝ)) ^ α i)
        ((t.map fun j ↦ (TestFunction.lineDerivCLM ℝ (stdBasis n j) :
          𝓓(Ω, ℝ) →L[ℝ] 𝓓(Ω, ℝ)) ^ α j).prod) :=
      commute_list_prod_right _ fun x hx ↦ by
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
        exact (commute_test_lineDerivCLM Ω i j).pow_pow (α i) (α j)
    have hcomm_apply :
        ((t.map fun j ↦ (TestFunction.lineDerivCLM ℝ (stdBasis n j) :
          𝓓(Ω, ℝ) →L[ℝ] 𝓓(Ω, ℝ)) ^ α j).prod)
          (((TestFunction.lineDerivCLM ℝ (stdBasis n i) :
            𝓓(Ω, ℝ) →L[ℝ] 𝓓(Ω, ℝ)) ^ α i) φ) =
        ((TestFunction.lineDerivCLM ℝ (stdBasis n i) :
          𝓓(Ω, ℝ) →L[ℝ] 𝓓(Ω, ℝ)) ^ α i)
          (((t.map fun j ↦ (TestFunction.lineDerivCLM ℝ (stdBasis n j) :
            𝓓(Ω, ℝ) →L[ℝ] 𝓓(Ω, ℝ)) ^ α j).prod) φ) := by
      simpa only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply] using
        (DFunLike.congr_fun hcomm.eq φ).symm
    rw [hcomm_apply]

/-- Multi-index partial derivative on complex-valued distributions is $\mathbb{C}$-linear. -/
theorem partialDerivDistrCLM_smul_complex (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (α : MultiIndex n) (c : ℂ) (T : 𝓓'(Ω, ℂ)) :
    partialDerivDistrCLM Ω α (c • T) = c • partialDerivDistrCLM Ω α T := by
  ext φ
  simp only [partialDerivDistrCLM_apply, smul_apply, Complex.real_smul, smul_eq_mul]
  ring

end PartialDeriv

section TemperedPartialDeriv

variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- Multi-index partial derivative $\partial^\alpha$ on tempered distributions
$\mathcal{S}'(\mathbb{R}^n, F)$. -/
def partialDerivTemperedCLM (α : MultiIndex n) :
    𝓢'(EuclideanSpace ℝ (Fin n), F) →L[ℂ] 𝓢'(EuclideanSpace ℝ (Fin n), F) :=
  multiIndexOp (fun i : Fin n ↦
    LineDeriv.lineDerivOpCLM ℂ 𝓢'(EuclideanSpace ℝ (Fin n), F) (stdBasis n i)) α

/-- Definitional unfolding of `partialDerivTemperedCLM`. -/
theorem partialDerivTemperedCLM_def (α : MultiIndex n) :
    partialDerivTemperedCLM (F := F) α =
      multiIndexOp (fun i : Fin n ↦
        LineDeriv.lineDerivOpCLM ℂ 𝓢'(EuclideanSpace ℝ (Fin n), F) (stdBasis n i)) α := by rfl

private theorem commute_tempered_lineDerivOpCLM (i j : Fin n) :
    Commute (LineDeriv.lineDerivOpCLM ℂ 𝓢'(EuclideanSpace ℝ (Fin n), F) (stdBasis n i))
      (LineDeriv.lineDerivOpCLM ℂ 𝓢'(EuclideanSpace ℝ (Fin n), F) (stdBasis n j)) := by
  ext u φ
  change (∂_{stdBasis n i} (∂_{stdBasis n j} u)) φ = (∂_{stdBasis n j} (∂_{stdBasis n i} u)) φ
  rw [TemperedDistribution.lineDerivOp_comm]

@[simp]
theorem partialDerivTemperedCLM_zero :
    partialDerivTemperedCLM (n := n) (F := F) (0 : MultiIndex n) =
      ContinuousLinearMap.id ℂ _ := by
  simp [partialDerivTemperedCLM, ContinuousLinearMap.one_def]

theorem partialDerivTemperedCLM_single_one (i : Fin n)
    (u : 𝓢'(EuclideanSpace ℝ (Fin n), F)) :
    partialDerivTemperedCLM (Pi.single i 1) u = ∂_{stdBasis n i} u := by
  simp only [partialDerivTemperedCLM, multiIndexOp_single, pow_one]
  rfl

theorem partialDerivTemperedCLM_add (α β : MultiIndex n)
    (u : 𝓢'(EuclideanSpace ℝ (Fin n), F)) :
    partialDerivTemperedCLM (α + β) u =
      partialDerivTemperedCLM α (partialDerivTemperedCLM β u) := by
  have h := multiIndexOp_add
    (fun i : Fin n ↦
      LineDeriv.lineDerivOpCLM ℂ 𝓢'(EuclideanSpace ℝ (Fin n), F) (stdBasis n i))
    commute_tempered_lineDerivOpCLM α β
  exact DFunLike.congr_fun h u

private theorem exists_multiIndex_split {n k : ℕ} {α : MultiIndex n}
    (h : multiIndexAbs α = k + 1) :
    ∃ (i : Fin n) (β : MultiIndex n), α = Pi.single i 1 + β ∧ multiIndexAbs β = k := by
  have hne : ∃ i, 0 < α i := by
    by_contra hall
    push Not at hall
    have h0 : multiIndexAbs α = 0 :=
      Finset.sum_eq_zero fun i _ ↦ Nat.eq_zero_of_le_zero (hall i)
    omega
  obtain ⟨i, hi⟩ := hne
  refine ⟨i, Function.update α i (α i - 1), ?_, ?_⟩
  · ext j
    by_cases hji : j = i
    · subst hji; simp; omega
    · simp [Pi.single_eq_of_ne hji, Function.update_of_ne hji]
  · have hαβ : α = Pi.single i 1 + Function.update α i (α i - 1) := by
      ext j
      by_cases hji : j = i
      · subst hji; simp; omega
      · simp [Pi.single_eq_of_ne hji, Function.update_of_ne hji]
    have := congrArg multiIndexAbs hαβ
    rw [h, multiIndexAbs_add, multiIndexAbs_single] at this
    omega

/-- Restriction to an open set `Ω` intertwines `partialDerivTemperedCLM` and
`partialDerivDistrCLM`. -/
theorem toDistributionOnLM_partialDerivTemperedCLM (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (α : MultiIndex n) (u : 𝓢'(EuclideanSpace ℝ (Fin n), F)) :
    TemperedDistribution.toDistributionOnLM Ω (partialDerivTemperedCLM α u) =
      partialDerivDistrCLM Ω α (TemperedDistribution.toDistributionOnLM Ω u) := by
  induction h : multiIndexAbs α generalizing α u with
  | zero =>
    have hα : α = 0 := by
      ext i
      exact Nat.eq_zero_of_le_zero (h ▸ apply_le_multiIndexAbs α i)
    subst hα
    simp
  | succ k ih =>
    obtain ⟨i, β, hαβ, hβ⟩ := exists_multiIndex_split h
    rw [hαβ, partialDerivTemperedCLM_add, partialDerivDistrCLM_add,
      partialDerivTemperedCLM_single_one, partialDerivDistrCLM_single_one,
      TemperedDistribution.toDistributionOnLM_lineDerivOp, ih β u hβ]

private theorem hasTemperateGrowth_finset_prod {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} (s : Finset ι) {g : ι → E → ℂ} (hg : ∀ i ∈ s, (g i).HasTemperateGrowth) :
    (fun x ↦ ∏ i ∈ s, g i x).HasTemperateGrowth := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.prod_empty] using Function.HasTemperateGrowth.const (1 : ℂ)
  | insert a s ha ih =>
    have h1 := hg a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    have hmul : (fun x ↦ g a x * ∏ i ∈ s, g i x) = g a * fun x ↦ ∏ i ∈ s, g i x := rfl
    simpa only [Finset.prod_insert ha, hmul] using h1.mul h2

/-- Coordinate monomials `ξ ↦ complexSymbolMonomial (2π • ξ) α` have temperate growth. -/
theorem hasTemperateGrowth_complexSymbolMonomial_two_pi (α : MultiIndex n) :
    (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      complexSymbolMonomial ((2 * π) • ξ) α).HasTemperateGrowth := by
  have hcoord : ∀ i : Fin n,
      (fun ξ : EuclideanSpace ℝ (Fin n) ↦
        (Complex.I * (((2 * π) • ξ) i : ℂ)) ^ α i).HasTemperateGrowth := fun i ↦ by
    have hr : (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ((2 * π) • ξ) i).HasTemperateGrowth := by
      have hproj :=
        ((2 * π) • (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)).hasTemperateGrowth
      convert hproj using 1
      ext ξ
      simp [PiLp.smul_apply]
    have h1 : (fun ξ : EuclideanSpace ℝ (Fin n) ↦ (((2 * π) • ξ) i : ℂ)).HasTemperateGrowth :=
      Complex.hasTemperateGrowth_ofReal.comp hr
    exact (Function.HasTemperateGrowth.const Complex.I |>.mul h1).pow (α i)
  simpa only [complexSymbolMonomial] using
    hasTemperateGrowth_finset_prod Finset.univ fun i _ ↦ hcoord i

/-- Fourier transform of a multi-index distributional derivative:
$\mathcal{F}(\partial^\alpha u)(\xi) = (2\pi i \xi)^\alpha \mathcal{F}(u)(\xi)$. -/
theorem fourier_partialDerivTemperedCLM (α : MultiIndex n)
    (u : 𝓢'(EuclideanSpace ℝ (Fin n), F)) :
    𝓕 (partialDerivTemperedCLM α u) =
      TemperedDistribution.smulLeftCLM F
        (fun ξ : EuclideanSpace ℝ (Fin n) ↦ complexSymbolMonomial ((2 * π) • ξ) α) (𝓕 u) := by
  induction h : multiIndexAbs α generalizing α u with
  | zero =>
    have hα : α = 0 := by
      ext i
      exact Nat.eq_zero_of_le_zero (h ▸ apply_le_multiIndexAbs α i)
    subst hα
    simp only [partialDerivTemperedCLM_zero, ContinuousLinearMap.id_apply,
      complexSymbolMonomial_zero]
    rw [TemperedDistribution.smulLeftCLM_const, one_smul]
  | succ k ih =>
    obtain ⟨i, β, hαβ, hβ⟩ := exists_multiIndex_split h
    rw [hαβ, partialDerivTemperedCLM_add, partialDerivTemperedCLM_single_one]
    rw [TemperedDistribution.lineDeriv_eq_fourierMultiplierCLM, FourierTransform.fourier_smul,
      TemperedDistribution.fourierMultiplierCLM_apply, FourierTransform.fourier_fourierInv_eq]
    have htg_in :
        (fun ξ : EuclideanSpace ℝ (Fin n) ↦
          (inner ℝ ξ (stdBasis n i) : ℂ)).HasTemperateGrowth := by
      have h1 : (fun ξ : EuclideanSpace ℝ (Fin n) ↦ (ξ i : ℂ)).HasTemperateGrowth :=
        Complex.hasTemperateGrowth_ofReal.comp
          (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).hasTemperateGrowth
      convert h1 using 1
      ext ξ
      simp
    have h1 : (2 * π * Complex.I : ℂ) • TemperedDistribution.smulLeftCLM F
        (fun ξ : EuclideanSpace ℝ (Fin n) ↦ (inner ℝ ξ (stdBasis n i) : ℂ))
        (𝓕 (partialDerivTemperedCLM β u)) =
        TemperedDistribution.smulLeftCLM F
          (fun ξ : EuclideanSpace ℝ (Fin n) ↦
            complexSymbolMonomial ((2 * π) • ξ) (Pi.single i 1))
          (𝓕 (partialDerivTemperedCLM β u)) := by
      have hfun : (fun ξ : EuclideanSpace ℝ (Fin n) ↦
            complexSymbolMonomial ((2 * π) • ξ) (Pi.single i 1)) =
          (2 * π * Complex.I : ℂ) • (fun ξ : EuclideanSpace ℝ (Fin n) ↦
            (inner ℝ ξ (stdBasis n i) : ℂ)) := by
        ext ξ
        rw [complexSymbolMonomial_eq_pow_I_mul, multiIndexAbs_single, pow_one,
          multiIndexPow_single]
        simp only [Pi.smul_apply, smul_eq_mul, inner_stdBasis_right, pow_one, PiLp.smul_apply,
          Complex.ofReal_mul, Complex.ofReal_ofNat]
        ring
      rw [hfun, TemperedDistribution.smulLeftCLM_smul htg_in, smul_apply]
    rw [h1, ih β u hβ]
    have htg1 := hasTemperateGrowth_complexSymbolMonomial_two_pi (Pi.single i 1)
    have htg2 := hasTemperateGrowth_complexSymbolMonomial_two_pi β
    rw [TemperedDistribution.smulLeftCLM_smulLeftCLM_apply htg2 htg1]
    have hprod :
        ((fun ξ : EuclideanSpace ℝ (Fin n) ↦ complexSymbolMonomial ((2 * π) • ξ) β) *
          fun ξ : EuclideanSpace ℝ (Fin n) ↦
            complexSymbolMonomial ((2 * π) • ξ) (Pi.single i 1)) =
        fun ξ : EuclideanSpace ℝ (Fin n) ↦
          complexSymbolMonomial ((2 * π) • ξ) (Pi.single i 1 + β) := by
      ext ξ
      simp [complexSymbolMonomial_add, mul_comm]
    rw [hprod]

end TemperedPartialDeriv

section TemperedPartialDerivSobolev

variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- A multi-index derivative of order $|\alpha|$ maps $H^s$ into $H^{s - |\alpha|}$. -/
theorem memSobolev_partialDerivTemperedCLM {s : ℝ} {u : 𝓢'(EuclideanSpace ℝ (Fin n), F)}
    (hu : u.MemSobolev s 2) (α : MultiIndex n) :
    (partialDerivTemperedCLM α u).MemSobolev (s - (multiIndexAbs α : ℝ)) 2 := by
  induction h : multiIndexAbs α generalizing α with
  | zero =>
    have hα : α = 0 := by
      ext i
      exact Nat.eq_zero_of_le_zero (h ▸ apply_le_multiIndexAbs α i)
    subst hα
    simpa using hu
  | succ k ih =>
    obtain ⟨i, β, hαβ, hβ⟩ := exists_multiIndex_split h
    have heq : s - ((k + 1 : ℕ) : ℝ) = (s - (k : ℝ)) - 1 := by push_cast; ring
    have hstep : (∂_{stdBasis n i} (partialDerivTemperedCLM β u)).MemSobolev
        ((s - (k : ℝ)) - 1) 2 :=
      (ih β hβ).lineDerivOp
    rw [hαβ, partialDerivTemperedCLM_add, partialDerivTemperedCLM_single_one, heq]
    exact hstep

end TemperedPartialDerivSobolev

/-! ### Section 3: Constant-Coefficient Partial Differential Operators -/

/-- A constant-coefficient partial differential operator
$P(\partial) = \sum_{|\alpha| \le m} c_\alpha \partial^\alpha$ of formal order at most $m$ on
$\mathbb{R}^n$. -/
@[ext]
structure ConstCoeffPDO (n m : ℕ) where
  /-- The complex coefficient $c_\alpha$ of $\partial^\alpha$. -/
  coeff : MultiIndex n → ℂ
  /-- Coefficients vanish for $|\alpha| > m$. -/
  coeff_eq_zero : ∀ α : MultiIndex n, m < multiIndexAbs α → coeff α = 0

namespace ConstCoeffPDO

variable {n m : ℕ}

/-- `P` has exact order `m`: some multi-index of degree `m` has nonzero coefficient. -/
def HasExactOrder (P : ConstCoeffPDO n m) : Prop :=
  ∃ α : MultiIndex n, multiIndexAbs α = m ∧ P.coeff α ≠ 0

/-- Definitional unfolding of `ConstCoeffPDO.HasExactOrder`. -/
theorem hasExactOrder_iff (P : ConstCoeffPDO n m) :
    P.HasExactOrder ↔ ∃ α : MultiIndex n, multiIndexAbs α = m ∧ P.coeff α ≠ 0 := by rfl

/-- The full symbol $P(\xi) = \sum_{|\alpha| \le m} c_\alpha (i\xi)^\alpha$. -/
def symbol (P : ConstCoeffPDO n m) (ξ : EuclideanSpace ℝ (Fin n)) : ℂ :=
  ∑ α ∈ multiIndexFinset n m, P.coeff α * complexSymbolMonomial ξ α

/-- Definitional unfolding of `ConstCoeffPDO.symbol`. -/
theorem symbol_def (P : ConstCoeffPDO n m) (ξ : EuclideanSpace ℝ (Fin n)) :
    P.symbol ξ = ∑ α ∈ multiIndexFinset n m, P.coeff α * complexSymbolMonomial ξ α := by rfl

/-- The principal symbol $P_m(\xi) = \sum_{|\alpha| = m} c_\alpha (i\xi)^\alpha$. -/
def principalSymbol (P : ConstCoeffPDO n m) (ξ : EuclideanSpace ℝ (Fin n)) : ℂ :=
  ∑ α ∈ (multiIndexFinset n m).filter (fun α ↦ multiIndexAbs α = m),
    P.coeff α * complexSymbolMonomial ξ α

/-- Definitional unfolding of `ConstCoeffPDO.principalSymbol`. -/
theorem principalSymbol_def (P : ConstCoeffPDO n m) (ξ : EuclideanSpace ℝ (Fin n)) :
    P.principalSymbol ξ =
      ∑ α ∈ (multiIndexFinset n m).filter (fun α ↦ multiIndexAbs α = m),
        P.coeff α * complexSymbolMonomial ξ α := by rfl

/-- `P` is elliptic if its principal symbol $P_m(\xi)$ is nonzero for every nonzero
$\xi \in \mathbb{R}^n$. -/
def IsElliptic (P : ConstCoeffPDO n m) : Prop :=
  ∀ ξ : EuclideanSpace ℝ (Fin n), ξ ≠ 0 → P.principalSymbol ξ ≠ 0

/-- Definitional unfolding of `ConstCoeffPDO.IsElliptic`. -/
theorem isElliptic_iff (P : ConstCoeffPDO n m) :
    P.IsElliptic ↔ ∀ ξ : EuclideanSpace ℝ (Fin n), ξ ≠ 0 → P.principalSymbol ξ ≠ 0 := by rfl

/-- The principal symbol is homogeneous of degree `m`. -/
theorem principalSymbol_smul (P : ConstCoeffPDO n m) (c : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    P.principalSymbol (c • ξ) = (c : ℂ) ^ m * P.principalSymbol ξ := by
  simp only [principalSymbol, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  have hm : multiIndexAbs α = m := (Finset.mem_filter.mp hα).2
  rw [complexSymbolMonomial_smul, hm]
  ring

private theorem hasTemperateGrowth_finset_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} (s : Finset ι) {g : ι → E → ℂ} (hg : ∀ i ∈ s, (g i).HasTemperateGrowth) :
    (fun x ↦ ∑ i ∈ s, g i x).HasTemperateGrowth := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using Function.HasTemperateGrowth.const (0 : ℂ)
  | insert a s ha ih =>
    have h1 := hg a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    have hadd : (fun x ↦ g a x + ∑ i ∈ s, g i x) = g a + fun x ↦ ∑ i ∈ s, g i x := rfl
    simpa only [Finset.sum_insert ha, hadd] using h1.add h2

/-- The symbol `ξ ↦ P.symbol (2π • ξ)` has temperate growth. -/
theorem hasTemperateGrowth_symbol_two_pi (P : ConstCoeffPDO n m) :
    (fun ξ : EuclideanSpace ℝ (Fin n) ↦ P.symbol ((2 * π) • ξ)).HasTemperateGrowth := by
  have hterm : ∀ α ∈ multiIndexFinset n m,
      (fun ξ : EuclideanSpace ℝ (Fin n) ↦
        P.coeff α * complexSymbolMonomial ((2 * π) • ξ) α).HasTemperateGrowth := fun α _ ↦ by
    have h := (Function.HasTemperateGrowth.const (P.coeff α)).mul
      (hasTemperateGrowth_complexSymbolMonomial_two_pi α)
    exact h
  simpa only [symbol] using hasTemperateGrowth_finset_sum (multiIndexFinset n m) hterm

/-- Action of `P(∂)` on complex distributions on an open set `Ω ⊆ ℝⁿ`. -/
def applyDistr (P : ConstCoeffPDO n m) (Ω : Opens (EuclideanSpace ℝ (Fin n))) :
    𝓓'(Ω, ℂ) →ₗ[ℂ] 𝓓'(Ω, ℂ) where
  toFun u := ∑ α ∈ multiIndexFinset n m, P.coeff α • partialDerivDistrCLM Ω α u
  map_add' u v := by
    simp only [map_add, smul_add, Finset.sum_add_distrib]
  map_smul' c u := by
    simp only [RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [partialDerivDistrCLM_smul_complex, smul_comm]

/-- Definitional unfolding of `ConstCoeffPDO.applyDistr`. -/
theorem applyDistr_apply (P : ConstCoeffPDO n m) (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (u : 𝓓'(Ω, ℂ)) :
    P.applyDistr Ω u = ∑ α ∈ multiIndexFinset n m, P.coeff α • partialDerivDistrCLM Ω α u := by
  rfl

/-- Action of `P(∂)` on complex tempered distributions on `ℝⁿ`. -/
def applyTempered (P : ConstCoeffPDO n m) :
    𝓢'(EuclideanSpace ℝ (Fin n), ℂ) →L[ℂ] 𝓢'(EuclideanSpace ℝ (Fin n), ℂ) :=
  ∑ α ∈ multiIndexFinset n m, P.coeff α • partialDerivTemperedCLM α

/-- Definitional unfolding of `ConstCoeffPDO.applyTempered`. -/
theorem applyTempered_apply (P : ConstCoeffPDO n m)
    (u : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) :
    P.applyTempered u = ∑ α ∈ multiIndexFinset n m, P.coeff α • partialDerivTemperedCLM α u := by
  simp [applyTempered]

/-- Restriction to an open set `Ω` intertwines `applyTempered` and `applyDistr`. -/
theorem toDistributionOnLM_applyTempered (P : ConstCoeffPDO n m)
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) (u : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) :
    TemperedDistribution.toDistributionOnLM Ω (P.applyTempered u) =
      P.applyDistr Ω (TemperedDistribution.toDistributionOnLM Ω u) := by
  simp only [applyTempered_apply, applyDistr_apply, map_sum, map_smul,
    toDistributionOnLM_partialDerivTemperedCLM]

/-- Fourier multiplier representation of `P(∂)` on tempered distributions:
$\mathcal{F}(P(\partial) u)(\xi) = P(2\pi \xi) \mathcal{F}(u)(\xi)$. -/
theorem fourier_applyTempered (P : ConstCoeffPDO n m)
    (u : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) :
    𝓕 (P.applyTempered u) =
      TemperedDistribution.smulLeftCLM ℂ
        (fun ξ : EuclideanSpace ℝ (Fin n) ↦ P.symbol ((2 * π) • ξ)) (𝓕 u) := by
  rw [applyTempered_apply]
  have hF : 𝓕 (∑ α ∈ multiIndexFinset n m, P.coeff α • partialDerivTemperedCLM α u) =
      ∑ α ∈ multiIndexFinset n m, P.coeff α • 𝓕 (partialDerivTemperedCLM α u) := by
    induction multiIndexFinset n m using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons, FourierTransform.fourier_add,
        FourierTransform.fourier_smul, ih]
  rw [hF]
  have htg : ∀ α ∈ multiIndexFinset n m,
      (fun ξ : EuclideanSpace ℝ (Fin n) ↦
        P.coeff α * complexSymbolMonomial ((2 * π) • ξ) α).HasTemperateGrowth := fun α _ ↦
    (Function.HasTemperateGrowth.const (P.coeff α)).mul
      (hasTemperateGrowth_complexSymbolMonomial_two_pi α)
  have hsum :
      TemperedDistribution.smulLeftCLM ℂ
          (fun ξ : EuclideanSpace ℝ (Fin n) ↦ P.symbol ((2 * π) • ξ)) =
        ∑ α ∈ multiIndexFinset n m,
          P.coeff α • TemperedDistribution.smulLeftCLM ℂ
            (fun ξ : EuclideanSpace ℝ (Fin n) ↦ complexSymbolMonomial ((2 * π) • ξ) α) := by
    simp only [symbol]
    rw [TemperedDistribution.smulLeftCLM_sum htg]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    have hsmul : (fun ξ : EuclideanSpace ℝ (Fin n) ↦
        P.coeff α * complexSymbolMonomial ((2 * π) • ξ) α) =
        P.coeff α • fun ξ ↦ complexSymbolMonomial ((2 * π) • ξ) α := rfl
    rw [hsmul, TemperedDistribution.smulLeftCLM_smul
      (hasTemperateGrowth_complexSymbolMonomial_two_pi α)]
  rw [hsum, sum_apply]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [fourier_partialDerivTemperedCLM, smul_apply]

/-- A constant-coefficient operator of order $\le m$ maps $H^s$ into $H^{s - m}$. -/
theorem memSobolev_applyTempered (P : ConstCoeffPDO n m) {s : ℝ}
    {u : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)} (hu : u.MemSobolev s 2) :
    (P.applyTempered u).MemSobolev (s - (m : ℝ)) 2 := by
  rw [applyTempered_apply]
  refine TemperedDistribution.MemSobolev.sum fun α hα ↦ ?_
  have hle : (multiIndexAbs α : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast (mem_multiIndexFinset.mp hα)
  exact ((memSobolev_partialDerivTemperedCLM hu α).mono (by linarith)).smul (P.coeff α)

end ConstCoeffPDO

/-! ### Section 4: Canonical PDE Operators (Laplacian, Heat, Wave, Cauchy–Riemann) -/

/-- The Laplacian $\Delta = \sum_{i=1}^n \partial_i^2$ as a `ConstCoeffPDO n 2`. -/
def laplacianPDO (n : ℕ) : ConstCoeffPDO n 2 where
  coeff α := if ∃ i : Fin n, α = Pi.single i 2 then 1 else 0
  coeff_eq_zero α hα := by
    split_ifs with h
    · obtain ⟨i, rfl⟩ := h
      simp at hα
    · rfl

/-- Definitional evaluation of `laplacianPDO.coeff`. -/
theorem laplacianPDO_coeff (n : ℕ) (α : MultiIndex n) :
    (laplacianPDO n).coeff α = if ∃ i : Fin n, α = Pi.single i 2 then 1 else 0 := by rfl

/-- The heat symbol $P(\xi, \tau) = i\tau + |\xi|^2$ on $\mathbb{R}^n \times \mathbb{R}$. -/
def heatSymbol {n : ℕ} (ξ : EuclideanSpace ℝ (Fin n)) (τ : ℝ) : ℂ :=
  Complex.I * (τ : ℂ) + (‖ξ‖ ^ 2 : ℝ)

/-- Definitional unfolding of `heatSymbol`. -/
theorem heatSymbol_def {n : ℕ} (ξ : EuclideanSpace ℝ (Fin n)) (τ : ℝ) :
    heatSymbol ξ τ = Complex.I * (τ : ℂ) + (‖ξ‖ ^ 2 : ℝ) := by rfl

/-- The norm squared of the heat symbol is $|P(\xi, \tau)|^2 = |\xi|^4 + \tau^2$. -/
theorem norm_sq_heatSymbol {n : ℕ} (ξ : EuclideanSpace ℝ (Fin n)) (τ : ℝ) :
    ‖heatSymbol ξ τ‖ ^ 2 = ‖ξ‖ ^ 4 + τ ^ 2 := by
  rw [heatSymbol, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.add_im, Complex.mul_im, zero_mul, one_mul, mul_zero, sub_zero,
    zero_add, add_zero]
  ring

/-- The heat operator $\partial_t - \Delta_x$ on $\mathbb{R}^{n+1}$ (with spatial coordinates
`0, …, n - 1` and time coordinate `Fin.last n`) as a `ConstCoeffPDO (n + 1) 2`. -/
def heatPDO (n : ℕ) : ConstCoeffPDO (n + 1) 2 where
  coeff α :=
    if α = Pi.single (Fin.last n) 1 then 1
    else if ∃ i : Fin n, α = Pi.single i.castSucc 2 then -1
    else 0
  coeff_eq_zero α hα := by
    split_ifs with h1 h2
    · subst h1; simp at hα
    · obtain ⟨i, rfl⟩ := h2; simp at hα
    · rfl

/-- Definitional evaluation of `heatPDO.coeff`. -/
theorem heatPDO_coeff (n : ℕ) (α : MultiIndex (n + 1)) :
    (heatPDO n).coeff α =
      if α = Pi.single (Fin.last n) 1 then 1
      else if ∃ i : Fin n, α = Pi.single i.castSucc 2 then -1
      else 0 := by rfl

/-- The wave operator $\partial_t^2 - \Delta_x$ on $\mathbb{R}^{n+1}$ as a
`ConstCoeffPDO (n + 1) 2`. -/
def wavePDO (n : ℕ) : ConstCoeffPDO (n + 1) 2 where
  coeff α :=
    if α = Pi.single (Fin.last n) 2 then 1
    else if ∃ i : Fin n, α = Pi.single i.castSucc 2 then -1
    else 0
  coeff_eq_zero α hα := by
    split_ifs with h1 h2
    · subst h1; simp at hα
    · obtain ⟨i, rfl⟩ := h2; simp at hα
    · rfl

/-- Definitional evaluation of `wavePDO.coeff`. -/
theorem wavePDO_coeff (n : ℕ) (α : MultiIndex (n + 1)) :
    (wavePDO n).coeff α =
      if α = Pi.single (Fin.last n) 2 then 1
      else if ∃ i : Fin n, α = Pi.single i.castSucc 2 then -1
      else 0 := by rfl

/-- The Cauchy–Riemann operator $\partial_1 + i \partial_2$ on $\mathbb{R}^2$ as a
`ConstCoeffPDO 2 1`. -/
def cauchyRiemannPDO : ConstCoeffPDO 2 1 where
  coeff α :=
    if α = Pi.single (0 : Fin 2) 1 then 1
    else if α = Pi.single (1 : Fin 2) 1 then Complex.I
    else 0
  coeff_eq_zero α hα := by
    split_ifs with h1 h2
    · subst h1; simp at hα
    · subst h2; simp at hα
    · rfl

/-- Definitional evaluation of `cauchyRiemannPDO.coeff`. -/
theorem cauchyRiemannPDO_coeff (α : MultiIndex 2) :
    cauchyRiemannPDO.coeff α =
      if α = Pi.single (0 : Fin 2) 1 then 1
      else if α = Pi.single (1 : Fin 2) 1 then Complex.I
      else 0 := by rfl

/-! ### Section 5: The Normed Space $C_0^k(\mathbb{R}^n, \mathbb{C})$ -/

/-- The space $C_0^k(\mathbb{R}^n, \mathbb{C})$ of $k$-times continuously differentiable complex
functions on $\mathbb{R}^n$ whose derivatives of all orders $j \le k$ vanish at infinity. -/
structure C0kSpace (n k : ℕ) where
  /-- The underlying complex function on $\mathbb{R}^n$. -/
  toFun : EuclideanSpace ℝ (Fin n) → ℂ
  /-- $C^k$ regularity on $\mathbb{R}^n$. -/
  contDiff' : ContDiff ℝ k toFun
  /-- Every iterated Fréchet derivative of order $j \le k$ vanishes at infinity. -/
  zero_at_infty' : ∀ j ≤ k,
    Tendsto (iteratedFDeriv ℝ j toFun) (cocompact (EuclideanSpace ℝ (Fin n))) (𝓝 0)

namespace C0kSpace

variable {n k : ℕ}

instance instFunLike : FunLike (C0kSpace n k) (EuclideanSpace ℝ (Fin n)) ℂ where
  coe f := f.toFun
  coe_injective f g h := by
    cases f; cases g; congr

@[ext]
theorem ext {f g : C0kSpace n k} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- Every $f \in C_0^k(\mathbb{R}^n, \mathbb{C})$ is $C^k$. -/
theorem contDiff (f : C0kSpace n k) : ContDiff ℝ k (f : EuclideanSpace ℝ (Fin n) → ℂ) :=
  f.contDiff'

/-- Every iterated Fréchet derivative of order $j \le k$ of $f \in C_0^k$ vanishes at infinity. -/
theorem iteratedFDeriv_zero_at_infty (f : C0kSpace n k) {j : ℕ} (hj : j ≤ k) :
    Tendsto (iteratedFDeriv ℝ j (f : EuclideanSpace ℝ (Fin n) → ℂ))
      (cocompact (EuclideanSpace ℝ (Fin n))) (𝓝 0) :=
  f.zero_at_infty' j hj

/-- The $j$-th iterated Fréchet derivative of $f \in C_0^k$ viewed as an element of $C_0$. -/
def iteratedFDerivC0 (f : C0kSpace n k) (j : Fin (k + 1)) :
    C₀(EuclideanSpace ℝ (Fin n),
      ContinuousMultilinearMap ℝ (fun _ : Fin j.1 ↦ EuclideanSpace ℝ (Fin n)) ℂ) where
  toFun := iteratedFDeriv ℝ j.1 f.toFun
  continuous_toFun :=
    f.contDiff'.continuous_iteratedFDeriv (Nat.cast_le.mpr (Nat.lt_succ_iff.mp j.2))
  zero_at_infty' := f.zero_at_infty' j.1 (Nat.lt_succ_iff.mp j.2)

@[simp]
theorem iteratedFDerivC0_apply (f : C0kSpace n k) (j : Fin (k + 1))
    (x : EuclideanSpace ℝ (Fin n)) :
    f.iteratedFDerivC0 j x = iteratedFDeriv ℝ j.1 f x := by rfl

instance instZero : Zero (C0kSpace n k) where
  zero :=
    { toFun := 0
      contDiff' := contDiff_const
      zero_at_infty' := fun j _ ↦ by
        have h0 : iteratedFDeriv ℝ j (0 : EuclideanSpace ℝ (Fin n) → ℂ) = 0 := by
          ext x m
          cases j with
          | zero => simp
          | succ j => simp
        rw [h0]
        exact tendsto_const_nhds }

@[simp]
theorem coe_zero : ((0 : C0kSpace n k) : EuclideanSpace ℝ (Fin n) → ℂ) = 0 := by rfl

instance instAdd : Add (C0kSpace n k) where
  add f g :=
    { toFun := fun x ↦ f.toFun x + g.toFun x
      contDiff' := f.contDiff'.add g.contDiff'
      zero_at_infty' := fun j hj ↦ by
        have hadd : iteratedFDeriv ℝ j (fun x ↦ f.toFun x + g.toFun x) =
            fun x ↦ iteratedFDeriv ℝ j f.toFun x + iteratedFDeriv ℝ j g.toFun x := by
          ext x m
          exact congrArg (fun L ↦ L m) (iteratedFDeriv_add_apply
            ((f.contDiff'.of_le (Nat.cast_le.mpr hj)).contDiffAt)
            ((g.contDiff'.of_le (Nat.cast_le.mpr hj)).contDiffAt))
        rw [hadd]
        simpa using (f.zero_at_infty' j hj).add (g.zero_at_infty' j hj) }

@[simp]
theorem coe_add (f g : C0kSpace n k) :
    ((f + g : C0kSpace n k) : EuclideanSpace ℝ (Fin n) → ℂ) = (f : _ → ℂ) + (g : _ → ℂ) := by rfl

instance instNeg : Neg (C0kSpace n k) where
  neg f :=
    { toFun := fun x ↦ -f.toFun x
      contDiff' := f.contDiff'.neg
      zero_at_infty' := fun j hj ↦ by
        have hneg : iteratedFDeriv ℝ j (fun x ↦ -f.toFun x) =
            fun x ↦ -iteratedFDeriv ℝ j f.toFun x := by
          ext x m
          exact congrArg (fun L ↦ L m)
            (iteratedFDeriv_neg_apply (𝕜 := ℝ) (f := f.toFun) (i := j) (x := x))
        rw [hneg]
        simpa using (f.zero_at_infty' j hj).neg }

@[simp]
theorem coe_neg (f : C0kSpace n k) :
    ((-f : C0kSpace n k) : EuclideanSpace ℝ (Fin n) → ℂ) = -(f : _ → ℂ) := by rfl

instance instSub : Sub (C0kSpace n k) where
  sub f g :=
    { toFun := fun x ↦ f.toFun x - g.toFun x
      contDiff' := f.contDiff'.sub g.contDiff'
      zero_at_infty' := fun j hj ↦ by
        have hsub : iteratedFDeriv ℝ j (fun x ↦ f.toFun x - g.toFun x) =
            fun x ↦ iteratedFDeriv ℝ j f.toFun x - iteratedFDeriv ℝ j g.toFun x := by
          ext x m
          exact congrArg (fun L ↦ L m) (iteratedFDeriv_sub_apply
            ((f.contDiff'.of_le (Nat.cast_le.mpr hj)).contDiffAt)
            ((g.contDiff'.of_le (Nat.cast_le.mpr hj)).contDiffAt))
        rw [hsub]
        simpa using (f.zero_at_infty' j hj).sub (g.zero_at_infty' j hj) }

@[simp]
theorem coe_sub (f g : C0kSpace n k) :
    ((f - g : C0kSpace n k) : EuclideanSpace ℝ (Fin n) → ℂ) = (f : _ → ℂ) - (g : _ → ℂ) := by rfl

instance instSMul : SMul ℂ (C0kSpace n k) where
  smul c f :=
    { toFun := fun x ↦ c * f.toFun x
      contDiff' := f.contDiff'.const_smul c
      zero_at_infty' := fun j hj ↦ by
        have hsmul : iteratedFDeriv ℝ j (fun x ↦ c * f.toFun x) =
            fun x ↦ c • iteratedFDeriv ℝ j f.toFun x := by
          ext x m
          exact congrArg (fun L ↦ L m) (iteratedFDeriv_const_smul_apply (a := c)
            ((f.contDiff'.of_le (Nat.cast_le.mpr hj)).contDiffAt))
        rw [hsmul]
        simpa using (f.zero_at_infty' j hj).const_smul c }

@[simp]
theorem coe_smul (c : ℂ) (f : C0kSpace n k) :
    ((c • f : C0kSpace n k) : EuclideanSpace ℝ (Fin n) → ℂ) = c • (f : _ → ℂ) := by rfl

instance instAddCommGroup : AddCommGroup (C0kSpace n k) where
  add_assoc a b c := by ext x; exact add_assoc (a.toFun x) (b.toFun x) (c.toFun x)
  zero_add a := by ext x; exact zero_add (a.toFun x)
  add_zero a := by ext x; exact add_zero (a.toFun x)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext x; exact neg_add_cancel (a.toFun x)
  sub_eq_add_neg a b := by ext x; exact sub_eq_add_neg (a.toFun x) (b.toFun x)
  add_comm a b := by ext x; exact add_comm (a.toFun x) (b.toFun x)

instance instModule : Module ℂ (C0kSpace n k) where
  one_smul a := by ext x; exact one_mul (a.toFun x)
  mul_smul r s a := by ext x; exact mul_assoc r s (a.toFun x)
  smul_zero r := by ext x; exact mul_zero r
  smul_add r a b := by ext x; exact mul_add r (a.toFun x) (b.toFun x)
  add_smul r s a := by ext x; exact add_mul r s (a.toFun x)
  zero_smul a := by ext x; exact zero_mul (a.toFun x)

/-- The linear embedding of `C0kSpace n k` into the product of `C₀` spaces of its iterated
derivatives of orders `0, …, k`. -/
def toDerivTuple (n k : ℕ) :
    C0kSpace n k →ₗ[ℂ]
      ∀ j : Fin (k + 1),
        C₀(EuclideanSpace ℝ (Fin n),
          ContinuousMultilinearMap ℝ (fun _ : Fin j.1 ↦ EuclideanSpace ℝ (Fin n)) ℂ) where
  toFun f j := f.iteratedFDerivC0 j
  map_add' f g := by
    ext j x m
    change iteratedFDeriv ℝ j.1 (fun y ↦ f.toFun y + g.toFun y) x m =
      iteratedFDeriv ℝ j.1 f.toFun x m + iteratedFDeriv ℝ j.1 g.toFun x m
    have hj := Nat.lt_succ_iff.mp j.2
    exact congrArg (fun L ↦ L m) (iteratedFDeriv_add_apply
      ((f.contDiff'.of_le (Nat.cast_le.mpr hj)).contDiffAt)
      ((g.contDiff'.of_le (Nat.cast_le.mpr hj)).contDiffAt))
  map_smul' c f := by
    ext j x m
    change iteratedFDeriv ℝ j.1 (c • f.toFun) x m =
      c * iteratedFDeriv ℝ j.1 f.toFun x m
    have hj := Nat.lt_succ_iff.mp j.2
    simpa using congrArg (fun L ↦ L m) (iteratedFDeriv_const_smul_apply (a := c)
      ((f.contDiff'.of_le (Nat.cast_le.mpr hj)).contDiffAt))

theorem toDerivTuple_injective (n k : ℕ) : Function.Injective (toDerivTuple n k) := by
  intro f g hfg
  ext x
  have h0 := congrFun hfg ⟨0, Nat.zero_lt_succ k⟩
  have hx := congrArg (fun u ↦ u x Fin.elim0) h0
  change iteratedFDeriv ℝ 0 f.toFun x Fin.elim0 = iteratedFDeriv ℝ 0 g.toFun x Fin.elim0 at hx
  simp only [iteratedFDeriv_zero_apply] at hx
  exact hx

instance instNormedAddCommGroup : NormedAddCommGroup (C0kSpace n k) :=
  NormedAddCommGroup.induced (C0kSpace n k)
    (∀ j : Fin (k + 1),
      C₀(EuclideanSpace ℝ (Fin n),
        ContinuousMultilinearMap ℝ (fun _ : Fin j.1 ↦ EuclideanSpace ℝ (Fin n)) ℂ))
    (toDerivTuple n k).toAddMonoidHom (toDerivTuple_injective n k)

instance instNormedSpace : NormedSpace ℂ (C0kSpace n k) :=
  NormedSpace.induced ℂ (C0kSpace n k)
    (∀ j : Fin (k + 1),
      C₀(EuclideanSpace ℝ (Fin n),
        ContinuousMultilinearMap ℝ (fun _ : Fin j.1 ↦ EuclideanSpace ℝ (Fin n)) ℂ))
    (toDerivTuple n k)

/-- The $C_0^k$ norm equals $\sup_{j \le k} \|D^j f\|_\infty$. -/
theorem norm_eq_toDerivTuple (f : C0kSpace n k) :
    ‖f‖ = ‖toDerivTuple n k f‖ := by rfl

/-- Pointwise bound on the $j$-th iterated Fréchet derivative by the $C_0^k$ norm. -/
theorem norm_iteratedFDeriv_le (f : C0kSpace n k) {j : ℕ} (hj : j ≤ k)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖iteratedFDeriv ℝ j f x‖ ≤ ‖f‖ := by
  have hj' : j < k + 1 := Nat.lt_succ_of_le hj
  calc ‖iteratedFDeriv ℝ j f x‖
      = ‖(f.iteratedFDerivC0 ⟨j, hj'⟩).toBCF x‖ := rfl
    _ ≤ ‖(f.iteratedFDerivC0 ⟨j, hj'⟩).toBCF‖ := BoundedContinuousFunction.norm_coe_le_norm _ x
    _ = ‖f.iteratedFDerivC0 ⟨j, hj'⟩‖ := rfl
    _ ≤ ‖toDerivTuple n k f‖ := norm_le_pi_norm (toDerivTuple n k f) ⟨j, hj'⟩
    _ = ‖f‖ := rfl

/-- Bounding the $C_0^k$ norm from uniform derivative bounds across $j \le k$. -/
theorem norm_le_of_forall_iteratedFDeriv_le (f : C0kSpace n k) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ j ≤ k, ∀ x : EuclideanSpace ℝ (Fin n), ‖iteratedFDeriv ℝ j f x‖ ≤ C) :
    ‖f‖ ≤ C := by
  rw [norm_eq_toDerivTuple, pi_norm_le_iff_of_nonneg hC]
  intro j
  change ‖(f.iteratedFDerivC0 j).toBCF‖ ≤ C
  rw [BoundedContinuousFunction.norm_le hC]
  intro x
  exact h j.1 (Nat.lt_succ_iff.mp j.2) x

end C0kSpace

/-! ### Section 6: Precompact Local Sobolev Space Definition -/

/-- The paper's definition of the localized Sobolev space $H^m_{\mathrm{loc}}(U)$: a distribution
$f \in \mathcal{D}'(U, \mathbb{C})$ belongs to $H^m_{\mathrm{loc}}(U)$ if for every precompact open
subset $V$ with $\overline{V} \subset U$, there exists $g \in H^m(\mathbb{R}^n)$ agreeing with $f$
on $V$. -/
def MemPrecompactLocalSobolev {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (U : Opens E) (m : ℝ) (f : 𝓓'(U, ℂ)) : Prop :=
  ∀ (V : Opens E), IsCompact (closure (V : Set E)) →
    closure (V : Set E) ⊆ (U : Set E) →
      ∃ g : 𝓢'(E, ℂ), g.MemSobolev m 2 ∧
        TemperedDistribution.toDistributionOnLM V g = Distribution.restrictCLM (Ω' := V) f

/-- Definitional unfolding of `MemPrecompactLocalSobolev`. -/
theorem memPrecompactLocalSobolev_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (U : Opens E) (m : ℝ) (f : 𝓓'(U, ℂ)) :
    MemPrecompactLocalSobolev U m f ↔
      ∀ (V : Opens E), IsCompact (closure (V : Set E)) →
        closure (V : Set E) ⊆ (U : Set E) →
          ∃ g : 𝓢'(E, ℂ), g.MemSobolev m 2 ∧
            TemperedDistribution.toDistributionOnLM V g = Distribution.restrictCLM (Ω' := V) f := by
  rfl

end Papers.arxiv_2606_14994
