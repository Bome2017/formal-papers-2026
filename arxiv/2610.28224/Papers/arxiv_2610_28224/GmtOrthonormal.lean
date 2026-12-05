module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamás Dózsa, Andrea Angino, Rolf Krause,
   Matthias Voigt, "Norm-optimal model order reduction in reproducing kernel Hilbert spaces",
   arXiv:2610.28224, https://arxiv.org/abs/2610.28224. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SeipSamplingInterpolation.ReproducingKernel
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2610_28224.DiskHardy
public import Papers.arxiv_2610_28224.ModelSpace

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Papers.arxiv_2610_28224.HardySpecializations
import TauCeti.Analysis.InnerProductSpace.GramSchmidtOrtho

/-!
# Generalized Malmquist–Takenaka Orthonormal Systems and Chebyshev–Haar Property

Formalization of the first half of Sections 5.1 and 5.2 of *Norm-optimal model order reduction in
reproducing kernel Hilbert spaces* (`arXiv:2610.28224`): multiplicity-aware GMT input vectors,
generalized Malmquist–Takenaka (GMT) orthonormal systems and partial sums, zero and
Hermite-interpolation properties, and the Chebyshev–Haar property for real totally positive kernels.

## Main declarations

- GMT construction (`§5.1`): `gmtOccCount`, `GmtMultiplicity`, `gmtInputVec`,
  `GmtKernelAssumptions`, `GmtFiniteAssumptions`, `gmtSubspace`, `gmtFun`, `gmtPartialSum`,
  `gmtFun_eq_recursive`, `diskHardy_gmtKernelAssumptions`, `diskHardy_gmtFiniteAssumptions`,
  `diskHardy_gmtKernelAssumptions_harmonic`.
- GMT properties (`§5.2`): `gmtFun_orthonormal`, `span_gmtFun_eq_gmtSubspace`,
  `gmtFun_iteratedWirtingerDeriv_eq_zero`, `gmtPartialSum_eq_starProjection`,
  `gmtPartialSum_iteratedWirtingerDeriv_eq`.
- Real Chebyshev–Haar property (`§5.2`): `IsTotalPosKernel`, `realGmtFun`,
  `realGmtFun_eq_lowerTriangular_sum`, `realGmt_chebyshev_haar`, `realGmt_only_zeros`.

## Source correspondence

From `sections/gmt_systems.tex` (`§5.1–5.2`, lines 1–193):
- `ass:GMTkers`, `eq:kers`, `eq:VnSec5`, `def:GMT`, `eq:GMTpartsum`.
- `thm:GMTONS` (`eq:GMTONS`, `eq:GMTspan`), `thm:GMTzers`, `thm:haar` (`eq:totalPos`),
  `thm:orthoProjGMT`, `thm:interpGMT`.
-/

@[expose] public section
noncomputable section

open Complex InnerProductSpace Matrix Set Submodule
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2610_28224

section GmtDefinitions

/-- Number of occurrences of `lam k` among earlier entries `lam 0, ..., lam (k - 1)`
(`ass:GMTkers`). -/
def gmtOccCount {α : Type*} (lam : ℕ → α) (k : ℕ) : ℕ := by
  classical
  exact ((Finset.range k).filter fun i ↦ lam i = lam k).card

theorem gmtOccCount_def {α : Type*} (lam : ℕ → α) (k : ℕ) :
    gmtOccCount lam k = by
      classical
      exact ((Finset.range k).filter fun i ↦ lam i = lam k).card := rfl

@[simp]
theorem gmtOccCount_zero {α : Type*} (lam : ℕ → α) : gmtOccCount lam 0 = 0 := by
  classical
  simp [gmtOccCount_def]

theorem gmtOccCount_eq_zero_of_lt {α : Type*} {lam : ℕ → α} {k : ℕ}
    (h : ∀ i < k, lam i ≠ lam k) : gmtOccCount lam k = 0 := by
  classical
  rw [gmtOccCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun i hi ↦ h i (Finset.mem_range.mp hi)

theorem gmtOccCount_eq_zero_of_injective {α : Type*} {lam : ℕ → α}
    (h : Function.Injective lam) (k : ℕ) : gmtOccCount lam k = 0 :=
  gmtOccCount_eq_zero_of_lt fun _ hi heq ↦ hi.ne (h heq)

/-- Multiplicity bound for `ass:GMTkers`: every earlier-occurrence count `d_k` is at most `m`. -/
def GmtMultiplicity {α : Type*} (lam : ℕ → α) (m : ℕ) : Prop :=
  ∀ k : ℕ, gmtOccCount lam k ≤ m

theorem gmtMultiplicity_def {α : Type*} (lam : ℕ → α) (m : ℕ) :
    GmtMultiplicity lam m = ∀ k : ℕ, gmtOccCount lam k ≤ m := rfl

@[simp, grind =]
theorem gmtMultiplicity_iff {α : Type*} {lam : ℕ → α} {m : ℕ} :
    GmtMultiplicity lam m ↔ ∀ k : ℕ, gmtOccCount lam k ≤ m := Iff.rfl

/-- Input vector `\eta_k = D_{\bar\lambda}^{d_k} \xi_{\lambda_k}` (`eq:kers`, `ass:GMTkers`). -/
def gmtInputVec (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (Ω : Set ℂ) [RKHS ℂ H ↥Ω ℂ] (lam : ℕ → ↥Ω) (k : ℕ) : H :=
  conjWirtingerSlice H Ω (gmtOccCount lam k) (lam k).1

/-- Full Assumption `ass:GMTkers` for an infinite center sequence `lam : ℕ → ↥Ω`. -/
structure GmtKernelAssumptions (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (Ω : Set ℂ) [RKHS ℂ H ↥Ω ℂ] (lam : ℕ → ↥Ω) (m : ℕ) : Prop where
  /-- Domain `Ω ⊆ ℂ` is open so Wirtinger derivatives are well-defined. -/
  isOpen : IsOpen Ω
  /-- Kernel slice map `λ ↦ ξ_λ` is `C^m` on `Ω`. -/
  contDiff : ContDiffOn ℝ (m : WithTop ℕ∞) (kernelSliceExt H Ω) Ω
  /-- Every node multiplicity is bounded by `m + 1` (`d_k ≤ m`). -/
  multiplicity : GmtMultiplicity lam m
  /-- Every finite initial segment `{η_0, ..., η_{n-1}}` is linearly independent. -/
  linearIndependent : ∀ n : ℕ, LinearIndependent ℂ (fun k : Fin n ↦ gmtInputVec H Ω lam k)

/-- Finite-prefix variant of `ass:GMTkers` up to length `N`, applicable to finite-dimensional
RKHSs as well. -/
structure GmtFiniteAssumptions (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (Ω : Set ℂ) [RKHS ℂ H ↥Ω ℂ] (lam : ℕ → ↥Ω) (N m : ℕ) : Prop where
  /-- Domain `Ω ⊆ ℂ` is open. -/
  isOpen : IsOpen Ω
  /-- Kernel slice map `λ ↦ ξ_λ` is `C^m` on `Ω`. -/
  contDiff : ContDiffOn ℝ (m : WithTop ℕ∞) (kernelSliceExt H Ω) Ω
  /-- Multiplicity bound `d_k ≤ m` for indices `k < N`. -/
  multiplicity_lt : ∀ k < N, gmtOccCount lam k ≤ m
  /-- Linear independence of the first `N` input vectors `η_0, ..., η_{N-1}`. -/
  linearIndependent_lt : LinearIndependent ℂ (fun k : Fin N ↦ gmtInputVec H Ω lam k)

/-- Generalized model subspace `V_n^{\boldsymbol{\lambda}} = span {η_0, ..., η_{n-1}}` packaged as
a `ClosedSubmodule ℂ H` (`eq:VnSec5`). -/
def gmtSubspace (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (Ω : Set ℂ) [RKHS ℂ H ↥Ω ℂ] (lam : ℕ → ↥Ω) (n : ℕ) : ClosedSubmodule ℂ H :=
  ⟨Submodule.span ℂ (Set.range fun k : Fin n ↦ gmtInputVec H Ω lam k), by
    have hfin : FiniteDimensional ℂ
        (Submodule.span ℂ (Set.range fun k : Fin n ↦ gmtInputVec H Ω lam k)) :=
      FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
    exact Submodule.isClosed_of_finiteDimensional _⟩

/-- Generalized Malmquist–Takenaka (GMT) functions `\varphi_k^{\boldsymbol{\lambda}}` obtained via
normalized Gram–Schmidt orthogonalization of `gmtInputVec` (`def:GMT`). -/
def gmtFun (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (Ω : Set ℂ) [RKHS ℂ H ↥Ω ℂ] (lam : ℕ → ↥Ω) : ℕ → H :=
  gramSchmidtNormed ℂ (gmtInputVec H Ω lam)

/-- `n`th GMT–Fourier partial sum `\mathcal{S}_n^{\boldsymbol{\lambda}}[G]` (`def:GMT`,
`eq:GMTpartsum`). -/
def gmtPartialSum (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (Ω : Set ℂ) [RKHS ℂ H ↥Ω ℂ] (lam : ℕ → ↥Ω) (n : ℕ) (G : H) : H :=
  ∑ k : Fin n, ⟪gmtFun H Ω lam k, G⟫_ℂ • gmtFun H Ω lam k

section ComplexGmtLemmas

variable {Ω : Set ℂ}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [RKHS ℂ H ↥Ω ℂ]

theorem gmtInputVec_def (lam : ℕ → ↥Ω) (k : ℕ) :
    gmtInputVec H Ω lam k = conjWirtingerSlice H Ω (gmtOccCount lam k) (lam k).1 := rfl

theorem gmtInputVec_eq_scalarKer_of_occCount_eq_zero {lam : ℕ → ↥Ω} {k : ℕ}
    (hk : gmtOccCount lam k = 0) : gmtInputVec H Ω lam k = RKHS.scalarKer H (lam k) := by
  rw [gmtInputVec_def, hk, conjWirtingerSlice_zero, kernelSliceExt_apply_mem (lam k).2]

theorem gmtInputVec_eq_scalarKer_of_injective {lam : ℕ → ↥Ω} (hlam : Function.Injective lam)
    (k : ℕ) : gmtInputVec H Ω lam k = RKHS.scalarKer H (lam k) :=
  gmtInputVec_eq_scalarKer_of_occCount_eq_zero (gmtOccCount_eq_zero_of_injective hlam k)

theorem GmtKernelAssumptions.toFinite {lam : ℕ → ↥Ω} {m : ℕ}
    (h : GmtKernelAssumptions H Ω lam m) (N : ℕ) : GmtFiniteAssumptions H Ω lam N m :=
  ⟨h.isOpen, h.contDiff, fun k _ ↦ h.multiplicity k, h.linearIndependent N⟩

theorem gmtSubspace_coe (lam : ℕ → ↥Ω) (n : ℕ) :
    (gmtSubspace H Ω lam n : Submodule ℂ H) =
      Submodule.span ℂ (Set.range fun k : Fin n ↦ gmtInputVec H Ω lam k) := rfl

theorem gmtInputVec_mem_gmtSubspace {lam : ℕ → ↥Ω} {k n : ℕ} (hk : k < n) :
    gmtInputVec H Ω lam k ∈ (gmtSubspace H Ω lam n : Submodule ℂ H) :=
  Submodule.subset_span ⟨⟨k, hk⟩, rfl⟩

theorem gmtFun_def (lam : ℕ → ↥Ω) :
    gmtFun H Ω lam = gramSchmidtNormed ℂ (gmtInputVec H Ω lam) := rfl

theorem gmtPartialSum_def (lam : ℕ → ↥Ω) (n : ℕ) (G : H) :
    gmtPartialSum H Ω lam n G = ∑ k : Fin n, ⟪gmtFun H Ω lam k, G⟫_ℂ • gmtFun H Ω lam k := rfl

private lemma inner_gramSchmidtNormed_smul_self {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] {ι : Type*} [LinearOrder ι] [LocallyFiniteOrderBot ι]
    (f : ι → E) (i : ι) (G : E) :
    ⟪gramSchmidtNormed 𝕜 f i, G⟫_𝕜 • gramSchmidtNormed 𝕜 f i =
      (⟪gramSchmidt 𝕜 f i, G⟫_𝕜 / (‖gramSchmidt 𝕜 f i‖ : 𝕜) ^ 2) • gramSchmidt 𝕜 f i := by
  by_cases h0 : gramSchmidt 𝕜 f i = 0
  · simp [gramSchmidtNormed, h0]
  · rw [gramSchmidtNormed, inner_smul_left, map_inv₀, RCLike.conj_ofReal, smul_smul]
    congr 1
    field_simp [RCLike.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0)]

/-- `gmtPartialSum` equals the `Finset.Iio n` Gram–Schmidt projection sum (`def:GMT`). -/
theorem gmtPartialSum_eq_sum_gramSchmidt (lam : ℕ → ↥Ω) (n : ℕ) (G : H) :
    gmtPartialSum H Ω lam n G =
      ∑ i ∈ Finset.Iio n,
        (⟪gramSchmidt ℂ (gmtInputVec H Ω lam) i, G⟫_ℂ /
          (‖gramSchmidt ℂ (gmtInputVec H Ω lam) i‖ : ℂ) ^ 2) •
            gramSchmidt ℂ (gmtInputVec H Ω lam) i := by
  rw [gmtPartialSum_def, Fin.sum_univ_eq_sum_range (fun i ↦
      ⟪gmtFun H Ω lam i, G⟫_ℂ • gmtFun H Ω lam i), ← Nat.Iio_eq_range]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [gmtFun_def, inner_gramSchmidtNormed_smul_self]; rfl

/-- Subtracting `gmtPartialSum H Ω lam n (η_n)` from `η_n` gives the `n`th residual (`def:GMT`). -/
theorem gmtInputVec_sub_gmtPartialSum_eq_gramSchmidt (lam : ℕ → ↥Ω) (n : ℕ) :
    gmtInputVec H Ω lam n - gmtPartialSum H Ω lam n (gmtInputVec H Ω lam n) =
      gramSchmidt ℂ (gmtInputVec H Ω lam) n := by
  rw [gmtPartialSum_eq_sum_gramSchmidt]
  exact (eq_sub_of_add_eq (gramSchmidt_def'' ℂ (gmtInputVec H Ω lam) n).symm).symm

/-- Exact recursive formula from `def:GMT`:
`\varphi_n = (\eta_n - \mathcal{S}_n[\eta_n]) / \|\eta_n - \mathcal{S}_n[\eta_n]\|`. -/
theorem gmtFun_eq_recursive (lam : ℕ → ↥Ω) (n : ℕ) :
    gmtFun H Ω lam n =
      (‖gmtInputVec H Ω lam n - gmtPartialSum H Ω lam n (gmtInputVec H Ω lam n)‖ : ℂ)⁻¹ •
        (gmtInputVec H Ω lam n - gmtPartialSum H Ω lam n (gmtInputVec H Ω lam n)) := by
  rw [gmtFun_def, gramSchmidtNormed, gmtInputVec_sub_gmtPartialSum_eq_gramSchmidt]; rfl

end ComplexGmtLemmas

end GmtDefinitions

section GmtProperties

variable {Ω : Set ℂ}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [RKHS ℂ H ↥Ω ℂ]

private lemma linearIndependent_Iic_of_fin {E : Type*} [AddCommGroup E] [Module ℂ E]
    {f : ℕ → E} {N : ℕ} (hli : LinearIndependent ℂ (fun k : Fin N ↦ f k)) {k : ℕ} (hk : k < N) :
    LinearIndependent ℂ (f ∘ ((↑) : Set.Iic k → ℕ)) :=
  hli.comp (fun i : Set.Iic k ↦ ⟨i.1, lt_of_le_of_lt i.2 hk⟩)
    fun _ _ hij ↦ Subtype.ext (congrArg Fin.val hij)

/-- Orthonormality of the first `N` GMT functions (`thm:GMTONS`, `eq:GMTONS`). -/
theorem gmtFun_orthonormal {lam : ℕ → ↥Ω} {N : ℕ}
    (hli : LinearIndependent ℂ (fun k : Fin N ↦ gmtInputVec H Ω lam k)) :
    Orthonormal ℂ (fun k : Fin N ↦ gmtFun H Ω lam k) := by
  refine ⟨fun k ↦ ?_, fun j k hjk ↦ ?_⟩
  · rw [gmtFun_def]
    exact gramSchmidtNormed_unit_length_coe k.1 (linearIndependent_Iic_of_fin hli k.2)
  · simp only [gmtFun_def, gramSchmidtNormed, inner_smul_left, inner_smul_right,
      gramSchmidt_orthogonal ℂ (gmtInputVec H Ω lam) (Fin.val_ne_of_ne hjk), mul_zero]

/-- Kronecker-delta form of `eq:GMTONS` for `j, k < N`. -/
theorem gmtFun_inner_eq_ite {lam : ℕ → ↥Ω} {N : ℕ}
    (hli : LinearIndependent ℂ (fun k : Fin N ↦ gmtInputVec H Ω lam k))
    {j k : ℕ} (hj : j < N) (hk : k < N) :
    ⟪gmtFun H Ω lam j, gmtFun H Ω lam k⟫_ℂ = if j = k then 1 else 0 := by
  classical
  simpa [Fin.ext_iff] using orthonormal_iff_ite.mp (gmtFun_orthonormal hli) ⟨j, hj⟩ ⟨k, hk⟩

/-- Span equality `span {\varphi_0, ..., \varphi_{n-1}} = V_n^{\boldsymbol{\lambda}}`
(`thm:GMTONS`, `eq:GMTspan`). -/
theorem span_gmtFun_eq_gmtSubspace (lam : ℕ → ↥Ω) (n : ℕ) :
    Submodule.span ℂ (Set.range fun k : Fin n ↦ gmtFun H Ω lam k) =
      (gmtSubspace H Ω lam n : Submodule ℂ H) := by
  have himg (g : ℕ → H) : Set.range (fun k : Fin n ↦ g k) = g '' Set.Iio n := by
    ext x; exact ⟨fun ⟨k, hk⟩ ↦ ⟨k.1, k.2, hk⟩, fun ⟨k, hk, hx⟩ ↦ ⟨⟨k, hk⟩, hx⟩⟩
  rw [gmtFun_def, gmtSubspace_coe, himg, himg, span_gramSchmidtNormed, span_gramSchmidt_Iio]

/-- Combined statement of `thm:GMTONS` (`eq:GMTONS` and `eq:GMTspan`). -/
theorem gmtFun_orthonormal_and_span {lam : ℕ → ↥Ω} {n : ℕ}
    (hli : LinearIndependent ℂ (fun k : Fin n ↦ gmtInputVec H Ω lam k)) :
    Orthonormal ℂ (fun k : Fin n ↦ gmtFun H Ω lam k) ∧
      Submodule.span ℂ (Set.range fun k : Fin n ↦ gmtFun H Ω lam k) =
        (gmtSubspace H Ω lam n : Submodule ℂ H) :=
  ⟨gmtFun_orthonormal hli, span_gmtFun_eq_gmtSubspace lam n⟩

/-- Every GMT vector `\varphi_k` is orthogonal to all earlier input vectors `\eta_j` (`j < k`). -/
theorem gmtFun_inner_gmtInputVec_eq_zero (lam : ℕ → ↥Ω) {j k : ℕ} (hjk : j < k) :
    ⟪gmtFun H Ω lam k, gmtInputVec H Ω lam j⟫_ℂ = 0 := by
  rw [gmtFun_def, gramSchmidtNormed, inner_smul_left,
    gramSchmidt_inv_triangular ℂ (gmtInputVec H Ω lam) hjk, mul_zero]

/-- Zero property of GMT functions (`thm:GMTzers`, finite prefix): for `j < k < N`,
`(\varphi_k)^{(d_j)}(\lambda_j) = 0`. -/
theorem gmtFun_iteratedWirtingerDeriv_eq_zero {lam : ℕ → ↥Ω} {N m : ℕ}
    (hass : GmtFiniteAssumptions H Ω lam N m) {j k : ℕ} (hjk : j < k) (hk : k < N) :
    iteratedWirtingerDeriv H Ω (gmtFun H Ω lam k) (gmtOccCount lam j) (lam j).1 = 0 := by
  rw [← inner_right_conjWirtingerSlice_iterated_eq hass.isOpen hass.contDiff
      (gmtFun H Ω lam k) (hass.multiplicity_lt j (hjk.trans hk)) (lam j).2]
  change starRingEnd ℂ ⟪gmtFun H Ω lam k, gmtInputVec H Ω lam j⟫_ℂ = 0
  rw [gmtFun_inner_gmtInputVec_eq_zero lam hjk, map_zero]

/-- Zero property of GMT functions (`thm:GMTzers`, full `ass:GMTkers` sequence). -/
theorem gmtFun_iteratedWirtingerDeriv_eq_zero_of_assumptions {lam : ℕ → ↥Ω} {m : ℕ}
    (hass : GmtKernelAssumptions H Ω lam m) {j k : ℕ} (hjk : j < k) :
    iteratedWirtingerDeriv H Ω (gmtFun H Ω lam k) (gmtOccCount lam j) (lam j).1 = 0 :=
  gmtFun_iteratedWirtingerDeriv_eq_zero (hass.toFinite (k + 1)) hjk (Nat.lt_succ_self k)

/-- Orthogonality of GMT–Fourier partial sums (`thm:orthoProjGMT`):
`\mathcal{S}_n^{\boldsymbol{\lambda}}[G] = P_{V_n^{\boldsymbol{\lambda}}}[G]`. -/
theorem gmtPartialSum_eq_starProjection {lam : ℕ → ↥Ω} {N n : ℕ}
    (hli : LinearIndependent ℂ (fun k : Fin N ↦ gmtInputVec H Ω lam k)) (hn : n ≤ N) (G : H) :
    gmtPartialSum H Ω lam n G =
      ((gmtSubspace H Ω lam n : Submodule ℂ H).starProjection G : H) := by
  symm
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ ?_
  · rw [← span_gmtFun_eq_gmtSubspace lam n, gmtPartialSum_def]
    exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  · intro w hw
    rw [← span_gmtFun_eq_gmtSubspace lam n, Submodule.mem_span_range_iff_exists_fun] at hw
    obtain ⟨c, rfl⟩ := hw
    rw [inner_sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hperp : ⟪gmtFun H Ω lam j.1, G - gmtPartialSum H Ω lam n G⟫_ℂ = 0 := by
      rw [inner_sub_right, gmtPartialSum_def, inner_sum]
      simp_rw [inner_smul_right]
      rw [Finset.sum_eq_single j]
      · simp only [gmtFun_inner_eq_ite hli (j.2.trans_le hn) (j.2.trans_le hn), ↓reduceIte,
          mul_one, sub_self]
      · intro k _ hkj
        have hne : j.1 ≠ k.1 := fun heq ↦ hkj.symm (Fin.ext heq)
        simp only [gmtFun_inner_eq_ite hli (j.2.trans_le hn) (k.2.trans_le hn), hne,
          ↓reduceIte, mul_zero]
      · intro hj_mem; exact absurd (Finset.mem_univ j) hj_mem
    rw [inner_smul_right, inner_eq_zero_symm.mp hperp, mul_zero]

/-- Hermite interpolation property of GMT–Fourier partial sums (`thm:interpGMT`, finite prefix):
for `k < n ≤ N`, `(\mathcal{S}_n[G])^{(d_k)}(\lambda_k) = G^{(d_k)}(\lambda_k)`. -/
theorem gmtPartialSum_iteratedWirtingerDeriv_eq {lam : ℕ → ↥Ω} {N m n k : ℕ}
    (hass : GmtFiniteAssumptions H Ω lam N m) (hn : n ≤ N) (hk : k < n) (G : H) :
    iteratedWirtingerDeriv H Ω (gmtPartialSum H Ω lam n G) (gmtOccCount lam k) (lam k).1 =
      iteratedWirtingerDeriv H Ω G (gmtOccCount lam k) (lam k).1 := by
  have hkN : k < N := hk.trans_le hn
  have horth : ⟪G - gmtPartialSum H Ω lam n G, gmtInputVec H Ω lam k⟫_ℂ = 0 := by
    rw [gmtPartialSum_eq_starProjection hass.linearIndependent_lt hn G]
    exact Submodule.starProjection_inner_eq_zero G _ (gmtInputVec_mem_gmtSubspace hk)
  have heq : ⟪gmtPartialSum H Ω lam n G, gmtInputVec H Ω lam k⟫_ℂ =
      ⟪G, gmtInputVec H Ω lam k⟫_ℂ := by
    rw [inner_sub_left, sub_eq_zero] at horth
    exact horth.symm
  rw [← inner_right_conjWirtingerSlice_iterated_eq hass.isOpen hass.contDiff
      (gmtPartialSum H Ω lam n G) (hass.multiplicity_lt k hkN) (lam k).2,
    ← inner_right_conjWirtingerSlice_iterated_eq hass.isOpen hass.contDiff
      G (hass.multiplicity_lt k hkN) (lam k).2]
  change starRingEnd ℂ ⟪gmtPartialSum H Ω lam n G, gmtInputVec H Ω lam k⟫_ℂ =
    starRingEnd ℂ ⟪G, gmtInputVec H Ω lam k⟫_ℂ
  rw [heq]

/-- Hermite interpolation property under full `GmtKernelAssumptions` (`thm:interpGMT`). -/
theorem gmtPartialSum_iteratedWirtingerDeriv_eq_of_assumptions {lam : ℕ → ↥Ω} {m n k : ℕ}
    (hass : GmtKernelAssumptions H Ω lam m) (hk : k < n) (G : H) :
    iteratedWirtingerDeriv H Ω (gmtPartialSum H Ω lam n G) (gmtOccCount lam k) (lam k).1 =
      iteratedWirtingerDeriv H Ω G (gmtOccCount lam k) (lam k).1 :=
  gmtPartialSum_iteratedWirtingerDeriv_eq (hass.toFinite n) le_rfl hk G

end GmtProperties

section DiskHardyGmtRealization

/-- Any injective center sequence in the open unit disk `𝔻` satisfies full `GmtKernelAssumptions`
(`ass:GMTkers`) in the Hardy–Hilbert space `DiskHardy` for every derivative order `m`. -/
theorem diskHardy_gmtKernelAssumptions {lam : ℕ → ↥(Metric.ball (0 : ℂ) 1)}
    (hlam : Function.Injective lam) (m : ℕ) :
    GmtKernelAssumptions DiskHardy (Metric.ball (0 : ℂ) 1) lam m where
  isOpen := Metric.isOpen_ball
  contDiff := DiskHardy.contDiffOn_kernelSliceExt.of_le le_top
  multiplicity k := by
    rw [gmtOccCount_eq_zero_of_injective hlam k]
    exact Nat.zero_le m
  linearIndependent n := by
    have hinj : Function.Injective (fun k : Fin n ↦ lam k) := hlam.comp Fin.val_injective
    have hli := szegoKer_linearIndependent hinj
    have heq : (fun k : Fin n ↦ gmtInputVec DiskHardy (Metric.ball (0 : ℂ) 1) lam k) =
        (fun k : Fin n ↦ szegoKer (lam k)) := by
      ext k
      rw [gmtInputVec_eq_scalarKer_of_injective hlam k, scalarKer_diskHardy_eq]
    rwa [heq]

/-- Finite-prefix realization of `GmtFiniteAssumptions` on `DiskHardy` for any injective center
sequence in `𝔻`. -/
theorem diskHardy_gmtFiniteAssumptions {lam : ℕ → ↥(Metric.ball (0 : ℂ) 1)}
    (hlam : Function.Injective lam) (N m : ℕ) :
    GmtFiniteAssumptions DiskHardy (Metric.ball (0 : ℂ) 1) lam N m :=
  (diskHardy_gmtKernelAssumptions hlam m).toFinite N

/-- Explicit injective harmonic center sequence `k ↦ 1 / (k + 2)` in the open unit disk `𝔻`. -/
def diskHarmonicCenters (k : ℕ) : ↥(Metric.ball (0 : ℂ) 1) :=
  ⟨((k + 2 : ℕ) : ℂ)⁻¹, by
    rw [Metric.mem_ball, dist_zero_right, norm_inv, Complex.norm_natCast]
    have hpos : (1 : ℝ) < (k + 2 : ℕ) := by exact_mod_cast (by omega : 1 < k + 2)
    exact inv_lt_one_of_one_lt₀ hpos⟩

theorem diskHarmonicCenters_injective : Function.Injective diskHarmonicCenters := by
  intro i j hij
  have hval : (((i + 2 : ℕ) : ℂ)⁻¹) = (((j + 2 : ℕ) : ℂ)⁻¹) := congrArg Subtype.val hij
  have hnat : ((i + 2 : ℕ) : ℂ) = ((j + 2 : ℕ) : ℂ) := inv_injective hval
  have hadd : i + 2 = j + 2 := Nat.cast_injective hnat
  omega

/-- Concrete zero-hypothesis witness that `GmtKernelAssumptions` holds on `DiskHardy` for the
infinite distinct sequence `diskHarmonicCenters` and every order `m`. -/
theorem diskHardy_gmtKernelAssumptions_harmonic (m : ℕ) :
    GmtKernelAssumptions DiskHardy (Metric.ball (0 : ℂ) 1) diskHarmonicCenters m :=
  diskHardy_gmtKernelAssumptions diskHarmonicCenters_injective m

end DiskHardyGmtRealization

section RealChebyshevHaar

/-- Total positivity of a real RKHS kernel (`eq:totalPos` in `thm:haar`): for every `n ≥ 1` and
strictly increasing `t, lam : Fin n → ↥Ω`, `det [ξ(t_k, λ_j)] > 0`. -/
def IsTotalPosKernel (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (Ω : Set ℝ) [RKHS ℝ H ↥Ω ℝ] : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ (t lam : Fin n → ↥Ω),
    StrictMono t → StrictMono lam →
      0 < (Matrix.of fun k j ↦ RKHS.scalarKer H (lam j) (t k)).det

theorem isTotalPosKernel_def (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (Ω : Set ℝ) [RKHS ℝ H ↥Ω ℝ] :
    IsTotalPosKernel H Ω =
      ∀ (n : ℕ), 1 ≤ n → ∀ (t lam : Fin n → ↥Ω),
        StrictMono t → StrictMono lam →
          0 < (Matrix.of fun k j ↦ RKHS.scalarKer H (lam j) (t k)).det := rfl

/-- Real GMT orthonormal system associated with a finite node tuple `lam : Fin n → ↥Ω`
(`thm:haar`). -/
def realGmtFun (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Ω : Set ℝ} [RKHS ℝ H ↥Ω ℝ] {n : ℕ} (lam : Fin n → ↥Ω) : Fin n → H :=
  gramSchmidtNormed ℝ (fun k : Fin n ↦ RKHS.scalarKer H (lam k))

section RealHaarLemmas

variable {Ω : Set ℝ}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable [RKHS ℝ H ↥Ω ℝ]

theorem realGmtFun_def {n : ℕ} (lam : Fin n → ↥Ω) :
    realGmtFun H lam = gramSchmidtNormed ℝ (fun k : Fin n ↦ RKHS.scalarKer H (lam k)) := rfl

/-- Total positivity implies linear independence of kernel slices for strictly increasing
centers. -/
theorem real_scalarKer_linearIndependent_of_totalPos (hpos : IsTotalPosKernel H Ω) {n : ℕ}
    [NeZero n] {lam : Fin n → ↥Ω} (hlam : StrictMono lam) :
    LinearIndependent ℝ (fun j : Fin n ↦ RKHS.scalarKer H (lam j)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let K : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun k j ↦ RKHS.scalarKer H (lam j) (lam k)
  have hKunit : IsUnit K.det :=
    (hpos n (Nat.pos_of_ne_zero (NeZero.ne n)) lam lam hlam hlam).ne'.isUnit
  have hmul : K *ᵥ c = 0 := by
    ext k
    have heval := congrArg (fun f : H ↦ f (lam k)) hc
    change ∑ j : Fin n, RKHS.scalarKer H (lam j) (lam k) * c j = 0
    have hsum : (∑ j : Fin n, c j • RKHS.scalarKer H (lam j)) (lam k) =
        ∑ j : Fin n, RKHS.scalarKer H (lam j) (lam k) * c j := by
      change (RKHS.coeCLM ℝ (∑ j : Fin n, c j • RKHS.scalarKer H (lam j))) (lam k) = _
      simp [map_sum, map_smul, mul_comm]
    rw [← hsum, heval, RKHS.coe_zero, Pi.zero_apply]
  have hc0 : c = 0 := by
    have hinv := congrArg (fun v ↦ K⁻¹ *ᵥ v) hmul
    rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul K hKunit, Matrix.one_mulVec,
      Matrix.mulVec_zero] at hinv
  exact fun i ↦ congrFun hc0 i

/-- Lower-triangular kernel-slice expansion of `realGmtFun` (`thm:haar`):
`\varphi_k = \sum_{j \le k} a_{k,j} \xi_{\lambda_j}` with `a_{k,k} \ne 0`. -/
theorem realGmtFun_eq_lowerTriangular_sum (hpos : IsTotalPosKernel H Ω) {n : ℕ} [NeZero n]
    {lam : Fin n → ↥Ω} (hlam : StrictMono lam) :
    ∃ A : Matrix (Fin n) (Fin n) ℝ,
      A.IsLowerTriangular ∧ (∀ k : Fin n, A k k ≠ 0) ∧
        ∀ k : Fin n, realGmtFun H lam k = ∑ j : Fin n, A k j • RKHS.scalarKer H (lam j) := by
  let b : Fin n → H := fun j ↦ RKHS.scalarKer H (lam j)
  have hli : LinearIndependent ℝ b := real_scalarKer_linearIndependent_of_totalPos hpos hlam
  have hcoeff : ∀ k : Fin n, ∃ row : Fin n → ℝ,
      (∀ j : Fin n, k < j → row j = 0) ∧ realGmtFun H lam k = ∑ j : Fin n, row j • b j := by
    intro k
    have hmem : realGmtFun H lam k ∈ Submodule.span ℝ (b '' Set.Iic k) := by
      rw [realGmtFun_def, gramSchmidtNormed]
      exact Submodule.smul_mem _ _ (gramSchmidt_mem_span ℝ b (le_refl k))
    rcases (Finsupp.mem_span_image_iff_linearCombination ℝ).mp hmem with ⟨l, hl_supp, hl_eq⟩
    refine ⟨l, fun j hkj ↦ (Finsupp.mem_supported' ℝ l).mp hl_supp j (not_le.mpr hkj), ?_⟩
    rw [← hl_eq, Finsupp.linearCombination_apply]
    exact Finsupp.sum_fintype l (fun i a ↦ a • b i) fun _ ↦ zero_smul _ _
  choose A hA_upper hA_eq using hcoeff
  refine ⟨Matrix.of A, fun k j hkj ↦ hA_upper k j (OrderDual.ofDual_lt_ofDual.mp hkj),
    fun k hk0 ↦ ?_, hA_eq⟩
  have hnorm1 : ⟪realGmtFun H lam k, realGmtFun H lam k⟫_ℝ = 1 := by
    rw [realGmtFun_def, real_inner_self_eq_norm_sq,
      (gramSchmidtNormed_orthonormal (𝕜 := ℝ) hli).1 k, one_pow]
  have hsum : ⟪realGmtFun H lam k, realGmtFun H lam k⟫_ℝ =
      ∑ j : Fin n, A k j * ⟪realGmtFun H lam k, b j⟫_ℝ := by
    nth_rw 2 [hA_eq k]
    rw [inner_sum]; simp_rw [inner_smul_right]
  have hzero : ∑ j : Fin n, A k j * ⟪realGmtFun H lam k, b j⟫_ℝ = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rcases lt_trichotomy j k with hjk | rfl | hkj
    · rw [realGmtFun_def, gramSchmidtNormed, inner_smul_left,
        gramSchmidt_inv_triangular ℝ b hjk, mul_zero, mul_zero]
    · rw [show A j j = 0 from hk0, zero_mul]
    · rw [hA_upper k j hkj, zero_mul]
  linarith

/-- Chebyshev–Haar nonvanishing property (`thm:haar`): no nonzero element of
`span {realGmtFun H lam k}` vanishes at `n` strictly increasing points `t : Fin n → ↥Ω`. -/
theorem realGmt_chebyshev_haar (hpos : IsTotalPosKernel H Ω) {n : ℕ} [NeZero n]
    {lam t : Fin n → ↥Ω} (hlam : StrictMono lam) (ht : StrictMono t)
    {h : H} (hh : h ∈ Submodule.span ℝ (Set.range (realGmtFun H lam)))
    (hvan : ∀ j : Fin n, h (t j) = 0) : h = 0 := by
  obtain ⟨A, hA_lower, hA_diag, hA_eq⟩ := realGmtFun_eq_lowerTriangular_sum hpos hlam
  let Xi : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ RKHS.scalarKer H (lam i) (t j)
  let Phi : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun k j ↦ realGmtFun H lam k (t j)
  have hPhi_eq : Phi = A * Xi := by
    ext k j
    rw [Matrix.mul_apply]
    change realGmtFun H lam k (t j) = ∑ i : Fin n, A k i * RKHS.scalarKer H (lam i) (t j)
    rw [hA_eq k]
    change (RKHS.coeCLM ℝ (∑ i : Fin n, A k i • RKHS.scalarKer H (lam i))) (t j) = _
    simp [map_sum, map_smul]
  have hXi_pos : 0 < Xi.det := by
    have hKpos := hpos n (Nat.pos_of_ne_zero (NeZero.ne n)) t lam ht hlam
    rwa [show (Matrix.of fun k j ↦ RKHS.scalarKer H (lam j) (t k)) = Xiᵀ from rfl,
      Matrix.det_transpose] at hKpos
  have hPhi_det : Phi.det ≠ 0 := by
    rw [hPhi_eq, Matrix.det_mul]
    exact mul_ne_zero (hA_lower.det_ne_zero_iff.mpr hA_diag) hXi_pos.ne'
  rw [Submodule.mem_span_range_iff_exists_fun] at hh
  obtain ⟨c, rfl⟩ := hh
  have hmul : Phiᵀ *ᵥ c = 0 := by
    ext j
    change ∑ k : Fin n, realGmtFun H lam k (t j) * c k = 0
    have hev : (∑ k : Fin n, c k • realGmtFun H lam k) (t j) =
        ∑ k : Fin n, realGmtFun H lam k (t j) * c k := by
      change (RKHS.coeCLM ℝ (∑ k : Fin n, c k • realGmtFun H lam k)) (t j) = _
      simp [map_sum, map_smul, mul_comm]
    rw [← hev, hvan j]
  have hunit : IsUnit (Phiᵀ).det := by rwa [Matrix.det_transpose, isUnit_iff_ne_zero]
  have hc0 : c = 0 := by
    have hinv := congrArg (fun v ↦ (Phiᵀ)⁻¹ *ᵥ v) hmul
    rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul (Phiᵀ) hunit, Matrix.one_mulVec,
      Matrix.mulVec_zero] at hinv
  simp [hc0]

private lemma gramSchmidt_castLE {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] {m n : ℕ} (hmn : m ≤ n) (f : Fin n → E) (i : Fin m) :
    gramSchmidt 𝕜 (fun j : Fin m ↦ f (j.castLE hmn)) i = gramSchmidt 𝕜 f (i.castLE hmn) := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    rw [gramSchmidt_def, gramSchmidt_def]
    congr 1
    have hmap : (Finset.Iio i).map (Fin.castLEEmb hmn) = Finset.Iio (i.castLE hmn) := by
      ext j'
      simp only [Finset.mem_map, Finset.mem_Iio, Fin.castLEEmb_apply, Fin.lt_def, Fin.val_castLE]
      exact ⟨fun ⟨_, hj, hj'⟩ ↦ hj' ▸ hj, fun hj' ↦ ⟨⟨j'.1, lt_trans hj' i.2⟩, hj', Fin.ext rfl⟩⟩
    rw [← hmap, Finset.sum_map]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Fin.castLEEmb_apply, ih j (Finset.mem_Iio.mp hj)]

private lemma gramSchmidtNormed_castLE {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] {m n : ℕ} (hmn : m ≤ n) (f : Fin n → E) (i : Fin m) :
    gramSchmidtNormed 𝕜 (fun j : Fin m ↦ f (j.castLE hmn)) i =
      gramSchmidtNormed 𝕜 f (i.castLE hmn) := by
  simp only [gramSchmidtNormed, gramSchmidt_castLE]

/-- Exact zero characterization (`thm:haar`): for `k : Fin n`, `(realGmtFun H lam k) t = 0` iff
`t = lam j` for some `j < k`. -/
theorem realGmt_only_zeros (hpos : IsTotalPosKernel H Ω) {n : ℕ} [NeZero n]
    {lam : Fin n → ↥Ω} (hlam : StrictMono lam) (k : Fin n) (t : ↥Ω) :
    realGmtFun H lam k t = 0 ↔ ∃ j : Fin n, j < k ∧ t = lam j := by
  constructor
  · intro ht
    by_contra hnot
    push Not at hnot
    let pts : Fin (k.1 + 1) → ↥Ω := fun i ↦
      if hi : i.1 < k.1 then lam ⟨i.1, hi.trans k.2⟩ else t
    have hpts_inj : Function.Injective pts := by
      intro i₁ i₂ heq
      by_cases h1 : i₁.1 < k.1 <;> by_cases h2 : i₂.1 < k.1
      · simp only [pts, h1, ↓reduceDIte, h2] at heq
        exact Fin.ext (congrArg (Fin.val : Fin n → ℕ) (hlam.injective heq))
      · simp only [pts, h1, ↓reduceDIte, h2] at heq
        exact absurd heq.symm (hnot ⟨i₁.1, h1.trans k.2⟩ h1)
      · simp only [pts, h1, ↓reduceDIte, h2] at heq
        exact absurd heq (hnot ⟨i₂.1, h2.trans k.2⟩ h2)
      · exact Fin.ext (by omega)
    let S : Finset ↥Ω := Finset.univ.image pts
    have hScard : S.card = k.1 + 1 := by
      rw [Finset.card_image_of_injective _ hpts_inj, Finset.card_fin]
    let tSorted : Fin (k.1 + 1) → ↥Ω := S.orderEmbOfFin hScard
    let lamPrefix : Fin (k.1 + 1) → ↥Ω := fun j ↦ lam (j.castLE (Nat.succ_le_of_lt k.2))
    have hlamPrefix_mono : StrictMono lamPrefix := fun _ _ hab ↦ hlam hab
    have hphi_eq : realGmtFun H lam k = realGmtFun H lamPrefix (Fin.last k.1) := by
      have hgs := gramSchmidtNormed_castLE (𝕜 := ℝ) (Nat.succ_le_of_lt k.2)
        (fun i : Fin n ↦ RKHS.scalarKer H (lam i)) (Fin.last k.1)
      have hcast : (Fin.last k.1).castLE (Nat.succ_le_of_lt k.2) = k := Fin.ext rfl
      rw [hcast] at hgs
      exact hgs.symm
    have hphi_mem : realGmtFun H lam k ∈ Submodule.span ℝ (Set.range (realGmtFun H lamPrefix)) := by
      rw [hphi_eq]; exact Submodule.subset_span ⟨Fin.last k.1, rfl⟩
    have hvan : ∀ m : Fin (k.1 + 1), realGmtFun H lam k (tSorted m) = 0 := by
      intro m
      rcases Finset.mem_image.mp (Finset.orderEmbOfFin_mem S hScard m) with ⟨i, _, hi_eq⟩
      change pts i = tSorted m at hi_eq
      rw [← hi_eq]
      by_cases hi : i.1 < k.1
      · simp only [pts, hi, ↓reduceDIte]
        rw [← RKHS.inner_scalarKer_left, inner_eq_zero_symm, realGmtFun_def, gramSchmidtNormed,
          inner_smul_left, gramSchmidt_inv_triangular ℝ _ (by simpa [Fin.lt_def]), mul_zero]
      · simp only [pts, hi, ↓reduceDIte, ht]
    have hphi_zero := realGmt_chebyshev_haar hpos hlamPrefix_mono
      (S.orderEmbOfFin hScard).strictMono hphi_mem hvan
    have hnorm := (gramSchmidtNormed_orthonormal (𝕜 := ℝ)
      (real_scalarKer_linearIndependent_of_totalPos hpos hlam)).1 k
    rw [← realGmtFun_def, hphi_zero, norm_zero] at hnorm
    norm_num at hnorm
  · rintro ⟨j, hjk, rfl⟩
    rw [← RKHS.inner_scalarKer_left, inner_eq_zero_symm, realGmtFun_def, gramSchmidtNormed,
      inner_smul_left, gramSchmidt_inv_triangular ℝ _ hjk, mul_zero]

end RealHaarLemmas

end RealChebyshevHaar

end Papers.arxiv_2610_28224
