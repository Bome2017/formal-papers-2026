module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Boumediene Hamzi, Houman Owhadi, Umesh Vaidya, "Kernel Methods for Some Transport Equations with
Application to Learning Kernels for the Approximation of Koopman Eigenfunctions: A Unified Approach
via Variational Methods, Green's Functions and the Method of Characteristics", arXiv:2603.06872
(2026-03-06, v1), https://arxiv.org/abs/2603.06872v1. Original paper copyright (c) 2026 Boumediene
Hamzi, Houman Owhadi, Umesh Vaidya, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5,
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements,
proofs, and formalization notes translated into Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Analysis.IntegralEquation.DegenerateKernel
public import PaperLib.Analysis.PositiveDefinite.Aronszajn
public import PaperLib.Analysis.PositiveDefinite.MercerTrace

import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Finite-Rank Mercer–Koopman Projection and Continuous RKHS Embedding

Formalization of the finite-rank Mercer–Koopman spectral projection and the continuous-kernel
RKHS-to-`L²` operator foundations for Section 3.2 of Boumediene Hamzi, Houman Owhadi, and Umesh
Vaidya, *Kernel Methods for Some Transport Equations with Application to Learning Kernels for the
Approximation of Koopman Eigenfunctions* (`arXiv:2603.06872v1`, lines 598–679), verified under
standard Lean axioms:

1. **Finite-rank Mercer–Koopman projection**: for an orthonormal family `φ : Fin m → Lp 𝕜 2 μ`,
   `T_K := ContinuousLinearMap.finiteRankPairingCLM (𝕜 := 𝕜) φ φ` acts `μ`-a.e. by integration
   against `degenerateScalarKernel`, fixes each mode `φ j`, coincides with the rank-`m` orthogonal
   projection onto `Submodule.span 𝕜 (Set.range φ)`, characterizes `T_K u = u` and `T_K u = 0`, has
   nonzero eigenvalues restricted to `{0, 1}`, and commutes with isometric Koopman composition
   operators on eigenmodes.
2. **Continuous RKHS embedding and integral-operator factorization**: on a compact metric space `X`
   with finite Borel measure `μ` and continuous positive-semidefinite kernel `K : C(X × X, ℝ)`, the
   Kolmogorov RKHS `Matrix.PosSemidef.KolmogorovSpace hK_mat` embeds continuously and injectively
   into `C(X, ℝ)` via `kolmogorovToContinuousMap` and into `Lp ℝ 2 μ` (for open-positive `μ`) via
   `rkhsToLp` with `‖rkhsToLp μ hK_mat‖ ≤ Real.sqrt (∫ x, K (x, x) ∂μ)`, factoring
   `hilbertSchmidtIntegralCLM` as `(rkhsToLp μ hK_mat) ∘L (rkhsToLp μ hK_mat).adjoint` and placing
   its range inside `(LinearMap.ker T_K)ᗮ`.

## Main declarations

- `Papers.arxiv_2603_06872.finiteRankPairingCLM_self_apply_basis`,
  `Papers.arxiv_2603_06872.finiteRankPairingCLM_self_comp_self`,
  `Papers.arxiv_2603_06872.range_finiteRankPairingCLM_self_eq_span`,
  `Papers.arxiv_2603_06872.finiteRankPairingCLM_self_eq_starProjection`,
  `Papers.arxiv_2603_06872.finrank_range_finiteRankPairingCLM_self`,
  `Papers.arxiv_2603_06872.finiteRankPairingCLM_self_apply_eq_self_iff`,
  `Papers.arxiv_2603_06872.finiteRankPairingCLM_self_apply_eq_zero_iff`,
  `Papers.arxiv_2603_06872.eigenvalue_eq_zero_or_one_of_finiteRankPairingCLM_self`,
  `Papers.arxiv_2603_06872.finiteRankPairingCLM_self_comm_isometry`,
  `Papers.arxiv_2603_06872.mercer_koopman_finiteRank_spectral`,
  `Papers.arxiv_2603_06872.finiteRankPairingCLM_self_comm_koopman`.
- `Papers.arxiv_2603_06872.posSemidef_of_forall_matrix_posSemidef`,
  `Papers.arxiv_2603_06872.kolmogorovToContinuousMap`,
  `Papers.arxiv_2603_06872.kolmogorovToContinuousMap_feature`,
  `Papers.arxiv_2603_06872.abs_kolmogorovToContinuousMap_le`,
  `Papers.arxiv_2603_06872.kolmogorovToContinuousMap_injective`,
  `Papers.arxiv_2603_06872.rkhsToLp`,
  `Papers.arxiv_2603_06872.rkhsToLp_kolmogorovFeature`,
  `Papers.arxiv_2603_06872.norm_rkhsToLp_apply_le`,
  `Papers.arxiv_2603_06872.norm_rkhsToLp_le`,
  `Papers.arxiv_2603_06872.rkhsToLp_injective`,
  `Papers.arxiv_2603_06872.rkhsToLp_comp_adjoint`,
  `Papers.arxiv_2603_06872.rkhsToLp_mem_orthogonal_ker_hilbertSchmidtIntegralCLM`.

## Source correspondence

Corresponds to `main_koopman.tex` (`arXiv:2603.06872v1`):
- Section 3.2 (`\label{lem:MercerKoopman}`, lines 598–615):
  `finiteRankPairingCLM_self_apply_basis`, `finiteRankPairingCLM_self_comp_self`,
  `range_finiteRankPairingCLM_self_eq_span`, `finiteRankPairingCLM_self_eq_starProjection`,
  `finrank_range_finiteRankPairingCLM_self`, `finiteRankPairingCLM_self_apply_eq_self_iff`,
  `finiteRankPairingCLM_self_apply_eq_zero_iff`,
  `eigenvalue_eq_zero_or_one_of_finiteRankPairingCLM_self`,
  `finiteRankPairingCLM_self_comm_isometry`, `mercer_koopman_finiteRank_spectral`,
  `finiteRankPairingCLM_self_comm_koopman`.
- Section 3.2 (`\label{thm:spectral-convergence}`, lines 619–679, RKHS-to-`L²` embedding and
  Hilbert–Schmidt factorization): `posSemidef_of_forall_matrix_posSemidef`,
  `kolmogorovToContinuousMap`, `rkhsToLp`, `norm_rkhsToLp_le`, `rkhsToLp_injective`,
  `rkhsToLp_comp_adjoint`, `rkhsToLp_mem_orthogonal_ker_hilbertSchmidtIntegralCLM`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2603_06872

open MeasureTheory Filter Finset Function Topology
open scoped ENNReal InnerProductSpace ComplexConjugate Matrix

/-! ### 1. Finite-Rank Mercer–Koopman Projection -/

section FiniteRankMercer

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Each vector `φ j` of an orthonormal family `φ : Fin m → H` is fixed by the symmetric
finite-rank pairing operator `ContinuousLinearMap.finiteRankPairingCLM (𝕜 := 𝕜) φ φ`. -/
theorem finiteRankPairingCLM_self_apply_basis {m : ℕ} {φ : Fin m → H}
    (hφ : Orthonormal 𝕜 φ) (j : Fin m) :
    ContinuousLinearMap.finiteRankPairingCLM (𝕜 := 𝕜) φ φ (φ j) = φ j := by
  rw [ContinuousLinearMap.finiteRankPairingCLM_apply]
  have hterm : ∀ i : Fin m, ⟪φ i, φ j⟫_𝕜 • φ i = if i = j then φ j else 0 := fun i ↦ by
    rw [orthonormal_iff_ite.mp hφ i j]
    split_ifs with hij
    · subst hij; exact one_smul 𝕜 (φ i)
    · exact zero_smul 𝕜 (φ i)
  simp [hterm]

/-- For an orthonormal family `φ : Fin m → H`, `finiteRankPairingCLM (𝕜 := 𝕜) φ φ` is idempotent.
-/
theorem finiteRankPairingCLM_self_comp_self {m : ℕ} {φ : Fin m → H} (hφ : Orthonormal 𝕜 φ) :
    ContinuousLinearMap.finiteRankPairingCLM (𝕜 := 𝕜) φ φ ∘L
        ContinuousLinearMap.finiteRankPairingCLM (𝕜 := 𝕜) φ φ =
      ContinuousLinearMap.finiteRankPairingCLM (𝕜 := 𝕜) φ φ := by
  ext u
  rw [ContinuousLinearMap.comp_apply]
  conv_lhs => arg 2; rw [ContinuousLinearMap.finiteRankPairingCLM_apply]
  rw [map_sum]
  refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans
    (ContinuousLinearMap.finiteRankPairingCLM_apply (𝕜 := 𝕜) φ φ u).symm
  rw [map_smul, finiteRankPairingCLM_self_apply_basis hφ i]

/-- For an orthonormal family `φ : Fin m → H`, the range of `finiteRankPairingCLM (𝕜 := 𝕜) φ φ`
equals `Submodule.span 𝕜 (Set.range φ)`. -/
theorem range_finiteRankPairingCLM_self_eq_span {m : ℕ} {φ : Fin m → H} (hφ : Orthonormal 𝕜 φ) :
    LinearMap.range
        ((ContinuousLinearMap.finiteRankPairingCLM (𝕜 := 𝕜) φ φ : H →L[𝕜] H) : H →ₗ[𝕜] H) =
      Submodule.span 𝕜 (Set.range φ) := by
  refine le_antisymm (ContinuousLinearMap.range_finiteRankPairingCLM_le_span φ φ)
    (Submodule.span_le.mpr ?_)
  rintro _ ⟨j, rfl⟩; exact ⟨φ j, finiteRankPairingCLM_self_apply_basis hφ j⟩

/-- On an inner product space `H`, for an orthonormal family `φ : Fin m → H`,
`finiteRankPairingCLM (𝕜 := 𝕜) φ φ` coincides pointwise with the orthogonal projection onto
`Submodule.span 𝕜 (Set.range φ)`. -/
theorem finiteRankPairingCLM_self_eq_starProjection {m : ℕ} {φ : Fin m → H}
    (hφ : Orthonormal 𝕜 φ) (u : H) :
    have : FiniteDimensional 𝕜 (Submodule.span 𝕜 (Set.range φ)) :=
      FiniteDimensional.span_of_finite 𝕜 (Set.finite_range φ)
    have : CompleteSpace (Submodule.span 𝕜 (Set.range φ)) := FiniteDimensional.completeSpace 𝕜 _
    ContinuousLinearMap.finiteRankPairingCLM (𝕜 := 𝕜) φ φ u =
      (Submodule.span 𝕜 (Set.range φ)).starProjection u := by
  intro _ _
  set S : Submodule 𝕜 H := Submodule.span 𝕜 (Set.range φ)
  let T := ContinuousLinearMap.finiteRankPairingCLM (𝕜 := 𝕜) φ φ
  have hTu_mem : T u ∈ S := by
    change T u ∈ Submodule.span 𝕜 (Set.range φ)
    rw [← range_finiteRankPairingCLM_self_eq_span hφ]; exact ⟨u, rfl⟩
  have hsub_orth : u - T u ∈ Sᗮ := by
    rw [Submodule.mem_orthogonal]; intro w hw
    have hw_fix : T w = w := by
      change w ∈ Submodule.span 𝕜 (Set.range φ) at hw
      rw [← range_finiteRankPairingCLM_self_eq_span hφ] at hw
      obtain ⟨v, rfl⟩ := hw; exact DFunLike.congr_fun (finiteRankPairingCLM_self_comp_self hφ) v
    rw [inner_sub_right, ← ContinuousLinearMap.inner_finiteRankPairingCLM_left φ φ w u,
      hw_fix, sub_self]
  symm; conv_lhs => rw [(add_sub_cancel (T u) u).symm]
  rw [map_add, S.starProjection_eq_self_iff.mpr hTu_mem,
    (Submodule.starProjection_apply_eq_zero_iff S).mpr hsub_orth, add_zero]

/-- For an orthonormal family `φ : Fin m → H`, the range of `finiteRankPairingCLM (𝕜 := 𝕜) φ φ`
has `𝕜`-dimension `m`. -/
theorem finrank_range_finiteRankPairingCLM_self {m : ℕ} {φ : Fin m → H} (hφ : Orthonormal 𝕜 φ) :
    Module.finrank 𝕜 (LinearMap.range
        ((ContinuousLinearMap.finiteRankPairingCLM (𝕜 := 𝕜) φ φ : H →L[𝕜] H) : H →ₗ[𝕜] H)) =
      m := by
  rw [range_finiteRankPairingCLM_self_eq_span hφ, finrank_span_eq_card hφ.linearIndependent,
    Fintype.card_fin]

/-- Exact fixed-point and `1`-eigenspace characterization for `finiteRankPairingCLM (𝕜 := 𝕜) φ φ`
when `φ : Fin m → H` is orthonormal: `T_K u = u ↔ u ∈ Submodule.span 𝕜 (Set.range φ)`. -/
theorem finiteRankPairingCLM_self_apply_eq_self_iff {m : ℕ} {φ : Fin m → H}
    (hφ : Orthonormal 𝕜 φ) (u : H) :
    ContinuousLinearMap.finiteRankPairingCLM (𝕜 := 𝕜) φ φ u = u ↔
      u ∈ Submodule.span 𝕜 (Set.range φ) := by
  rw [← range_finiteRankPairingCLM_self_eq_span hφ]
  exact ⟨fun hu ↦ ⟨u, hu⟩, fun ⟨v, hv⟩ ↦ by
    rw [← hv]; exact DFunLike.congr_fun (finiteRankPairingCLM_self_comp_self hφ) v⟩

/-- Exact kernel and `0`-eigenspace characterization for `finiteRankPairingCLM (𝕜 := 𝕜) φ φ` when
`φ : Fin m → H` is orthonormal: `T_K u = 0 ↔ u ∈ (Submodule.span 𝕜 (Set.range φ))ᗮ`. -/
theorem finiteRankPairingCLM_self_apply_eq_zero_iff {m : ℕ} {φ : Fin m → H}
    (hφ : Orthonormal 𝕜 φ) (u : H) :
    ContinuousLinearMap.finiteRankPairingCLM (𝕜 := 𝕜) φ φ u = 0 ↔
      u ∈ (Submodule.span 𝕜 (Set.range φ))ᗮ := by
  constructor
  · intro hu; rw [Submodule.mem_orthogonal]; intro w hw
    have hw_fix := (finiteRankPairingCLM_self_apply_eq_self_iff hφ w).mpr hw
    calc ⟪w, u⟫_𝕜 = ⟪ContinuousLinearMap.finiteRankPairingCLM (𝕜 := 𝕜) φ φ w, u⟫_𝕜 := by
          rw [hw_fix]
      _ = ⟪w, ContinuousLinearMap.finiteRankPairingCLM (𝕜 := 𝕜) φ φ u⟫_𝕜 :=
          ContinuousLinearMap.inner_finiteRankPairingCLM_left φ φ w u
      _ = 0 := by rw [hu, inner_zero_right]
  · intro hu; rw [ContinuousLinearMap.finiteRankPairingCLM_apply]
    exact Finset.sum_eq_zero fun i _ ↦ by
      rw [(Submodule.mem_orthogonal _ _).mp hu (φ i) (Submodule.subset_span ⟨i, rfl⟩), zero_smul]

/-- For an orthonormal family `φ : Fin m → H`, any eigenvalue of a nonzero eigenvector of
`finiteRankPairingCLM (𝕜 := 𝕜) φ φ` is either `0` or `1`. -/
theorem eigenvalue_eq_zero_or_one_of_finiteRankPairingCLM_self {m : ℕ} {φ : Fin m → H}
    (hφ : Orthonormal 𝕜 φ) {u : H} (hu : u ≠ 0) {c : 𝕜}
    (heig : ContinuousLinearMap.finiteRankPairingCLM (𝕜 := 𝕜) φ φ u = c • u) : c = 0 ∨ c = 1 := by
  have h2 : c • (c • u) = c • u := by
    calc c • (c • u) = ContinuousLinearMap.finiteRankPairingCLM (𝕜 := 𝕜) φ φ (c • u) := by
          rw [map_smul, heig]
      _ = (ContinuousLinearMap.finiteRankPairingCLM (𝕜 := 𝕜) φ φ ∘L
            ContinuousLinearMap.finiteRankPairingCLM (𝕜 := 𝕜) φ φ) u := by
          rw [ContinuousLinearMap.comp_apply, heig]
      _ = c • u := by rw [finiteRankPairingCLM_self_comp_self hφ, heig]
  rw [smul_smul, ← sub_eq_zero, ← sub_smul] at h2
  rcases smul_eq_zero.mp h2 with hc | hu0
  · rw [show c * c - c = c * (c - 1) by ring, mul_eq_zero, sub_eq_zero] at hc; exact hc
  · exact absurd hu0 hu

/-- Any linear isometry `U : H →ₗᵢ[𝕜] H` having an orthonormal family `φ : Fin m → H` as
eigenvectors commutes with `finiteRankPairingCLM (𝕜 := 𝕜) φ φ`. -/
theorem finiteRankPairingCLM_self_comm_isometry {m : ℕ} {φ : Fin m → H}
    (hφ : Orthonormal 𝕜 φ) (U : H →ₗᵢ[𝕜] H) (c : Fin m → 𝕜)
    (heig : ∀ j, U (φ j) = c j • φ j) (u : H) :
    U (ContinuousLinearMap.finiteRankPairingCLM (𝕜 := 𝕜) φ φ u) =
      ContinuousLinearMap.finiteRankPairingCLM (𝕜 := 𝕜) φ φ (U u) := by
  have hc_norm (j : Fin m) : ‖c j‖ = 1 := by
    have hnorm : ‖c j • φ j‖ = 1 := by rw [← heig j, U.norm_map, hφ.1 j]
    rwa [norm_smul, hφ.1 j, mul_one] at hnorm
  have hinner (j : Fin m) : ⟪φ j, U u⟫_𝕜 = c j * ⟪φ j, u⟫_𝕜 := by
    have hisom : ⟪U (φ j), U u⟫_𝕜 = ⟪φ j, u⟫_𝕜 := U.inner_map_map (φ j) u
    rw [heig j, inner_smul_left] at hisom
    have hmul := congrArg (c j * ·) hisom
    rw [← mul_assoc, RCLike.mul_conj, hc_norm j] at hmul
    simpa only [RCLike.ofReal_one, one_pow, one_mul] using hmul
  simp only [ContinuousLinearMap.finiteRankPairingCLM_apply, map_sum, map_smul, heig, hinner]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_comm, smul_smul, mul_comm (c j)]

end FiniteRankMercer

section MercerKoopmanL2

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- **Mercer–Koopman finite-rank spectral projection**:
for any orthonormal family `φ : Fin m → Lp 𝕜 2 μ`, the degenerate kernel
`K(x, y) = degenerateScalarKernel (fun j ↦ ⇑(φ j)) (fun j ↦ ⇑(φ j)) x y` and operator
`T_K = ContinuousLinearMap.finiteRankPairingCLM (𝕜 := 𝕜) φ φ` satisfy:
(a) `(T_K u) x = ∫ y, K x y * u y ∂μ` for `μ`-a.e. `x`,
(b) `T_K (φ j) = φ j` for every `j : Fin m`,
(c) `T_K` is the self-adjoint orthogonal projection onto `Submodule.span 𝕜 (Set.range φ)`,
(d) `Module.finrank 𝕜 (LinearMap.range (T_K : Lp 𝕜 2 μ →ₗ[𝕜] Lp 𝕜 2 μ)) = m`,
(e) `T_K u = u ↔ u ∈ Submodule.span 𝕜 (Set.range φ)` and
    `T_K u = 0 ↔ u ∈ (Submodule.span 𝕜 (Set.range φ))ᗮ`, and every nonzero eigenvector of `T_K`
    has eigenvalue `0` or `1`. -/
theorem mercer_koopman_finiteRank_spectral {𝕜 : Type*} [RCLike 𝕜] {m : ℕ} {φ : Fin m → Lp 𝕜 2 μ}
    (hφ : Orthonormal 𝕜 φ) :
    let T_K : Lp 𝕜 2 μ →L[𝕜] Lp 𝕜 2 μ := ContinuousLinearMap.finiteRankPairingCLM (𝕜 := 𝕜) φ φ
    let K : Ω → Ω → 𝕜 := degenerateScalarKernel (fun j ↦ ⇑(φ j)) (fun j ↦ ⇑(φ j))
    (∀ u : Lp 𝕜 2 μ, ⇑(T_K u) =ᵐ[μ] fun x ↦ ∫ y, K x y * u y ∂μ) ∧
      (∀ j : Fin m, T_K (φ j) = φ j) ∧
      (T_K ∘L T_K = T_K ∧ IsSelfAdjoint T_K ∧
        LinearMap.range (T_K : Lp 𝕜 2 μ →ₗ[𝕜] Lp 𝕜 2 μ) = Submodule.span 𝕜 (Set.range φ)) ∧
      Module.finrank 𝕜 (LinearMap.range (T_K : Lp 𝕜 2 μ →ₗ[𝕜] Lp 𝕜 2 μ)) = m ∧
      (∀ u : Lp 𝕜 2 μ, (T_K u = u ↔ u ∈ Submodule.span 𝕜 (Set.range φ)) ∧
        (T_K u = 0 ↔ u ∈ (Submodule.span 𝕜 (Set.range φ))ᗮ)) ∧
      (∀ u : Lp 𝕜 2 μ, u ≠ 0 → ∀ c : 𝕜, T_K u = c • u → c = 0 ∨ c = 1) := by
  intro T_K K
  refine ⟨fun u ↦ finiteRankPairingCLM_ae_eq_integral φ φ u,
    finiteRankPairingCLM_self_apply_basis hφ,
    ⟨finiteRankPairingCLM_self_comp_self hφ,
      ContinuousLinearMap.isSelfAdjoint_finiteRankPairingCLM_self φ,
      range_finiteRankPairingCLM_self_eq_span hφ⟩,
    finrank_range_finiteRankPairingCLM_self hφ,
    fun u ↦ ⟨finiteRankPairingCLM_self_apply_eq_self_iff hφ u,
      finiteRankPairingCLM_self_apply_eq_zero_iff hφ u⟩,
    fun u hu c heig ↦ eigenvalue_eq_zero_or_one_of_finiteRankPairingCLM_self hφ hu heig⟩

/-- When `φ : Fin m → Lp ℂ 2 μ` are orthonormal `L²` Koopman eigenfunctions of a
measure-preserving map `T : Ω → Ω`, the finite-rank Mercer operator
`ContinuousLinearMap.finiteRankPairingCLM (𝕜 := ℂ) φ φ` commutes with the unitary Koopman
composition operator `Lp.compMeasurePreservingₗᵢ ℂ T hT`. -/
theorem finiteRankPairingCLM_self_comm_koopman {m : ℕ} {T : Ω → Ω}
    (hT : MeasurePreserving T μ μ) {φ : Fin m → Lp ℂ 2 μ} (hφ : Orthonormal ℂ φ)
    (c : Fin m → ℂ) (heig : ∀ j, Lp.compMeasurePreservingₗᵢ ℂ T hT (φ j) = c j • φ j)
    (u : Lp ℂ 2 μ) :
    Lp.compMeasurePreservingₗᵢ ℂ T hT
        (ContinuousLinearMap.finiteRankPairingCLM (𝕜 := ℂ) φ φ u) =
      ContinuousLinearMap.finiteRankPairingCLM (𝕜 := ℂ) φ φ
        (Lp.compMeasurePreservingₗᵢ ℂ T hT u) :=
  finiteRankPairingCLM_self_comm_isometry hφ (Lp.compMeasurePreservingₗᵢ ℂ T hT) c heig u

end MercerKoopmanL2

/-! ### 2. Continuous RKHS Embedding and Integral-Operator Factorization -/

section PosSemidefHelpers

private theorem norm_kolmogorovFeature_eq_sqrt {X : Type*} {K : X → X → ℝ}
    (hK_mat : Matrix.PosSemidef K) (y : X) :
    ‖Matrix.PosSemidef.kolmogorovFeature hK_mat y‖ = Real.sqrt (K y y) := by
  have hsq := Matrix.PosSemidef.norm_kolmogorovFeature_sq hK_mat y
  rw [RCLike.re_to_real] at hsq; rw [← Real.sqrt_sq (norm_nonneg _), hsq]

private theorem diag_nonneg_of_posSemidef {X : Type*} {K : X → X → ℝ}
    (hK_mat : Matrix.PosSemidef K) (y : X) : 0 ≤ K y y := by
  have hsq : ‖Matrix.PosSemidef.kolmogorovFeature hK_mat y‖ ^ 2 = K y y := by simp
  rw [← hsq]; exact sq_nonneg _

private theorem symm_of_posSemidef {X : Type*} {K : X → X → ℝ}
    (hK_mat : Matrix.PosSemidef K) (x y : X) : K x y = K y x := by
  simpa [Matrix.conjTranspose_apply, Matrix.of_apply] using hK_mat.isHermitian.apply y x

/-- Finite-matrix positive semidefiniteness for a continuous real kernel `K : C(X × X, ℝ)` implies
infinite-matrix positive semidefiniteness `Matrix.PosSemidef (fun x y : X ↦ K (x, y))`. -/
theorem posSemidef_of_forall_matrix_posSemidef {X : Type*} [TopologicalSpace X] {K : C(X × X, ℝ)}
    (hK_psd : ∀ (n : ℕ) (x : Fin n → X), (Matrix.of fun i j ↦ K (x i, x j)).PosSemidef) :
    Matrix.PosSemidef fun x y : X ↦ K (x, y) := by
  classical
  have hsymm (x y : X) : K (x, y) = K (y, x) := by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun (hK_psd 2 ![x, y]).1 1) 0
  refine TauCeti.posSemidef_of_support_posSemidef (fun x y ↦ K (x, y)) ?_ fun v ↦ ?_
  · ext x y; simpa [Matrix.conjTranspose_apply, Matrix.of_apply] using hsymm y x
  · let e : v.support ≃ Fin (Fintype.card v.support) := Fintype.equivFin v.support
    have heq : (Matrix.of fun i j : v.support ↦ K ((i : X), (j : X))) =
        (Matrix.of fun i j ↦ K ((e.symm i : X), (e.symm j : X))).submatrix e e := by ext i j; simp
    rw [heq]; exact (hK_psd (Fintype.card v.support) fun k ↦ (e.symm k : X)).submatrix e

end PosSemidefHelpers

section ContinuousRKHS

variable {X : Type*} [MetricSpace X] [CompactSpace X]

private def kernelSectionCM (K : C(X × X, ℝ)) (x : X) : C(X, ℝ) :=
  ⟨fun y ↦ K (x, y), K.continuous.comp (continuous_const.prodMk continuous_id)⟩

private def kernelDiagCM (K : C(X × X, ℝ)) : C(X, ℝ) :=
  ⟨fun x ↦ K (x, x), K.continuous.comp (continuous_id.prodMk continuous_id)⟩

/-- Continuous linear evaluation map sending an element `f` of the Kolmogorov space
`Matrix.PosSemidef.KolmogorovSpace hK_mat` to the continuous function
`y ↦ ⟪Matrix.PosSemidef.kolmogorovFeature hK_mat y, f⟫_ℝ` in `C(X, ℝ)`. -/
def kolmogorovToContinuousMap {K : C(X × X, ℝ)}
    (hK_mat : Matrix.PosSemidef fun x y : X ↦ K (x, y)) :
    Matrix.PosSemidef.KolmogorovSpace hK_mat →L[ℝ] C(X, ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨fun y ↦ ⟪Matrix.PosSemidef.kolmogorovFeature hK_mat y, f⟫_ℝ,
        (Matrix.PosSemidef.continuous_kolmogorovFeature hK_mat K.continuous).inner
          continuous_const⟩
      map_add' := fun f g ↦ by ext y; simp [inner_add_right]
      map_smul' := fun r f ↦ by ext y; simp [real_inner_smul_right] }
    (Real.sqrt ‖kernelDiagCM K‖)
    fun f ↦ ContinuousMap.norm_le _ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg f)) |>.mpr
      fun y ↦ by
        have hy_le : K (y, y) ≤ ‖kernelDiagCM K‖ := by
          simpa [Real.norm_eq_abs, abs_of_nonneg (diag_nonneg_of_posSemidef hK_mat y),
            kernelDiagCM] using (kernelDiagCM K).norm_coe_le_norm y
        calc ‖⟪Matrix.PosSemidef.kolmogorovFeature hK_mat y, f⟫_ℝ‖
            = |⟪Matrix.PosSemidef.kolmogorovFeature hK_mat y, f⟫_ℝ| := Real.norm_eq_abs _
          _ ≤ ‖Matrix.PosSemidef.kolmogorovFeature hK_mat y‖ * ‖f‖ := abs_real_inner_le_norm _ _
          _ = Real.sqrt (K (y, y)) * ‖f‖ := by rw [norm_kolmogorovFeature_eq_sqrt]
          _ ≤ Real.sqrt ‖kernelDiagCM K‖ * ‖f‖ :=
              mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hy_le) (norm_nonneg f)

/-- Unfolding formula for `kolmogorovToContinuousMap`. -/
theorem kolmogorovToContinuousMap_def {K : C(X × X, ℝ)}
    (hK_mat : Matrix.PosSemidef fun x y : X ↦ K (x, y))
    (f : Matrix.PosSemidef.KolmogorovSpace hK_mat) :
    kolmogorovToContinuousMap hK_mat f =
      ⟨fun y ↦ ⟪Matrix.PosSemidef.kolmogorovFeature hK_mat y, f⟫_ℝ,
        (Matrix.PosSemidef.continuous_kolmogorovFeature hK_mat K.continuous).inner
          continuous_const⟩ := by rfl

/-- Pointwise evaluation formula for `kolmogorovToContinuousMap`. -/
@[simp, grind =]
theorem kolmogorovToContinuousMap_apply {K : C(X × X, ℝ)}
    (hK_mat : Matrix.PosSemidef fun x y : X ↦ K (x, y))
    (f : Matrix.PosSemidef.KolmogorovSpace hK_mat) (y : X) :
    kolmogorovToContinuousMap hK_mat f y =
      ⟪Matrix.PosSemidef.kolmogorovFeature hK_mat y, f⟫_ℝ := by rfl

/-- On a canonical feature vector `kolmogorovFeature hK_mat x`,
`kolmogorovToContinuousMap` produces the continuous kernel section `y ↦ K (x, y)`. -/
theorem kolmogorovToContinuousMap_feature {K : C(X × X, ℝ)}
    (hK_mat : Matrix.PosSemidef fun x y : X ↦ K (x, y)) (x y : X) :
    kolmogorovToContinuousMap hK_mat (Matrix.PosSemidef.kolmogorovFeature hK_mat x) y =
      K (x, y) := by
  rw [kolmogorovToContinuousMap_apply, Matrix.PosSemidef.inner_kolmogorovFeature,
    symm_of_posSemidef hK_mat y x]

/-- Pointwise RKHS evaluation bound `|f(y)| ≤ ‖f‖ * √(K(y, y))` for `f` in the Kolmogorov
space `Matrix.PosSemidef.KolmogorovSpace hK_mat`. -/
theorem abs_kolmogorovToContinuousMap_le {K : C(X × X, ℝ)}
    (hK_mat : Matrix.PosSemidef fun x y : X ↦ K (x, y))
    (f : Matrix.PosSemidef.KolmogorovSpace hK_mat) (y : X) :
    |kolmogorovToContinuousMap hK_mat f y| ≤ ‖f‖ * Real.sqrt (K (y, y)) := by
  rw [kolmogorovToContinuousMap_apply]
  calc |⟪Matrix.PosSemidef.kolmogorovFeature hK_mat y, f⟫_ℝ|
      ≤ ‖Matrix.PosSemidef.kolmogorovFeature hK_mat y‖ * ‖f‖ := abs_real_inner_le_norm _ _
    _ = ‖f‖ * Real.sqrt (K (y, y)) := by rw [norm_kolmogorovFeature_eq_sqrt, mul_comm]

/-- `kolmogorovToContinuousMap` is injective because the canonical feature vectors have dense
linear span in `Matrix.PosSemidef.KolmogorovSpace hK_mat`. -/
theorem kolmogorovToContinuousMap_injective {K : C(X × X, ℝ)}
    (hK_mat : Matrix.PosSemidef fun x y : X ↦ K (x, y)) :
    Function.Injective (kolmogorovToContinuousMap hK_mat) := by
  refine (injective_iff_map_eq_zero _).2 fun f hf ↦ ?_
  have horth :
      f ∈ (Submodule.span ℝ (Set.range (Matrix.PosSemidef.kolmogorovFeature hK_mat)))ᗮ := by
    rw [Submodule.mem_orthogonal]; intro w hw
    induction hw using Submodule.span_induction with
    | mem _ hy =>
      obtain ⟨y, rfl⟩ := hy
      simpa only [kolmogorovToContinuousMap_apply, ContinuousMap.zero_apply] using
        DFunLike.congr_fun hf y
    | zero => simp
    | add _ _ _ _ h₁ h₂ => simp [inner_add_left, h₁, h₂]
    | smul _ _ _ h => simp [inner_smul_left, h]
  have hbot : (Submodule.span ℝ
      (Set.range (Matrix.PosSemidef.kolmogorovFeature hK_mat)))ᗮ = ⊥ := by
    rw [← Submodule.orthogonal_closure,
      Matrix.PosSemidef.kolmogorovFeature_dense hK_mat, Submodule.top_orthogonal_eq_bot]
  rw [hbot, Submodule.mem_bot] at horth; exact horth

end ContinuousRKHS

section RKHSToLp

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [IsFiniteMeasure μ]

/-- Continuous linear embedding `rkhsToLp : H_K →L[ℝ] Lp ℝ 2 μ` from the Kolmogorov RKHS
`Matrix.PosSemidef.KolmogorovSpace hK_mat` into `Lp ℝ 2 μ`. -/
def rkhsToLp {K : C(X × X, ℝ)} (hK_mat : Matrix.PosSemidef fun x y : X ↦ K (x, y)) :
    Matrix.PosSemidef.KolmogorovSpace hK_mat →L[ℝ] Lp ℝ 2 μ :=
  (ContinuousMap.toLp 2 μ ℝ).comp (kolmogorovToContinuousMap hK_mat)

/-- Unfolding formula for `rkhsToLp`. -/
theorem rkhsToLp_def {K : C(X × X, ℝ)} (hK_mat : Matrix.PosSemidef fun x y : X ↦ K (x, y)) :
    rkhsToLp μ hK_mat = (ContinuousMap.toLp 2 μ ℝ).comp (kolmogorovToContinuousMap hK_mat) := by
  rfl

/-- Applying `rkhsToLp` sends `f` to `(kolmogorovToContinuousMap hK_mat f).toLp 2 μ ℝ`. -/
@[simp, grind =]
theorem rkhsToLp_apply {K : C(X × X, ℝ)} (hK_mat : Matrix.PosSemidef fun x y : X ↦ K (x, y))
    (f : Matrix.PosSemidef.KolmogorovSpace hK_mat) :
    rkhsToLp μ hK_mat f = (kolmogorovToContinuousMap hK_mat f).toLp 2 μ ℝ := by rfl

/-- On a canonical feature vector `kolmogorovFeature hK_mat x`, `rkhsToLp` yields the `L²` class
of the continuous kernel section `y ↦ K (x, y)`. -/
theorem rkhsToLp_kolmogorovFeature {K : C(X × X, ℝ)}
    (hK_mat : Matrix.PosSemidef fun x y : X ↦ K (x, y)) (x : X) :
    rkhsToLp μ hK_mat (Matrix.PosSemidef.kolmogorovFeature hK_mat x) =
      (⟨fun y ↦ K (x, y),
        K.continuous.comp (continuous_const.prodMk continuous_id)⟩ : C(X, ℝ)).toLp 2 μ ℝ := by
  rw [rkhsToLp_apply]; congr 1; ext y; exact kolmogorovToContinuousMap_feature hK_mat x y

/-- `L²` norm estimate `‖rkhsToLp μ hK_mat f‖ ≤ Real.sqrt (∫ x, K (x, x) ∂μ) * ‖f‖` derived
from the pointwise RKHS bound `|f y| ≤ ‖f‖ * √(K (y, y))`. -/
theorem norm_rkhsToLp_apply_le {K : C(X × X, ℝ)}
    (hK_mat : Matrix.PosSemidef fun x y : X ↦ K (x, y))
    (f : Matrix.PosSemidef.KolmogorovSpace hK_mat) :
    ‖rkhsToLp μ hK_mat f‖ ≤ Real.sqrt (∫ x, K (x, x) ∂μ) * ‖f‖ := by
  let g : C(X, ℝ) := kolmogorovToContinuousMap hK_mat f
  have hg_sq : Integrable (fun y : X ↦ (g y) ^ 2) μ :=
    (g.continuous.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hdiag : Integrable (fun y : X ↦ K (y, y)) μ :=
    (kernelDiagCM K).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hnorm_sq : ‖rkhsToLp μ hK_mat f‖ ^ 2 = ∫ y, (g y) ^ 2 ∂μ := by
    rw [rkhsToLp_apply, ← real_inner_self_eq_norm_sq, L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [g.coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℝ)] with y hy
    rw [hy, RCLike.inner_apply, conj_trivial, sq]
  have hint_le : ‖rkhsToLp μ hK_mat f‖ ^ 2 ≤ ‖f‖ ^ 2 * ∫ x, K (x, x) ∂μ := by
    rw [hnorm_sq, ← integral_const_mul]
    refine integral_mono hg_sq (hdiag.const_mul _) fun y ↦ ?_
    have hsq := pow_le_pow_left₀ (abs_nonneg (g y)) (abs_kolmogorovToContinuousMap_le hK_mat f y) 2
    rwa [sq_abs, mul_pow, Real.sq_sqrt (diag_nonneg_of_posSemidef hK_mat y)] at hsq
  calc ‖rkhsToLp μ hK_mat f‖ = Real.sqrt (‖rkhsToLp μ hK_mat f‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (‖f‖ ^ 2 * ∫ x, K (x, x) ∂μ) := Real.sqrt_le_sqrt hint_le
    _ = Real.sqrt (∫ x, K (x, x) ∂μ) * ‖f‖ := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg f), mul_comm]

/-- Operator-norm bound `‖rkhsToLp μ hK_mat‖ ≤ Real.sqrt (∫ x, K (x, x) ∂μ)`. -/
theorem norm_rkhsToLp_le {K : C(X × X, ℝ)} (hK_mat : Matrix.PosSemidef fun x y : X ↦ K (x, y)) :
    ‖rkhsToLp μ hK_mat‖ ≤ Real.sqrt (∫ x, K (x, x) ∂μ) :=
  ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) (norm_rkhsToLp_apply_le μ hK_mat)

/-- When `μ` is open-positive, `rkhsToLp μ hK_mat` is injective. -/
theorem rkhsToLp_injective [μ.IsOpenPosMeasure] {K : C(X × X, ℝ)}
    (hK_mat : Matrix.PosSemidef fun x y : X ↦ K (x, y)) : Function.Injective (rkhsToLp μ hK_mat) :=
  (ContinuousMap.toLp_injective μ).comp (kolmogorovToContinuousMap_injective hK_mat)

/-- Factorization of the Hilbert–Schmidt integral operator through the RKHS-to-`L²` embedding:
`(rkhsToLp μ hK_mat) ∘L (rkhsToLp μ hK_mat).adjoint =
  hilbertSchmidtIntegralCLM (K.toLp 2 (μ.prod μ) ℝ)`. -/
theorem rkhsToLp_comp_adjoint {K : C(X × X, ℝ)}
    (hK_mat : Matrix.PosSemidef fun x y : X ↦ K (x, y)) :
    (rkhsToLp μ hK_mat) ∘L (rkhsToLp μ hK_mat).adjoint =
      hilbertSchmidtIntegralCLM (K.toLp 2 (μ.prod μ) ℝ) := by
  ext1 u; symm; rw [ContinuousLinearMap.comp_apply, hilbertSchmidtIntegralCLM_eq_iff]
  have hadj (x : X) :
      kolmogorovToContinuousMap hK_mat ((rkhsToLp μ hK_mat).adjoint u) x =
        ∫ y, K (x, y) * u y ∂μ := by
    rw [kolmogorovToContinuousMap_apply, ContinuousLinearMap.adjoint_inner_right,
      rkhsToLp_kolmogorovFeature, L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [(kernelSectionCM K x).coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℝ)] with y hy
    change ⟪((kernelSectionCM K x).toLp 2 μ ℝ) y, u y⟫_ℝ = K (x, y) * u y
    rw [hy]; simp only [kernelSectionCM, ContinuousMap.coe_mk, RCLike.inner_apply, conj_trivial,
      mul_comm]
  filter_upwards [Measure.ae_ae_of_ae_prod (K.coeFn_toLp (p := 2) (μ := μ.prod μ) (𝕜 := ℝ)),
    (kolmogorovToContinuousMap hK_mat ((rkhsToLp μ hK_mat).adjoint u)).coeFn_toLp
      (p := 2) (μ := μ) (𝕜 := ℝ)] with x hxK hxf
  have h1 : (∫ y, (K.toLp 2 (μ.prod μ) ℝ) (x, y) * u y ∂μ) = ∫ y, K (x, y) * u y ∂μ := by
    refine integral_congr_ae ?_; filter_upwards [hxK] with y hy; rw [hy]
  rw [h1, ← hadj x, ← rkhsToLp_apply] at *; exact hxf.symm

/-- For an open-positive measure `μ`, the image of `rkhsToLp μ hK_mat` is orthogonal to
`LinearMap.ker (hilbertSchmidtIntegralCLM (K.toLp 2 (μ.prod μ) ℝ))`. -/
theorem rkhsToLp_mem_orthogonal_ker_hilbertSchmidtIntegralCLM [μ.IsOpenPosMeasure]
    {K : C(X × X, ℝ)} (hK_mat : Matrix.PosSemidef fun x y : X ↦ K (x, y))
    (f : Matrix.PosSemidef.KolmogorovSpace hK_mat) :
    rkhsToLp μ hK_mat f ∈ (LinearMap.ker ((hilbertSchmidtIntegralCLM (K.toLp 2 (μ.prod μ) ℝ) :
        Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) : Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 μ))ᗮ := by
  rw [Submodule.mem_orthogonal]; intro u hu; rw [LinearMap.mem_ker] at hu
  have hTu : hilbertSchmidtIntegralCLM (K.toLp 2 (μ.prod μ) ℝ) u = 0 := hu
  rw [← rkhsToLp_comp_adjoint μ hK_mat, ContinuousLinearMap.comp_apply] at hTu
  have hadj0 : (rkhsToLp μ hK_mat).adjoint u = 0 :=
    rkhsToLp_injective μ hK_mat (hTu.trans (map_zero _).symm)
  rw [real_inner_comm, ← ContinuousLinearMap.adjoint_inner_right, hadj0, inner_zero_right]

end RKHSToLp

end Papers.arxiv_2603_06872
end
