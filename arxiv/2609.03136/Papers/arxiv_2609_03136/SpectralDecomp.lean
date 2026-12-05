/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amadou Cissé, "Structural Compatibility and
   Uniform Stability of Temporally Degenerate Parabolic Systems", arXiv:2609.03136 (v1),
   https://arxiv.org/abs/2609.03136. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TauCeti.Analysis.InnerProductSpace.HilbertBasis.FiniteSection.Basic
public import TauCeti.Analysis.InnerProductSpace.Positive.SquareRoot
public import Papers.arxiv_2609_03136.Defs

import Mathlib.Analysis.InnerProductSpace.Spectrum
import TauCeti.Analysis.InnerProductSpace.Spectrum

/-!
# Critical–Residual Spectral Decomposition and Lyapunov Quantities

Spectral critical/residual subspaces `X_c`, `X_s`, orthogonal projections `P_N`, `Q_N`, block
operators `G_{cc}(d)`, `G_{cs}`, `G_{sc}`, residual dissipation margin `μ_s`, positive-definite
critical Lyapunov weight `P`, weighted spillover constants `γ_{cs}`, `γ_{sc}`, and the common
quadratic LMI condition for Amadou Cissé, *Structural Compatibility and Uniform Stability of
Temporally Degenerate Parabolic Systems* (`arXiv:2609.03136v1`).

## Main declarations

* `Papers.arxiv_2609_03136.criticalSubspace`, `Papers.arxiv_2609_03136.residualSubspace`,
  `Papers.arxiv_2609_03136.criticalProj`, `Papers.arxiv_2609_03136.residualProj`
* `Papers.arxiv_2609_03136.criticalPrincipalOp`, `Papers.arxiv_2609_03136.blockGcc`,
  `Papers.arxiv_2609_03136.blockGcs`, `Papers.arxiv_2609_03136.blockGsc`
* `Papers.arxiv_2609_03136.residualAntidissip`, `Papers.arxiv_2609_03136.residualMargin`,
  `Papers.arxiv_2609_03136.IsCriticalWeight`, `Papers.arxiv_2609_03136.criticalWeightSqrt`,
  `Papers.arxiv_2609_03136.criticalWeightInvSqrt`, `Papers.arxiv_2609_03136.criticalWeightInv`,
  `Papers.arxiv_2609_03136.weightedGammaCS`, `Papers.arxiv_2609_03136.weightedGammaSC`,
  `Papers.arxiv_2609_03136.SatisfiesCriticalLMI`

## Source correspondence

Corresponds to `sn-article.tex` (`arXiv:2609.03136v1`):
, , ,
, , ,
, , and .

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_03136

open Filter Module Submodule Topology
open scoped InnerProductSpace LinearPMap

section CriticalResidual

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- The finite-dimensional critical subspace `X_c = span {b 0, ..., b (N - 1)}`
(; `0`-indexed `b i` corresponds to `\phi_{i+1}`). -/
def criticalSubspace (b : HilbertBasis ℕ ℝ X) (N : ℕ) : Submodule ℝ X :=
  Submodule.span ℝ (Set.range fun i : Fin N ↦ b i)

theorem criticalSubspace_def (b : HilbertBasis ℕ ℝ X) (N : ℕ) :
    criticalSubspace b N = Submodule.span ℝ (Set.range fun i : Fin N ↦ b i) := by rfl

/-- The critical subspace `criticalSubspace b N` is finite-dimensional. -/
instance instFiniteDimensionalCriticalSubspace (b : HilbertBasis ℕ ℝ X) (N : ℕ) :
    FiniteDimensional ℝ (criticalSubspace b N) :=
  FiniteDimensional.span_of_finite ℝ (Set.finite_range _)

/-- The critical subspace `criticalSubspace b N` is complete. -/
instance instCompleteSpaceCriticalSubspace (b : HilbertBasis ℕ ℝ X) (N : ℕ) :
    CompleteSpace (criticalSubspace b N) :=
  FiniteDimensional.completeSpace ℝ (criticalSubspace b N)

/-- The critical subspace `criticalSubspace b N` admits an orthogonal projection. -/
instance instHasOrthogonalProjectionCriticalSubspace (b : HilbertBasis ℕ ℝ X) (N : ℕ) :
    (criticalSubspace b N).HasOrthogonalProjection :=
  Submodule.HasOrthogonalProjection.ofCompleteSpace (criticalSubspace b N)

/-- The residual subspace `X_s = X_cᗮ`. -/
def residualSubspace (b : HilbertBasis ℕ ℝ X) (N : ℕ) : Submodule ℝ X :=
  (criticalSubspace b N)ᗮ

theorem residualSubspace_def (b : HilbertBasis ℕ ℝ X) (N : ℕ) :
    residualSubspace b N = (criticalSubspace b N)ᗮ := by rfl

/-- The residual subspace `residualSubspace b N` admits an orthogonal projection. -/
instance instHasOrthogonalProjectionResidualSubspace (b : HilbertBasis ℕ ℝ X) (N : ℕ) :
    (residualSubspace b N).HasOrthogonalProjection := by
  rw [residualSubspace_def]; infer_instance

/-- The orthogonal projection `P_N : X →L[ℝ] X` onto the critical subspace `X_c`. -/
def criticalProj (b : HilbertBasis ℕ ℝ X) (N : ℕ) : X →L[ℝ] X :=
  (criticalSubspace b N).starProjection

theorem criticalProj_def (b : HilbertBasis ℕ ℝ X) (N : ℕ) :
    criticalProj b N = (criticalSubspace b N).starProjection := by rfl

/-- The orthogonal projection `Q_N = I - P_N : X →L[ℝ] X` onto the residual subspace `X_s`. -/
def residualProj (b : HilbertBasis ℕ ℝ X) (N : ℕ) : X →L[ℝ] X :=
  (residualSubspace b N).starProjection

theorem residualProj_def (b : HilbertBasis ℕ ℝ X) (N : ℕ) :
    residualProj b N = (residualSubspace b N).starProjection := by rfl

theorem residualProj_eq_id_sub (b : HilbertBasis ℕ ℝ X) (N : ℕ) :
    residualProj b N = ContinuousLinearMap.id ℝ X - criticalProj b N :=
  (criticalSubspace b N).starProjection_orthogonal

theorem basis_mem_criticalSubspace (b : HilbertBasis ℕ ℝ X) {N i : ℕ} (hi : i < N) :
    b i ∈ criticalSubspace b N :=
  Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩

theorem basis_mem_residualSubspace (b : HilbertBasis ℕ ℝ X) {N i : ℕ} (hi : N ≤ i) :
    b i ∈ residualSubspace b N := by
  rw [residualSubspace_def, Submodule.mem_orthogonal]
  intro u hu
  refine Submodule.span_induction ?_ (by simp)
    (fun x y _ _ hx hy ↦ by rw [inner_add_left, hx, hy, add_zero])
    (fun c x _ hx ↦ by rw [inner_smul_left, hx, mul_zero]) hu
  rintro _ ⟨j, rfl⟩
  exact b.orthonormal.2 (Nat.ne_of_lt (lt_of_lt_of_le j.isLt hi))

/-- For `1 ≤ N`, `criticalProj b N` coincides with `b.finiteProjection (N - 1)`. -/
theorem criticalProj_eq_finiteProjection [CompleteSpace X] (b : HilbertBasis ℕ ℝ X)
    {N : ℕ} (hN : 1 ≤ N) :
    criticalProj b N = b.finiteProjection (N - 1) := by
  ext x
  have hmem : b.finiteProjection (N - 1) x ∈ criticalSubspace b N := by
    rw [HilbertBasis.finiteProjection_apply]
    refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
    exact basis_mem_criticalSubspace b (by omega)
  have horth : ∀ w ∈ criticalSubspace b N, ⟪x - b.finiteProjection (N - 1) x, w⟫_ℝ = 0 := by
    intro w hw
    refine Submodule.span_induction ?_ (by simp)
      (fun u v _ _ hu hv ↦ by rw [inner_add_right, hu, hv, add_zero])
      (fun c u _ hu ↦ by rw [inner_smul_right, hu, mul_zero]) hw
    rintro _ ⟨j, rfl⟩
    have hj : (j : ℕ) < N - 1 + 1 := by omega
    rw [real_inner_comm, ← b.repr_apply_apply, map_sub, lp.coeFn_sub, Pi.sub_apply,
      b.repr_finiteProjection]
    simp only [hj, ↓reduceIte, sub_self]
  exact Submodule.eq_starProjection_of_mem_of_inner_eq_zero hmem horth

theorem criticalProj_apply_mem (b : HilbertBasis ℕ ℝ X) (N : ℕ) (x : X) :
    criticalProj b N x ∈ criticalSubspace b N :=
  Submodule.starProjection_apply_mem _ x

theorem residualProj_apply_mem (b : HilbertBasis ℕ ℝ X) (N : ℕ) (x : X) :
    residualProj b N x ∈ residualSubspace b N :=
  Submodule.starProjection_apply_mem _ x

theorem criticalProj_add_residualProj (b : HilbertBasis ℕ ℝ X) (N : ℕ) (x : X) :
    criticalProj b N x + residualProj b N x = x := by
  rw [residualProj_eq_id_sub, sub_apply, ContinuousLinearMap.id_apply]
  abel

theorem inner_criticalProj_residualProj (b : HilbertBasis ℕ ℝ X) (N : ℕ)
    (x y : X) :
    ⟪criticalProj b N x, residualProj b N y⟫_ℝ = 0 :=
  (Submodule.mem_orthogonal _ _).mp (residualProj_apply_mem b N y) _ (criticalProj_apply_mem b N x)

theorem norm_sq_eq_critical_add_residual (b : HilbertBasis ℕ ℝ X) (N : ℕ)
    (x : X) :
    ‖x‖ ^ 2 = ‖criticalProj b N x‖ ^ 2 + ‖residualProj b N x‖ ^ 2 := by
  have h1 : x = criticalProj b N x + residualProj b N x :=
    (criticalProj_add_residualProj b N x).symm
  conv_lhs => rw [h1]
  rw [norm_add_sq_real, inner_criticalProj_residualProj, mul_zero, add_zero]

/-- The bounded critical restriction `A_{0,c} : X_c →L[ℝ] X_c` acting on `b i` (`i < N`) as
multiplication by `lam i`. -/
def criticalPrincipalOp (b : HilbertBasis ℕ ℝ X) (lam : ℕ → ℝ) (N : ℕ) :
    criticalSubspace b N →L[ℝ] criticalSubspace b N :=
  ({ toFun := fun (x : criticalSubspace b N) ↦
      ∑ i : Fin N, (lam i * ⟪b i, (x : X)⟫_ℝ) •
        (⟨b i, basis_mem_criticalSubspace b i.isLt⟩ : criticalSubspace b N)
     map_add' := fun x y ↦ by
       simp only [Submodule.coe_add, inner_add_right, mul_add, add_smul, Finset.sum_add_distrib]
     map_smul' := fun c x ↦ by
       simp only [Submodule.coe_smul, inner_smul_right, RingHom.id_apply, Finset.smul_sum,
         smul_smul]
       refine Finset.sum_congr rfl fun i _ ↦ ?_
       ring_nf } : criticalSubspace b N →ₗ[ℝ] criticalSubspace b N).toContinuousLinearMap

theorem criticalPrincipalOp_apply (b : HilbertBasis ℕ ℝ X) (lam : ℕ → ℝ) (N : ℕ)
    (x : criticalSubspace b N) :
    (criticalPrincipalOp b lam N x : X) = ∑ i : Fin N, (lam i * ⟪b i, (x : X)⟫_ℝ) • b i := by
  rw [criticalPrincipalOp]
  simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
    Submodule.coe_sum, Submodule.coe_smul]

/-- `criticalPrincipalOp` agrees with `A₀` on `criticalSubspace b N` whenever `b` is an
eigenbasis of `A₀` with eigenvalues `lam`. -/
theorem criticalPrincipalOp_eq_apply [CompleteSpace X] {A₀ : X →ₗ.[ℝ] X}
    {b : HilbertBasis ℕ ℝ X} {lam : ℕ → ℝ}
    (hb : ∀ n, ∃ hn : b n ∈ A₀.domain, A₀ ⟨b n, hn⟩ = lam n • b n) (N : ℕ)
    (x : criticalSubspace b N) :
    ∃ hx : (x : X) ∈ A₀.domain, A₀ ⟨(x : X), hx⟩ = (criticalPrincipalOp b lam N x : X) := by
  have hrep : (x : X) = ∑ i : Fin N, ⟪b i, (x : X)⟫_ℝ • b i := by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · have hbot : criticalSubspace b 0 = ⊥ := by
        rw [criticalSubspace_def, Set.range_eq_empty, Submodule.span_empty]
      have hx0 : (x : X) = 0 := (Submodule.mem_bot ℝ).mp (hbot ▸ x.property)
      simp [hx0]
    · have hp : criticalProj b N (x : X) = (x : X) :=
        Submodule.starProjection_eq_self_iff.mpr x.property
      rw [criticalProj_eq_finiteProjection b hN, HilbertBasis.finiteProjection_apply] at hp
      have hcast : N - 1 + 1 = N := Nat.sub_add_cancel hN
      conv_lhs => rw [← hp]
      refine Finset.sum_equiv (finCongr hcast) (fun _ ↦ by simp) fun i _ ↦ ?_
      simp [HilbertBasis.repr_apply_apply]
  have hmem : (x : X) ∈ A₀.domain := by
    rw [hrep]
    exact A₀.domain.sum_mem fun i _ ↦ A₀.domain.smul_mem _ (hb i).choose
  refine ⟨hmem, ?_⟩
  have hsub : (⟨(x : X), hmem⟩ : A₀.domain) =
      ∑ i : Fin N, ⟪b i, (x : X)⟫_ℝ • ⟨b i, (hb i).choose⟩ := by
    ext1; simpa only [Submodule.coe_sum, Submodule.coe_smul] using hrep
  rw [hsub]
  change A₀.toFun (∑ i : Fin N, ⟪b i, (x : X)⟫_ℝ • ⟨b i, (hb i).choose⟩) = _
  rw [map_sum, criticalPrincipalOp_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [A₀.toFun.map_smul]
  change ⟪b i, (x : X)⟫_ℝ • A₀ ⟨b i, (hb i).choose⟩ = _
  rw [(hb i).choose_spec, smul_smul, mul_comm]

/-- Critical block operator `G_{cc}(d) = -d A_{0,c} - P_N L P_N|_{X_c}`. -/
def blockGcc (b : HilbertBasis ℕ ℝ X) (lam : ℕ → ℝ) (L : X →L[ℝ] X) (N : ℕ) (d : ℝ) :
    criticalSubspace b N →L[ℝ] criticalSubspace b N :=
  (-d) • criticalPrincipalOp b lam N -
    (criticalSubspace b N).orthogonalProjectionOnto.comp (L.comp (criticalSubspace b N).subtypeL)

theorem blockGcc_def (b : HilbertBasis ℕ ℝ X) (lam : ℕ → ℝ) (L : X →L[ℝ] X) (N : ℕ) (d : ℝ) :
    blockGcc b lam L N d =
      (-d) • criticalPrincipalOp b lam N -
        (criticalSubspace b N).orthogonalProjectionOnto.comp
          (L.comp (criticalSubspace b N).subtypeL) := by rfl

@[simp]
theorem coe_blockGcc_apply (b : HilbertBasis ℕ ℝ X) (lam : ℕ → ℝ) (L : X →L[ℝ] X) (N : ℕ)
    (d : ℝ) (x : criticalSubspace b N) :
    (blockGcc b lam L N d x : X) =
      -d • (criticalPrincipalOp b lam N x : X) - criticalProj b N (L (x : X)) := by
  change ((-d • criticalPrincipalOp b lam N x : criticalSubspace b N) : X) -
    (((criticalSubspace b N).orthogonalProjectionOnto (L (x : X)) : criticalSubspace b N) : X) = _
  rw [Submodule.coe_smul, neg_smul, Submodule.coe_orthogonalProjectionOnto_apply, criticalProj_def]

/-- Critical-from-residual coupling block `G_{cs} = -P_N L Q_N : X_s →L[ℝ] X_c`. -/
def blockGcs (b : HilbertBasis ℕ ℝ X) (L : X →L[ℝ] X) (N : ℕ) :
    residualSubspace b N →L[ℝ] criticalSubspace b N :=
  -((criticalSubspace b N).orthogonalProjectionOnto.comp (L.comp (residualSubspace b N).subtypeL))

theorem blockGcs_def (b : HilbertBasis ℕ ℝ X) (L : X →L[ℝ] X) (N : ℕ) :
    blockGcs b L N =
      -((criticalSubspace b N).orthogonalProjectionOnto.comp
        (L.comp (residualSubspace b N).subtypeL)) := by rfl

@[simp]
theorem coe_blockGcs_apply (b : HilbertBasis ℕ ℝ X) (L : X →L[ℝ] X) (N : ℕ)
    (x : residualSubspace b N) :
    (blockGcs b L N x : X) = -criticalProj b N (L (x : X)) := by
  change -(((criticalSubspace b N).orthogonalProjectionOnto (L (x : X)) :
    criticalSubspace b N) : X) = _
  rw [Submodule.coe_orthogonalProjectionOnto_apply, criticalProj_def]

/-- Residual-from-critical coupling block `G_{sc} = -Q_N L P_N : X_c →L[ℝ] X_s`. -/
def blockGsc (b : HilbertBasis ℕ ℝ X) (L : X →L[ℝ] X) (N : ℕ) :
    criticalSubspace b N →L[ℝ] residualSubspace b N :=
  -((residualSubspace b N).orthogonalProjectionOnto.comp (L.comp (criticalSubspace b N).subtypeL))

theorem blockGsc_def (b : HilbertBasis ℕ ℝ X) (L : X →L[ℝ] X) (N : ℕ) :
    blockGsc b L N =
      -((residualSubspace b N).orthogonalProjectionOnto.comp
        (L.comp (criticalSubspace b N).subtypeL)) := by rfl

@[simp]
theorem coe_blockGsc_apply (b : HilbertBasis ℕ ℝ X) (L : X →L[ℝ] X) (N : ℕ)
    (x : criticalSubspace b N) :
    (blockGsc b L N x : X) = -residualProj b N (L (x : X)) := by
  change -(((residualSubspace b N).orthogonalProjectionOnto (L (x : X)) :
    residualSubspace b N) : X) = _
  rw [Submodule.coe_orthogonalProjectionOnto_apply, residualProj_def]

/-- The residual antidissipative constant
`ℓ_s = sup { ⟪-Q_N L Q_N x_s, x_s⟫ | x_s ∈ X_s, ‖x_s‖ = 1 }`. -/
def residualAntidissip (b : HilbertBasis ℕ ℝ X) (L : X →L[ℝ] X) (N : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ x : residualSubspace b N, ‖(x : X)‖ = 1 ∧
    r = ⟪-(residualProj b N (L (residualProj b N (x : X)))), (x : X)⟫_ℝ}

theorem residualAntidissip_def (b : HilbertBasis ℕ ℝ X) (L : X →L[ℝ] X) (N : ℕ) :
    residualAntidissip b L N =
      sSup {r : ℝ | ∃ x : residualSubspace b N, ‖(x : X)‖ = 1 ∧
        r = ⟪-(residualProj b N (L (residualProj b N (x : X)))), (x : X)⟫_ℝ} := by rfl

/-- The residual dissipation margin `μ_s = d_- λ_{N+1} - ℓ_s` (;
`0`-indexed `lam N` equals `1`-indexed `\lambda_{N+1}`). -/
def residualMargin (b : HilbertBasis ℕ ℝ X) (lam : ℕ → ℝ) (L : X →L[ℝ] X)
    (dMinus : ℝ) (N : ℕ) : ℝ :=
  dMinus * lam N - residualAntidissip b L N

theorem residualMargin_def (b : HilbertBasis ℕ ℝ X) (lam : ℕ → ℝ)
    (L : X →L[ℝ] X) (dMinus : ℝ) (N : ℕ) :
    residualMargin b lam L dMinus N = dMinus * lam N - residualAntidissip b L N := by rfl

/-- A self-adjoint positive-definite Lyapunov weight operator `P ∈ ℒ(X_c)`. -/
def IsCriticalWeight (b : HilbertBasis ℕ ℝ X) (N : ℕ)
    (P : criticalSubspace b N →L[ℝ] criticalSubspace b N) : Prop :=
  IsSelfAdjoint P ∧ ∀ x : criticalSubspace b N, x ≠ 0 → 0 < ⟪P x, x⟫_ℝ

theorem isCriticalWeight_def (b : HilbertBasis ℕ ℝ X) (N : ℕ)
    (P : criticalSubspace b N →L[ℝ] criticalSubspace b N) :
    IsCriticalWeight b N P ↔
      IsSelfAdjoint P ∧ ∀ x : criticalSubspace b N, x ≠ 0 → 0 < ⟪P x, x⟫_ℝ := by
  rfl

theorem IsCriticalWeight.isPositive {b : HilbertBasis ℕ ℝ X} {N : ℕ}
    {P : criticalSubspace b N →L[ℝ] criticalSubspace b N} (hP : IsCriticalWeight b N P) :
    (P : criticalSubspace b N →ₗ[ℝ] criticalSubspace b N).IsPositive := by
  refine (LinearMap.isPositive_iff _).mpr
    ⟨ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hP.1, fun x ↦ ?_⟩
  by_cases hx : x = 0
  · simp [hx]
  · exact (hP.2 x hx).le

theorem IsCriticalWeight.ker_eq_bot {b : HilbertBasis ℕ ℝ X} {N : ℕ}
    {P : criticalSubspace b N →L[ℝ] criticalSubspace b N} (hP : IsCriticalWeight b N P) :
    LinearMap.ker (P : criticalSubspace b N →ₗ[ℝ] criticalSubspace b N) = ⊥ := by
  rw [LinearMap.ker_eq_bot']
  intro x hx
  by_contra hx0
  have hpos := hP.2 x hx0
  change 0 < ⟪(P : criticalSubspace b N →ₗ[ℝ] criticalSubspace b N) x, x⟫_ℝ at hpos
  rw [hx, inner_zero_left] at hpos
  exact lt_irrefl 0 hpos

theorem IsCriticalWeight.isUnit {b : HilbertBasis ℕ ℝ X} {N : ℕ}
    {P : criticalSubspace b N →L[ℝ] criticalSubspace b N} (hP : IsCriticalWeight b N P) :
    IsUnit P := by
  have hinj : Function.Injective (P : criticalSubspace b N →ₗ[ℝ] criticalSubspace b N) :=
    LinearMap.ker_eq_bot.mp hP.ker_eq_bot
  have hbij : Function.Bijective (P : criticalSubspace b N →ₗ[ℝ] criticalSubspace b N) :=
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  exact ContinuousLinearMap.isUnit_iff_bijective.mpr hbij

/-- The unique self-adjoint positive-definite square root `P^{1/2} ∈ ℒ(X_c)`. -/
def criticalWeightSqrt {b : HilbertBasis ℕ ℝ X} {N : ℕ}
    {P : criticalSubspace b N →L[ℝ] criticalSubspace b N} (hP : IsCriticalWeight b N P) :
    criticalSubspace b N →L[ℝ] criticalSubspace b N :=
  hP.isPositive.sqrt.toContinuousLinearMap

theorem criticalWeightSqrt_sq {b : HilbertBasis ℕ ℝ X} {N : ℕ}
    {P : criticalSubspace b N →L[ℝ] criticalSubspace b N} (hP : IsCriticalWeight b N P) :
    (criticalWeightSqrt hP).comp (criticalWeightSqrt hP) = P := by
  ext x
  exact congrArg Subtype.val
    (congrArg (fun f : criticalSubspace b N →ₗ[ℝ] criticalSubspace b N ↦ f x)
      hP.isPositive.sqrt_sq)

theorem criticalWeightSqrt_isSelfAdjoint {b : HilbertBasis ℕ ℝ X} {N : ℕ}
    {P : criticalSubspace b N →L[ℝ] criticalSubspace b N} (hP : IsCriticalWeight b N P) :
    IsSelfAdjoint (criticalWeightSqrt hP) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr hP.isPositive.sqrt_isSymmetric

theorem norm_criticalWeightSqrt_sq {b : HilbertBasis ℕ ℝ X} {N : ℕ}
    {P : criticalSubspace b N →L[ℝ] criticalSubspace b N} (hP : IsCriticalWeight b N P)
    (x : criticalSubspace b N) :
    ‖criticalWeightSqrt hP x‖ ^ 2 = ⟪P x, x⟫_ℝ :=
  hP.isPositive.norm_sqrt_apply_sq x

theorem criticalWeightSqrt_isUnit {b : HilbertBasis ℕ ℝ X} {N : ℕ}
    {P : criticalSubspace b N →L[ℝ] criticalSubspace b N} (hP : IsCriticalWeight b N P) :
    IsUnit (criticalWeightSqrt hP) := by
  have hker : LinearMap.ker (hP.isPositive.sqrt) = ⊥ := by
    rw [hP.isPositive.ker_sqrt, hP.ker_eq_bot]
  have hinj : Function.Injective hP.isPositive.sqrt := LinearMap.ker_eq_bot.mp hker
  exact ContinuousLinearMap.isUnit_iff_bijective.mpr
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

/-- The inverse square root `P^{-1/2} ∈ ℒ(X_c)`. -/
def criticalWeightInvSqrt {b : HilbertBasis ℕ ℝ X} {N : ℕ}
    {P : criticalSubspace b N →L[ℝ] criticalSubspace b N} (hP : IsCriticalWeight b N P) :
    criticalSubspace b N →L[ℝ] criticalSubspace b N :=
  ((criticalWeightSqrt_isUnit hP).unit⁻¹ : (criticalSubspace b N →L[ℝ] criticalSubspace b N)ˣ)

@[simp]
theorem criticalWeightInvSqrt_comp_sqrt {b : HilbertBasis ℕ ℝ X} {N : ℕ}
    {P : criticalSubspace b N →L[ℝ] criticalSubspace b N} (hP : IsCriticalWeight b N P) :
    (criticalWeightInvSqrt hP).comp (criticalWeightSqrt hP) =
      ContinuousLinearMap.id ℝ (criticalSubspace b N) := by
  change ((criticalWeightSqrt_isUnit hP).unit⁻¹ * (criticalWeightSqrt_isUnit hP).unit :
    criticalSubspace b N →L[ℝ] criticalSubspace b N) = 1
  simp

@[simp]
theorem criticalWeightSqrt_comp_invSqrt {b : HilbertBasis ℕ ℝ X} {N : ℕ}
    {P : criticalSubspace b N →L[ℝ] criticalSubspace b N} (hP : IsCriticalWeight b N P) :
    (criticalWeightSqrt hP).comp (criticalWeightInvSqrt hP) =
      ContinuousLinearMap.id ℝ (criticalSubspace b N) := by
  change ((criticalWeightSqrt_isUnit hP).unit * (criticalWeightSqrt_isUnit hP).unit⁻¹ :
    criticalSubspace b N →L[ℝ] criticalSubspace b N) = 1
  simp

@[simp]
theorem criticalWeightInvSqrt_apply_sqrt {b : HilbertBasis ℕ ℝ X} {N : ℕ}
    {P : criticalSubspace b N →L[ℝ] criticalSubspace b N} (hP : IsCriticalWeight b N P)
    (x : criticalSubspace b N) :
    criticalWeightInvSqrt hP (criticalWeightSqrt hP x) = x :=
  DFunLike.congr_fun (criticalWeightInvSqrt_comp_sqrt hP) x

@[simp]
theorem criticalWeightSqrt_apply_invSqrt {b : HilbertBasis ℕ ℝ X} {N : ℕ}
    {P : criticalSubspace b N →L[ℝ] criticalSubspace b N} (hP : IsCriticalWeight b N P)
    (x : criticalSubspace b N) :
    criticalWeightSqrt hP (criticalWeightInvSqrt hP x) = x :=
  DFunLike.congr_fun (criticalWeightSqrt_comp_invSqrt hP) x

/-- The inverse weight `P⁻¹ ∈ ℒ(X_c)`. -/
def criticalWeightInv {b : HilbertBasis ℕ ℝ X} {N : ℕ}
    {P : criticalSubspace b N →L[ℝ] criticalSubspace b N} (hP : IsCriticalWeight b N P) :
    criticalSubspace b N →L[ℝ] criticalSubspace b N :=
  (hP.isUnit.unit⁻¹ : (criticalSubspace b N →L[ℝ] criticalSubspace b N)ˣ)

theorem criticalWeightInvSqrt_sq {b : HilbertBasis ℕ ℝ X} {N : ℕ}
    {P : criticalSubspace b N →L[ℝ] criticalSubspace b N} (hP : IsCriticalWeight b N P) :
    (criticalWeightInvSqrt hP).comp (criticalWeightInvSqrt hP) = criticalWeightInv hP := by
  have hmul :
      ((criticalWeightInvSqrt hP).comp (criticalWeightInvSqrt hP)).comp P =
        ContinuousLinearMap.id ℝ (criticalSubspace b N) := by
    calc ((criticalWeightInvSqrt hP).comp (criticalWeightInvSqrt hP)).comp P
        = ((criticalWeightInvSqrt hP).comp (criticalWeightInvSqrt hP)).comp
            ((criticalWeightSqrt hP).comp (criticalWeightSqrt hP)) := by
              rw [criticalWeightSqrt_sq hP]
      _ = (criticalWeightInvSqrt hP).comp
            (((criticalWeightInvSqrt hP).comp (criticalWeightSqrt hP)).comp
              (criticalWeightSqrt hP)) := by
              simp only [ContinuousLinearMap.comp_assoc]
      _ = ContinuousLinearMap.id ℝ (criticalSubspace b N) := by
              rw [criticalWeightInvSqrt_comp_sqrt, ContinuousLinearMap.id_comp,
                criticalWeightInvSqrt_comp_sqrt]
  have h1 : (criticalWeightInvSqrt hP).comp (criticalWeightInvSqrt hP) *
      (hP.isUnit.unit : criticalSubspace b N →L[ℝ] criticalSubspace b N) = 1 := hmul
  have h2 := congrArg (fun T ↦ T * ((hP.isUnit.unit⁻¹ :
    (criticalSubspace b N →L[ℝ] criticalSubspace b N)ˣ) :
      criticalSubspace b N →L[ℝ] criticalSubspace b N)) h1
  simpa [mul_assoc, criticalWeightInv] using h2

/-- Weighted spillover constant `γ_{cs} = ‖P^{1/2} G_{cs}‖`. -/
def weightedGammaCS {b : HilbertBasis ℕ ℝ X} {N : ℕ} (L : X →L[ℝ] X)
    {P : criticalSubspace b N →L[ℝ] criticalSubspace b N} (hP : IsCriticalWeight b N P) : ℝ :=
  ‖(criticalWeightSqrt hP).comp (blockGcs b L N)‖

theorem weightedGammaCS_def {b : HilbertBasis ℕ ℝ X} {N : ℕ} (L : X →L[ℝ] X)
    {P : criticalSubspace b N →L[ℝ] criticalSubspace b N} (hP : IsCriticalWeight b N P) :
    weightedGammaCS L hP = ‖(criticalWeightSqrt hP).comp (blockGcs b L N)‖ := by rfl

/-- Weighted spillover constant `γ_{sc} = ‖G_{sc} P^{-1/2}‖`. -/
def weightedGammaSC {b : HilbertBasis ℕ ℝ X} {N : ℕ} (L : X →L[ℝ] X)
    {P : criticalSubspace b N →L[ℝ] criticalSubspace b N} (hP : IsCriticalWeight b N P) : ℝ :=
  ‖(blockGsc b L N).comp (criticalWeightInvSqrt hP)‖

theorem weightedGammaSC_def {b : HilbertBasis ℕ ℝ X} {N : ℕ} (L : X →L[ℝ] X)
    {P : criticalSubspace b N →L[ℝ] criticalSubspace b N} (hP : IsCriticalWeight b N P) :
    weightedGammaSC L hP = ‖(blockGsc b L N).comp (criticalWeightInvSqrt hP)‖ := by rfl

/-- The common quadratic LMI condition on the critical subsystem:
`P G_{cc}(d) + G_{cc}(d)^* P ≤ -2 μ_c P` in the Loewner order for all `d ∈ [dMinus, dPlus]`. -/
def SatisfiesCriticalLMI (b : HilbertBasis ℕ ℝ X) (lam : ℕ → ℝ) (L : X →L[ℝ] X)
    (dMinus dPlus : ℝ) (N : ℕ) (P : criticalSubspace b N →L[ℝ] criticalSubspace b N)
    (μc : ℝ) : Prop :=
  IsCriticalWeight b N P ∧
  0 < μc ∧
  ∀ d ∈ Set.Icc dMinus dPlus,
    P.comp (blockGcc b lam L N d) + (blockGcc b lam L N d).adjoint.comp P ≤ -((2 * μc) • P)

theorem satisfiesCriticalLMI_def (b : HilbertBasis ℕ ℝ X) (lam : ℕ → ℝ) (L : X →L[ℝ] X)
    (dMinus dPlus : ℝ) (N : ℕ) (P : criticalSubspace b N →L[ℝ] criticalSubspace b N) (μc : ℝ) :
    SatisfiesCriticalLMI b lam L dMinus dPlus N P μc ↔
      IsCriticalWeight b N P ∧ 0 < μc ∧
      ∀ d ∈ Set.Icc dMinus dPlus,
        P.comp (blockGcc b lam L N d) + (blockGcc b lam L N d).adjoint.comp P ≤
          -((2 * μc) • P) := by
  rfl

end CriticalResidual

end Papers.arxiv_2609_03136

end
