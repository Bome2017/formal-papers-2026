module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shane Farnsworth, Felix Finster, Claudio F.
   Paganini, Tejinder P. Singh, "Causal Fermion Systems, Non-Commutative Geometry and
   Generalized Trace Dynamics", arXiv:2603.05018, https://arxiv.org/abs/2603.05018, DOI:
   https://doi.org/10.22323/1.509.0253. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Module.LinearMap.FiniteRange
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.MeasureTheory.Measure.Support
public import TauCeti.Analysis.InnerProductSpace.Spectrum

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Causal Fermion Systems: Definitions, Causal Structure, and Causal Action

Formalizes the foundational structures of Causal Fermion Systems (CFS) from Section 2.2 of
Farnsworth–Finster–Paganini–Singh (`arXiv:2603.05018`, `tracedynamics.tex`):

* The ambient set of finite-rank self-adjoint operators with at most `n` positive and at most `n`
  negative eigenvalues (`causalFermionSpace`) and a causal fermion system `(H, F, ρ)`
  (`CausalFermionSystem`), together with the pushforward measure construction and emergent
  spacetime `M = supp ρ`.
* Spin spaces `S_x = range x`, orthogonal projections `π_x`, the indefinite spin inner product
  `≺u | v≻_x = -⟪u, x v⟫`, physical wave functions `ψ^u(x) = π_x u`.
* Nontrivial closed-chain eigenvalues `λ^{xy}_1, ..., λ^{xy}_{2n}` of `x * y` (`closedChainPoly`,
  `closedChainEigenvalues`), their symmetry in `x` and `y`, and diagonal square formula.
* The causal Lagrangian `L(x, y)`, causal action `S(ρ)`
  (`eq.Causalaction`), boundedness functional `T(ρ)`, and the causal structure
  (`IsSpacelike`, `IsTimelike`, `IsLightlike`), together with compatibility
  (`L(x, y) = 0 ↔ IsSpacelike n x y`).
* Non-vacuity witnesses on `EuclideanSpace ℂ (Fin 4)` with spin dimension `n = 2`.

## Source correspondence

* `tracedynamics.tex:403-412`: `pushforwardCFS`,
  `integral_pushforwardCFS`
* `tracedynamics.tex:420, 481`: `CausalFermionSystem.spacetime`
* `tracedynamics.tex:438-446`: `causalFermionSpace`, `CausalFermionSystem`
* `tracedynamics.tex:451-474`:
  `closedChainEigenvalues`, `causalLagrangian`, `causalAction`, `boundednessFunctional`,
  `volumeFunctional`, `traceFunctional`
* `tracedynamics.tex:486-505`: `IsSpacelike`, `IsTimelike`, `IsLightlike`,
  `causalLagrangian_eq_zero_of_isSpacelike`, `causalLagrangian_eq_zero_iff_isSpacelike`
* `tracedynamics.tex:509-520`: `spinSpace`, `spinProj`, `spinInner`,
  `physicalWaveFunction`

## Formalization Notes

None.
-/

public section

open scoped ComplexConjugate InnerProductSpace ComplexOrder
open Complex Filter MeasureTheory Polynomial

namespace Papers.arxiv_2603_05018

section SpinSpaceAndSpectralCounts

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The **spin space** `S_x = x(H) ≤ H` associated to a bounded linear operator `x : H →L[ℂ] H`
(`tracedynamics.tex:509-510`). -/
def spinSpace (x : H →L[ℂ] H) : Submodule ℂ H :=
  LinearMap.range (x : H →ₗ[ℂ] H)

/-- Definitional formula for `spinSpace x`. -/
theorem spinSpace_def (x : H →L[ℂ] H) :
    spinSpace x = LinearMap.range (x : H →ₗ[ℂ] H) := by rfl

/-- Characterization of membership in `spinSpace x`. -/
@[simp, grind =]
theorem mem_spinSpace_iff {x : H →L[ℂ] H} {v : H} :
    v ∈ spinSpace x ↔ ∃ u : H, x u = v := by
  rw [spinSpace_def]
  exact LinearMap.mem_range

/-- When `x` has finite range, `spinSpace x` is finite-dimensional. -/
theorem finiteDimensional_spinSpace {x : H →L[ℂ] H}
    (hr : (x : H →ₗ[ℂ] H).HasFiniteRange) : FiniteDimensional ℂ (spinSpace x) := by
  rw [spinSpace_def]
  exact (Submodule.fg_iff_finiteDimensional _).mp (LinearMap.hasFiniteRange_iff_range.mp hr)

/-- Every operator maps `H` into its own `spinSpace x`. -/
theorem apply_mem_spinSpace (x : H →L[ℂ] H) (u : H) : x u ∈ spinSpace x := by
  rw [mem_spinSpace_iff]
  exact ⟨u, rfl⟩

/-- A symmetric operator vanishes on `(spinSpace x)ᗮ`. -/
theorem apply_eq_zero_of_mem_spinSpace_orthogonal_of_isSymmetric {x : H →L[ℂ] H}
    (hx : (x : H →ₗ[ℂ] H).IsSymmetric) {v : H} (hv : v ∈ (spinSpace x)ᗮ) : x v = 0 := by
  refine ext_inner_left ℂ fun w ↦ ?_
  rw [inner_zero_right]
  calc
    ⟪w, x v⟫_ℂ = ⟪x w, v⟫_ℂ := (hx w v).symm
    _ = 0 := (Submodule.mem_orthogonal (spinSpace x) v).mp hv (x w) (apply_mem_spinSpace x w)

/-- A self-adjoint operator vanishes on `(spinSpace x)ᗮ`. -/
theorem apply_eq_zero_of_mem_spinSpace_orthogonal [CompleteSpace H] {x : H →L[ℂ] H}
    (hx : IsSelfAdjoint x) {v : H} (hv : v ∈ (spinSpace x)ᗮ) : x v = 0 :=
  apply_eq_zero_of_mem_spinSpace_orthogonal_of_isSymmetric
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hx) hv

/-- The restriction of `x : H →L[ℂ] H` to `spinSpace x`. -/
def spinRestriction (x : H →L[ℂ] H) : spinSpace x →ₗ[ℂ] spinSpace x :=
  (x : H →ₗ[ℂ] H).restrict fun v _ ↦ apply_mem_spinSpace x v

/-- Evaluation formula for `spinRestriction x`. -/
@[simp, grind =]
theorem spinRestriction_apply (x : H →L[ℂ] H) (v : spinSpace x) :
    (spinRestriction x v : H) = x v := by rfl

/-- `spinRestriction x` is symmetric whenever `x` is symmetric. -/
theorem isSymmetric_spinRestriction_of_isSymmetric {x : H →L[ℂ] H}
    (hx : (x : H →ₗ[ℂ] H).IsSymmetric) : (spinRestriction x).IsSymmetric := by
  intro u v
  change ⟪(spinRestriction x u : H), (v : H)⟫_ℂ = ⟪(u : H), (spinRestriction x v : H)⟫_ℂ
  rw [spinRestriction_apply, spinRestriction_apply]
  exact hx u.1 v.1

/-- `spinRestriction x` is symmetric whenever `x` is self-adjoint. -/
theorem isSymmetric_spinRestriction [CompleteSpace H] {x : H →L[ℂ] H}
    (hx : IsSelfAdjoint x) : (spinRestriction x).IsSymmetric :=
  isSymmetric_spinRestriction_of_isSymmetric
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hx)

/-- For finite-rank self-adjoint `x`, `spinRestriction x` is injective. -/
theorem ker_spinRestriction_eq_bot [CompleteSpace H] {x : H →L[ℂ] H}
    (hx : IsSelfAdjoint x) (hr : (x : H →ₗ[ℂ] H).HasFiniteRange) :
    LinearMap.ker (spinRestriction x) = ⊥ := by
  have _ : FiniteDimensional ℂ (spinSpace x) := finiteDimensional_spinSpace hr
  rw [LinearMap.ker_eq_bot']
  intro v hv
  have hxv : x v.1 = 0 := by
    simpa [spinRestriction_apply] using congrArg Subtype.val hv
  have hv_orth : (v : H) ∈ (spinSpace x)ᗮ := by
    rw [Submodule.mem_orthogonal]
    rintro _ ⟨u, rfl⟩
    calc
      ⟪x u, v.1⟫_ℂ = ⟪u, x v.1⟫_ℂ :=
        ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hx u v.1
      _ = 0 := by rw [hxv, inner_zero_right]
  have hself : ⟪(v : H), (v : H)⟫_ℂ = 0 :=
    (Submodule.mem_orthogonal (spinSpace x) v.1).mp hv_orth v.1 v.2
  exact Subtype.ext (inner_self_eq_zero.mp hself)

/-- Subspace spanned by all positive-eigenvalue eigenspaces of `x`. -/
def posEigenSubspace (x : H →L[ℂ] H) : Submodule ℂ H :=
  ⨆ (μ : ℝ) (_ : 0 < μ), Module.End.eigenspace (x : H →ₗ[ℂ] H) (μ : ℂ)

/-- Subspace spanned by all negative-eigenvalue eigenspaces of `x`. -/
def negEigenSubspace (x : H →L[ℂ] H) : Submodule ℂ H :=
  ⨆ (μ : ℝ) (_ : μ < 0), Module.End.eigenspace (x : H →ₗ[ℂ] H) (μ : ℂ)

/-- Definitional formula for `posEigenSubspace`. -/
theorem posEigenSubspace_def (x : H →L[ℂ] H) :
    posEigenSubspace x =
      ⨆ (μ : ℝ) (_ : 0 < μ), Module.End.eigenspace (x : H →ₗ[ℂ] H) (μ : ℂ) := by rfl

/-- Definitional formula for `negEigenSubspace`. -/
theorem negEigenSubspace_def (x : H →L[ℂ] H) :
    negEigenSubspace x =
      ⨆ (μ : ℝ) (_ : μ < 0), Module.End.eigenspace (x : H →ₗ[ℂ] H) (μ : ℂ) := by rfl

/-- Every nonzero eigenspace of `x` lies inside `spinSpace x`. -/
theorem eigenspace_le_spinSpace (x : H →L[ℂ] H) {μ : ℂ} (hμ : μ ≠ 0) :
    Module.End.eigenspace (x : H →ₗ[ℂ] H) μ ≤ spinSpace x := by
  intro v hv
  rw [Module.End.mem_eigenspace_iff] at hv
  rw [mem_spinSpace_iff]
  refine ⟨μ⁻¹ • v, ?_⟩
  change (x : H →ₗ[ℂ] H) (μ⁻¹ • v) = v
  rw [map_smul, hv, smul_smul, inv_mul_cancel₀ hμ, one_smul]

/-- `posEigenSubspace x ≤ spinSpace x`. -/
theorem posEigenSubspace_le_spinSpace (x : H →L[ℂ] H) :
    posEigenSubspace x ≤ spinSpace x := by
  rw [posEigenSubspace_def]
  exact iSup₂_le fun μ hμ ↦ eigenspace_le_spinSpace x (Complex.ofReal_ne_zero.mpr hμ.ne')

/-- `negEigenSubspace x ≤ spinSpace x`. -/
theorem negEigenSubspace_le_spinSpace (x : H →L[ℂ] H) :
    negEigenSubspace x ≤ spinSpace x := by
  rw [negEigenSubspace_def]
  exact iSup₂_le fun μ hμ ↦ eigenspace_le_spinSpace x (Complex.ofReal_ne_zero.mpr hμ.ne)

/-- Mapping `Submodule.map (spinSpace x).subtype` sends `positiveSpectralSubspace` of
`spinRestriction x` identically to `posEigenSubspace x`. -/
theorem map_positiveSpectralSubspace_spinRestriction [CompleteSpace H] {x : H →L[ℂ] H}
    (hx : IsSelfAdjoint x) (hr : (x : H →ₗ[ℂ] H).HasFiniteRange) :
    have _inst : FiniteDimensional ℂ (spinSpace x) := finiteDimensional_spinSpace hr
    Submodule.map (spinSpace x).subtype
        ((isSymmetric_spinRestriction hx).positiveSpectralSubspace rfl) =
      posEigenSubspace x := by
  have _ : FiniteDimensional ℂ (spinSpace x) := finiteDimensional_spinSpace hr
  set hxR := isSymmetric_spinRestriction hx
  set b := hxR.eigenvectorBasis rfl
  set ev := hxR.eigenvalues rfl
  apply le_antisymm
  · rw [Submodule.map_le_iff_le_comap]
    intro v hv
    have hv' := (hxR.mem_positiveSpectralSubspace_iff rfl).mp hv
    rw [← b.toBasis.sum_repr v, Submodule.mem_comap, map_sum]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    by_cases hcoeff : (b.toBasis.repr v) i = 0
    · simp [hcoeff]
    · have hi_pos : 0 < ev i := hv' i (Finsupp.mem_support_iff.mpr hcoeff)
      rw [map_smul]
      refine Submodule.smul_mem _ _ ?_
      rw [posEigenSubspace_def]
      refine Submodule.mem_iSup_of_mem (ev i) (Submodule.mem_iSup_of_mem hi_pos ?_)
      rw [Module.End.mem_eigenspace_iff]
      change x (b.toBasis i : H) = (ev i : ℂ) • (b.toBasis i : H)
      have hbi := congrArg Subtype.val (hxR.apply_eigenvectorBasis rfl i)
      rw [spinRestriction_apply] at hbi
      change x (b i : H) = (ev i : ℂ) • (b i : H)
      simpa [RCLike.real_smul_eq_coe_mul] using hbi
  · rw [posEigenSubspace_def]
    refine iSup₂_le fun μ hμ v hv ↦ ?_
    have hv_mem : v ∈ spinSpace x :=
      eigenspace_le_spinSpace x (Complex.ofReal_ne_zero.mpr hμ.ne') hv
    refine ⟨⟨v, hv_mem⟩, ?_, rfl⟩
    change (⟨v, hv_mem⟩ : spinSpace x) ∈ hxR.positiveSpectralSubspace rfl
    rw [hxR.mem_positiveSpectralSubspace_iff rfl]
    intro i hi
    have hcoeff : (b.toBasis.repr ⟨v, hv_mem⟩) i ≠ 0 := Finsupp.mem_support_iff.mp hi
    have hinner : ⟪(b i : spinSpace x), (⟨v, hv_mem⟩ : spinSpace x)⟫_ℂ ≠ 0 := by
      rwa [b.coe_toBasis_repr_apply, b.repr_apply_apply] at hcoeff
    have heig : (x v : H) = (μ : ℂ) • v := Module.End.mem_eigenspace_iff.mp hv
    have hsym : (ev i : ℂ) * ⟪(b i : spinSpace x), ⟨v, hv_mem⟩⟫_ℂ =
        (μ : ℂ) * ⟪(b i : spinSpace x), ⟨v, hv_mem⟩⟫_ℂ := by
      have h1 : ⟪spinRestriction x (b i), (⟨v, hv_mem⟩ : spinSpace x)⟫_ℂ =
          ⟪(b i : spinSpace x), spinRestriction x ⟨v, hv_mem⟩⟫_ℂ :=
        hxR (b i) ⟨v, hv_mem⟩
      rw [hxR.apply_eigenvectorBasis rfl i, inner_smul_real_left] at h1
      have hsr : spinRestriction x ⟨v, hv_mem⟩ = (μ : ℂ) • ⟨v, hv_mem⟩ :=
        Subtype.ext heig
      rw [hsr, inner_smul_right] at h1
      exact h1
    have hev_eq : ev i = μ := Complex.ofReal_inj.mp (mul_right_cancel₀ hinner hsym)
    change 0 < ev i
    rw [hev_eq]
    exact hμ

/-- Mapping `Submodule.map (spinSpace x).subtype` sends `negativeSpectralSubspace` of
`spinRestriction x` identically to `negEigenSubspace x`. -/
theorem map_negativeSpectralSubspace_spinRestriction [CompleteSpace H] {x : H →L[ℂ] H}
    (hx : IsSelfAdjoint x) (hr : (x : H →ₗ[ℂ] H).HasFiniteRange) :
    have _inst : FiniteDimensional ℂ (spinSpace x) := finiteDimensional_spinSpace hr
    Submodule.map (spinSpace x).subtype
        ((isSymmetric_spinRestriction hx).negativeSpectralSubspace rfl) =
      negEigenSubspace x := by
  have _ : FiniteDimensional ℂ (spinSpace x) := finiteDimensional_spinSpace hr
  set hxR := isSymmetric_spinRestriction hx
  set b := hxR.eigenvectorBasis rfl
  set ev := hxR.eigenvalues rfl
  apply le_antisymm
  · rw [Submodule.map_le_iff_le_comap]
    intro v hv
    have hv' := (hxR.mem_negativeSpectralSubspace_iff rfl).mp hv
    rw [← b.toBasis.sum_repr v, Submodule.mem_comap, map_sum]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    by_cases hcoeff : (b.toBasis.repr v) i = 0
    · simp [hcoeff]
    · have hi_neg : ev i < 0 := hv' i (Finsupp.mem_support_iff.mpr hcoeff)
      rw [map_smul]
      refine Submodule.smul_mem _ _ ?_
      rw [negEigenSubspace_def]
      refine Submodule.mem_iSup_of_mem (ev i) (Submodule.mem_iSup_of_mem hi_neg ?_)
      rw [Module.End.mem_eigenspace_iff]
      change x (b.toBasis i : H) = (ev i : ℂ) • (b.toBasis i : H)
      have hbi := congrArg Subtype.val (hxR.apply_eigenvectorBasis rfl i)
      rw [spinRestriction_apply] at hbi
      change x (b i : H) = (ev i : ℂ) • (b i : H)
      simpa [RCLike.real_smul_eq_coe_mul] using hbi
  · rw [negEigenSubspace_def]
    refine iSup₂_le fun μ hμ v hv ↦ ?_
    have hv_mem : v ∈ spinSpace x :=
      eigenspace_le_spinSpace x (Complex.ofReal_ne_zero.mpr hμ.ne) hv
    refine ⟨⟨v, hv_mem⟩, ?_, rfl⟩
    change (⟨v, hv_mem⟩ : spinSpace x) ∈ hxR.negativeSpectralSubspace rfl
    rw [hxR.mem_negativeSpectralSubspace_iff rfl]
    intro i hi
    have hcoeff : (b.toBasis.repr ⟨v, hv_mem⟩) i ≠ 0 := Finsupp.mem_support_iff.mp hi
    have hinner : ⟪(b i : spinSpace x), (⟨v, hv_mem⟩ : spinSpace x)⟫_ℂ ≠ 0 := by
      rwa [b.coe_toBasis_repr_apply, b.repr_apply_apply] at hcoeff
    have heig : (x v : H) = (μ : ℂ) • v := Module.End.mem_eigenspace_iff.mp hv
    have hsym : (ev i : ℂ) * ⟪(b i : spinSpace x), ⟨v, hv_mem⟩⟫_ℂ =
        (μ : ℂ) * ⟪(b i : spinSpace x), ⟨v, hv_mem⟩⟫_ℂ := by
      have h1 : ⟪spinRestriction x (b i), (⟨v, hv_mem⟩ : spinSpace x)⟫_ℂ =
          ⟪(b i : spinSpace x), spinRestriction x ⟨v, hv_mem⟩⟫_ℂ :=
        hxR (b i) ⟨v, hv_mem⟩
      rw [hxR.apply_eigenvectorBasis rfl i, inner_smul_real_left] at h1
      have hsr : spinRestriction x ⟨v, hv_mem⟩ = (μ : ℂ) • ⟨v, hv_mem⟩ :=
        Subtype.ext heig
      rw [hsr, inner_smul_right] at h1
      exact h1
    have hev_eq : ev i = μ := Complex.ofReal_inj.mp (mul_right_cancel₀ hinner hsym)
    change ev i < 0
    rw [hev_eq]
    exact hμ

/-- `finrank ℂ (posEigenSubspace x)` equals the multiplicity count of positive eigenvalues of
`spinRestriction x`. -/
theorem finrank_posEigenSubspace_eq [CompleteSpace H] {x : H →L[ℂ] H}
    (hx : IsSelfAdjoint x) (hr : (x : H →ₗ[ℂ] H).HasFiniteRange) :
    have _inst : FiniteDimensional ℂ (spinSpace x) := finiteDimensional_spinSpace hr
    Module.finrank ℂ (posEigenSubspace x) =
      {i | 0 < (isSymmetric_spinRestriction hx).eigenvalues rfl i}.ncard := by
  have _ : FiniteDimensional ℂ (spinSpace x) := finiteDimensional_spinSpace hr
  set hxR := isSymmetric_spinRestriction hx
  rw [← map_positiveSpectralSubspace_spinRestriction hx hr,
    Submodule.finrank_map_subtype_eq, hxR.finrank_positiveSpectralSubspace rfl]

/-- `finrank ℂ (negEigenSubspace x)` equals the multiplicity count of negative eigenvalues of
`spinRestriction x`. -/
theorem finrank_negEigenSubspace_eq [CompleteSpace H] {x : H →L[ℂ] H}
    (hx : IsSelfAdjoint x) (hr : (x : H →ₗ[ℂ] H).HasFiniteRange) :
    have _inst : FiniteDimensional ℂ (spinSpace x) := finiteDimensional_spinSpace hr
    Module.finrank ℂ (negEigenSubspace x) =
      {i | (isSymmetric_spinRestriction hx).eigenvalues rfl i < 0}.ncard := by
  have _ : FiniteDimensional ℂ (spinSpace x) := finiteDimensional_spinSpace hr
  set hxR := isSymmetric_spinRestriction hx
  rw [← map_negativeSpectralSubspace_spinRestriction hx hr,
    Submodule.finrank_map_subtype_eq, hxR.finrank_negativeSpectralSubspace rfl]

/-- For a self-adjoint finite-rank operator `x`, the dimension of `spinSpace x` equals
`finrank ℂ (posEigenSubspace x) + finrank ℂ (negEigenSubspace x)`. -/
theorem finrank_spinSpace_eq_pos_add_neg [CompleteSpace H] {x : H →L[ℂ] H}
    (hx : IsSelfAdjoint x) (hr : (x : H →ₗ[ℂ] H).HasFiniteRange) :
    Module.finrank ℂ (spinSpace x) =
      Module.finrank ℂ (posEigenSubspace x) + Module.finrank ℂ (negEigenSubspace x) := by
  have _ : FiniteDimensional ℂ (spinSpace x) := finiteDimensional_spinSpace hr
  set hxR := isSymmetric_spinRestriction hx
  have hcompl := hxR.isCompl_negativeSpectralSubspace_positiveSpectralSubspace_of_ker_eq_bot
    rfl (ker_spinRestriction_eq_bot hx hr)
  have hsum := Submodule.finrank_add_eq_of_isCompl hcompl
  rw [finrank_posEigenSubspace_eq hx hr, finrank_negEigenSubspace_eq hx hr,
    ← hxR.finrank_positiveSpectralSubspace rfl, ← hxR.finrank_negativeSpectralSubspace rfl]
  omega

/-- Trace of the `k`-th power of `spinRestriction x` equals the sum of the `k`-th powers of its
eigenvalues on `spinSpace x`. -/
theorem trace_spinRestriction_pow_eq_sum_eigenvalues [CompleteSpace H] {x : H →L[ℂ] H}
    (hx : IsSelfAdjoint x) (hr : (x : H →ₗ[ℂ] H).HasFiniteRange) (k : ℕ) :
    have _inst : FiniteDimensional ℂ (spinSpace x) := finiteDimensional_spinSpace hr
    LinearMap.trace ℂ (spinSpace x) (spinRestriction x ^ k) =
      ∑ i : Fin (Module.finrank ℂ (spinSpace x)),
        ((isSymmetric_spinRestriction hx).eigenvalues rfl i : ℂ) ^ k := by
  have _ : FiniteDimensional ℂ (spinSpace x) := finiteDimensional_spinSpace hr
  set hxR := isSymmetric_spinRestriction hx
  set b := hxR.eigenvectorBasis rfl
  have hpow_mat : LinearMap.toMatrix b.toBasis b.toBasis (spinRestriction x ^ k) =
      (LinearMap.toMatrix b.toBasis b.toBasis (spinRestriction x)) ^ k := by
    induction k with
    | zero => rw [pow_zero, pow_zero, LinearMap.toMatrix_one]
    | succ k ih =>
      rw [pow_succ, pow_succ, Module.End.mul_eq_comp,
        LinearMap.toMatrix_comp b.toBasis b.toBasis b.toBasis, ih]
  rw [LinearMap.trace_eq_matrix_trace ℂ b.toBasis, hpow_mat,
    hxR.toMatrix_eigenvectorBasis rfl, Matrix.diagonal_pow, Matrix.trace_diagonal]
  simp only [Function.comp_apply, Pi.pow_apply]
  rfl

end SpinSpaceAndSpectralCounts

section CausalFermionSystemDef

variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The ambient operator space `F_n ⊆ L(H)` of self-adjoint finite-rank operators having at most
`n` positive and at most `n` negative eigenvalues counting multiplicities
(`tracedynamics.tex:440-442`). -/
def causalFermionSpace [CompleteSpace H] (n : ℕ) : Set (H →L[ℂ] H) :=
  {x : H →L[ℂ] H |
    IsSelfAdjoint x ∧
    (x : H →ₗ[ℂ] H).HasFiniteRange ∧
    Module.finrank ℂ (posEigenSubspace x) ≤ n ∧
    Module.finrank ℂ (negEigenSubspace x) ≤ n}

variable {H}

/-- Definitional formula for `causalFermionSpace H n`. -/
theorem causalFermionSpace_def [CompleteSpace H] (n : ℕ) :
    causalFermionSpace H n =
      {x : H →L[ℂ] H |
        IsSelfAdjoint x ∧
        (x : H →ₗ[ℂ] H).HasFiniteRange ∧
        Module.finrank ℂ (posEigenSubspace x) ≤ n ∧
        Module.finrank ℂ (negEigenSubspace x) ≤ n} := by rfl

/-- Characterization of membership in `causalFermionSpace H n`. -/
@[simp, grind =]
theorem mem_causalFermionSpace_iff [CompleteSpace H] {n : ℕ} {x : H →L[ℂ] H} :
    x ∈ causalFermionSpace H n ↔
      IsSelfAdjoint x ∧
      (x : H →ₗ[ℂ] H).HasFiniteRange ∧
      Module.finrank ℂ (posEigenSubspace x) ≤ n ∧
      Module.finrank ℂ (negEigenSubspace x) ≤ n := by
  rw [causalFermionSpace_def]
  exact Iff.rfl

/-- Every operator in `causalFermionSpace H n` has `finrank ℂ (spinSpace x) ≤ 2 * n`. -/
theorem finrank_spinSpace_le_two_mul [CompleteSpace H] {n : ℕ} {x : H →L[ℂ] H}
    (hx : x ∈ causalFermionSpace H n) :
    Module.finrank ℂ (spinSpace x) ≤ 2 * n := by
  rw [mem_causalFermionSpace_iff] at hx
  rw [finrank_spinSpace_eq_pos_add_neg hx.1 hx.2.1]
  omega

/-- An element `x ∈ causalFermionSpace H n` is **regular** if `rank(x) = 2 * n`
(`tracedynamics.tex:936, 1079`). -/
def IsRegular [CompleteSpace H] (n : ℕ) (x : H →L[ℂ] H) : Prop :=
  x ∈ causalFermionSpace H n ∧ Module.finrank ℂ (spinSpace x) = 2 * n

/-- Characterization of `IsRegular n x`. -/
@[simp, grind =]
theorem isRegular_iff [CompleteSpace H] {n : ℕ} {x : H →L[ℂ] H} :
    IsRegular n x ↔ x ∈ causalFermionSpace H n ∧ Module.finrank ℂ (spinSpace x) = 2 * n := by
  exact Iff.rfl

end CausalFermionSystemDef

/-- A **causal fermion system** `(H, F_n, ρ)` of spin dimension `n` on a separable complex
Hilbert space `H` equipped with a positive measure `ρ` on a σ-algebra on `F_n`
(`tracedynamics.tex:438-446`). -/
structure CausalFermionSystem (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H] (n : ℕ) where
  /-- The σ-algebra on the ambient set `causalFermionSpace H n`. -/
  measSpace : MeasurableSpace (causalFermionSpace H n)
  /-- The positive measure `ρ` on `(causalFermionSpace H n, measSpace)`. -/
  measure : @Measure (causalFermionSpace H n) measSpace

section SpinStructures

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The **emergent spacetime** `M := supp ρ ⊆ F_n` associated to a causal fermion system with a
Borel-compatible σ-algebra (`tracedynamics.tex:420, 481`). -/
noncomputable def CausalFermionSystem.spacetime [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {n : ℕ}
    (cfs : CausalFermionSystem H n) : Set (causalFermionSpace H n) :=
  @Measure.support (causalFermionSpace H n) _ cfs.measSpace cfs.measure

/-- Definitional formula for `CausalFermionSystem.spacetime`. -/
theorem CausalFermionSystem.spacetime_def [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {n : ℕ}
    (cfs : CausalFermionSystem H n) :
    cfs.spacetime = @Measure.support (causalFermionSpace H n) _ cfs.measSpace cfs.measure := by
  rfl

/-- Pushforward construction of a causal fermion system from a classical measure space `(M, μ)`
along a local correlation map `F : M → causalFermionSpace H n` (`tracedynamics.tex:403-412`). -/
noncomputable def pushforwardCFS {M : Type*} [mM : MeasurableSpace M] (μ : Measure M)
    {n : ℕ} [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    (mF : MeasurableSpace (causalFermionSpace H n))
    (F : M → causalFermionSpace H n) : CausalFermionSystem H n where
  measSpace := mF
  measure := @Measure.map M (causalFermionSpace H n) mM mF F μ

/-- Integration against a pushforward CFS reduces to integration over the base space `M`
(`tracedynamics.tex:411`). -/
theorem integral_pushforwardCFS {M G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [MeasurableSpace M] (μ : Measure M) {n : ℕ} [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
    [mF : MeasurableSpace (causalFermionSpace H n)]
    {F : M → causalFermionSpace H n} (hF : AEMeasurable F μ)
    {g : causalFermionSpace H n → G}
    (hg : AEStronglyMeasurable g (pushforwardCFS μ mF F).measure) :
    ∫ x, g x ∂(pushforwardCFS μ mF F).measure = ∫ y, g (F y) ∂μ :=
  MeasureTheory.integral_map hF hg

/-- The orthogonal projection `π_x` onto `spinSpace x` (`tracedynamics.tex:1083`). -/
noncomputable def spinProj (x : H →L[ℂ] H)
    (hr : (x : H →ₗ[ℂ] H).HasFiniteRange) : H →L[ℂ] H :=
  have : FiniteDimensional ℂ (spinSpace x) := finiteDimensional_spinSpace hr
  (spinSpace x).starProjection

/-- Definitional formula for `spinProj x hr`. -/
theorem spinProj_def (x : H →L[ℂ] H) (hr : (x : H →ₗ[ℂ] H).HasFiniteRange) :
    spinProj x hr =
      have _inst : FiniteDimensional ℂ (spinSpace x) := finiteDimensional_spinSpace hr
      (spinSpace x).starProjection := by
  have : FiniteDimensional ℂ (spinSpace x) := finiteDimensional_spinSpace hr
  rfl

/-- Applying `spinProj x hr` gives `(spinSpace x).starProjection u`. -/
@[simp, grind =]
theorem spinProj_apply (x : H →L[ℂ] H) (hr : (x : H →ₗ[ℂ] H).HasFiniteRange)
    (_inst : FiniteDimensional ℂ (spinSpace x) := finiteDimensional_spinSpace hr) (u : H) :
    spinProj x hr u = (spinSpace x).starProjection u := by
  have : FiniteDimensional ℂ (spinSpace x) := _inst
  rfl

/-- `spinProj x hr` maps every `u : H` into `spinSpace x`. -/
theorem spinProj_mem_spinSpace (x : H →L[ℂ] H)
    (hr : (x : H →ₗ[ℂ] H).HasFiniteRange) (u : H) :
    spinProj x hr u ∈ spinSpace x := by
  have _ : FiniteDimensional ℂ (spinSpace x) := finiteDimensional_spinSpace hr
  rw [spinProj_apply]
  exact Submodule.starProjection_apply_mem (spinSpace x) u

/-- `spinProj x hr u = u` if and only if `u ∈ spinSpace x`. -/
theorem spinProj_eq_self_iff (x : H →L[ℂ] H)
    (hr : (x : H →ₗ[ℂ] H).HasFiniteRange) {u : H} :
    spinProj x hr u = u ↔ u ∈ spinSpace x := by
  have _ : FiniteDimensional ℂ (spinSpace x) := finiteDimensional_spinSpace hr
  rw [spinProj_apply]
  exact Submodule.starProjection_eq_self_iff

/-- `spinProj x hr` is symmetric. -/
theorem spinProj_isSymmetric (x : H →L[ℂ] H)
    (hr : (x : H →ₗ[ℂ] H).HasFiniteRange) :
    (spinProj x hr : H →ₗ[ℂ] H).IsSymmetric := by
  have _ : FiniteDimensional ℂ (spinSpace x) := finiteDimensional_spinSpace hr
  simpa [spinProj_def] using Submodule.starProjection_isSymmetric (spinSpace x)

/-- `spinProj x hr` is self-adjoint on a complete Hilbert space. -/
theorem isSelfAdjoint_spinProj [CompleteSpace H] (x : H →L[ℂ] H)
    (hr : (x : H →ₗ[ℂ] H).HasFiniteRange) : IsSelfAdjoint (spinProj x hr) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (spinProj_isSymmetric x hr)

/-- `spinProj x hr` is idempotent. -/
theorem spinProj_mul_spinProj (x : H →L[ℂ] H)
    (hr : (x : H →ₗ[ℂ] H).HasFiniteRange) :
    spinProj x hr * spinProj x hr = spinProj x hr := by
  have _ : FiniteDimensional ℂ (spinSpace x) := finiteDimensional_spinSpace hr
  ext u
  change spinProj x hr (spinProj x hr u) = spinProj x hr u
  rw [spinProj_eq_self_iff]
  exact spinProj_mem_spinSpace x hr u

/-- `spinProj x hr * x = x`. -/
theorem spinProj_mul_self (x : H →L[ℂ] H)
    (hr : (x : H →ₗ[ℂ] H).HasFiniteRange) :
    spinProj x hr * x = x := by
  ext u
  change spinProj x hr (x u) = x u
  rw [spinProj_eq_self_iff]
  exact apply_mem_spinSpace x u

/-- `x * spinProj x hr = x` when `x` is self-adjoint. -/
theorem self_mul_spinProj [CompleteSpace H] {x : H →L[ℂ] H} (hx : IsSelfAdjoint x)
    (hr : (x : H →ₗ[ℂ] H).HasFiniteRange) :
    x * spinProj x hr = x := by
  have _ : FiniteDimensional ℂ (spinSpace x) := finiteDimensional_spinSpace hr
  ext u
  change x (spinProj x hr u) = x u
  rw [spinProj_apply]
  have hsub : u - (spinSpace x).starProjection u ∈ (spinSpace x)ᗮ :=
    Submodule.sub_starProjection_mem_orthogonal u
  have hzero : x (u - (spinSpace x).starProjection u) = 0 :=
    apply_eq_zero_of_mem_spinSpace_orthogonal hx hsub
  rw [map_sub, sub_eq_zero] at hzero
  exact hzero.symm

/-- The **spin inner product** `≺u | v≻_x = -⟪u, x v⟫_ℂ` (`tracedynamics.tex:513`). -/
def spinInner (x : H →L[ℂ] H) (u v : H) : ℂ :=
  -⟪u, x v⟫_ℂ

/-- Definitional formula for `spinInner`. -/
theorem spinInner_def (x : H →L[ℂ] H) (u v : H) :
    spinInner x u v = -⟪u, x v⟫_ℂ := by rfl

/-- `spinInner` is Hermitian when `x` is self-adjoint. -/
theorem spinInner_conj_symm [CompleteSpace H] {x : H →L[ℂ] H} (hx : IsSelfAdjoint x) (u v : H) :
    conj (spinInner x u v) = spinInner x v u := by
  rw [spinInner_def, spinInner_def, map_neg, inner_conj_symm]
  have hsym : ⟪x v, u⟫_ℂ = ⟪v, x u⟫_ℂ := by
    simpa using ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hx v u
  rw [hsym]

/-- The **physical wave function** `ψ^u(x) = π_x u ∈ S_x` associated with `u ∈ H`
(`tracedynamics.tex:516-519, 1322`). -/
noncomputable def physicalWaveFunction (x : H →L[ℂ] H)
    (hr : (x : H →ₗ[ℂ] H).HasFiniteRange) (u : H) : H :=
  spinProj x hr u

/-- Definitional formula for `physicalWaveFunction`. -/
theorem physicalWaveFunction_def (x : H →L[ℂ] H)
    (hr : (x : H →ₗ[ℂ] H).HasFiniteRange) (u : H) :
    physicalWaveFunction x hr u = spinProj x hr u := by rfl

/-- `physicalWaveFunction x hr u` lies in the spin space `spinSpace x`. -/
theorem physicalWaveFunction_mem_spinSpace (x : H →L[ℂ] H)
    (hr : (x : H →ₗ[ℂ] H).HasFiniteRange) (u : H) :
    physicalWaveFunction x hr u ∈ spinSpace x :=
  spinProj_mem_spinSpace x hr u

/-- Trace of `x : H →L[ℂ] H` restricted to its finite-dimensional spin space `spinSpace x`,
returning `0` when `x` does not have finite range. -/
noncomputable def spinTrace (x : H →L[ℂ] H) : ℂ := by
  classical
  exact if hr : (x : H →ₗ[ℂ] H).HasFiniteRange then
    have : FiniteDimensional ℂ (spinSpace x) := finiteDimensional_spinSpace hr
    LinearMap.trace ℂ (spinSpace x) (spinRestriction x)
  else 0

/-- Evaluation of `spinTrace` when `x` has finite range. -/
theorem spinTrace_of_hasFiniteRange (x : H →L[ℂ] H)
    (hr : (x : H →ₗ[ℂ] H).HasFiniteRange) :
    have _inst : FiniteDimensional ℂ (spinSpace x) := finiteDimensional_spinSpace hr
    spinTrace x = LinearMap.trace ℂ (spinSpace x) (spinRestriction x) := by
  classical
  dsimp [spinTrace]
  split_ifs
  rfl

end SpinStructures

section ClosedChainAndCausalStructure

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The closed-chain operator `x * y` restricted to `spinSpace x`, used to extract the `2n`
nontrivial eigenvalues `λ^{xy}_1, ..., λ^{xy}_{2n}` (`tracedynamics.tex:453-462`). -/
def closedChainRestrict (x y : H →L[ℂ] H) : spinSpace x →ₗ[ℂ] spinSpace x where
  toFun v := ⟨x (y v.1), apply_mem_spinSpace x (y v.1)⟩
  map_add' u v := Subtype.ext (by simp [map_add])
  map_smul' c v := Subtype.ext (by simp [map_smul])

/-- Evaluation formula for `closedChainRestrict`. -/
@[simp, grind =]
theorem closedChainRestrict_apply (x y : H →L[ℂ] H) (v : spinSpace x) :
    (closedChainRestrict x y v : H) = x (y v.1) := by rfl

/-- The characteristic polynomial of `x * y` padded with zeros to degree `2 * n` when `x` has
finite range, and `0` otherwise (`tracedynamics.tex:457-462`). -/
noncomputable def closedChainPoly (n : ℕ) (x y : H →L[ℂ] H) : ℂ[X] := by
  classical
  exact if hr : (x : H →ₗ[ℂ] H).HasFiniteRange then
    have : FiniteDimensional ℂ (spinSpace x) := finiteDimensional_spinSpace hr
    Polynomial.X ^ (2 * n - Module.finrank ℂ (spinSpace x)) * (closedChainRestrict x y).charpoly
  else 0

/-- Formula for `closedChainPoly` when `x` has finite range. -/
theorem closedChainPoly_of_hasFiniteRange (n : ℕ) {x : H →L[ℂ] H} (y : H →L[ℂ] H)
    (hr : (x : H →ₗ[ℂ] H).HasFiniteRange) :
    have _inst : FiniteDimensional ℂ (spinSpace x) := finiteDimensional_spinSpace hr
    closedChainPoly n x y =
      Polynomial.X ^ (2 * n - Module.finrank ℂ (spinSpace x)) *
        (closedChainRestrict x y).charpoly := by
  classical
  dsimp [closedChainPoly]
  split_ifs
  rfl

/-- The multiset of `2n` closed-chain eigenvalues `λ^{xy}_1, ..., λ^{xy}_{2n} ∈ ℂ`, counting
algebraic multiplicities (`tracedynamics.tex:457-462, 487-489`). -/
noncomputable def closedChainEigenvalues (n : ℕ) (x y : H →L[ℂ] H) : Multiset ℂ :=
  (closedChainPoly n x y).roots

/-- Definitional formula for `closedChainEigenvalues`. -/
theorem closedChainEigenvalues_def (n : ℕ) (x y : H →L[ℂ] H) :
    closedChainEigenvalues n x y = (closedChainPoly n x y).roots := by rfl

/-- For `x ∈ causalFermionSpace H n`, `closedChainPoly n x y` is monic of degree `2 * n`
and splits over `ℂ`, so `closedChainEigenvalues n x y` has cardinality `2 * n`. -/
theorem card_closedChainEigenvalues [CompleteSpace H] {n : ℕ} {x : H →L[ℂ] H}
    (hx : x ∈ causalFermionSpace H n) (y : H →L[ℂ] H) :
    (closedChainEigenvalues n x y).card = 2 * n := by
  have hr : (x : H →ₗ[ℂ] H).HasFiniteRange := (mem_causalFermionSpace_iff.mp hx).2.1
  have _ : FiniteDimensional ℂ (spinSpace x) := finiteDimensional_spinSpace hr
  have hle : Module.finrank ℂ (spinSpace x) ≤ 2 * n := finrank_spinSpace_le_two_mul hx
  have hpoly : closedChainPoly n x y =
      Polynomial.X ^ (2 * n - Module.finrank ℂ (spinSpace x)) *
        (closedChainRestrict x y).charpoly :=
    closedChainPoly_of_hasFiniteRange n y hr
  have hsplits : (closedChainPoly n x y).Splits := IsAlgClosed.splits _
  rw [closedChainEigenvalues_def, hsplits.natDegree_eq_card_roots.symm, hpoly,
    Polynomial.natDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero)
      (LinearMap.charpoly_monic _).ne_zero,
    Polynomial.natDegree_X_pow, LinearMap.charpoly_natDegree]
  omega

/-- Symmetry of the closed-chain characteristic polynomial `closedChainPoly n x y` for
`x, y ∈ causalFermionSpace H n`: `x * y` and `y * x` share the same nonzero spectrum with
algebraic multiplicities. -/
theorem closedChainPoly_symm [CompleteSpace H] {n : ℕ} {x y : H →L[ℂ] H}
    (hx : x ∈ causalFermionSpace H n) (hy : y ∈ causalFermionSpace H n) :
    closedChainPoly n x y = closedChainPoly n y x := by
  have hrx : (x : H →ₗ[ℂ] H).HasFiniteRange := (mem_causalFermionSpace_iff.mp hx).2.1
  have hry : (y : H →ₗ[ℂ] H).HasFiniteRange := (mem_causalFermionSpace_iff.mp hy).2.1
  have _ : FiniteDimensional ℂ (spinSpace x) := finiteDimensional_spinSpace hrx
  have _ : FiniteDimensional ℂ (spinSpace y) := finiteDimensional_spinSpace hry
  set dx := Module.finrank ℂ (spinSpace x)
  set dy := Module.finrank ℂ (spinSpace y)
  have hlex : dx ≤ 2 * n := finrank_spinSpace_le_two_mul hx
  have hley : dy ≤ 2 * n := finrank_spinSpace_le_two_mul hy
  let bx := Module.finBasis ℂ (spinSpace x)
  let by_ := Module.finBasis ℂ (spinSpace y)
  let A : spinSpace y →ₗ[ℂ] spinSpace x :=
    { toFun := fun v ↦ ⟨x v.1, apply_mem_spinSpace x v.1⟩
      map_add' := fun u v ↦ Subtype.ext (by simp)
      map_smul' := fun c v ↦ Subtype.ext (by simp) }
  let B : spinSpace x →ₗ[ℂ] spinSpace y :=
    { toFun := fun v ↦ ⟨y v.1, apply_mem_spinSpace y v.1⟩
      map_add' := fun u v ↦ Subtype.ext (by simp)
      map_smul' := fun c v ↦ Subtype.ext (by simp) }
  have hAB : A.comp B = closedChainRestrict x y := by ext v; rfl
  have hBA : B.comp A = closedChainRestrict y x := by ext v; rfl
  let MA := LinearMap.toMatrix by_ bx A
  let MB := LinearMap.toMatrix bx by_ B
  have hcAB : (closedChainRestrict x y).charpoly = (MA * MB).charpoly := by
    rw [← LinearMap.charpoly_toMatrix (closedChainRestrict x y) bx, ← hAB,
      LinearMap.toMatrix_comp bx by_ bx A B]
  have hcBA : (closedChainRestrict y x).charpoly = (MB * MA).charpoly := by
    rw [← LinearMap.charpoly_toMatrix (closedChainRestrict y x) by_, ← hBA,
      LinearMap.toMatrix_comp by_ bx by_ B A]
  have hcomm := Matrix.charpoly_mul_comm' MA MB
  simp only [Fintype.card_fin] at hcomm
  rw [← hcAB, ← hcBA] at hcomm
  have hpx := closedChainPoly_of_hasFiniteRange n y hrx
  have hpy := closedChainPoly_of_hasFiniteRange n x hry
  have hpow : (Polynomial.X : ℂ[X]) ^ (dx + dy) * closedChainPoly n x y =
      (Polynomial.X : ℂ[X]) ^ (dx + dy) * closedChainPoly n y x := by
    calc
      (Polynomial.X : ℂ[X]) ^ (dx + dy) * closedChainPoly n x y
          = Polynomial.X ^ (dx + dy) *
              (Polynomial.X ^ (2 * n - dx) * (closedChainRestrict x y).charpoly) := by rw [hpx]
      _ = Polynomial.X ^ (dx + dy + (2 * n - dx)) * (closedChainRestrict x y).charpoly := by
            rw [← mul_assoc, ← pow_add]
      _ = Polynomial.X ^ (2 * n) * (Polynomial.X ^ dy * (closedChainRestrict x y).charpoly) := by
            have hexp : dx + dy + (2 * n - dx) = 2 * n + dy := by omega
            rw [hexp, pow_add, mul_assoc]
      _ = Polynomial.X ^ (2 * n) * (Polynomial.X ^ dx * (closedChainRestrict y x).charpoly) := by
            rw [hcomm]
      _ = Polynomial.X ^ (dx + dy + (2 * n - dy)) * (closedChainRestrict y x).charpoly := by
            have hexp : dx + dy + (2 * n - dy) = 2 * n + dx := by omega
            rw [← mul_assoc, ← pow_add, ← hexp]
      _ = Polynomial.X ^ (dx + dy) *
              (Polynomial.X ^ (2 * n - dy) * (closedChainRestrict y x).charpoly) := by
            rw [pow_add, mul_assoc]
      _ = (Polynomial.X : ℂ[X]) ^ (dx + dy) * closedChainPoly n y x := by rw [hpy]
  exact mul_left_cancel₀ (pow_ne_zero _ Polynomial.X_ne_zero) hpow

/-- Symmetry of `closedChainEigenvalues n x y` for `x, y ∈ causalFermionSpace H n`. -/
theorem closedChainEigenvalues_symm [CompleteSpace H] {n : ℕ} {x y : H →L[ℂ] H}
    (hx : x ∈ causalFermionSpace H n) (hy : y ∈ causalFermionSpace H n) :
    closedChainEigenvalues n x y = closedChainEigenvalues n y x := by
  rw [closedChainEigenvalues_def, closedChainEigenvalues_def, closedChainPoly_symm hx hy]

/-- On the diagonal `y = x`, `closedChainPoly n x x` has roots given by the squares of the
eigenvalues of `spinRestriction x` padded by `2 * n - finrank (spinSpace x)` zeros. -/
theorem closedChainPoly_self [CompleteSpace H] {n : ℕ} {x : H →L[ℂ] H}
    (hx : x ∈ causalFermionSpace H n) :
    have _inst : FiniteDimensional ℂ (spinSpace x) :=
      finiteDimensional_spinSpace (mem_causalFermionSpace_iff.mp hx).2.1
    closedChainPoly n x x =
      Polynomial.X ^ (2 * n - Module.finrank ℂ (spinSpace x)) *
        ∏ i : Fin (Module.finrank ℂ (spinSpace x)),
          (Polynomial.X -
            Polynomial.C (((isSymmetric_spinRestriction
              (mem_causalFermionSpace_iff.mp hx).1).eigenvalues rfl i : ℂ) ^ 2)) := by
  have hmem := mem_causalFermionSpace_iff.mp hx
  have _ : FiniteDimensional ℂ (spinSpace x) := finiteDimensional_spinSpace hmem.2.1
  set hxR := isSymmetric_spinRestriction hmem.1
  set b := hxR.eigenvectorBasis rfl
  have hsq : closedChainRestrict x x = spinRestriction x * spinRestriction x := by
    ext v; rfl
  have hmat : LinearMap.toMatrix b.toBasis b.toBasis (closedChainRestrict x x) =
      Matrix.diagonal fun i ↦ ((hxR.eigenvalues rfl i : ℂ) ^ 2) := by
    rw [hsq, Module.End.mul_eq_comp, LinearMap.toMatrix_comp b.toBasis b.toBasis b.toBasis,
      hxR.toMatrix_eigenvectorBasis rfl, Matrix.diagonal_mul_diagonal]
    ext i j
    simp [Matrix.diagonal_apply, pow_two]
  rw [closedChainPoly_of_hasFiniteRange n x hmem.2.1,
    ← LinearMap.charpoly_toMatrix (closedChainRestrict x x) b.toBasis, hmat,
    Matrix.charpoly_diagonal]

/-- Explicit multiset formula for `closedChainEigenvalues n x x`. -/
theorem closedChainEigenvalues_self [CompleteSpace H] {n : ℕ} {x : H →L[ℂ] H}
    (hx : x ∈ causalFermionSpace H n) :
    have _inst : FiniteDimensional ℂ (spinSpace x) :=
      finiteDimensional_spinSpace (mem_causalFermionSpace_iff.mp hx).2.1
    closedChainEigenvalues n x x =
      (2 * n - Module.finrank ℂ (spinSpace x)) • {0} +
        Finset.univ.val.map fun i : Fin (Module.finrank ℂ (spinSpace x)) ↦
          ((isSymmetric_spinRestriction
            (mem_causalFermionSpace_iff.mp hx).1).eigenvalues rfl i : ℂ) ^ 2 := by
  have hmem := mem_causalFermionSpace_iff.mp hx
  have _ : FiniteDimensional ℂ (spinSpace x) := finiteDimensional_spinSpace hmem.2.1
  let f : Fin (Module.finrank ℂ (spinSpace x)) → ℂ[X] := fun i ↦
    Polynomial.X - Polynomial.C (((isSymmetric_spinRestriction hmem.1).eigenvalues rfl i : ℂ) ^ 2)
  let p : ℂ[X] := ∏ i : Fin (Module.finrank ℂ (spinSpace x)), f i
  have hp_ne : p ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ Polynomial.X_sub_C_ne_zero _
  rw [closedChainEigenvalues_def, closedChainPoly_self hx,
    Polynomial.roots_mul (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) hp_ne),
    Polynomial.roots_X_pow]
  congr 1
  rw [show p = Finset.univ.prod f from rfl, Polynomial.roots_prod f Finset.univ hp_ne]
  simp only [f, Polynomial.roots_X_sub_C, Multiset.bind_singleton]

/-- The **causal Lagrangian** `L(x, y) = (1 / (4n)) ∑_{i,j} (|λ^{xy}_i| - |λ^{xy}_j|)^2`
(`tracedynamics.tex:465`). -/
noncomputable def causalLagrangian (n : ℕ) (x y : H →L[ℂ] H) : ℝ :=
  (1 / (4 * (n : ℝ))) *
    (((closedChainEigenvalues n x y).product (closedChainEigenvalues n x y)).map
      fun p ↦ (‖p.1‖ - ‖p.2‖) ^ 2).sum

/-- Definitional formula for `causalLagrangian`. -/
theorem causalLagrangian_def (n : ℕ) (x y : H →L[ℂ] H) :
    causalLagrangian n x y =
      (1 / (4 * (n : ℝ))) *
        (((closedChainEigenvalues n x y).product (closedChainEigenvalues n x y)).map
          fun p ↦ (‖p.1‖ - ‖p.2‖) ^ 2).sum := by rfl

/-- `causalLagrangian` is always nonnegative. -/
theorem causalLagrangian_nonneg (n : ℕ) (x y : H →L[ℂ] H) :
    0 ≤ causalLagrangian n x y := by
  rw [causalLagrangian_def]
  refine mul_nonneg (by positivity) (Multiset.sum_nonneg ?_)
  intro r hr
  rcases Multiset.mem_map.mp hr with ⟨p, _, rfl⟩
  exact sq_nonneg _

/-- `causalLagrangian` is symmetric in `x` and `y` for `x, y ∈ causalFermionSpace H n`. -/
theorem causalLagrangian_symm [CompleteSpace H] {n : ℕ} {x y : H →L[ℂ] H}
    (hx : x ∈ causalFermionSpace H n) (hy : y ∈ causalFermionSpace H n) :
    causalLagrangian n x y = causalLagrangian n y x := by
  rw [causalLagrangian_def, causalLagrangian_def, closedChainEigenvalues_symm hx hy]

private theorem sum_map_product_left {α γ : Type*} [AddCommMonoid γ]
    (s t : Multiset α) (f : α → α → γ) :
    ((s.product t).map fun p ↦ f p.1 p.2).sum =
      (s.map fun a ↦ (t.map fun b ↦ f a b).sum).sum := by
  change ((s ×ˢ t).map fun p ↦ f p.1 p.2).sum = _
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.cons_product, Multiset.map_add, Multiset.sum_add, ih,
      Multiset.map_cons, Multiset.sum_cons, Multiset.map_map]
    rfl

/-- Formula for `causalLagrangian n x y` in terms of any indexed enumeration `lam : Fin k → ℂ` of
the multiset `closedChainEigenvalues n x y`. -/
theorem causalLagrangian_eq_of_ordered {n k : ℕ} {x y : H →L[ℂ] H} (lam : Fin k → ℂ)
    (hlam : Finset.univ.val.map lam = closedChainEigenvalues n x y) :
    causalLagrangian n x y =
      (1 / (4 * (n : ℝ))) * ∑ i : Fin k, ∑ j : Fin k, (‖lam i‖ - ‖lam j‖) ^ 2 := by
  rw [causalLagrangian_def, ← hlam, sum_map_product_left _ _ (fun a b ↦ (‖a‖ - ‖b‖) ^ 2)]
  congr 1
  rw [Multiset.map_map]
  simp only [Function.comp_apply, Multiset.map_map]
  simp only [Finset.sum_map_val]

/-- The **causal action** `S(ρ) = ∬ L(x, y) dρ(x) dρ(y)`
(`tracedynamics.tex:452`). -/
noncomputable def causalAction [CompleteSpace H] [TopologicalSpace.SeparableSpace H] {n : ℕ}
    (cfs : CausalFermionSystem H n) : ℝ :=
  let _inst := cfs.measSpace
  ∫ p : causalFermionSpace H n × causalFermionSpace H n,
    causalLagrangian n p.1.1 p.2.1 ∂(cfs.measure.prod cfs.measure)

/-- The **boundedness functional** `T(ρ) = ∬ (∑ |λ^{xy}_j|)^2 dρ(x) dρ(y)`
(`tracedynamics.tex:471-473`). -/
noncomputable def boundednessFunctional [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    {n : ℕ} (cfs : CausalFermionSystem H n) : ℝ :=
  let _inst := cfs.measSpace
  ∫ p : causalFermionSpace H n × causalFermionSpace H n,
    ((closedChainEigenvalues n p.1.1 p.2.1).map norm).sum ^ 2 ∂(cfs.measure.prod cfs.measure)

/-- Total volume `ρ(F_n)` for the volume constraint (`tracedynamics.tex:469`). -/
noncomputable def volumeFunctional [CompleteSpace H] [TopologicalSpace.SeparableSpace H] {n : ℕ}
    (cfs : CausalFermionSystem H n) : ENNReal :=
  cfs.measure Set.univ

/-- Integrated trace `∫ Tr(x) dρ(x)` for the trace constraint (`tracedynamics.tex:470`). -/
noncomputable def traceFunctional [CompleteSpace H] [TopologicalSpace.SeparableSpace H] {n : ℕ}
    (cfs : CausalFermionSystem H n) : ℂ :=
  let _inst := cfs.measSpace
  ∫ x : causalFermionSpace H n, spinTrace x.1 ∂cfs.measure

/-- Spacelike separation of `x, y ∈ F_n`: all closed-chain eigenvalues have equal modulus
(`tracedynamics.tex:486-492`). -/
def IsSpacelike [CompleteSpace H] (n : ℕ) (x y : H →L[ℂ] H) : Prop :=
  x ∈ causalFermionSpace H n ∧ y ∈ causalFermionSpace H n ∧
    ∀ μ ∈ closedChainEigenvalues n x y, ∀ ν ∈ closedChainEigenvalues n x y, ‖μ‖ = ‖ν‖

/-- Timelike separation of `x, y ∈ F_n`: all closed-chain eigenvalues are real and do not all
have the same modulus (`tracedynamics.tex:492-493`). -/
def IsTimelike [CompleteSpace H] (n : ℕ) (x y : H →L[ℂ] H) : Prop :=
  x ∈ causalFermionSpace H n ∧ y ∈ causalFermionSpace H n ∧
    (∀ μ ∈ closedChainEigenvalues n x y, μ.im = 0) ∧
    ∃ μ ∈ closedChainEigenvalues n x y, ∃ ν ∈ closedChainEigenvalues n x y, ‖μ‖ ≠ ‖ν‖

/-- Lightlike separation of `x, y ∈ F_n`: not all closed-chain eigenvalues are real and they do
not all have the same modulus (`tracedynamics.tex:494-496`). -/
def IsLightlike [CompleteSpace H] (n : ℕ) (x y : H →L[ℂ] H) : Prop :=
  x ∈ causalFermionSpace H n ∧ y ∈ causalFermionSpace H n ∧
    (∃ μ ∈ closedChainEigenvalues n x y, μ.im ≠ 0) ∧
    ∃ μ ∈ closedChainEigenvalues n x y, ∃ ν ∈ closedChainEigenvalues n x y, ‖μ‖ ≠ ‖ν‖

/-- Characterization of `IsSpacelike n x y`. -/
@[simp, grind =]
theorem isSpacelike_iff [CompleteSpace H] {n : ℕ} {x y : H →L[ℂ] H} :
    IsSpacelike n x y ↔
      x ∈ causalFermionSpace H n ∧ y ∈ causalFermionSpace H n ∧
        ∀ μ ∈ closedChainEigenvalues n x y, ∀ ν ∈ closedChainEigenvalues n x y, ‖μ‖ = ‖ν‖ := by
  exact Iff.rfl

/-- Characterization of `IsTimelike n x y`. -/
@[simp, grind =]
theorem isTimelike_iff [CompleteSpace H] {n : ℕ} {x y : H →L[ℂ] H} :
    IsTimelike n x y ↔
      x ∈ causalFermionSpace H n ∧ y ∈ causalFermionSpace H n ∧
        (∀ μ ∈ closedChainEigenvalues n x y, μ.im = 0) ∧
        ∃ μ ∈ closedChainEigenvalues n x y, ∃ ν ∈ closedChainEigenvalues n x y, ‖μ‖ ≠ ‖ν‖ := by
  exact Iff.rfl

/-- Characterization of `IsLightlike n x y`. -/
@[simp, grind =]
theorem isLightlike_iff [CompleteSpace H] {n : ℕ} {x y : H →L[ℂ] H} :
    IsLightlike n x y ↔
      x ∈ causalFermionSpace H n ∧ y ∈ causalFermionSpace H n ∧
        (∃ μ ∈ closedChainEigenvalues n x y, μ.im ≠ 0) ∧
        ∃ μ ∈ closedChainEigenvalues n x y, ∃ ν ∈ closedChainEigenvalues n x y, ‖μ‖ ≠ ‖ν‖ := by
  exact Iff.rfl

/-- Trichotomy of causal relations on `causalFermionSpace H n` (`tracedynamics.tex:486-496`). -/
theorem causal_trichotomy [CompleteSpace H] {n : ℕ} {x y : H →L[ℂ] H}
    (hx : x ∈ causalFermionSpace H n) (hy : y ∈ causalFermionSpace H n) :
    IsSpacelike n x y ∨ IsTimelike n x y ∨ IsLightlike n x y := by
  by_cases hsp : ∀ μ ∈ closedChainEigenvalues n x y, ∀ ν ∈ closedChainEigenvalues n x y, ‖μ‖ = ‖ν‖
  · exact Or.inl ⟨hx, hy, hsp⟩
  · push Not at hsp
    by_cases hre : ∀ μ ∈ closedChainEigenvalues n x y, μ.im = 0
    · exact Or.inr (Or.inl ⟨hx, hy, hre, hsp⟩)
    · push Not at hre
      exact Or.inr (Or.inr ⟨hx, hy, hre, hsp⟩)

/-- Spacelike pairs are not timelike. -/
theorem not_isTimelike_of_isSpacelike [CompleteSpace H] {n : ℕ} {x y : H →L[ℂ] H}
    (h : IsSpacelike n x y) : ¬ IsTimelike n x y := by
  intro ⟨_, _, _, μ, hμ, ν, hν, hne⟩
  exact hne (h.2.2 μ hμ ν hν)

/-- Spacelike pairs are not lightlike. -/
theorem not_isLightlike_of_isSpacelike [CompleteSpace H] {n : ℕ} {x y : H →L[ℂ] H}
    (h : IsSpacelike n x y) : ¬ IsLightlike n x y := by
  intro ⟨_, _, _, μ, hμ, ν, hν, hne⟩
  exact hne (h.2.2 μ hμ ν hν)

/-- Timelike pairs are not lightlike. -/
theorem not_isLightlike_of_isTimelike [CompleteSpace H] {n : ℕ} {x y : H →L[ℂ] H}
    (h : IsTimelike n x y) : ¬ IsLightlike n x y := by
  intro ⟨_, _, ⟨μ, hμ, him⟩, _⟩
  exact him (h.2.2.1 μ hμ)

/-- Vanishing of the causal Lagrangian for spacelike pairs (`tracedynamics.tex:500-505`). -/
theorem causalLagrangian_eq_zero_of_isSpacelike [CompleteSpace H] {n : ℕ} {x y : H →L[ℂ] H}
    (h : IsSpacelike n x y) : causalLagrangian n x y = 0 := by
  rw [causalLagrangian_def]
  have hzero : (((closedChainEigenvalues n x y).product (closedChainEigenvalues n x y)).map
      fun p ↦ (‖p.1‖ - ‖p.2‖) ^ 2).sum = 0 := by
    refine Multiset.sum_eq_zero ?_
    intro r hr
    rcases Multiset.mem_map.mp hr with ⟨⟨μ, ν⟩, hmem, rfl⟩
    rcases Multiset.mem_product.mp hmem with ⟨hμ, hν⟩
    rw [h.2.2 μ hμ ν hν, sub_self, sq, mul_zero]
  rw [hzero, mul_zero]

private theorem multiset_eq_zero_of_nonneg_of_sum_eq_zero {M : Multiset ℝ}
    (hnonneg : ∀ r ∈ M, 0 ≤ r) (hsum : M.sum = 0) : ∀ r ∈ M, r = 0 := by
  induction M using Multiset.induction_on with
  | empty => intro r hr; simp at hr
  | cons a s ih =>
    intro r hr
    have ha : 0 ≤ a := hnonneg a (Multiset.mem_cons_self a s)
    have hs_nonneg : ∀ z ∈ s, 0 ≤ z := fun z hz ↦ hnonneg z (Multiset.mem_cons_of_mem hz)
    have hs : 0 ≤ s.sum := Multiset.sum_nonneg hs_nonneg
    rw [Multiset.sum_cons] at hsum
    rcases Multiset.mem_cons.mp hr with rfl | hrs
    · linarith
    · exact ih hs_nonneg (by linarith) r hrs

/-- For `0 < n` and `x, y ∈ causalFermionSpace H n`, the causal Lagrangian vanishes if and only
if `x` and `y` are spacelike separated (`tracedynamics.tex:500-505`). -/
theorem causalLagrangian_eq_zero_iff_isSpacelike [CompleteSpace H] {n : ℕ} (hn : 0 < n)
    {x y : H →L[ℂ] H} (hx : x ∈ causalFermionSpace H n) (hy : y ∈ causalFermionSpace H n) :
    causalLagrangian n x y = 0 ↔ IsSpacelike n x y := by
  refine ⟨fun hL ↦ ?_, causalLagrangian_eq_zero_of_isSpacelike⟩
  refine ⟨hx, hy, fun μ hμ ν hν ↦ ?_⟩
  rw [causalLagrangian_def, mul_eq_zero] at hL
  have hden : (1 : ℝ) / (4 * (n : ℝ)) ≠ 0 := by positivity
  set M := ((closedChainEigenvalues n x y).product (closedChainEigenvalues n x y)).map
    fun p ↦ (‖p.1‖ - ‖p.2‖) ^ 2
  have hsum : M.sum = 0 := hL.resolve_left hden
  have hnonneg : ∀ r ∈ M, 0 ≤ r := by
    rintro r hr
    rcases Multiset.mem_map.mp hr with ⟨p, _, rfl⟩
    exact sq_nonneg _
  have hmem : (‖μ‖ - ‖ν‖) ^ 2 ∈ M :=
    Multiset.mem_map.mpr ⟨(μ, ν), Multiset.mem_product.mpr ⟨hμ, hν⟩, rfl⟩
  have hsq : (‖μ‖ - ‖ν‖) ^ 2 = 0 :=
    multiset_eq_zero_of_nonneg_of_sum_eq_zero hnonneg hsum _ hmem
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)

end ClosedChainAndCausalStructure

section NonVacuityWitness

private noncomputable def diagOp4 (d : Fin 4 → ℝ) :
    EuclideanSpace ℂ (Fin 4) →L[ℂ] EuclideanSpace ℂ (Fin 4) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 (fun i ↦ (d i : ℂ) * v i)
      map_add' := fun u v ↦ by ext i; simp [mul_add]
      map_smul' := fun c v ↦ by ext i; simp; ring }

private theorem diagOp4_apply (d : Fin 4 → ℝ) (v : EuclideanSpace ℂ (Fin 4)) (i : Fin 4) :
    diagOp4 d v i = (d i : ℂ) * v i := rfl

private theorem isSelfAdjoint_diagOp4 (d : Fin 4 → ℝ) : IsSelfAdjoint (diagOp4 d) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro u v
  simp only [PiLp.inner_apply, ContinuousLinearMap.coe_coe, diagOp4_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  ring

private theorem diagOp4_mem_causalFermionSpace (d : Fin 4 → ℝ)
    (hpos : (Finset.univ.filter fun i ↦ 0 < d i).card ≤ 2)
    (hneg : (Finset.univ.filter fun i ↦ d i < 0).card ≤ 2) :
    diagOp4 d ∈ causalFermionSpace (EuclideanSpace ℂ (Fin 4)) 2 := by
  classical
  have hfin : ((diagOp4 d : EuclideanSpace ℂ (Fin 4) →L[ℂ] EuclideanSpace ℂ (Fin 4)) :
      EuclideanSpace ℂ (Fin 4) →ₗ[ℂ] EuclideanSpace ℂ (Fin 4)).HasFiniteRange :=
    LinearMap.hasFiniteRange_iff_range.mpr (IsNoetherian.noetherian _)
  refine ⟨isSelfAdjoint_diagOp4 d, hfin, ?_, ?_⟩
  · have hsub : posEigenSubspace (diagOp4 d) ≤
        Submodule.span ℂ ((fun i ↦ (EuclideanSpace.basisFun (Fin 4) ℂ) i) ''
          {i : Fin 4 | 0 < d i}) := by
      rw [posEigenSubspace_def]
      refine iSup₂_le fun μ hμ v hv ↦ ?_
      rw [Module.End.mem_eigenspace_iff] at hv
      have hrepr := (EuclideanSpace.basisFun (Fin 4) ℂ).toBasis.sum_repr v
      rw [← hrepr]
      refine Submodule.sum_mem _ fun i _ ↦ ?_
      by_cases hi : 0 < d i
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
      · have hvi : v i = 0 := by
          have hv_i := congrArg (fun w : EuclideanSpace ℂ (Fin 4) ↦ w i) hv
          change diagOp4 d v i = ((μ : ℂ) • v) i at hv_i
          rw [diagOp4_apply] at hv_i
          have hne : (d i : ℂ) ≠ (μ : ℂ) := fun hceq ↦
            hi ((Complex.ofReal_inj.mp hceq).symm ▸ hμ)
          have hmul : ((d i : ℂ) - (μ : ℂ)) * v i = 0 := by
            simpa [sub_mul, sub_eq_zero] using hv_i
          exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hne)
        have hcoeff : ((EuclideanSpace.basisFun (Fin 4) ℂ).toBasis.repr v) i = 0 := by
          simp [EuclideanSpace.basisFun, hvi]
        simp [hcoeff]
    have hcard : (((fun i ↦ (EuclideanSpace.basisFun (Fin 4) ℂ) i) ''
        {i : Fin 4 | 0 < d i}).toFinset).card ≤ 2 := by
      rw [Set.toFinset_image]
      refine (Finset.card_image_le).trans ?_
      convert hpos using 2
      ext i; simp
    exact (Submodule.finrank_mono hsub).trans ((finrank_span_le_card _).trans hcard)
  · have hsub : negEigenSubspace (diagOp4 d) ≤
        Submodule.span ℂ ((fun i ↦ (EuclideanSpace.basisFun (Fin 4) ℂ) i) ''
          {i : Fin 4 | d i < 0}) := by
      rw [negEigenSubspace_def]
      refine iSup₂_le fun μ hμ v hv ↦ ?_
      rw [Module.End.mem_eigenspace_iff] at hv
      have hrepr := (EuclideanSpace.basisFun (Fin 4) ℂ).toBasis.sum_repr v
      rw [← hrepr]
      refine Submodule.sum_mem _ fun i _ ↦ ?_
      by_cases hi : d i < 0
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
      · have hvi : v i = 0 := by
          have hv_i := congrArg (fun w : EuclideanSpace ℂ (Fin 4) ↦ w i) hv
          change diagOp4 d v i = ((μ : ℂ) • v) i at hv_i
          rw [diagOp4_apply] at hv_i
          have hne : (d i : ℂ) ≠ (μ : ℂ) := fun hceq ↦
            hi ((Complex.ofReal_inj.mp hceq).symm ▸ hμ)
          have hmul : ((d i : ℂ) - (μ : ℂ)) * v i = 0 := by
            simpa [sub_mul, sub_eq_zero] using hv_i
          exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hne)
        have hcoeff : ((EuclideanSpace.basisFun (Fin 4) ℂ).toBasis.repr v) i = 0 := by
          simp [EuclideanSpace.basisFun, hvi]
        simp [hcoeff]
    have hcard : (((fun i ↦ (EuclideanSpace.basisFun (Fin 4) ℂ) i) ''
        {i : Fin 4 | d i < 0}).toFinset).card ≤ 2 := by
      rw [Set.toFinset_image]
      refine (Finset.card_image_le).trans ?_
      convert hneg using 2
      ext i; simp
    exact (Submodule.finrank_mono hsub).trans ((finrank_span_le_card _).trans hcard)

private noncomputable def witnessD0 : Fin 4 → ℝ := ![1, 1, -1, -1]
private noncomputable def witnessD1 : Fin 4 → ℝ := ![2, 1, -1, -2]

private noncomputable def witnessX :
    EuclideanSpace ℂ (Fin 4) →L[ℂ] EuclideanSpace ℂ (Fin 4) :=
  diagOp4 witnessD0

private noncomputable def witnessY :
    EuclideanSpace ℂ (Fin 4) →L[ℂ] EuclideanSpace ℂ (Fin 4) :=
  diagOp4 witnessD1

/-- Intended-domain non-vacuity witness on `EuclideanSpace ℂ (Fin 4)` with spin dimension `n = 2`:
exhibits a regular spacetime point operator `x ∈ F_2` (`rank = 4`), a second regular operator `y`,
a non-empty `CausalFermionSystem` with positive measure, a spacelike self-pair (`L(x, x) = 0`),
and a timelike pair (`L(x, y) > 0`). -/
theorem causalFermionSystem_nonvacuity_witness :
    ∃ (cfs : CausalFermionSystem (EuclideanSpace ℂ (Fin 4)) 2)
      (x y : EuclideanSpace ℂ (Fin 4) →L[ℂ] EuclideanSpace ℂ (Fin 4)),
      IsRegular 2 x ∧
      y ∈ causalFermionSpace (EuclideanSpace ℂ (Fin 4)) 2 ∧
      IsSpacelike 2 x x ∧
      IsTimelike 2 x y ∧
      causalLagrangian 2 x x = 0 ∧
      0 < causalLagrangian 2 x y ∧
      0 < volumeFunctional cfs := by
  have hx_mem : witnessX ∈ causalFermionSpace (EuclideanSpace ℂ (Fin 4)) 2 := by
    refine diagOp4_mem_causalFermionSpace witnessD0 ?_ ?_
    · have hf : Finset.univ.filter (fun i : Fin 4 ↦ 0 < witnessD0 i) = {0, 1} := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        fin_cases i <;> norm_num [witnessD0]
      rw [hf]; decide
    · have hf : Finset.univ.filter (fun i : Fin 4 ↦ witnessD0 i < 0) = {2, 3} := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        fin_cases i <;> norm_num [witnessD0]
      rw [hf]; decide
  have hy_mem : witnessY ∈ causalFermionSpace (EuclideanSpace ℂ (Fin 4)) 2 := by
    refine diagOp4_mem_causalFermionSpace witnessD1 ?_ ?_
    · have hf : Finset.univ.filter (fun i : Fin 4 ↦ 0 < witnessD1 i) = {0, 1} := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        fin_cases i <;> norm_num [witnessD1]
      rw [hf]; decide
    · have hf : Finset.univ.filter (fun i : Fin 4 ↦ witnessD1 i < 0) = {2, 3} := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        fin_cases i <;> norm_num [witnessD1]
      rw [hf]; decide
  have hx_spin : spinSpace witnessX = ⊤ := by
    rw [eq_top_iff]
    intro v _
    rw [mem_spinSpace_iff]
    refine ⟨witnessX v, ?_⟩
    ext i
    rw [witnessX, diagOp4_apply, diagOp4_apply]
    fin_cases i <;> simp [witnessD0]
  have hx_reg : IsRegular 2 witnessX := by
    refine ⟨hx_mem, ?_⟩
    rw [hx_spin, finrank_top]
    simp
  let b := (EuclideanSpace.basisFun (Fin 4) ℂ).toBasis
  let e : spinSpace witnessX ≃ₗ[ℂ] EuclideanSpace ℂ (Fin 4) :=
    LinearEquiv.ofTop (spinSpace witnessX) hx_spin
  have hxy_eval : closedChainEigenvalues 2 witnessX witnessY =
      {(2 : ℂ), (1 : ℂ), (1 : ℂ), (2 : ℂ)} := by
    have hchar : (closedChainRestrict witnessX witnessY).charpoly =
        (Matrix.diagonal (fun i : Fin 4 ↦ (witnessD0 i : ℂ) * (witnessD1 i : ℂ))).charpoly := by
      rw [← LinearEquiv.charpoly_conj e (closedChainRestrict witnessX witnessY),
        ← LinearMap.charpoly_toMatrix _ b]
      congr 1
      ext i j
      rw [LinearMap.toMatrix_apply, LinearEquiv.conj_apply]
      have hval : e ((closedChainRestrict witnessX witnessY) (e.symm (b j))) =
          witnessX (witnessY (b j)) := rfl
      change (b.repr (e ((closedChainRestrict witnessX witnessY) (e.symm (b j))))) i = _
      rw [hval]
      have hxy : witnessX (witnessY (b j)) =
          ((witnessD0 j : ℂ) * (witnessD1 j : ℂ)) • b j := by
        ext k
        rw [witnessX, witnessY, diagOp4_apply, diagOp4_apply, PiLp.smul_apply, smul_eq_mul]
        simp only [b, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
        by_cases hjk : k = j
        · subst hjk
          simp [mul_comm]
        · simp [EuclideanSpace.single, hjk]
      rw [hxy, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
        b.repr_self, Finsupp.single_apply, Matrix.diagonal_apply]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Ne.symm hij]
    have hzero : 2 * 2 - Module.finrank ℂ (spinSpace witnessX) = 0 := by
      rw [hx_reg.2]
    let f : Fin 4 → ℂ[X] := fun i ↦
      Polynomial.X - Polynomial.C ((witnessD0 i : ℂ) * (witnessD1 i : ℂ))
    have hprod_ne : Finset.univ.prod f ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ Polynomial.X_sub_C_ne_zero _
    rw [closedChainEigenvalues_def, closedChainPoly_of_hasFiniteRange 2 witnessY
        (mem_causalFermionSpace_iff.mp hx_mem).2.1, hzero, pow_zero, one_mul, hchar,
      Matrix.charpoly_diagonal, Polynomial.roots_prod f Finset.univ hprod_ne]
    simp only [f, Polynomial.roots_X_sub_C, Multiset.bind_singleton]
    have huniv : (Finset.univ : Finset (Fin 4)).val = {0, 1, 2, 3} := by decide
    rw [huniv]
    simp only [Multiset.insert_eq_cons, Multiset.map_cons]
    norm_num [witnessD0, witnessD1]
  have hxx_eval : closedChainEigenvalues 2 witnessX witnessX =
      {(1 : ℂ), (1 : ℂ), (1 : ℂ), (1 : ℂ)} := by
    have hchar : (closedChainRestrict witnessX witnessX).charpoly =
        (Matrix.diagonal (fun _ : Fin 4 ↦ (1 : ℂ))).charpoly := by
      rw [← LinearEquiv.charpoly_conj e (closedChainRestrict witnessX witnessX),
        ← LinearMap.charpoly_toMatrix _ b]
      congr 1
      ext i j
      rw [LinearMap.toMatrix_apply, LinearEquiv.conj_apply]
      have hval : e ((closedChainRestrict witnessX witnessX) (e.symm (b j))) =
          witnessX (witnessX (b j)) := rfl
      change (b.repr (e ((closedChainRestrict witnessX witnessX) (e.symm (b j))))) i = _
      rw [hval]
      have hxx : witnessX (witnessX (b j)) = (1 : ℂ) • b j := by
        ext k
        rw [witnessX, diagOp4_apply, diagOp4_apply, one_smul]
        simp only [b, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
        by_cases hjk : k = j
        · subst hjk
          fin_cases k <;> simp [witnessD0]
        · simp [EuclideanSpace.single, hjk]
      rw [hxx, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
        b.repr_self, Finsupp.single_apply, Matrix.diagonal_apply]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Ne.symm hij]
    have hzero : 2 * 2 - Module.finrank ℂ (spinSpace witnessX) = 0 := by
      rw [hx_reg.2]
    let f : Fin 4 → ℂ[X] := fun _ ↦ Polynomial.X - Polynomial.C (1 : ℂ)
    have hprod_ne : Finset.univ.prod f ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ Polynomial.X_sub_C_ne_zero _
    rw [closedChainEigenvalues_def, closedChainPoly_of_hasFiniteRange 2 witnessX
        (mem_causalFermionSpace_iff.mp hx_mem).2.1, hzero, pow_zero, one_mul, hchar,
      Matrix.charpoly_diagonal, Polynomial.roots_prod f Finset.univ hprod_ne]
    simp only [f, Polynomial.roots_X_sub_C, Multiset.bind_singleton]
    rfl
  have hxx_sp : IsSpacelike 2 witnessX witnessX := by
    refine ⟨hx_mem, hx_mem, fun μ hμ ν hν ↦ ?_⟩
    rw [hxx_eval] at hμ hν
    rcases (by simpa using hμ : μ = 1) with rfl
    rcases (by simpa using hν : ν = 1) with rfl
    rfl
  have hxy_tl : IsTimelike 2 witnessX witnessY := by
    refine ⟨hx_mem, hy_mem, ?_, ?_⟩
    · intro μ hμ
      rw [hxy_eval] at hμ
      rcases (by simpa using hμ : μ = 2 ∨ μ = 1 ∨ μ = 2) with rfl | rfl | rfl <;> simp
    · refine ⟨2, by rw [hxy_eval]; simp, 1, by rw [hxy_eval]; simp, ?_⟩
      norm_num
  have hL_xx : causalLagrangian 2 witnessX witnessX = 0 :=
    causalLagrangian_eq_zero_of_isSpacelike hxx_sp
  have hL_xy_pos : 0 < causalLagrangian 2 witnessX witnessY := by
    by_contra hle
    have h0 : causalLagrangian 2 witnessX witnessY = 0 :=
      le_antisymm (not_lt.mp hle) (causalLagrangian_nonneg 2 witnessX witnessY)
    have hsp := (causalLagrangian_eq_zero_iff_isSpacelike (by omega) hx_mem hy_mem).mp h0
    exact not_isTimelike_of_isSpacelike hsp hxy_tl
  let cfs : CausalFermionSystem (EuclideanSpace ℂ (Fin 4)) 2 :=
    { measSpace := ⊤
      measure := @Measure.dirac (causalFermionSpace (EuclideanSpace ℂ (Fin 4)) 2) ⊤
        ⟨witnessX, hx_mem⟩ }
  refine ⟨cfs, witnessX, witnessY, hx_reg, hy_mem, hxx_sp, hxy_tl, hL_xx, hL_xy_pos, ?_⟩
  rw [volumeFunctional]
  let _inst : MeasurableSpace (causalFermionSpace (EuclideanSpace ℂ (Fin 4)) 2) := ⊤
  change (0 : ENNReal) < Measure.dirac (⟨witnessX, hx_mem⟩ :
    causalFermionSpace (EuclideanSpace ℂ (Fin 4)) 2) Set.univ
  rw [Measure.dirac_apply_of_mem (Set.mem_univ _)]
  exact zero_lt_one

end NonVacuityWitness

end Papers.arxiv_2603_05018

end
