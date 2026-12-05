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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2603_05018.CausalFermionDefs
public import Papers.arxiv_2603_05018.DiagonalAction
public import Papers.arxiv_2603_05018.SpectralTripleEmbedding
public import Papers.arxiv_2603_05018.TraceDynamicsAndBateman
public import TauCeti.Analysis.InnerProductSpace.Spectrum

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Local Correlation Operators, Closed-Chain Bounds, and CFS Two-Point Correlator

Completes the CFS and NCG–CFS–GTD bridge constructions from Sections 2.2, 2.3.3, and 3.7 of
Farnsworth–Finster–Paganini–Singh (`arXiv:2603.05018`, `tracedynamics.tex`):

1. **Local correlation operators** (`\label{define-F}`, `tracedynamics.tex:385-400`):
   basis-independent definition `⟪ψ, F(x) φ⟫ = -⟪ev ψ, J (ev φ)⟫`, orthonormal-basis matrix
   formula, self-adjointness, finite-rank signature inertia bound into `causalFermionSpace H n`,
   and the Dirac `(2, 2)` spin-dimension `n = 2` realization (`rank ≤ 4`).
2. **Closed-chain rank & spectral scale** (`tracedynamics.tex:430-431, 453-462, 678`):
   `finrank (spinSpace (x * y)) ≤ 2 * n`, nonzero closed-chain eigenvalue correspondence, and
   `Tr(L_P² D²) = ∑ (L_P λ_i)²`.
3. **CFS two-point correlator `P(x, y)`** (`tracedynamics.tex:549-550, 1286, 1329`):
   sum-over-basis realization `-∑_i ψ^{e_i}(x) ≺ψ^{e_i}(y) | φ≻_y = π_x (y φ)`, basis
   independence, sign comparison with line 1286, and `spinTrace (zeroExtendOp ξ D_F) = 0`.
4. **Unitary invariance & trace variation of `freeTraceLagrangian`**
   (`tracedynamics.tex:628, 636`).

All declarations are verified under standard Lean axioms.

## Source correspondence

* `tracedynamics.tex:385-400`: `localCorrelationOp`,
  `localCorrelationOp_inner`, `localCorrelationOp_matrix_entry`,
  `isSelfAdjoint_localCorrelationOp`, `hasFiniteRange_localCorrelationOp`,
  `localCorrelationOp_mem_causalFermionSpace`, `diracLocalCorrelationOp_mem_causalFermionSpace`,
  `diracLocalCorrelationOp_nonvacuity_witness`
* `tracedynamics.tex:430-431, 453-462, 678`: `spinSpace_mul_le`, `finrank_spinSpace_mul_le`,
  `rootMultiplicity_closedChainPoly_of_ne_zero`, `trace_scale_sq_dirac_eq_sum_eigenvalues`
* `tracedynamics.tex:549-550, 1286, 1329`: `cfsTwoPointCorrelator`,
  `cfsTwoPointCorrelatorOfBasis`, `cfsTwoPointCorrelatorOfBasis_eq`,
  `cfsTwoPointCorrelator_indep_of_basis`, `cfsTwoPointCorrelatorOfBasis_posSign_eq`,
  `spinTrace_zeroExtendOp_eq_zero`, `spinTrace_zeroExtendOp_evenSpectralTriple_eq_zero`
* `tracedynamics.tex:628, 636`: `freeTraceLagrangian_unitary_invariant`,
  `freeTraceLagrangian_first_variation`

## Formalization Notes

* Note on `tracedynamics.tex:550` vs. `1286`: line 550 includes the leading minus sign in
  `P(x, y) φ = -∑_i ψ^{e_i}(x) ≺ψ^{e_i}(y) | φ≻_y = π_x (y φ)`, whereas line 1286 omits the
  leading minus sign under the same `-⟪u, x v⟫` convention (`cfsTwoPointCorrelatorOfBasis_eq`
  vs. `cfsTwoPointCorrelatorOfBasis_posSign_eq`).
-/

public section

open scoped ComplexConjugate InnerProductSpace ComplexOrder
open Complex ContinuousLinearMap Filter

namespace Papers.arxiv_2603_05018

section LocalCorrelationOperators

variable {H S : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup S] [InnerProductSpace ℂ S]

section GeneralSpinSpace

variable [CompleteSpace S]

/-- The **local correlation operator** `F(x) = -ev† ∘ J ∘ ev : H →L[ℂ] H` associated with a
spinor-evaluation map `ev : H →L[ℂ] S` and self-adjoint signature operator `J : S →L[ℂ] S`
(`tracedynamics.tex:385-388`). -/
noncomputable def localCorrelationOp (ev : H →L[ℂ] S) (J : S →L[ℂ] S) : H →L[ℂ] H :=
  -(ev.adjoint ∘L J ∘L ev)

/-- Definitional formula for `localCorrelationOp`. -/
theorem localCorrelationOp_def (ev : H →L[ℂ] S) (J : S →L[ℂ] S) :
    localCorrelationOp ev J = -(ev.adjoint ∘L J ∘L ev) := by rfl

/-- Basis-independent defining relation `⟪ψ, F(x) φ⟫_ℂ = -⟪ev ψ, J (ev φ)⟫_ℂ`
(`tracedynamics.tex:388`). -/
theorem localCorrelationOp_inner (ev : H →L[ℂ] S) (J : S →L[ℂ] S) (ψ φ : H) :
    ⟪ψ, localCorrelationOp ev J φ⟫_ℂ = -⟪ev ψ, J (ev φ)⟫_ℂ := by
  rw [localCorrelationOp_def, neg_apply, inner_neg_right, comp_apply, comp_apply,
    ContinuousLinearMap.adjoint_inner_right]

/-- Orthonormal-basis matrix entry formula `⟪b_i, F(x) b_j⟫_ℂ = -⟪ev b_i, J (ev b_j)⟫_ℂ`
(`tracedynamics.tex:385`). -/
theorem localCorrelationOp_matrix_entry {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ H)
    (ev : H →L[ℂ] S) (J : S →L[ℂ] S) (i j : ι) :
    ⟪b i, localCorrelationOp ev J (b j)⟫_ℂ = -⟪ev (b i), J (ev (b j))⟫_ℂ :=
  localCorrelationOp_inner ev J (b i) (b j)

/-- `localCorrelationOp ev J` is self-adjoint whenever `J` is self-adjoint
(`tracedynamics.tex:395`). -/
theorem isSelfAdjoint_localCorrelationOp (ev : H →L[ℂ] S) {J : S →L[ℂ] S}
    (hJ : IsSelfAdjoint J) : IsSelfAdjoint (localCorrelationOp ev J) := by
  rw [localCorrelationOp_def, IsSelfAdjoint, star_neg, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.comp_assoc,
    (ContinuousLinearMap.star_eq_adjoint J).symm.trans hJ]

end GeneralSpinSpace

/-- When the local spin space `S` is finite-dimensional, `localCorrelationOp ev J` has finite
range (`tracedynamics.tex:395`). -/
theorem hasFiniteRange_localCorrelationOp [FiniteDimensional ℂ S] (ev : H →L[ℂ] S)
    (J : S →L[ℂ] S) : ((localCorrelationOp ev J : H →L[ℂ] H) : H →ₗ[ℂ] H).HasFiniteRange := by
  rw [LinearMap.hasFiniteRange_iff_range, Submodule.fg_iff_finiteDimensional]
  have hle : LinearMap.range ((localCorrelationOp ev J : H →L[ℂ] H) : H →ₗ[ℂ] H) ≤
      LinearMap.range (ev.adjoint : S →ₗ[ℂ] H) := by
    rintro _ ⟨v, rfl⟩
    exact ⟨-(J (ev v)), by simp [localCorrelationOp_def]⟩
  have _ : FiniteDimensional ℂ (LinearMap.range (ev.adjoint : S →ₗ[ℂ] H)) :=
    Module.Finite.range _
  exact Submodule.finiteDimensional_of_le hle

private theorem inner_re_pos_of_mem_posEigenSubspace {F : H →L[ℂ] H} (hF : IsSelfAdjoint F)
    (hr : (F : H →ₗ[ℂ] H).HasFiniteRange) {v : H} (hv : v ∈ posEigenSubspace F)
    (hv0 : v ≠ 0) : 0 < (⟪v, F v⟫_ℂ).re := by
  have _ : FiniteDimensional ℂ (spinSpace F) := finiteDimensional_spinSpace hr
  set hxR := isSymmetric_spinRestriction hF
  set b := hxR.eigenvectorBasis rfl
  set ev := hxR.eigenvalues rfl
  let v' : spinSpace F := ⟨v, posEigenSubspace_le_spinSpace F hv⟩
  have hv'_mem : v' ∈ hxR.positiveSpectralSubspace rfl := by
    have hmap := map_positiveSpectralSubspace_spinRestriction hF hr
    have hv_img : v ∈ Submodule.map (spinSpace F).subtype (hxR.positiveSpectralSubspace rfl) :=
      hmap.symm ▸ hv
    rcases hv_img with ⟨w, hw, hweq⟩
    have hw_eq : w = v' := Subtype.ext hweq
    exact hw_eq ▸ hw
  have hv'_pos := (hxR.mem_positiveSpectralSubspace_iff rfl).mp hv'_mem
  have hv'_ne : v' ≠ 0 := fun h ↦ hv0 (congrArg Subtype.val h)
  have hrepr := b.toBasis.sum_repr v'
  have hex : ∃ i, (b.toBasis.repr v') i ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hv'_ne
    rw [← hrepr]
    exact Finset.sum_eq_zero fun i _ ↦ by simp [hall i]
  have hinner : ⟪v, F v⟫_ℂ =
      ∑ i : Fin (Module.finrank ℂ (spinSpace F)),
        ((ev i : ℝ) : ℂ) * ((‖(b.toBasis.repr v') i‖ ^ 2 : ℝ) : ℂ) := by
    change ⟪(v' : H), F (v' : H)⟫_ℂ = _
    have hFv' : F v = (spinRestriction F v' : H) := (spinRestriction_apply F v').symm
    have hs : ⟪v', spinRestriction F v'⟫_ℂ =
        ∑ i, ((ev i : ℝ) : ℂ) * ((‖(b.toBasis.repr v') i‖ ^ 2 : ℝ) : ℂ) := by
      have h1 : ⟪v', spinRestriction F v'⟫_ℂ =
          ⟪∑ i, ⟪b i, v'⟫_ℂ • b i, spinRestriction F v'⟫_ℂ := by
        rw [b.sum_repr' v']
      rw [h1, sum_inner]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_smul_left, (hxR (b i) v').symm, hxR.apply_eigenvectorBasis rfl i,
        inner_smul_real_left, RCLike.real_smul_eq_coe_mul, b.coe_toBasis_repr_apply,
        b.repr_apply_apply]
      have hconj : (starRingEnd ℂ) ⟪b i, v'⟫_ℂ * ⟪b i, v'⟫_ℂ = ((‖⟪b i, v'⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
        simpa [Complex.ofReal_pow] using RCLike.conj_mul (⟪b i, v'⟫_ℂ)
      dsimp only [b, ev]
      linear_combination ((hxR.eigenvalues rfl i : ℝ) : ℂ) * hconj
    change ⟪(v' : H), F v⟫_ℂ = _
    rw [hFv']
    exact hs
  rw [hinner, Complex.re_sum]
  rcases hex with ⟨i₀, hi₀⟩
  refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
  · by_cases hc : (b.toBasis.repr v') i = 0
    · simp [hc]
    · have hev : 0 < ev i := hv'_pos i (Finsupp.mem_support_iff.mpr hc)
      simp only [← Complex.ofReal_mul, Complex.ofReal_re]
      exact mul_nonneg hev.le (sq_nonneg _)
  · have hev : 0 < ev i₀ := hv'_pos i₀ (Finsupp.mem_support_iff.mpr hi₀)
    simp only [← Complex.ofReal_mul, Complex.ofReal_re]
    exact mul_pos hev (sq_pos_of_pos (norm_pos_iff.mpr hi₀))

private theorem inner_re_neg_of_mem_negEigenSubspace {F : H →L[ℂ] H} (hF : IsSelfAdjoint F)
    (hr : (F : H →ₗ[ℂ] H).HasFiniteRange) {v : H} (hv : v ∈ negEigenSubspace F)
    (hv0 : v ≠ 0) : (⟪v, F v⟫_ℂ).re < 0 := by
  have hneg_pos : posEigenSubspace (-F) = negEigenSubspace F := by
    rw [posEigenSubspace_def, negEigenSubspace_def]
    refine le_antisymm ?_ ?_
    · refine iSup₂_le fun μ hμ v hv ↦ ?_
      rw [Module.End.mem_eigenspace_iff] at hv
      refine Submodule.mem_iSup_of_mem (-μ) (Submodule.mem_iSup_of_mem (neg_lt_zero.mpr hμ) ?_)
      rw [Module.End.mem_eigenspace_iff]
      change F v = ((-μ : ℝ) : ℂ) • v
      have h1 : -F v = (μ : ℂ) • v := hv
      have h2 := neg_eq_iff_eq_neg.mp h1
      rw [h2, Complex.ofReal_neg, neg_smul]
    · refine iSup₂_le fun μ hμ v hv ↦ ?_
      rw [Module.End.mem_eigenspace_iff] at hv
      refine Submodule.mem_iSup_of_mem (-μ) (Submodule.mem_iSup_of_mem (neg_pos.mpr hμ) ?_)
      rw [Module.End.mem_eigenspace_iff]
      change (-F : H →ₗ[ℂ] H) v = ((-μ : ℝ) : ℂ) • v
      have h1 : F v = (μ : ℂ) • v := hv
      change -F v = _
      rw [h1, Complex.ofReal_neg, neg_smul]
  have hF_neg : IsSelfAdjoint (-F) := hF.neg
  have hr_neg : ((-F : H →L[ℂ] H) : H →ₗ[ℂ] H).HasFiniteRange := by
    change (-(F : H →ₗ[ℂ] H)).HasFiniteRange
    rw [LinearMap.hasFiniteRange_iff_range] at hr ⊢
    convert hr using 1
    ext w
    simp [LinearMap.mem_range]
  have hpos := inner_re_pos_of_mem_posEigenSubspace hF_neg hr_neg (hneg_pos ▸ hv) hv0
  rw [neg_apply, inner_neg_right, Complex.neg_re, neg_pos] at hpos
  exact hpos

private theorem inner_re_nonneg_of_mem_negEigenSubspace_orthogonal [FiniteDimensional ℂ S]
    {J : S →L[ℂ] S} (hJ : IsSelfAdjoint J) {w : S} (hw : w ∈ (negEigenSubspace J)ᗮ) :
    0 ≤ (⟪w, J w⟫_ℂ).re := by
  set hJs := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hJ
  set b := hJs.eigenvectorBasis rfl
  set ev := hJs.eigenvalues rfl
  have hcoeff0 : ∀ i, ev i < 0 → ⟪b i, w⟫_ℂ = 0 := fun i hi ↦ by
    have hmem : (b i : S) ∈ negEigenSubspace J := by
      rw [negEigenSubspace_def]
      refine Submodule.mem_iSup_of_mem (ev i) (Submodule.mem_iSup_of_mem hi ?_)
      rw [Module.End.mem_eigenspace_iff]
      exact hJs.apply_eigenvectorBasis rfl i
    exact ((Submodule.mem_orthogonal (negEigenSubspace J) w).mp hw (b i) hmem)
  have hinner : ⟪w, J w⟫_ℂ =
      ∑ i : Fin (Module.finrank ℂ S), ((ev i : ℝ) : ℂ) * ((‖⟪b i, w⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    have h1 : ⟪w, J w⟫_ℂ = ⟪∑ i, ⟪b i, w⟫_ℂ • b i, J w⟫_ℂ := by
      rw [b.sum_repr' w]
    rw [h1, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_smul_left]
    change (starRingEnd ℂ) ⟪b i, w⟫_ℂ * ⟪b i, (J : S →ₗ[ℂ] S) w⟫_ℂ = _
    rw [(hJs (b i) w).symm]
    have hJb : (J : S →ₗ[ℂ] S) (b i) = ((ev i : ℝ) : ℂ) • (b i : S) :=
      hJs.apply_eigenvectorBasis rfl i
    rw [hJb, inner_smul_left, Complex.conj_ofReal]
    have hconj : (starRingEnd ℂ) ⟪b i, w⟫_ℂ * ⟪b i, w⟫_ℂ = ((‖⟪b i, w⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      simpa [Complex.ofReal_pow] using RCLike.conj_mul (⟪b i, w⟫_ℂ)
    dsimp only [b, ev]
    linear_combination ((hJs.eigenvalues rfl i : ℝ) : ℂ) * hconj
  rw [hinner, Complex.re_sum]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  by_cases hi : ev i < 0
  · simp [hcoeff0 i hi]
  · simp only [← Complex.ofReal_mul, Complex.ofReal_re]
    exact mul_nonneg (not_lt.mp hi) (sq_nonneg _)

private theorem inner_re_nonpos_of_mem_posEigenSubspace_orthogonal [FiniteDimensional ℂ S]
    {J : S →L[ℂ] S} (hJ : IsSelfAdjoint J) {w : S} (hw : w ∈ (posEigenSubspace J)ᗮ) :
    (⟪w, J w⟫_ℂ).re ≤ 0 := by
  have hpos_neg : negEigenSubspace (-J) = posEigenSubspace J := by
    rw [negEigenSubspace_def, posEigenSubspace_def]
    refine le_antisymm ?_ ?_
    · refine iSup₂_le fun μ hμ v hv ↦ ?_
      rw [Module.End.mem_eigenspace_iff] at hv
      refine Submodule.mem_iSup_of_mem (-μ) (Submodule.mem_iSup_of_mem (neg_pos.mpr hμ) ?_)
      rw [Module.End.mem_eigenspace_iff]
      change J v = ((-μ : ℝ) : ℂ) • v
      have h1 : -J v = (μ : ℂ) • v := hv
      rw [neg_eq_iff_eq_neg.mp h1, Complex.ofReal_neg, neg_smul]
    · refine iSup₂_le fun μ hμ v hv ↦ ?_
      rw [Module.End.mem_eigenspace_iff] at hv
      refine Submodule.mem_iSup_of_mem (-μ) (Submodule.mem_iSup_of_mem (neg_lt_zero.mpr hμ) ?_)
      rw [Module.End.mem_eigenspace_iff]
      change (-J : S →ₗ[ℂ] S) v = ((-μ : ℝ) : ℂ) • v
      change -J v = _
      rw [show J v = (μ : ℂ) • v from hv, Complex.ofReal_neg, neg_smul]
  have hnonneg := inner_re_nonneg_of_mem_negEigenSubspace_orthogonal hJ.neg (hpos_neg ▸ hw)
  rw [neg_apply, inner_neg_right, Complex.neg_re, neg_nonneg] at hnonneg
  exact hnonneg

/-- **Signature bound for local correlation operators** (`tracedynamics.tex:395-400`): if `J` is
self-adjoint on finite-dimensional `S` with at most `n` negative and at most `n` positive
eigenvalues, then `localCorrelationOp ev J` belongs to `causalFermionSpace H n` and has spin-space
dimension at most `2 * n`. -/
theorem localCorrelationOp_mem_causalFermionSpace [FiniteDimensional ℂ S] {n : ℕ}
    (ev : H →L[ℂ] S) {J : S →L[ℂ] S} (hJ : IsSelfAdjoint J)
    (hneg : Module.finrank ℂ (negEigenSubspace J) ≤ n)
    (hpos : Module.finrank ℂ (posEigenSubspace J) ≤ n) :
    localCorrelationOp ev J ∈ causalFermionSpace H n ∧
      Module.finrank ℂ (spinSpace (localCorrelationOp ev J)) ≤ 2 * n := by
  let F := localCorrelationOp ev J
  have hF_sa : IsSelfAdjoint F := isSelfAdjoint_localCorrelationOp ev hJ
  have hF_fr : (F : H →ₗ[ℂ] H).HasFiniteRange := hasFiniteRange_localCorrelationOp ev J
  have hpos_le : Module.finrank ℂ (posEigenSubspace F) ≤ n := by
    let projMinus := (negEigenSubspace J).orthogonalProjectionOnto
    let φ : posEigenSubspace F →ₗ[ℂ] negEigenSubspace J :=
      { toFun := fun v ↦ projMinus (ev v.1)
        map_add' := fun u v ↦ by simp [map_add]
        map_smul' := fun c v ↦ by simp [map_smul] }
    have hinj : Function.Injective φ := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      by_contra hv0
      have hv_ne : (v : H) ≠ 0 := fun h ↦ hv0 (Subtype.ext h)
      have horth : ev v.1 ∈ (negEigenSubspace J)ᗮ :=
        Submodule.orthogonalProjectionOnto_eq_zero_iff.mp hv
      have hre_ge := inner_re_nonneg_of_mem_negEigenSubspace_orthogonal hJ horth
      have hre_lt : (⟪ev v.1, J (ev v.1)⟫_ℂ).re < 0 := by
        have hp := inner_re_pos_of_mem_posEigenSubspace hF_sa hF_fr v.2 hv_ne
        rw [localCorrelationOp_inner, Complex.neg_re] at hp
        linarith
      linarith
    exact (LinearMap.finrank_le_finrank_of_injective hinj).trans hneg
  have hneg_le : Module.finrank ℂ (negEigenSubspace F) ≤ n := by
    let projPlus := (posEigenSubspace J).orthogonalProjectionOnto
    let φ : negEigenSubspace F →ₗ[ℂ] posEigenSubspace J :=
      { toFun := fun v ↦ projPlus (ev v.1)
        map_add' := fun u v ↦ by simp [map_add]
        map_smul' := fun c v ↦ by simp [map_smul] }
    have hinj : Function.Injective φ := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      by_contra hv0
      have hv_ne : (v : H) ≠ 0 := fun h ↦ hv0 (Subtype.ext h)
      have horth : ev v.1 ∈ (posEigenSubspace J)ᗮ :=
        Submodule.orthogonalProjectionOnto_eq_zero_iff.mp hv
      have hre_le := inner_re_nonpos_of_mem_posEigenSubspace_orthogonal hJ horth
      have hre_gt : 0 < (⟪ev v.1, J (ev v.1)⟫_ℂ).re := by
        have hn := inner_re_neg_of_mem_negEigenSubspace hF_sa hF_fr v.2 hv_ne
        rw [localCorrelationOp_inner, Complex.neg_re] at hn
        linarith
      linarith
    exact (LinearMap.finrank_le_finrank_of_injective hinj).trans hpos
  have hmem : F ∈ causalFermionSpace H n :=
    mem_causalFermionSpace_iff.mpr ⟨hF_sa, hF_fr, hpos_le, hneg_le⟩
  exact ⟨hmem, finrank_spinSpace_le_two_mul hmem⟩

private noncomputable def diracSigJ :
    EuclideanSpace ℂ (Fin 4) →L[ℂ] EuclideanSpace ℂ (Fin 4) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 ![v 0, v 1, -v 2, -v 3]
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp [add_comm]
      map_smul' := fun c v ↦ by ext i; fin_cases i <;> simp }

private theorem diracSigJ_apply (v : EuclideanSpace ℂ (Fin 4)) (i : Fin 4) :
    diracSigJ v i = (![v 0, v 1, -v 2, -v 3] : Fin 4 → ℂ) i := rfl

private theorem isSelfAdjoint_diracSigJ : IsSelfAdjoint diracSigJ := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro u v
  simp only [PiLp.inner_apply, ContinuousLinearMap.coe_coe, Fin.sum_univ_four,
    RCLike.inner_apply, diracSigJ_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, map_neg]
  ring

/-- For any `(2, 2)` signature Dirac evaluation map `ev : H →L[ℂ] EuclideanSpace ℂ (Fin 4)`, the
local correlation operator lies in `causalFermionSpace H 2` (`n = 2`) and has rank at most `4`
(`tracedynamics.tex:395-400`). -/
theorem diracLocalCorrelationOp_mem_causalFermionSpace
    (ev : H →L[ℂ] EuclideanSpace ℂ (Fin 4)) :
    let J := LinearMap.toContinuousLinearMap
      { toFun := fun v : EuclideanSpace ℂ (Fin 4) ↦ WithLp.toLp 2 ![v 0, v 1, -v 2, -v 3]
        map_add' := fun u v ↦ by ext i; fin_cases i <;> simp [add_comm]
        map_smul' := fun c v ↦ by ext i; fin_cases i <;> simp }
    localCorrelationOp ev J ∈ causalFermionSpace H 2 ∧
      Module.finrank ℂ (spinSpace (localCorrelationOp ev J)) ≤ 4 := by
  intro J
  change localCorrelationOp ev diracSigJ ∈ causalFermionSpace H 2 ∧
    Module.finrank ℂ (spinSpace (localCorrelationOp ev diracSigJ)) ≤ 4
  have hpos_sub : posEigenSubspace diracSigJ ≤
      Submodule.span ℂ ({EuclideanSpace.basisFun (Fin 4) ℂ 0,
        EuclideanSpace.basisFun (Fin 4) ℂ 1} : Set (EuclideanSpace ℂ (Fin 4))) := by
    rw [posEigenSubspace_def]
    refine iSup₂_le fun μ hμ v hv ↦ ?_
    rw [Module.End.mem_eigenspace_iff] at hv
    have hv2 : v 2 = 0 := by
      have h2 := congrArg (fun w : EuclideanSpace ℂ (Fin 4) ↦ w 2) hv
      simp only [ContinuousLinearMap.coe_coe, diracSigJ_apply, Matrix.cons_val,
        PiLp.smul_apply, smul_eq_mul] at h2
      have hne : ((μ : ℂ) + 1) ≠ 0 := by
        intro heq
        have hre := congrArg Complex.re heq
        simp at hre
        linarith
      exact (mul_eq_zero.mp (by linear_combination -h2 : ((μ : ℂ) + 1) * v 2 = 0)).resolve_left hne
    have hv3 : v 3 = 0 := by
      have h3 := congrArg (fun w : EuclideanSpace ℂ (Fin 4) ↦ w 3) hv
      simp only [ContinuousLinearMap.coe_coe, diracSigJ_apply, Matrix.cons_val,
        PiLp.smul_apply, smul_eq_mul] at h3
      have hne : ((μ : ℂ) + 1) ≠ 0 := by
        intro heq
        have hre := congrArg Complex.re heq
        simp at hre
        linarith
      exact (mul_eq_zero.mp (by linear_combination -h3 : ((μ : ℂ) + 1) * v 3 = 0)).resolve_left hne
    have hv_eq : v = v 0 • EuclideanSpace.basisFun (Fin 4) ℂ 0 +
        v 1 • EuclideanSpace.basisFun (Fin 4) ℂ 1 := by
      ext i
      fin_cases i <;> simp [EuclideanSpace.basisFun_apply, hv2, hv3]
    rw [hv_eq]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  have hneg_sub : negEigenSubspace diracSigJ ≤
      Submodule.span ℂ ({EuclideanSpace.basisFun (Fin 4) ℂ 2,
        EuclideanSpace.basisFun (Fin 4) ℂ 3} : Set (EuclideanSpace ℂ (Fin 4))) := by
    rw [negEigenSubspace_def]
    refine iSup₂_le fun μ hμ v hv ↦ ?_
    rw [Module.End.mem_eigenspace_iff] at hv
    have hv0 : v 0 = 0 := by
      have h0 := congrArg (fun w : EuclideanSpace ℂ (Fin 4) ↦ w 0) hv
      simp only [ContinuousLinearMap.coe_coe, diracSigJ_apply, Matrix.cons_val_zero,
        PiLp.smul_apply, smul_eq_mul] at h0
      have hne : (1 - (μ : ℂ)) ≠ 0 := by
        intro heq
        have hre := congrArg Complex.re heq
        simp at hre
        linarith
      exact (mul_eq_zero.mp (by linear_combination h0 : (1 - (μ : ℂ)) * v 0 = 0)).resolve_left hne
    have hv1 : v 1 = 0 := by
      have h1 := congrArg (fun w : EuclideanSpace ℂ (Fin 4) ↦ w 1) hv
      simp only [ContinuousLinearMap.coe_coe, diracSigJ_apply, Matrix.cons_val_one,
        Matrix.cons_val_zero, PiLp.smul_apply, smul_eq_mul] at h1
      have hne : (1 - (μ : ℂ)) ≠ 0 := by
        intro heq
        have hre := congrArg Complex.re heq
        simp at hre
        linarith
      exact (mul_eq_zero.mp (by linear_combination h1 : (1 - (μ : ℂ)) * v 1 = 0)).resolve_left hne
    have hv_eq : v = v 2 • EuclideanSpace.basisFun (Fin 4) ℂ 2 +
        v 3 • EuclideanSpace.basisFun (Fin 4) ℂ 3 := by
      ext i
      fin_cases i <;> simp [EuclideanSpace.basisFun_apply, hv0, hv1]
    rw [hv_eq]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  have hpos_le : Module.finrank ℂ (posEigenSubspace diracSigJ) ≤ 2 := by
    refine (Submodule.finrank_mono hpos_sub).trans ((finrank_span_le_card _).trans ?_)
    rw [Set.toFinset_insert, Set.toFinset_singleton]
    exact Finset.card_le_two
  have hneg_le : Module.finrank ℂ (negEigenSubspace diracSigJ) ≤ 2 := by
    refine (Submodule.finrank_mono hneg_sub).trans ((finrank_span_le_card _).trans ?_)
    rw [Set.toFinset_insert, Set.toFinset_singleton]
    exact Finset.card_le_two
  exact localCorrelationOp_mem_causalFermionSpace ev isSelfAdjoint_diracSigJ hneg_le hpos_le

/-- Concrete non-vacuity realization of `diracLocalCorrelationOp_mem_causalFermionSpace`:
taking `ev = id` on `EuclideanSpace ℂ (Fin 4)` yields a regular CFS operator of spin dimension `2`
(`rank = 4`) matching `tracedynamics.tex:395-400`. -/
theorem diracLocalCorrelationOp_nonvacuity_witness :
    let ev := ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 4))
    let J := LinearMap.toContinuousLinearMap
      { toFun := fun v : EuclideanSpace ℂ (Fin 4) ↦ WithLp.toLp 2 ![v 0, v 1, -v 2, -v 3]
        map_add' := fun u v ↦ by ext i; fin_cases i <;> simp [add_comm]
        map_smul' := fun c v ↦ by ext i; fin_cases i <;> simp }
    let F := localCorrelationOp ev J
    IsRegular 2 F ∧ Module.finrank ℂ (spinSpace F) = 4 := by
  intro ev J F
  change IsRegular 2 (localCorrelationOp ev diracSigJ) ∧
    Module.finrank ℂ (spinSpace (localCorrelationOp ev diracSigJ)) = 4
  have hmem := diracLocalCorrelationOp_mem_causalFermionSpace ev
  have hspin : spinSpace (localCorrelationOp ev diracSigJ) = ⊤ := by
    rw [eq_top_iff]
    intro v _
    rw [mem_spinSpace_iff]
    refine ⟨localCorrelationOp ev diracSigJ v, ?_⟩
    ext i
    simp only [localCorrelationOp_def, neg_apply, comp_apply, id_apply,
      ContinuousLinearMap.adjoint_id, ev]
    fin_cases i <;> simp [diracSigJ_apply]
  have hrank : Module.finrank ℂ (spinSpace (localCorrelationOp ev diracSigJ)) = 4 := by
    rw [hspin, finrank_top, finrank_euclideanSpace_fin]
  exact ⟨isRegular_iff.mpr ⟨hmem.1, hrank⟩, hrank⟩

end LocalCorrelationOperators

section ClosedChainAndSpectralScale

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The spin space of a product `x * y` is contained in `spinSpace x`
(`tracedynamics.tex:430-431, 453`). -/
theorem spinSpace_mul_le (x y : H →L[ℂ] H) : spinSpace (x * y) ≤ spinSpace x := by
  intro w hw
  rw [mem_spinSpace_iff] at hw ⊢
  rcases hw with ⟨v, rfl⟩
  exact ⟨y v, rfl⟩

/-- For any `x ∈ causalFermionSpace H n` and `y : H →L[ℂ] H`, the closed-chain operator `x * y`
has rank at most `2 * n` (`tracedynamics.tex:431, 453`). -/
theorem finrank_spinSpace_mul_le [CompleteSpace H] {n : ℕ} {x : H →L[ℂ] H}
    (hx : x ∈ causalFermionSpace H n) (y : H →L[ℂ] H) :
    Module.finrank ℂ (spinSpace (x * y)) ≤ 2 * n := by
  have _ : FiniteDimensional ℂ (spinSpace x) :=
    finiteDimensional_spinSpace (mem_causalFermionSpace_iff.mp hx).2.1
  exact (Submodule.finrank_mono (spinSpace_mul_le x y)).trans (finrank_spinSpace_le_two_mul hx)

/-- Every nonzero eigenvalue of `closedChainPoly n x y` coincides (with identical algebraic
multiplicity) with the nonzero eigenvalues of `closedChainRestrict x y`
(`tracedynamics.tex:457-462`). -/
theorem rootMultiplicity_closedChainPoly_of_ne_zero {n : ℕ} {x : H →L[ℂ] H}
    (hr : (x : H →ₗ[ℂ] H).HasFiniteRange) (y : H →L[ℂ] H) {μ : ℂ} (hμ : μ ≠ 0) :
    have _inst : FiniteDimensional ℂ (spinSpace x) := finiteDimensional_spinSpace hr
    (closedChainPoly n x y).rootMultiplicity μ =
      (closedChainRestrict x y).charpoly.rootMultiplicity μ := by
  have _ : FiniteDimensional ℂ (spinSpace x) := finiteDimensional_spinSpace hr
  rw [closedChainPoly_of_hasFiniteRange n y hr,
    Polynomial.rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero)
      (LinearMap.charpoly_monic _).ne_zero),
    Polynomial.rootMultiplicity_eq_zero (by simp [Polynomial.IsRoot, hμ]), zero_add]

/-- Finite-dimensional spectral identity for the GTD gravitational trace action
`Tr(L_P² D²) = ∑ (L_P λ_i)²` (`tracedynamics.tex:678`). -/
theorem trace_scale_sq_dirac_eq_sum_eigenvalues [FiniteDimensional ℂ H] (LP : ℝ)
    (D : H →L[ℂ] H) (hD : IsSelfAdjoint D) :
    LinearMap.trace ℂ H (((LP ^ 2 : ℝ) : ℂ) • ((D : H →ₗ[ℂ] H) ^ 2)) =
      ∑ i : Fin (Module.finrank ℂ H),
        ((LP * (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hD).eigenvalues rfl i :
          ℝ) : ℂ) ^ 2 := by
  classical
  set hDs := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hD
  set b := hDs.eigenvectorBasis rfl
  rw [map_smul, LinearMap.trace_eq_matrix_trace ℂ b.toBasis, Matrix.trace]
  have hsq : LinearMap.toMatrix b.toBasis b.toBasis ((D : H →ₗ[ℂ] H) ^ 2) =
      Matrix.diagonal fun i ↦ ((hDs.eigenvalues rfl i : ℂ) ^ 2) := by
    rw [pow_two]
    change LinearMap.toMatrix b.toBasis b.toBasis ((D : H →ₗ[ℂ] H) ∘ₗ (D : H →ₗ[ℂ] H)) = _
    rw [LinearMap.toMatrix_comp b.toBasis b.toBasis b.toBasis,
      hDs.toMatrix_eigenvectorBasis rfl, Matrix.diagonal_mul_diagonal]
    ext i j
    simp [Matrix.diagonal_apply, pow_two]
  rw [hsq]
  simp only [Matrix.diag_apply, Matrix.diagonal_apply_eq, Finset.mul_sum, smul_eq_mul,
    ← Complex.ofReal_pow, ← Complex.ofReal_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  push_cast
  ring

end ClosedChainAndSpectralScale

section CFSTwoPointCorrelator

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The **CFS two-point correlator** (kernel of the fermionic projector) `P(x, y) = π_x ∘ y`
(`tracedynamics.tex:549-550`). -/
noncomputable def cfsTwoPointCorrelator (x : H →L[ℂ] H)
    (hr_x : (x : H →ₗ[ℂ] H).HasFiniteRange) (y : H →L[ℂ] H) : H →L[ℂ] H :=
  spinProj x hr_x ∘L y

/-- Definitional formula for `cfsTwoPointCorrelator`. -/
theorem cfsTwoPointCorrelator_def (x : H →L[ℂ] H)
    (hr_x : (x : H →ₗ[ℂ] H).HasFiniteRange) (y : H →L[ℂ] H) :
    cfsTwoPointCorrelator x hr_x y = spinProj x hr_x ∘L y := by rfl

/-- Sum-over-basis realization `-∑_i ≺ψ^{b_i}(y) | w≻_y • ψ^{b_i}(x)` matching
`tracedynamics.tex:550`. -/
noncomputable def cfsTwoPointCorrelatorOfBasis [FiniteDimensional ℂ H] {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℂ H) (x y : H →L[ℂ] H)
    (hr_x : (x : H →ₗ[ℂ] H).HasFiniteRange) (hr_y : (y : H →ₗ[ℂ] H).HasFiniteRange) :
    H →L[ℂ] H :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w ↦ -∑ i : ι,
        spinInner y (physicalWaveFunction y hr_y (b i)) w • physicalWaveFunction x hr_x (b i)
      map_add' := fun w₁ w₂ ↦ by
        rw [← neg_add]
        congr 1
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← add_smul, spinInner_def, spinInner_def, spinInner_def, map_add, inner_add_right,
          neg_add]
      map_smul' := fun c w ↦ by
        rw [RingHom.id_apply, smul_neg, Finset.smul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [spinInner_def, spinInner_def, map_smul, inner_smul_right, ← mul_neg, ← smul_smul] }

/-- Evaluation formula for `cfsTwoPointCorrelatorOfBasis`. -/
@[simp, grind =]
theorem cfsTwoPointCorrelatorOfBasis_apply [FiniteDimensional ℂ H] {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℂ H) (x y : H →L[ℂ] H)
    (hr_x : (x : H →ₗ[ℂ] H).HasFiniteRange) (hr_y : (y : H →ₗ[ℂ] H).HasFiniteRange) (w : H) :
    cfsTwoPointCorrelatorOfBasis b x y hr_x hr_y w =
      -∑ i : ι, spinInner y (physicalWaveFunction y hr_y (b i)) w •
        physicalWaveFunction x hr_x (b i) := by rfl

/-- On finite-dimensional `H`, for any finite-range `y`,
`cfsTwoPointCorrelatorOfBasis b x y hr_x hr_y` equals `cfsTwoPointCorrelator x hr_x y = π_x ∘ y`
(`tracedynamics.tex:550`). -/
theorem cfsTwoPointCorrelatorOfBasis_eq [FiniteDimensional ℂ H] {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℂ H) (x : H →L[ℂ] H) {y : H →L[ℂ] H}
    (hr_x : (x : H →ₗ[ℂ] H).HasFiniteRange) (hr_y : (y : H →ₗ[ℂ] H).HasFiniteRange) :
    cfsTwoPointCorrelatorOfBasis b x y hr_x hr_y = cfsTwoPointCorrelator x hr_x y := by
  ext w
  rw [cfsTwoPointCorrelatorOfBasis_apply, cfsTwoPointCorrelator_def, comp_apply]
  have hinner : ∀ i : ι,
      -spinInner y (physicalWaveFunction y hr_y (b i)) w = ⟪b i, y w⟫_ℂ := fun i ↦ by
    rw [spinInner_def, neg_neg, physicalWaveFunction_def, spinProj_apply]
    have _ : FiniteDimensional ℂ (spinSpace y) := finiteDimensional_spinSpace hr_y
    rw [Submodule.inner_starProjection_left_eq_right, ← spinProj_apply y hr_y (u := y w)]
    change ⟪b i, (spinProj y hr_y * y) w⟫_ℂ = ⟪b i, y w⟫_ℂ
    rw [spinProj_mul_self y hr_y]
  rw [← Finset.sum_neg_distrib]
  simp_rw [← neg_smul, hinner, physicalWaveFunction_def]
  have hsum : ∑ i : ι, ⟪b i, y w⟫_ℂ • spinProj x hr_x (b i) =
      spinProj x hr_x (∑ i : ι, ⟪b i, y w⟫_ℂ • b i) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (map_smul _ _ _).symm
  rw [hsum, b.sum_repr']

/-- Independence of `cfsTwoPointCorrelatorOfBasis` across any two orthonormal bases `b₁`, `b₂`
(`tracedynamics.tex:550`). -/
theorem cfsTwoPointCorrelator_indep_of_basis [FiniteDimensional ℂ H] {ι₁ ι₂ : Type*}
    [Fintype ι₁] [Fintype ι₂] (b₁ : OrthonormalBasis ι₁ ℂ H) (b₂ : OrthonormalBasis ι₂ ℂ H)
    (x : H →L[ℂ] H) {y : H →L[ℂ] H} (hr_x : (x : H →ₗ[ℂ] H).HasFiniteRange)
    (hr_y : (y : H →ₗ[ℂ] H).HasFiniteRange) :
    cfsTwoPointCorrelatorOfBasis b₁ x y hr_x hr_y =
      cfsTwoPointCorrelatorOfBasis b₂ x y hr_x hr_y := by
  rw [cfsTwoPointCorrelatorOfBasis_eq b₁ x hr_x hr_y,
    cfsTwoPointCorrelatorOfBasis_eq b₂ x hr_x hr_y]

/-- Comparison with the signless formula of `tracedynamics.tex:1286`: omitting the minus sign in
`tracedynamics.tex:550` under `≺u | v≻_y = -⟪u, y v⟫` yields `-(cfsTwoPointCorrelator x hr_x y)`.
-/
theorem cfsTwoPointCorrelatorOfBasis_posSign_eq [FiniteDimensional ℂ H] {ι : Type*}
    [Fintype ι] (b : OrthonormalBasis ι ℂ H) (x : H →L[ℂ] H) {y : H →L[ℂ] H}
    (hr_x : (x : H →ₗ[ℂ] H).HasFiniteRange) (hr_y : (y : H →ₗ[ℂ] H).HasFiniteRange) (w : H) :
    (∑ i : ι, spinInner y (physicalWaveFunction y hr_y (b i)) w •
        physicalWaveFunction x hr_x (b i)) =
      -(cfsTwoPointCorrelator x hr_x y w) := by
  have heq := congrArg (fun L : H →L[ℂ] H ↦ L w) (cfsTwoPointCorrelatorOfBasis_eq b x hr_x hr_y)
  rw [cfsTwoPointCorrelatorOfBasis_apply] at heq
  exact neg_eq_iff_eq_neg.mp heq

/-- Every zero-extension operator `zeroExtendOp ξ D_F` from an anticommuting `D_F` has zero
spin trace (`tracedynamics.tex:1329`). -/
theorem spinTrace_zeroExtendOp_eq_zero [CompleteSpace H] {HF : Type*} [NormedAddCommGroup HF]
    [InnerProductSpace ℂ HF] [FiniteDimensional ℂ HF] (ξ : InternalEmbedding HF H)
    {D_F γ : HF →L[ℂ] HF} (hγγ : γ * γ = 1) (hanti : γ * D_F + D_F * γ = 0) :
    spinTrace (zeroExtendOp ξ D_F) = 0 := by
  let b := stdOrthonormalBasis ℂ HF
  have hD_sum : D_F = ∑ i : Fin (Module.finrank ℂ HF),
      InnerProductSpace.rankOne ℂ (b i : HF) (D_F.adjoint (b i : HF)) := by
    ext v
    rw [sum_apply]
    have hrepr := b.sum_repr' (D_F v)
    refine hrepr.symm.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [InnerProductSpace.rankOne_apply, ContinuousLinearMap.adjoint_inner_left]
  have hzero_rank : ∀ u v : HF,
      zeroExtendOp ξ (InnerProductSpace.rankOne ℂ u v) =
        InnerProductSpace.rankOne ℂ (ξ u) (ξ v) := fun u v ↦ by
    ext w
    rw [zeroExtendOp_apply, InnerProductSpace.rankOne_apply, InnerProductSpace.rankOne_apply,
      map_smul, ContinuousLinearMap.adjoint_inner_right]
    rfl
  have hsum_ext : zeroExtendOp ξ D_F = ∑ i : Fin (Module.finrank ℂ HF),
      InnerProductSpace.rankOne ℂ (ξ (b i)) (ξ (D_F.adjoint (b i))) := by
    have hlin : zeroExtendOp ξ D_F = ∑ i : Fin (Module.finrank ℂ HF),
        zeroExtendOp ξ (InnerProductSpace.rankOne ℂ (b i : HF) (D_F.adjoint (b i : HF))) := by
      ext w
      rw [zeroExtendOp_apply, sum_apply]
      conv_lhs => rw [hD_sum, sum_apply]
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ (zeroExtendOp_apply ξ _ w).symm
    rw [hlin]
    exact Finset.sum_congr rfl fun i _ ↦ hzero_rank _ _
  have htr_D : LinearMap.trace ℂ HF (D_F : HF →ₗ[ℂ] HF) = 0 :=
    trace_eq_zero_of_anticommute hγγ hanti
  have htr_sum : LinearMap.trace ℂ HF (D_F : HF →ₗ[ℂ] HF) =
      ∑ i : Fin (Module.finrank ℂ HF), ⟪b i, D_F (b i)⟫_ℂ := by
    rw [LinearMap.trace_eq_matrix_trace ℂ b.toBasis, Matrix.trace]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply, b.coe_toBasis_repr_apply, b.repr_apply_apply]
    rfl
  rw [← operatorTrace_eq_spinTrace (zeroExtendOp_hasFiniteRange ξ D_F), hsum_ext,
    ContinuousLinearMap.operatorTrace_finset_sum fun i _ ↦
      ContinuousLinearMap.hasSummableDiagonalTrace_of_mem_traceClass
        (ContinuousLinearMap.rankOne_mem_traceClass _ _) _]
  have hterm : ∀ i : Fin (Module.finrank ℂ HF),
      (InnerProductSpace.rankOne ℂ (ξ (b i)) (ξ (D_F.adjoint (b i)))).operatorTrace =
        ⟪b i, D_F (b i)⟫_ℂ := fun i ↦ by
    rw [ContinuousLinearMap.operatorTrace_rankOne, ξ.inner_map_map,
      ContinuousLinearMap.adjoint_inner_left]
  simp_rw [hterm, ← htr_sum, htr_D]

/-- `TauCeti.EvenSpectralTriple` specialization: `spinTrace (zeroExtendOp ξ D_F) = 0`
(`tracedynamics.tex:1329`). -/
theorem spinTrace_zeroExtendOp_evenSpectralTriple_eq_zero [CompleteSpace H] {A HF : Type*}
    [NonUnitalNonAssocSemiring A] [Module ℂ A] [Star A] [NormedAddCommGroup HF]
    [InnerProductSpace ℂ HF] [FiniteDimensional ℂ HF] (E : TauCeti.EvenSpectralTriple A HF)
    (ξ : InternalEmbedding HF H) :
    spinTrace (zeroExtendOp ξ (spectralTripleDiracCLM E.toSpectralTriple)) = 0 :=
  spinTrace_zeroExtendOp_eq_zero ξ E.grading_mul_grading
    (evenSpectralTriple_grading_anticommute E)

end CFSTwoPointCorrelator

section TraceDynamicsFreeVariation

/-- **Global unitary invariance of `freeTraceLagrangian`** (`tracedynamics.tex:636`): for any
invertible complex scalar matrix `U : Matrix (Fin d) (Fin d) ℂ` embedded in
`ExteriorAlgebra ℂ (ℂ × ℂ)`, conjugating `(vB, vF₀, vF₁)` by `U` leaves `freeTraceLagrangian`
unchanged. -/
theorem freeTraceLagrangian_unitary_invariant {d : ℕ}
    {U : Matrix (Fin d) (Fin d) ℂ} (hU : IsUnit U)
    (vB : Matrix (Fin d) (Fin d) (ExteriorAlgebra ℂ (ℂ × ℂ)))
    (vF : Fin 2 → Matrix (Fin d) (Fin d) (ExteriorAlgebra ℂ (ℂ × ℂ))) :
    let UA := U.map (algebraMap ℂ (ExteriorAlgebra ℂ (ℂ × ℂ)))
    let UAinv := (hU.unit⁻¹ : Matrix (Fin d) (Fin d) ℂ).map
      (algebraMap ℂ (ExteriorAlgebra ℂ (ℂ × ℂ)))
    freeTraceLagrangian (UA * vB * UAinv) (fun r ↦ UA * vF r * UAinv) =
      freeTraceLagrangian vB vF := by
  intro UA UAinv
  let 𝒜 := CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (ℂ × ℂ))
  have hUA : ∀ i j, UA i j ∈ 𝒜 0 := fun i j ↦ SetLike.algebraMap_mem_graded 𝒜 (U i j)
  have hinv_left : UAinv * UA = 1 := by
    have hmul1 : (hU.unit⁻¹ : Matrix (Fin d) (Fin d) ℂ) * U = 1 := by
      calc (hU.unit⁻¹ : Matrix (Fin d) (Fin d) ℂ) * U
          = (hU.unit⁻¹ : Matrix (Fin d) (Fin d) ℂ) * (hU.unit : Matrix (Fin d) (Fin d) ℂ) := by
            rw [hU.unit_spec]
        _ = 1 := by exact_mod_cast hU.unit.inv_mul
    ext i j
    have hij := congrArg (algebraMap ℂ (ExteriorAlgebra ℂ (ℂ × ℂ)))
      (congrArg (fun M : Matrix (Fin d) (Fin d) ℂ ↦ M i j) hmul1)
    simpa only [UAinv, UA, Matrix.mul_apply, Matrix.map_apply, Matrix.one_apply, map_sum,
      map_mul, apply_ite, map_one, map_zero] using hij
  have hB : (UA * vB * UAinv * (UA * vB * UAinv)).trace = (vB * vB).trace := by
    have h1 : (UA * vB * UAinv * (UA * vB * UAinv)) = UA * (vB * vB * UAinv) := by
      calc
        UA * vB * UAinv * (UA * vB * UAinv)
            = UA * vB * (UAinv * UA) * (vB * UAinv) := by simp only [Matrix.mul_assoc]
        _ = UA * vB * 1 * (vB * UAinv) := by rw [hinv_left]
        _ = UA * (vB * vB * UAinv) := by simp only [Matrix.mul_one, Matrix.mul_assoc]
    rw [h1, matrixTrace_mul_comm_even_left 𝒜 hUA]
    calc
      (vB * vB * UAinv * UA).trace = (vB * vB * (UAinv * UA)).trace := by
        simp only [Matrix.mul_assoc]
      _ = (vB * vB).trace := by rw [hinv_left, Matrix.mul_one]
  have hF : (UA * vF 0 * UAinv * (UA * vF 1 * UAinv)).trace = (vF 0 * vF 1).trace := by
    have h1 : (UA * vF 0 * UAinv * (UA * vF 1 * UAinv)) = UA * (vF 0 * vF 1 * UAinv) := by
      calc
        UA * vF 0 * UAinv * (UA * vF 1 * UAinv)
            = UA * vF 0 * (UAinv * UA) * (vF 1 * UAinv) := by simp only [Matrix.mul_assoc]
        _ = UA * vF 0 * 1 * (vF 1 * UAinv) := by rw [hinv_left]
        _ = UA * (vF 0 * vF 1 * UAinv) := by simp only [Matrix.mul_one, Matrix.mul_assoc]
    rw [h1, matrixTrace_mul_comm_even_left 𝒜 hUA]
    calc
      (vF 0 * vF 1 * UAinv * UA).trace = (vF 0 * vF 1 * (UAinv * UA)).trace := by
        simp only [Matrix.mul_assoc]
      _ = (vF 0 * vF 1).trace := by rw [hinv_left, Matrix.mul_one]
  rw [freeTraceLagrangian_def, freeTraceLagrangian_def, Matrix.trace_smul, Matrix.trace_smul,
    hB, hF]

/-- **First variation / trace derivative of `freeTraceLagrangian`** (`tracedynamics.tex:628`):
when `vB, δvB` have even Grassmann entries and `vF, δvF` have odd Grassmann entries, the linear
variation of `freeTraceLagrangian` equals
`Tr(vB * δvB) - Tr(vF 1 * δvF 0) + Tr(vF 0 * δvF 1)` (identifying `δL/δvB = vB`,
`δL/δvF₀ = -vF₁`, `δL/δvF₁ = vF₀` with the odd Grassmann cyclicity sign). -/
theorem freeTraceLagrangian_first_variation {d : ℕ}
    (vB δvB : Matrix (Fin d) (Fin d) (ExteriorAlgebra ℂ (ℂ × ℂ)))
    (vF δvF : Fin 2 → Matrix (Fin d) (Fin d) (ExteriorAlgebra ℂ (ℂ × ℂ)))
    (hvB : ∀ i j, vB i j ∈ (CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (ℂ × ℂ))) 0)
    (hvF1 : ∀ i j, vF 1 i j ∈ (CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (ℂ × ℂ))) 1)
    (hδF0 : ∀ i j, δvF 0 i j ∈ (CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (ℂ × ℂ))) 1) :
    freeTraceLagrangian (vB + δvB) (fun r ↦ vF r + δvF r) - freeTraceLagrangian vB vF =
      ((vB * δvB).trace - (vF 1 * δvF 0).trace + (vF 0 * δvF 1).trace) +
        freeTraceLagrangian δvB δvF := by
  let 𝒜 := CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (ℂ × ℂ))
  have hB_cyc : (δvB * vB).trace = (vB * δvB).trace :=
    matrixTrace_mul_comm_even_right 𝒜 hvB
  have hF_cyc : (δvF 0 * vF 1).trace = -(vF 1 * δvF 0).trace :=
    matrixTrace_mul_comm_odd 𝒜 hδF0 hvF1
  have hhalf : (1 / 2 : ℂ) • (vB * δvB).trace + (1 / 2 : ℂ) • (vB * δvB).trace =
      (vB * δvB).trace := by
    rw [← smul_add, ← two_smul ℂ, smul_smul]
    norm_num
  rw [freeTraceLagrangian_def, freeTraceLagrangian_def, freeTraceLagrangian_def]
  simp only [Matrix.add_mul, Matrix.mul_add, smul_add, Matrix.trace_add, Matrix.trace_smul]
  rw [hB_cyc, hF_cyc]
  rw [add_assoc ((1 / 2 : ℂ) • (vB * vB).trace), ← add_assoc ((1 / 2 : ℂ) • (vB * δvB).trace),
    hhalf]
  abel

end TraceDynamicsFreeVariation

end Papers.arxiv_2603_05018

end

