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

public import PaperLib.Analysis.OperatorAlgebras.NoncommutativeGeometry.SpectralTriple.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Papers.arxiv_2603_05018.CausalFermionDefs
public import TauCeti.Analysis.InnerProductSpace.Spectrum
public import TauCeti.Analysis.InnerProductSpace.Symmetric.FunctionalCalculus

import PaperLib.LinearAlgebra.Matrix.BlockDeterminant
import TauCeti.LinearAlgebra.Eigenspace.Anticommute

/-!
# NCG Spectral Action, Tensor Enlargement, Internal Embeddings, and `Lemma \ref{lem:nn}`

Formalizes the Non-Commutative Geometry (NCG) constructions and the CFS–NCG comparison from
Sections 2.1.2 and 3.7 of Farnsworth–Finster–Paganini–Singh (`arXiv:2603.05018`,
`tracedynamics.tex`):

* Finite-dimensional spectral action `S(D) = Tr[f(D / Λ)] = ∑_λ f(λ / Λ)` via symmetric
  functional calculus (`finiteSpectralAction`, `trace_cfc_eq_finiteSpectralAction`).
* Tensor-product enlargement `Hc ⊗[ℂ] HF` (`tensorLift`), spin-space dimension scaling
  `rank(x ⊗ I_F) = rank(x) * dim(H_F)`, preservation of `causalFermionSpace` and `IsRegular`,
  and the Standard Model `dim(H_F) = 32` specialization.
* Isometric internal embeddings `Ξ` (`InternalEmbedding`), unitary-equivalence quotient `Ξ̃`
  (`EmbeddingQuotient`), and `ξ₁ ≈ ξ₂ ↔ ∃ U, ξ₂ = ξ₁ ∘ U`.
* Commuting-block determinant `det (fromBlocks A B C D) = det (A D - C B)` without invertibility
  and off-diagonal Dirac characteristic polynomial `charpoly (fromBlocks 0 X Xᴴ 0)`.
* Unconditional spectral symmetry and tracelessness for any finite-dimensional
  `TauCeti.EvenSpectralTriple`, Case-1 counterexamples (`lem_nn_counterexample_zero`,
  `lem_nn_counterexample_nonzero_singular`) refuting the unguarded full-rank / `n + n` claim
  of Lemma 3.3 and `\mathcal{D}_f`, and the sharp repair
  `lem_nn_of_ker_eq_bot` under `ker D_F = ⊥`.
* Zero-extension embeddings `D_F[ξ]` into `causalFermionSpace H n`, NCG physical wave functions
  and basis-independent two-point correlator `P(a, b)`, and a witness in `F_1` separating
  regular CFS operators from traceless NCG Dirac operators.

All theorems use standard Lean axioms only.

## Source correspondence

* `tracedynamics.tex:297-305`: `finiteSpectralAction`, `trace_cfc_eq_finiteSpectralAction`,
  `trace_cfc_div_eq_finiteSpectralAction`
* `tracedynamics.tex:1254-1269`: `tensorLift`, `isSelfAdjoint_tensorLift`,
  `finrank_spinSpace_tensorLift`, `tensorLift_mem_causalFermionSpace`, `isRegular_tensorLift`,
  `tensorLift_sm_dim_thirtyTwo`
* `tracedynamics.tex:1290-1291`: `InternalEmbedding`, `embeddingSetoid`, `EmbeddingQuotient`,
  `embeddingSetoid_iff_exists_unitary`, `embeddingQuotientRange_injective`
* `tracedynamics.tex:1293-1317`: `det_fromBlocks_of_commute`,
  `charpoly_offDiagBlock`, `charpoly_offDiagBlock_eval_neg`,
  `isRoot_charpoly_offDiagBlock_neg_iff`, `trace_fromBlocks_zero_diag`,
  `lem_nn_counterexample_zero`, `lem_nn_counterexample_nonzero_singular`,
  `finrank_posEigenSubspace_eq_negEigenSubspace_of_evenSpectralTriple`,
  `eigenvalues_rev_of_evenSpectralTriple`, `trace_dirac_eq_zero_of_evenSpectralTriple`,
  `finrank_posEigenSubspace_le_half_of_evenSpectralTriple`, `lem_nn_of_ker_eq_bot`
* `tracedynamics.tex:1319-1330`: `zeroExtendOp`, `zeroExtendOp_isSelfAdjoint`,
  `zeroExtendOp_hasFiniteRange`, `zeroExtendOp_mem_causalFermionSpace`,
  `isRegular_zeroExtendOp`, `ncgWaveFunction`, `ncgSpinInner`, `ncgTwoPointCorrelator`,
  `ncgTwoPointCorrelatorOfBasis_eq`, `ncgTwoPointCorrelator_indep_of_basis`,
  `cfs_strictly_larger_than_ncg_witness`

## Formalization Notes

* **Erratum 1 (Case 1, `tracedynamics.tex:1293-1295`, and `1328-1329`)**:
  Lemma 3.3 states that if `dim H_F = 2 n` and `D_F` is self-adjoint and
  anticommutes with a grading `γ`, then `D_F` has `n` positive and `n` negative eigenvalues;
  line 1328–1329 likewise asserts that every operator in `\mathcal{D}_f` has full rank. Both
  fail without a non-degeneracy hypothesis `ker D_F = ⊥`: `lem_nn_counterexample_zero` exhibits
  `D_F = 0` on `EuclideanSpace ℂ (Fin 2)` (`0 ≠ 1`), and `lem_nn_counterexample_nonzero_singular`
  exhibits a nonzero singular block operator on `EuclideanSpace ℂ (Fin 4)` (`1 ≠ 2`).
  Unconditionally one obtains only spectral symmetry, `finrank (posEigenSubspace D_F) =
  finrank (negEigenSubspace D_F) ≤ n`, and `trace D_F = 0`; adding `ker D_F = ⊥` yields the
  sharp repair `lem_nn_of_ker_eq_bot` (including balanced grading eigenspace dimensions `n`).
-/

public section

open scoped ComplexConjugate InnerProductSpace Matrix TensorProduct
open Complex Polynomial

namespace Papers.arxiv_2603_05018

section DiagonalONBHelpers

private theorem iSup_eigenspace_eq_span_of_onb_diag {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {ι : Type*} [Fintype ι]
    (e : OrthonormalBasis ι ℂ E) (T : E →L[ℂ] E) (d : ι → ℝ)
    (he : ∀ i, T (e i) = (d i : ℂ) • e i) (P : ℝ → Prop) :
    (⨆ (μ : ℝ) (_ : P μ), Module.End.eigenspace (T : E →ₗ[ℂ] E) (μ : ℂ)) =
      Submodule.span ℂ ((e : ι → E) '' {i : ι | P (d i)}) := by
  classical
  have hrepr : ∀ v i, e.repr (T v) i = (d i : ℂ) * e.repr v i := fun v i ↦ by
    have hTv : T v = ∑ j, (e.repr v j * (d j : ℂ)) • e j := by
      conv_lhs => rw [← e.sum_repr' v]
      simp only [map_sum, map_smul, he, smul_smul, e.repr_apply_apply]
    rw [e.repr_apply_apply, hTv, inner_sum, Finset.sum_eq_single i]
    · simp [inner_smul_right, e.repr_apply_apply, mul_comm]
    · intro j _ hji
      simp [inner_smul_right, e.inner_eq_ite, Ne.symm hji]
    · exact fun hi ↦ False.elim (hi (Finset.mem_univ i))
  apply le_antisymm
  · refine iSup₂_le fun μ hμ v hv ↦ ?_
    rw [Module.End.mem_eigenspace_iff] at hv
    rw [← e.sum_repr' v]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    by_cases hdi : P (d i)
    · rw [← e.repr_apply_apply]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hdi, rfl⟩)
    · have hne : (d i : ℂ) ≠ (μ : ℂ) := fun h ↦ hdi (Complex.ofReal_inj.mp h ▸ hμ)
      have h1 : e.repr (T v) i = e.repr ((μ : ℂ) • v) i := congrArg (fun w ↦ e.repr w i) hv
      rw [hrepr v i, map_smul, PiLp.smul_apply, smul_eq_mul] at h1
      have h0 : e.repr v i = 0 :=
        (mul_eq_zero.mp (by linear_combination h1 :
          ((d i : ℂ) - μ) * e.repr v i = 0)).resolve_left (sub_ne_zero.mpr hne)
      rw [← e.repr_apply_apply, h0, zero_smul]
      exact Submodule.zero_mem _
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, hi, rfl⟩
    refine SetLike.mem_coe.mpr (Submodule.mem_iSup_of_mem (d i) (Submodule.mem_iSup_of_mem hi ?_))
    rw [Module.End.mem_eigenspace_iff]; exact he i

private theorem finrank_span_image_onb {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {ι : Type*} [Fintype ι]
    (e : OrthonormalBasis ι ℂ E) (s : Set ι) :
    Module.finrank ℂ (Submodule.span ℂ ((e : ι → E) '' s)) = s.ncard := by
  let _inst : Fintype s := Fintype.ofFinite s
  have hli : LinearIndependent ℂ (fun x : s ↦ e x.1) :=
    e.toBasis.linearIndependent.comp Subtype.val Subtype.coe_injective
  have hrng : Set.range (fun x : s ↦ e x.1) = (e : ι → E) '' s := by ext v; simp [Set.mem_image]
  rw [← hrng, finrank_span_eq_card hli, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]

private theorem finrank_posEigenSubspace_of_onb_diag {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {ι : Type*} [Fintype ι]
    (e : OrthonormalBasis ι ℂ E) (T : E →L[ℂ] E) (d : ι → ℝ)
    (he : ∀ i, T (e i) = (d i : ℂ) • e i) :
    Module.finrank ℂ (posEigenSubspace T) = {i : ι | 0 < d i}.ncard := by
  rw [posEigenSubspace_def, iSup_eigenspace_eq_span_of_onb_diag e T d he, finrank_span_image_onb]

private theorem finrank_negEigenSubspace_of_onb_diag {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {ι : Type*} [Fintype ι]
    (e : OrthonormalBasis ι ℂ E) (T : E →L[ℂ] E) (d : ι → ℝ)
    (he : ∀ i, T (e i) = (d i : ℂ) • e i) :
    Module.finrank ℂ (negEigenSubspace T) = {i : ι | d i < 0}.ncard := by
  rw [negEigenSubspace_def, iSup_eigenspace_eq_span_of_onb_diag e T d he, finrank_span_image_onb]

private theorem posEigenSubspace_eq_positiveSpectralSubspace {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {T : E →L[ℂ] E} (hT : IsSelfAdjoint T) :
    posEigenSubspace T =
      (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hT).positiveSpectralSubspace rfl := by
  classical
  set hTs := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hT
  rw [posEigenSubspace_def, iSup_eigenspace_eq_span_of_onb_diag (hTs.eigenvectorBasis rfl) T
    (hTs.eigenvalues rfl) (fun i ↦ hTs.apply_eigenvectorBasis rfl i)]
  ext v
  rw [← OrthonormalBasis.coe_toBasis, Module.Basis.mem_span_image,
    hTs.mem_positiveSpectralSubspace_iff rfl, Set.subset_def]
  simp

private theorem negEigenSubspace_eq_negativeSpectralSubspace {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {T : E →L[ℂ] E} (hT : IsSelfAdjoint T) :
    negEigenSubspace T =
      (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hT).negativeSpectralSubspace rfl := by
  classical
  set hTs := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hT
  rw [negEigenSubspace_def, iSup_eigenspace_eq_span_of_onb_diag (hTs.eigenvectorBasis rfl) T
    (hTs.eigenvalues rfl) (fun i ↦ hTs.apply_eigenvectorBasis rfl i)]
  ext v
  rw [← OrthonormalBasis.coe_toBasis, Module.Basis.mem_span_image,
    hTs.mem_negativeSpectralSubspace_iff rfl, Set.subset_def]
  simp

private noncomputable def diagOp {k : ℕ} (d : Fin k → ℝ) :
    EuclideanSpace ℂ (Fin k) →L[ℂ] EuclideanSpace ℂ (Fin k) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 (fun i ↦ (d i : ℂ) * v i)
      map_add' := fun u v ↦ by ext i; simp [mul_add]
      map_smul' := fun c v ↦ by ext i; simp; ring }

private theorem diagOp_apply {k : ℕ} (d : Fin k → ℝ) (v : EuclideanSpace ℂ (Fin k))
    (i : Fin k) : diagOp d v i = (d i : ℂ) * v i := rfl

private theorem isSelfAdjoint_diagOp {k : ℕ} (d : Fin k → ℝ) : IsSelfAdjoint (diagOp d) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro u v
  simp only [PiLp.inner_apply, ContinuousLinearMap.coe_coe, diagOp_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  ring

private theorem diagOp_basisFun {k : ℕ} (d : Fin k → ℝ) (i : Fin k) :
    diagOp d (EuclideanSpace.basisFun (Fin k) ℂ i) =
      (d i : ℂ) • EuclideanSpace.basisFun (Fin k) ℂ i := by
  ext j
  rw [diagOp_apply, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.basisFun_apply]
  by_cases hji : j = i
  · subst hji; simp
  · simp [EuclideanSpace.single, hji]

end DiagonalONBHelpers

section SpectralAction

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

/-- The **spectral action** `S(D) = ∑_λ f(λ / Λ)` of a self-adjoint operator `D` on a
finite-dimensional Hilbert space `H` at energy cutoff `Λ` (`tracedynamics.tex:297-305`). -/
noncomputable def finiteSpectralAction (f : ℝ → ℝ) (Λ : ℝ) (D : H →L[ℂ] H)
    (hD : IsSelfAdjoint D) : ℝ :=
  ∑ i : Fin (Module.finrank ℂ H),
    f ((ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hD).eigenvalues rfl i / Λ)

/-- Definitional formula for `finiteSpectralAction`. -/
theorem finiteSpectralAction_def (f : ℝ → ℝ) (Λ : ℝ) (D : H →L[ℂ] H) (hD : IsSelfAdjoint D) :
    finiteSpectralAction f Λ D hD =
      ∑ i : Fin (Module.finrank ℂ H),
        f ((ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hD).eigenvalues rfl i / Λ) := by
  rfl

/-- The operator trace of `f(D / Λ)` via `LinearMap.IsSymmetric.cfc` equals
`finiteSpectralAction f Λ D hD` (`tracedynamics.tex:297-305`). -/
theorem trace_cfc_eq_finiteSpectralAction (f : ℝ → ℝ) (Λ : ℝ) (D : H →L[ℂ] H)
    (hD : IsSelfAdjoint D) :
    LinearMap.trace ℂ H
        ((ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hD).cfc fun μ ↦ f (μ / Λ)) =
      (finiteSpectralAction f Λ D hD : ℂ) := by
  classical
  set hDs := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hD
  set b := hDs.eigenvectorBasis rfl
  rw [LinearMap.trace_eq_matrix_trace ℂ b.toBasis, Matrix.trace, finiteSpectralAction_def,
    Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
    hDs.cfc_apply_eigenvectorBasis rfl, b.coe_toBasis_repr_apply, b.repr_apply_apply,
    inner_smul_right, show (hDs.eigenvectorBasis rfl) i = b i from rfl,
    (orthonormal_iff_ite.mp b.orthonormal i i).trans
      (ite_eq_left_iff.mpr fun h ↦ (h rfl).elim), mul_one]
  rfl

/-- Rescaling a symmetric operator by a real inverse cutoff `Λ⁻¹` preserves symmetry. -/
theorem isSymmetric_inv_smul {D : H →L[ℂ] H} (hD : IsSelfAdjoint D) (Λ : ℝ) :
    ((Λ⁻¹ : ℝ) • (D : H →ₗ[ℂ] H)).IsSymmetric := by
  intro u v
  rw [LinearMap.smul_apply, LinearMap.smul_apply, ← Complex.coe_smul Λ⁻¹,
    ← Complex.coe_smul Λ⁻¹, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  congr 1
  exact ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hD u v

/-- Operator trace of the rescaled functional calculus `f(Λ⁻¹ • D)` equals
`finiteSpectralAction f Λ D hD` (`tracedynamics.tex:297-305`). -/
theorem trace_cfc_div_eq_finiteSpectralAction (f : ℝ → ℝ) (Λ : ℝ) (D : H →L[ℂ] H)
    (hD : IsSelfAdjoint D) :
    LinearMap.trace ℂ H ((isSymmetric_inv_smul hD Λ).cfc f) =
      (finiteSpectralAction f Λ D hD : ℂ) := by
  set hDs := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hD
  set hDiv := isSymmetric_inv_smul hD Λ
  have heq : hDiv.cfc f = hDs.cfc (fun μ ↦ f (μ / Λ)) := by
    refine (hDs.eq_cfc_iff (fun μ ↦ f (μ / Λ))).mpr fun μ x hx ↦ ?_
    have hx' : ((Λ⁻¹ : ℝ) • (D : H →ₗ[ℂ] H)) x = ((μ / Λ : ℝ) : ℂ) • x := by
      rw [LinearMap.smul_apply, ← Complex.coe_smul, hx, smul_smul]
      simp only [Complex.coe_algebraMap, ← Complex.ofReal_mul, mul_comm, ← div_eq_mul_inv]
    exact hDiv.cfc_apply_of_apply_eq_smul f hx'
  rw [heq, trace_cfc_eq_finiteSpectralAction]

end SpectralAction

section TensorEnlargement

variable {Hc HF : Type*} [NormedAddCommGroup Hc] [InnerProductSpace ℂ Hc]
  [NormedAddCommGroup HF] [InnerProductSpace ℂ HF]

/-- Lift `x : Hc →L[ℂ] Hc` to `x ⊗ I_F` on the enlarged Hilbert space `Hc ⊗[ℂ] HF`
(`tracedynamics.tex:1254-1262`). -/
noncomputable def tensorLift (x : Hc →L[ℂ] Hc) : (Hc ⊗[ℂ] HF) →L[ℂ] (Hc ⊗[ℂ] HF) :=
  x.rTensor HF

/-- Definitional formula for `tensorLift`. -/
theorem tensorLift_def (x : Hc →L[ℂ] Hc) :
    tensorLift (HF := HF) x = x.rTensor HF := by rfl

/-- Action of `tensorLift x` on elementary tensors `u ⊗ₜ[ℂ] v`. -/
@[simp, grind =]
theorem tensorLift_tmul (x : Hc →L[ℂ] Hc) (u : Hc) (v : HF) :
    tensorLift (HF := HF) x (u ⊗ₜ[ℂ] v) = x u ⊗ₜ[ℂ] v := by rfl

section FiniteDimEnlargement

variable [FiniteDimensional ℂ Hc] [FiniteDimensional ℂ HF]

/-- `tensorLift x` is self-adjoint whenever `x` is self-adjoint. -/
theorem isSelfAdjoint_tensorLift {x : Hc →L[ℂ] Hc} (hx : IsSelfAdjoint x) :
    IsSelfAdjoint (tensorLift (HF := HF) x) := by
  rw [tensorLift_def, IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_rTensor, ← ContinuousLinearMap.star_eq_adjoint, hx]

/-- The spin-space dimension scales multiplicatively under tensor-product enlargement:
`dim S_{x ⊗ I_F} = dim S_x * dim H_F` (`tracedynamics.tex:1260-1262`). -/
theorem finrank_spinSpace_tensorLift (x : Hc →L[ℂ] Hc) :
    Module.finrank ℂ (spinSpace (tensorLift (HF := HF) x)) =
      Module.finrank ℂ (spinSpace x) * Module.finrank ℂ HF := by
  let dF := Module.finrank ℂ HF
  let bF := stdOrthonormalBasis ℂ HF
  let bc := stdOrthonormalBasis ℂ Hc
  let φ : (Fin dF → spinSpace x) →ₗ[ℂ] spinSpace (tensorLift (HF := HF) x) :=
    { toFun := fun g ↦
        ⟨∑ j : Fin dF, (g j : Hc) ⊗ₜ[ℂ] bF j, Submodule.sum_mem _ fun j _ ↦ by
          rcases mem_spinSpace_iff.mp (g j).2 with ⟨u, hu⟩
          exact mem_spinSpace_iff.mpr ⟨u ⊗ₜ[ℂ] bF j, by simp [hu]⟩⟩
      map_add' := fun _ _ ↦ Subtype.ext <| by
        simp [Finset.sum_add_distrib, TensorProduct.add_tmul]
      map_smul' := fun _ _ ↦ Subtype.ext <| by
        simp [Finset.smul_sum, TensorProduct.smul_tmul'] }
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro g hg
    ext j : 1
    apply Subtype.ext
    rw [← bc.sum_repr' (g j : Hc)]
    have hzero : (∑ k : Fin dF, (g k : Hc) ⊗ₜ[ℂ] bF k) = 0 := congrArg Subtype.val hg
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have h0 := congrArg (fun z ↦ ⟪bc i ⊗ₜ[ℂ] bF j, z⟫_ℂ) hzero
    rw [inner_zero_right, inner_sum, Finset.sum_eq_single j] at h0
    · have hinner : ⟪bc i, (g j : Hc)⟫_ℂ = 0 := by
        simpa [TensorProduct.inner_tmul, bF.inner_eq_ite] using h0
      rw [hinner, zero_smul]
    · intro k _ hkj; simp [TensorProduct.inner_tmul, bF.inner_eq_ite, Ne.symm hkj]
    · exact fun hj ↦ False.elim (hj (Finset.mem_univ j))
  have hsurj : Function.Surjective φ := by
    rintro ⟨y, hy⟩
    rcases mem_spinSpace_iff.mp hy with ⟨z, rfl⟩
    let b := bc.tensorProduct bF
    have hz : z = ∑ j : Fin dF,
        (∑ i, ⟪bc i ⊗ₜ[ℂ] bF j, z⟫_ℂ • bc i) ⊗ₜ[ℂ] bF j := by
      conv_lhs => rw [← b.sum_repr' z, Fintype.sum_prod_type, Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ by
        simp [b, TensorProduct.sum_tmul, TensorProduct.smul_tmul']
    refine ⟨fun j ↦ ⟨x (∑ i, ⟪bc i ⊗ₜ[ℂ] bF j, z⟫_ℂ • bc i), apply_mem_spinSpace x _⟩, ?_⟩
    apply Subtype.ext
    change ∑ j, x (∑ i, ⟪bc i ⊗ₜ[ℂ] bF j, z⟫_ℂ • bc i) ⊗ₜ[ℂ] bF j = tensorLift (HF := HF) x z
    conv_rhs => rw [hz, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ (tensorLift_tmul x _ _).symm
  have heq : (Fin dF → spinSpace x) ≃ₗ[ℂ] spinSpace (tensorLift (HF := HF) x) :=
    LinearEquiv.ofBijective φ ⟨hinj, hsurj⟩
  rw [← heq.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_fin,
    smul_eq_mul, mul_comm]

private theorem finrank_iSup_eigenspace_tensorLift {x : Hc →L[ℂ] Hc} (hx : IsSelfAdjoint x)
    (P : ℝ → Prop) :
    Module.finrank ℂ (⨆ (μ : ℝ) (_ : P μ),
        Module.End.eigenspace (tensorLift (HF := HF) x : (Hc ⊗[ℂ] HF) →ₗ[ℂ]
          (Hc ⊗[ℂ] HF)) (μ : ℂ) : Submodule ℂ (Hc ⊗[ℂ] HF)) =
      Module.finrank ℂ (⨆ (μ : ℝ) (_ : P μ),
        Module.End.eigenspace (x : Hc →ₗ[ℂ] Hc) (μ : ℂ) : Submodule ℂ Hc) *
        Module.finrank ℂ HF := by
  let hxs := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hx
  let bc := hxs.eigenvectorBasis rfl
  let bF := stdOrthonormalBasis ℂ HF
  let b := bc.tensorProduct bF
  have hdiag : ∀ p : Fin (Module.finrank ℂ Hc) × Fin (Module.finrank ℂ HF),
      tensorLift (HF := HF) x (b p) = (hxs.eigenvalues rfl p.1 : ℂ) • b p := fun p ↦ by
    have hxbc : x (bc p.1) = (hxs.eigenvalues rfl p.1 : ℂ) • bc p.1 :=
      hxs.apply_eigenvectorBasis rfl p.1
    rw [OrthonormalBasis.tensorProduct_apply', tensorLift_tmul, hxbc, TensorProduct.smul_tmul']
  rw [iSup_eigenspace_eq_span_of_onb_diag b (tensorLift (HF := HF) x)
      (fun p ↦ hxs.eigenvalues rfl p.1) hdiag P, finrank_span_image_onb,
    iSup_eigenspace_eq_span_of_onb_diag bc x (hxs.eigenvalues rfl)
      (fun i ↦ hxs.apply_eigenvectorBasis rfl i) P, finrank_span_image_onb]
  have hset : {p : Fin (Module.finrank ℂ Hc) × Fin (Module.finrank ℂ HF) |
      P (hxs.eigenvalues rfl p.1)} =
      {i : Fin (Module.finrank ℂ Hc) | P (hxs.eigenvalues rfl i)} ×ˢ Set.univ := by ext p; simp
  rw [hset, Set.ncard_prod, Set.ncard_univ, Nat.card_fin]

/-- Tensor-product enlargement maps `causalFermionSpace Hc n` into
`causalFermionSpace (Hc ⊗[ℂ] HF) (n * Module.finrank ℂ HF)` (`tracedynamics.tex:1254-1262`). -/
theorem tensorLift_mem_causalFermionSpace {n : ℕ} {x : Hc →L[ℂ] Hc}
    (hx : x ∈ causalFermionSpace Hc n) :
    tensorLift (HF := HF) x ∈ causalFermionSpace (Hc ⊗[ℂ] HF) (n * Module.finrank ℂ HF) := by
  rw [mem_causalFermionSpace_iff] at hx ⊢
  refine ⟨isSelfAdjoint_tensorLift hx.1,
    LinearMap.hasFiniteRange_iff_range.mpr (IsNoetherian.noetherian _), ?_, ?_⟩
  · rw [posEigenSubspace_def, finrank_iSup_eigenspace_tensorLift (Hc := Hc) (HF := HF) hx.1 (0 < ·),
      ← posEigenSubspace_def]
    exact Nat.mul_le_mul_right _ hx.2.2.1
  · rw [negEigenSubspace_def, finrank_iSup_eigenspace_tensorLift (Hc := Hc) (HF := HF) hx.1 (· < 0),
      ← negEigenSubspace_def]
    exact Nat.mul_le_mul_right _ hx.2.2.2

/-- Tensor-product enlargement preserves regularity: `IsRegular n x` implies
`IsRegular (n * Module.finrank ℂ HF) (tensorLift x)`. -/
theorem isRegular_tensorLift {n : ℕ} {x : Hc →L[ℂ] Hc} (hx : IsRegular n x) :
    IsRegular (n * Module.finrank ℂ HF) (tensorLift (HF := HF) x) := by
  rw [isRegular_iff] at hx ⊢
  refine ⟨tensorLift_mem_causalFermionSpace hx.1, ?_⟩
  rw [finrank_spinSpace_tensorLift, hx.2]
  ring

/-- Standard Model specialization: when `dim H_F = 32` and `x` is regular of spin dimension `1`,
`tensorLift x` is regular of spin dimension `32` (`tracedynamics.tex:1261-1262`). -/
theorem tensorLift_sm_dim_thirtyTwo (h32 : Module.finrank ℂ HF = 32) {x : Hc →L[ℂ] Hc}
    (hx : IsRegular 1 x) :
    IsRegular 32 (tensorLift (HF := HF) x) ∧
      Module.finrank ℂ (spinSpace (tensorLift (HF := HF) x)) = 64 := by
  have hreg := isRegular_tensorLift (HF := HF) hx
  rw [one_mul, h32] at hreg
  exact ⟨hreg, (isRegular_iff.mp hreg).2⟩

end FiniteDimEnlargement

end TensorEnlargement

section EmbeddingsAndQuotient

/-- The space `Ξ` of isometric embeddings `ξ : HF →ₗᵢ[ℂ] H` (`tracedynamics.tex:1290`). -/
abbrev InternalEmbedding (HF H : Type*) [NormedAddCommGroup HF] [InnerProductSpace ℂ HF]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] : Type _ :=
  HF →ₗᵢ[ℂ] H

/-- Two isometric embeddings `ξ₁, ξ₂ : HF →ₗᵢ[ℂ] H` are equivalent if they have the same image
subspace `ξ₁(HF) = ξ₂(HF) ⊆ H` (`tracedynamics.tex:1290`). -/
def embeddingSetoid (HF H : Type*) [NormedAddCommGroup HF] [InnerProductSpace ℂ HF]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    Setoid (InternalEmbedding HF H) where
  r ξ₁ ξ₂ := LinearMap.range ξ₁.toLinearMap = LinearMap.range ξ₂.toLinearMap
  iseqv := ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Characterization of equivalence in `embeddingSetoid`. -/
@[simp, grind =]
theorem embeddingSetoid_iff {HF H : Type*} [NormedAddCommGroup HF] [InnerProductSpace ℂ HF]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (ξ₁ ξ₂ : InternalEmbedding HF H) :
    embeddingSetoid HF H ξ₁ ξ₂ ↔
      LinearMap.range ξ₁.toLinearMap = LinearMap.range ξ₂.toLinearMap := by
  exact Iff.rfl

/-- The quotient space `Ξ̃ := Ξ / ∼` of embedding subspaces (`tracedynamics.tex:1290-1291`). -/
abbrev EmbeddingQuotient (HF H : Type*) [NormedAddCommGroup HF] [InnerProductSpace ℂ HF]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] : Type _ :=
  Quotient (embeddingSetoid HF H)

/-- Two isometric embeddings have the same image iff they differ by a unitary automorphism
`U : HF ≃ₗᵢ[ℂ] HF` (`tracedynamics.tex:1290`). -/
theorem embeddingSetoid_iff_exists_unitary {HF H : Type*} [NormedAddCommGroup HF]
    [InnerProductSpace ℂ HF] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ξ₁ ξ₂ : InternalEmbedding HF H) :
    embeddingSetoid HF H ξ₁ ξ₂ ↔
      ∃ U : HF ≃ₗᵢ[ℂ] HF, ξ₂ = ξ₁.comp U.toLinearIsometry := by
  classical
  rw [embeddingSetoid_iff]
  constructor
  · intro hrng
    have hmem₁ : ∀ x : HF, ∃ y : HF, ξ₁ y = ξ₂ x := fun x ↦
      LinearMap.mem_range.mp (hrng ▸ LinearMap.mem_range_self _ x)
    have hmem₂ : ∀ y : HF, ∃ x : HF, ξ₂ x = ξ₁ y := fun y ↦
      LinearMap.mem_range.mp (hrng.symm ▸ LinearMap.mem_range_self _ y)
    let toFun : HF → HF := fun x ↦ Classical.choose (hmem₁ x)
    have hto : ∀ x, ξ₁ (toFun x) = ξ₂ x := fun x ↦ Classical.choose_spec (hmem₁ x)
    let invFun : HF → HF := fun y ↦ Classical.choose (hmem₂ y)
    have hinv : ∀ y, ξ₂ (invFun y) = ξ₁ y := fun y ↦ Classical.choose_spec (hmem₂ y)
    let Ulin : HF ≃ₗ[ℂ] HF :=
      { toFun := toFun, invFun := invFun
        left_inv := fun x ↦ ξ₂.injective (by rw [hinv, hto])
        right_inv := fun y ↦ ξ₁.injective (by rw [hto, hinv])
        map_add' := fun _ _ ↦ ξ₁.injective (by simp [hto, map_add])
        map_smul' := fun _ _ ↦ ξ₁.injective (by simp [hto, map_smul]) }
    let U : HF ≃ₗᵢ[ℂ] HF :=
      { toLinearEquiv := Ulin
        norm_map' := fun x ↦ by
          change ‖toFun x‖ = ‖x‖
          rw [← ξ₁.norm_map (toFun x), hto, ξ₂.norm_map] }
    exact ⟨U, by ext x; exact (hto x).symm⟩
  · rintro ⟨U, rfl⟩
    change LinearMap.range ξ₁.toLinearMap =
      LinearMap.range (ξ₁.toLinearMap.comp U.toLinearEquiv.toLinearMap)
    rw [LinearMap.range_comp, LinearEquiv.range, Submodule.map_top]

/-- Well-defined map from `EmbeddingQuotient HF H` to subspaces of `H`. -/
def embeddingQuotientRange {HF H : Type*} [NormedAddCommGroup HF] [InnerProductSpace ℂ HF]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    EmbeddingQuotient HF H → Submodule ℂ H :=
  Quotient.lift (fun ξ ↦ LinearMap.range ξ.toLinearMap) fun _ _ h ↦ h

/-- The range map `EmbeddingQuotient HF H → Submodule ℂ H` is injective. -/
theorem embeddingQuotientRange_injective {HF H : Type*} [NormedAddCommGroup HF]
    [InnerProductSpace ℂ HF] [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    Function.Injective (embeddingQuotientRange (HF := HF) (H := H)) := by
  intro q₁ q₂ h
  induction q₁ using Quotient.ind with
  | _ ξ₁ => induction q₂ using Quotient.ind with | _ ξ₂ => exact Quotient.sound h

end EmbeddingsAndQuotient

section BlockDeterminantAndCharpoly

/-- Block determinant formula `det (fromBlocks A B C D) = det (A * D - C * B)` for commuting
`A` and `C` over any commutative ring, without invertibility (`tracedynamics.tex:1303-1306`). -/
theorem det_fromBlocks_of_commute {R : Type*} [CommRing R] {n : ℕ}
    (A B C D : Matrix (Fin n) (Fin n) R) (hAC : A * C = C * A) :
    (Matrix.fromBlocks A B C D).det = (A * D - C * B).det :=
  Matrix.det_fromBlocks_of_commute_left hAC

/-- Characteristic polynomial of an off-diagonal Hermitian block matrix:
`(Matrix.fromBlocks 0 X Xᴴ 0).charpoly = (Xᴴ * X).charpoly.comp (Polynomial.X ^ 2)`
(`tracedynamics.tex:1307-1315`). -/
theorem charpoly_offDiagBlock {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) :
    (Matrix.fromBlocks 0 X Xᴴ 0).charpoly =
      (Xᴴ * X).charpoly.comp (Polynomial.X ^ 2) := by
  have hch : (Matrix.fromBlocks 0 X Xᴴ 0).charmatrix =
      Matrix.fromBlocks (Matrix.scalar (Fin n) (Polynomial.X : ℂ[X]))
        (-X.map Polynomial.C) (-Xᴴ.map Polynomial.C)
        (Matrix.scalar (Fin n) (Polynomial.X : ℂ[X])) := by
    rw [Matrix.charmatrix_fromBlocks, Matrix.charmatrix_zero]
  have hcomm : Matrix.scalar (Fin n) (Polynomial.X : ℂ[X]) * (-Xᴴ.map Polynomial.C) =
      (-Xᴴ.map Polynomial.C) * Matrix.scalar (Fin n) (Polynomial.X : ℂ[X]) := by
    refine Matrix.ext fun i j ↦ ?_
    simp only [Matrix.scalar_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm]
  rw [Matrix.charpoly, hch, det_fromBlocks_of_commute _ _ _ _ hcomm]
  have hsq : Matrix.scalar (Fin n) (Polynomial.X : ℂ[X]) *
      Matrix.scalar (Fin n) (Polynomial.X : ℂ[X]) =
      Matrix.scalar (Fin n) (Polynomial.X ^ 2) := by
    refine Matrix.ext fun i j ↦ ?_
    simp only [Matrix.scalar_apply, Matrix.diagonal_mul, Matrix.diagonal_apply, mul_ite, mul_zero,
      sq]
  have hmat : Matrix.scalar (Fin n) (Polynomial.X : ℂ[X]) *
        Matrix.scalar (Fin n) (Polynomial.X : ℂ[X]) -
        (-Xᴴ.map Polynomial.C) * (-X.map Polynomial.C) =
      Matrix.scalar (Fin n) (Polynomial.X ^ 2) - (Xᴴ * X).map Polynomial.C := by
    rw [hsq, Matrix.neg_mul, Matrix.mul_neg, neg_neg, ← Matrix.map_mul]
  rw [hmat, ← Matrix.eval_charpoly ((Xᴴ * X).map Polynomial.C) (Polynomial.X ^ 2),
    Matrix.charpoly_map, Polynomial.eval_map]
  rfl

/-- Symmetry of the off-diagonal block characteristic polynomial: `eval (-μ) = eval μ`. -/
theorem charpoly_offDiagBlock_eval_neg {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) (μ : ℂ) :
    (Matrix.fromBlocks 0 X Xᴴ 0).charpoly.eval (-μ) =
      (Matrix.fromBlocks 0 X Xᴴ 0).charpoly.eval μ := by
  simp [charpoly_offDiagBlock]

/-- Root symmetry of an off-diagonal block Dirac matrix: `μ` is a root iff `-μ` is a root
(`tracedynamics.tex:1316`). -/
theorem isRoot_charpoly_offDiagBlock_neg_iff {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) (μ : ℂ) :
    (Matrix.fromBlocks 0 X Xᴴ 0).charpoly.IsRoot (-μ) ↔
      (Matrix.fromBlocks 0 X Xᴴ 0).charpoly.IsRoot μ := by
  simp [Polynomial.IsRoot, charpoly_offDiagBlock_eval_neg]

/-- Any off-diagonal block matrix `fromBlocks 0 X Y 0` is traceless (`tracedynamics.tex:1302`). -/
theorem trace_fromBlocks_zero_diag {n : ℕ} (X Y : Matrix (Fin n) (Fin n) ℂ) :
    (Matrix.fromBlocks 0 X Y 0).trace = 0 := by
  simp [Matrix.trace]

end BlockDeterminantAndCharpoly

section LemmaNnAndEvenSpectralTriple

/-- **Case-1 Erratum Counterexample 1a (`tracedynamics.tex:1293-1295, 1328-1329`)**:
for `n = 1` on `EuclideanSpace ℂ (Fin 2)`, `D_F = 0` is self-adjoint and anticommutes with
`γ = diag(1, -1)`, yet has `0 ≠ 1` positive and negative eigenvalues and `¬ IsUnit D_F`. -/
theorem lem_nn_counterexample_zero :
    ∃ (D_F γ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)),
      IsSelfAdjoint D_F ∧ IsSelfAdjoint γ ∧ γ * γ = 1 ∧ γ * D_F + D_F * γ = 0 ∧
      Module.finrank ℂ (posEigenSubspace D_F) = 0 ∧
      Module.finrank ℂ (negEigenSubspace D_F) = 0 ∧
      ¬ IsUnit D_F := by
  let b := EuclideanSpace.basisFun (Fin 2) ℂ
  let γ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := diagOp ![1, -1]
  have hγγ : γ * γ = 1 := by
    ext v i; change γ (γ v) i = v i; fin_cases i <;> simp [γ, diagOp_apply]
  have hdiag : ∀ i : Fin 2, (0 : EuclideanSpace ℂ (Fin 2) →L[ℂ] _) (b i) =
      ((0 : ℝ) : ℂ) • b i := fun i ↦ by simp
  have hempty : {i : Fin 2 | (0 : ℝ) < 0} = ∅ := by ext i; simp
  exact ⟨0, γ, IsSelfAdjoint.zero _, isSelfAdjoint_diagOp ![1, -1], hγγ, by simp,
    by rw [finrank_posEigenSubspace_of_onb_diag b 0 _ hdiag, hempty, Set.ncard_empty],
    by rw [finrank_negEigenSubspace_of_onb_diag b 0 _ hdiag, hempty, Set.ncard_empty],
    not_isUnit_zero⟩

private noncomputable def offDiagSing4 :
    EuclideanSpace ℂ (Fin 4) →L[ℂ] EuclideanSpace ℂ (Fin 4) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 ![v 2, 0, v 0, 0]
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun c v ↦ by ext i; fin_cases i <;> simp }

private theorem offDiagSing4_apply (v : EuclideanSpace ℂ (Fin 4)) (i : Fin 4) :
    offDiagSing4 v i = (![v 2, 0, v 0, 0] : Fin 4 → ℂ) i := rfl

private theorem offDiagSing4_eigenspace_subset {μ : ℝ} (hμ : μ ≠ 0) {v : EuclideanSpace ℂ (Fin 4)}
    (hv : v ∈ Module.End.eigenspace (offDiagSing4 : EuclideanSpace ℂ (Fin 4) →ₗ[ℂ]
      EuclideanSpace ℂ (Fin 4)) (μ : ℂ)) :
    (v = 0) ∨ (μ = 1 ∧ v = v 0 • WithLp.toLp 2 ![1, 0, 1, 0]) ∨
      (μ = -1 ∧ v = v 0 • WithLp.toLp 2 ![1, 0, -1, 0]) := by
  rw [Module.End.mem_eigenspace_iff] at hv
  have hcoord : ∀ i : Fin 4, offDiagSing4 v i = (μ : ℂ) * v i := fun i ↦ by
    simpa [PiLp.smul_apply, smul_eq_mul] using
      congrArg (fun w : EuclideanSpace ℂ (Fin 4) ↦ w i) hv
  have h0 := hcoord 0; have h1 := hcoord 1; have h2 := hcoord 2; have h3 := hcoord 3
  simp only [offDiagSing4_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at h0 h1 h2 h3
  have hμ_ne : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ
  have hv1 : v 1 = 0 := (mul_eq_zero.mp h1.symm).resolve_left hμ_ne
  have hv3 : v 3 = 0 := (mul_eq_zero.mp h3.symm).resolve_left hμ_ne
  by_cases hv0 : v 0 = 0
  · exact Or.inl (by
      have hv2 : v 2 = 0 := by rw [h0, hv0, mul_zero]
      ext i; fin_cases i <;> simp [hv0, hv1, hv2, hv3])
  · have hsq : v 0 = (μ : ℂ) ^ 2 * v 0 := by
      calc v 0 = (μ : ℂ) * v 2 := h2
        _ = (μ : ℂ) * ((μ : ℂ) * v 0) := by rw [h0]
        _ = (μ : ℂ) ^ 2 * v 0 := by ring
    have hμsqC : (μ : ℂ) ^ 2 = 1 :=
      mul_right_cancel₀ hv0 (by linear_combination -hsq : (μ : ℂ) ^ 2 * v 0 = 1 * v 0)
    have hμsqR : μ ^ 2 = 1 := Complex.ofReal_inj.mp (by simpa using hμsqC)
    rcases sq_eq_one_iff.mp hμsqR with rfl | rfl
    · refine Or.inr (Or.inl ⟨rfl, ?_⟩)
      have hv2 : v 2 = v 0 := by rw [h0, Complex.ofReal_one, one_mul]
      ext i; fin_cases i <;> simp [hv1, hv2, hv3]
    · refine Or.inr (Or.inr ⟨rfl, ?_⟩)
      have hv2 : v 2 = -v 0 := by rw [h0, Complex.ofReal_neg, Complex.ofReal_one]; ring
      ext i; fin_cases i <;> simp [hv1, hv2, hv3]

/-- **Case-1 Erratum Counterexample 1b (`tracedynamics.tex:1293-1295, 1328-1329`)**:
for `n = 2` on `EuclideanSpace ℂ (Fin 4)`, the nonzero self-adjoint off-diagonal block operator
with `X = diag(1, 0)` anticommutes with `γ = diag(1, 1, -1, -1)`, yet has `1 ≠ 2` positive
eigenvalues and nontrivial kernel `ker D_F ≠ ⊥`. -/
theorem lem_nn_counterexample_nonzero_singular :
    ∃ (D_F γ : EuclideanSpace ℂ (Fin 4) →L[ℂ] EuclideanSpace ℂ (Fin 4)),
      D_F ≠ 0 ∧ IsSelfAdjoint D_F ∧ IsSelfAdjoint γ ∧ γ * γ = 1 ∧
      γ * D_F + D_F * γ = 0 ∧
      Module.finrank ℂ (posEigenSubspace D_F) = 1 ∧
      Module.finrank ℂ (negEigenSubspace D_F) = 1 ∧
      LinearMap.ker (D_F : EuclideanSpace ℂ (Fin 4) →ₗ[ℂ] EuclideanSpace ℂ (Fin 4)) ≠ ⊥ := by
  let γ : EuclideanSpace ℂ (Fin 4) →L[ℂ] EuclideanSpace ℂ (Fin 4) := diagOp ![1, 1, -1, -1]
  have hne0 : offDiagSing4 ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun T : EuclideanSpace ℂ (Fin 4) →L[ℂ] EuclideanSpace ℂ (Fin 4) ↦
      (T (EuclideanSpace.basisFun (Fin 4) ℂ 0) : EuclideanSpace ℂ (Fin 4)) 2) h
    simp [offDiagSing4_apply, EuclideanSpace.basisFun_apply] at h0
  have hD : IsSelfAdjoint offDiagSing4 := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro u v
    simp only [PiLp.inner_apply, ContinuousLinearMap.coe_coe, Fin.sum_univ_four,
      RCLike.inner_apply, offDiagSing4_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, map_zero, zero_mul, mul_zero, add_zero]
    ring
  have hγγ : γ * γ = 1 := by
    ext v i; change γ (γ v) i = v i; fin_cases i <;> simp [γ, diagOp_apply]
  have hanti : γ * offDiagSing4 + offDiagSing4 * γ = 0 := by
    ext v i; change γ (offDiagSing4 v) i + offDiagSing4 (γ v) i = 0
    fin_cases i <;> simp [γ, diagOp_apply, offDiagSing4_apply]
  let vpos : EuclideanSpace ℂ (Fin 4) := WithLp.toLp 2 ![1, 0, 1, 0]
  let vneg : EuclideanSpace ℂ (Fin 4) := WithLp.toLp 2 ![1, 0, -1, 0]
  have hvpos_ne : vpos ≠ 0 := fun h ↦ by simpa [vpos] using congrArg (fun w ↦ w 0) h
  have hvneg_ne : vneg ≠ 0 := fun h ↦ by simpa [vneg] using congrArg (fun w ↦ w 0) h
  have hpos_span : posEigenSubspace offDiagSing4 = Submodule.span ℂ {vpos} := by
    rw [posEigenSubspace_def]
    refine le_antisymm (iSup₂_le fun μ hμ v hv ↦ ?_)
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (SetLike.mem_coe.mpr
        (Submodule.mem_iSup_of_mem (1 : ℝ) (Submodule.mem_iSup_of_mem zero_lt_one
          (Module.End.mem_eigenspace_iff.mpr (by ext i; fin_cases i <;>
            simp [vpos, offDiagSing4_apply])))))))
    rcases offDiagSing4_eigenspace_subset hμ.ne' hv with rfl | ⟨_, h⟩ | ⟨rfl, _⟩
    · exact Submodule.zero_mem _
    · rw [h]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    · linarith
  have hneg_span : negEigenSubspace offDiagSing4 = Submodule.span ℂ {vneg} := by
    rw [negEigenSubspace_def]
    refine le_antisymm (iSup₂_le fun μ hμ v hv ↦ ?_)
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (SetLike.mem_coe.mpr
        (Submodule.mem_iSup_of_mem (-1 : ℝ) (Submodule.mem_iSup_of_mem (by norm_num : (-1 : ℝ) < 0)
          (Module.End.mem_eigenspace_iff.mpr (by ext i; fin_cases i <;>
            simp [vneg, offDiagSing4_apply])))))))
    rcases offDiagSing4_eigenspace_subset hμ.ne hv with rfl | ⟨rfl, _⟩ | ⟨_, h⟩
    · exact Submodule.zero_mem _
    · linarith
    · rw [h]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  have hker : LinearMap.ker (offDiagSing4 : EuclideanSpace ℂ (Fin 4) →ₗ[ℂ]
      EuclideanSpace ℂ (Fin 4)) ≠ ⊥ := fun hbot ↦ by
    have he1 : EuclideanSpace.basisFun (Fin 4) ℂ 1 ∈
        LinearMap.ker (offDiagSing4 : EuclideanSpace ℂ (Fin 4) →ₗ[ℂ]
          EuclideanSpace ℂ (Fin 4)) := by
      rw [LinearMap.mem_ker]
      ext i; fin_cases i <;> simp [offDiagSing4_apply, EuclideanSpace.basisFun_apply]
    rw [hbot, Submodule.mem_bot] at he1
    simpa [EuclideanSpace.basisFun_apply] using congrArg (fun w ↦ w 1) he1
  refine ⟨offDiagSing4, γ, hne0, hD, isSelfAdjoint_diagOp ![1, 1, -1, -1], hγγ, hanti, ?_, ?_, hker⟩
  · rw [hpos_span, finrank_span_singleton hvpos_ne]
  · rw [hneg_span, finrank_span_singleton hvneg_ne]

section GeneralCLMAnticommute

private noncomputable def gradingEquiv {HF : Type*} [NormedAddCommGroup HF]
    [InnerProductSpace ℂ HF] {γ : HF →L[ℂ] HF} (hγγ : γ * γ = 1) : HF ≃ₗ[ℂ] HF :=
  LinearEquiv.ofInvolutive (γ : HF →ₗ[ℂ] HF) fun v ↦ by
    simpa [mul_apply_eq_comp] using congrArg (fun T : HF →L[ℂ] HF ↦ T v) hγγ

private theorem anticommute_linearMap {HF : Type*} [NormedAddCommGroup HF]
    [InnerProductSpace ℂ HF] {D γ : HF →L[ℂ] HF} (hanti : γ * D + D * γ = 0)
    (hγγ : γ * γ = 1) :
    (D : HF →ₗ[ℂ] HF) * (gradingEquiv hγγ : HF →ₗ[ℂ] HF) +
      (gradingEquiv hγγ : HF →ₗ[ℂ] HF) * (D : HF →ₗ[ℂ] HF) = 0 := by
  ext v
  have h := congrArg (fun T : HF →L[ℂ] HF ↦ T v) hanti
  change γ (D v) + D (γ v) = 0 at h
  change D (γ v) + γ (D v) = 0
  rw [add_comm, h]

private theorem trace_eq_zero_of_isUnit_anticommute {HF : Type*} [NormedAddCommGroup HF]
    [InnerProductSpace ℂ HF] {D γ : HF →L[ℂ] HF} (hγ : IsUnit γ) (hanti : γ * D + D * γ = 0) :
    LinearMap.trace ℂ HF (D : HF →ₗ[ℂ] HF) = 0 := by
  rcases hγ with ⟨u, rfl⟩
  let eu : HF ≃ₗ[ℂ] HF := LinearEquiv.ofLinearMap (u.1 : _ →ₗ[ℂ] _) (u.2 : _ →ₗ[ℂ] _)
    (by ext v; exact congrArg (fun L : _ →L[ℂ] _ ↦ L v) u.val_inv)
    (by ext v; exact congrArg (fun L : _ →L[ℂ] _ ↦ L v) u.inv_val)
  have hconj : eu.conj (D : HF →ₗ[ℂ] HF) = -(D : HF →ₗ[ℂ] HF) := by
    ext v
    have h1 := congrArg (fun T : HF →L[ℂ] HF ↦ T (eu.symm v)) hanti
    have heinv : u.1 (eu.symm v) = v := eu.apply_symm_apply v
    change (u.1 * D + D * u.1) (eu.symm v) = 0 at h1
    rw [add_apply, mul_apply_eq_comp, mul_apply_eq_comp, heinv] at h1
    exact eq_neg_of_add_eq_zero_left h1
  have htr : LinearMap.trace ℂ HF (D : HF →ₗ[ℂ] HF) =
      -LinearMap.trace ℂ HF (D : HF →ₗ[ℂ] HF) := by
    calc LinearMap.trace ℂ HF (D : HF →ₗ[ℂ] HF)
        = LinearMap.trace ℂ HF (eu.conj (D : HF →ₗ[ℂ] HF)) :=
          (LinearMap.trace_conj' (D : HF →ₗ[ℂ] HF) eu).symm
      _ = LinearMap.trace ℂ HF (-(D : HF →ₗ[ℂ] HF)) := by rw [hconj]
      _ = -LinearMap.trace ℂ HF (D : HF →ₗ[ℂ] HF) := map_neg _ _
  exact (mul_eq_zero.mp (by linear_combination htr :
    (2 : ℂ) * LinearMap.trace ℂ HF (D : HF →ₗ[ℂ] HF) = 0)).resolve_left (by norm_num)

/-- Any operator `D` anticommuting with an involution `γ` is traceless
(`tracedynamics.tex:1294, 1302`). -/
theorem trace_eq_zero_of_anticommute {HF : Type*} [NormedAddCommGroup HF]
    [InnerProductSpace ℂ HF] {D γ : HF →L[ℂ] HF} (hγγ : γ * γ = 1)
    (hanti : γ * D + D * γ = 0) :
    LinearMap.trace ℂ HF (D : HF →ₗ[ℂ] HF) = 0 :=
  trace_eq_zero_of_isUnit_anticommute ⟨⟨γ, γ, hγγ, hγγ⟩, rfl⟩ hanti

variable {HF : Type*} [NormedAddCommGroup HF] [InnerProductSpace ℂ HF] [FiniteDimensional ℂ HF]

/-- For any self-adjoint operator `D` anticommuting with an involution `γ` on finite-dimensional
`HF`, the positive and negative eigenspaces have equal dimension. -/
theorem finrank_posEigenSubspace_eq_negEigenSubspace_of_anticommute {D γ : HF →L[ℂ] HF}
    (hD : IsSelfAdjoint D) (hγγ : γ * γ = 1) (hanti : γ * D + D * γ = 0) :
    Module.finrank ℂ (posEigenSubspace D) = Module.finrank ℂ (negEigenSubspace D) := by
  rw [posEigenSubspace_eq_positiveSpectralSubspace hD,
    negEigenSubspace_eq_negativeSpectralSubspace hD]
  exact (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    hD).finrank_positiveSpectralSubspace_eq_finrank_negativeSpectralSubspace_of_anticommute
    rfl (gradingEquiv hγγ) (anticommute_linearMap hanti hγγ)

/-- Unconditional half-dimension bound: for `dim HF = 2 * n`, any self-adjoint `D` anticommuting
with an involution `γ` satisfies `finrank (posEigenSubspace D) ≤ n` and
`finrank (negEigenSubspace D) ≤ n`. -/
theorem finrank_posEigenSubspace_le_half_of_anticommute {n : ℕ} (hn : Module.finrank ℂ HF = 2 * n)
    {D γ : HF →L[ℂ] HF} (hD : IsSelfAdjoint D) (hγγ : γ * γ = 1) (hanti : γ * D + D * γ = 0) :
    Module.finrank ℂ (posEigenSubspace D) ≤ n ∧
      Module.finrank ℂ (negEigenSubspace D) ≤ n := by
  set hDs := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hD
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq
    (hDs.negativeSpectralSubspace rfl) (hDs.positiveSpectralSubspace rfl)
  rw [(hDs.disjoint_negativeSpectralSubspace_positiveSpectralSubspace rfl).eq_bot,
    finrank_bot, add_zero] at hsup
  have hsum : Module.finrank ℂ (negEigenSubspace D) +
      Module.finrank ℂ (posEigenSubspace D) ≤ 2 * n := by
    rw [negEigenSubspace_eq_negativeSpectralSubspace hD,
      posEigenSubspace_eq_positiveSpectralSubspace hD, ← hsup, ← hn]
    exact Submodule.finrank_le _
  have heq := finrank_posEigenSubspace_eq_negEigenSubspace_of_anticommute hD hγγ hanti
  omega

/-- Sharp repaired Lemma 3.3 for CLMs: adding `ker D = ⊥` forces
`finrank (posEigenSubspace D) = n`, `finrank (negEigenSubspace D) = n`, and balanced grading
eigenspaces of dimension `n`. -/
theorem lem_nn_clm_of_ker_eq_bot {n : ℕ} (hn : Module.finrank ℂ HF = 2 * n)
    {D γ : HF →L[ℂ] HF} (hD : IsSelfAdjoint D) (hγγ : γ * γ = 1) (hanti : γ * D + D * γ = 0)
    (hker : LinearMap.ker (D : HF →ₗ[ℂ] HF) = ⊥) :
    Module.finrank ℂ (posEigenSubspace D) = n ∧
      Module.finrank ℂ (negEigenSubspace D) = n ∧
      Module.finrank ℂ (Module.End.eigenspace (γ : HF →ₗ[ℂ] HF) 1) = n ∧
      Module.finrank ℂ (Module.End.eigenspace (γ : HF →ₗ[ℂ] HF) (-1)) = n := by
  set hDs := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hD
  have hsum_pn := Submodule.finrank_add_eq_of_isCompl
    (hDs.isCompl_negativeSpectralSubspace_positiveSpectralSubspace_of_ker_eq_bot rfl hker)
  rw [← negEigenSubspace_eq_negativeSpectralSubspace hD,
    ← posEigenSubspace_eq_positiveSpectralSubspace hD, hn] at hsum_pn
  have heq_pn := finrank_posEigenSubspace_eq_negEigenSubspace_of_anticommute hD hγγ hanti
  let E1 := Module.End.eigenspace (γ : HF →ₗ[ℂ] HF) 1
  let Em1 := Module.End.eigenspace (γ : HF →ₗ[ℂ] HF) (-1)
  have hdisj_γ : Disjoint E1 Em1 := Submodule.disjoint_def.mpr fun v hv1 hvm1 ↦ by
    rw [Module.End.mem_eigenspace_iff, one_smul] at hv1
    rw [Module.End.mem_eigenspace_iff, neg_one_smul] at hvm1
    have h2 : (2 : ℂ) • v = 0 := by
      rw [two_smul]
      calc v + v = (γ : HF →ₗ[ℂ] HF) v + v := by rw [hv1]
        _ = -v + v := by rw [hvm1]
        _ = 0 := neg_add_cancel v
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  have hcodisj_γ : Codisjoint E1 Em1 := codisjoint_iff.mpr <| eq_top_iff.mpr fun v _ ↦ by
    have hγv : ∀ w, γ (γ w) = w := fun w ↦ by
      simpa [mul_apply_eq_comp] using congrArg (fun T : HF →L[ℂ] HF ↦ T w) hγγ
    have hv1 : (2 : ℂ)⁻¹ • (v + γ v) ∈ E1 := Submodule.smul_mem _ _
      (Module.End.mem_eigenspace_iff.mpr <| by
        rw [one_smul, map_add]; change γ v + γ (γ v) = v + γ v; rw [hγv, add_comm])
    have hvm1 : (2 : ℂ)⁻¹ • (v - γ v) ∈ Em1 := Submodule.smul_mem _ _
      (Module.End.mem_eigenspace_iff.mpr <| by
        rw [neg_one_smul, map_sub]; change γ v - γ (γ v) = -(v - γ v); rw [hγv, neg_sub])
    rw [show v = (2 : ℂ)⁻¹ • (v + γ v) + (2 : ℂ)⁻¹ • (v - γ v) by
      rw [← smul_add, add_add_sub_cancel, ← two_smul ℂ v, smul_smul,
        inv_mul_cancel₀ (by norm_num), one_smul]]
    exact Submodule.add_mem _ (Submodule.mem_sup_left hv1) (Submodule.mem_sup_right hvm1)
  have hsum_γ := Submodule.finrank_add_eq_of_isCompl ⟨hdisj_γ, hcodisj_γ⟩
  rw [hn] at hsum_γ
  have hanti_apply : ∀ w, γ (D w) = -D (γ w) := fun w ↦ eq_neg_of_add_eq_zero_left <| by
    simpa [add_apply, mul_apply_eq_comp] using congrArg (fun T : HF →L[ℂ] HF ↦ T w) hanti
  let D1 : E1 →ₗ[ℂ] Em1 := ((D : HF →ₗ[ℂ] HF).comp E1.subtype).codRestrict Em1 fun w ↦ by
    have hw := Module.End.mem_eigenspace_iff.mp w.2
    rw [one_smul] at hw
    change γ w.1 = w.1 at hw
    rw [Module.End.mem_eigenspace_iff, neg_one_smul]
    change γ (D w.1) = -D w.1; rw [hanti_apply, hw]
  let Dm1 : Em1 →ₗ[ℂ] E1 := ((D : HF →ₗ[ℂ] HF).comp Em1.subtype).codRestrict E1 fun w ↦ by
    have hw := Module.End.mem_eigenspace_iff.mp w.2
    rw [neg_one_smul] at hw
    change γ w.1 = -w.1 at hw
    rw [Module.End.mem_eigenspace_iff, one_smul]
    change γ (D w.1) = D w.1; rw [hanti_apply, hw, map_neg, neg_neg]
  have hDinj : Function.Injective (D : HF →ₗ[ℂ] HF) := LinearMap.ker_eq_bot.mp hker
  have hle1 : Module.finrank ℂ E1 ≤ Module.finrank ℂ Em1 :=
    LinearMap.finrank_le_finrank_of_injective (f := D1) fun _ _ h ↦
      Subtype.ext (hDinj (congrArg Subtype.val h))
  have hle2 : Module.finrank ℂ Em1 ≤ Module.finrank ℂ E1 :=
    LinearMap.finrank_le_finrank_of_injective (f := Dm1) fun _ _ h ↦
      Subtype.ext (hDinj (congrArg Subtype.val h))
  dsimp only [E1, Em1] at hsum_γ hle1 hle2
  exact ⟨by omega, by omega, by omega, by omega⟩

end GeneralCLMAnticommute

section EvenSpectralTripleResults

variable {A HF : Type*} [NonUnitalNonAssocSemiring A] [Module ℂ A] [Star A]
  [NormedAddCommGroup HF] [InnerProductSpace ℂ HF] [FiniteDimensional ℂ HF]

/-- On a finite-dimensional Hilbert space, the Dirac domain of any `SpectralTriple` is `⊤`. -/
theorem spectralTriple_dirac_domain_eq_top (S : TauCeti.SpectralTriple A HF) :
    S.dirac.domain = ⊤ := by
  have hclosed : IsClosed (S.dirac.domain : Set HF) := S.dirac.domain.isClosed_of_finiteDimensional
  have huniv : (S.dirac.domain : Set HF) = Set.univ := by
    rw [← hclosed.closure_eq, S.dense_domain.closure_eq]
  exact SetLike.coe_injective (by simpa using huniv)

/-- The bounded Dirac operator `D_F : HF →L[ℂ] HF` extracted from a finite-dimensional
`TauCeti.SpectralTriple`. -/
noncomputable def spectralTripleDiracCLM (S : TauCeti.SpectralTriple A HF) : HF →L[ℂ] HF :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦
        S.dirac ⟨v, (spectralTriple_dirac_domain_eq_top S).symm ▸ Submodule.mem_top⟩
      map_add' := fun u v ↦ by
        let hu : u ∈ S.dirac.domain :=
          (spectralTriple_dirac_domain_eq_top S).symm ▸ Submodule.mem_top
        let hv : v ∈ S.dirac.domain :=
          (spectralTriple_dirac_domain_eq_top S).symm ▸ Submodule.mem_top
        have hsum : (⟨u + v, (spectralTriple_dirac_domain_eq_top S).symm ▸ Submodule.mem_top⟩ :
            S.dirac.domain) = ⟨u, hu⟩ + ⟨v, hv⟩ := rfl
        rw [hsum, S.dirac.map_add]
      map_smul' := fun c v ↦ by
        let hv : v ∈ S.dirac.domain :=
          (spectralTriple_dirac_domain_eq_top S).symm ▸ Submodule.mem_top
        have hsm : (⟨c • v, (spectralTriple_dirac_domain_eq_top S).symm ▸ Submodule.mem_top⟩ :
            S.dirac.domain) = c • ⟨v, hv⟩ := rfl
        rw [hsm, S.dirac.map_smul, RingHom.id_apply] }

/-- Evaluation formula for `spectralTripleDiracCLM`. -/
@[simp, grind =]
theorem spectralTripleDiracCLM_apply (S : TauCeti.SpectralTriple A HF) (v : HF)
    (hv : v ∈ S.dirac.domain := (spectralTriple_dirac_domain_eq_top S).symm ▸ Submodule.mem_top) :
    spectralTripleDiracCLM S v = S.dirac ⟨v, hv⟩ := by rfl

/-- `spectralTripleDiracCLM S` is self-adjoint. -/
theorem isSelfAdjoint_spectralTripleDiracCLM (S : TauCeti.SpectralTriple A HF) :
    IsSelfAdjoint (spectralTripleDiracCLM S) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro u v
  exact S.isSelfAdjoint_dirac.isFormalAdjoint ⟨u, _⟩ ⟨v, _⟩

/-- Grading anticommutation `γ * D_F + D_F * γ = 0` for any finite-dimensional
`TauCeti.EvenSpectralTriple`. -/
theorem evenSpectralTriple_grading_anticommute (E : TauCeti.EvenSpectralTriple A HF) :
    E.grading * spectralTripleDiracCLM E.toSpectralTriple +
      spectralTripleDiracCLM E.toSpectralTriple * E.grading = 0 := by
  ext v
  have hv : v ∈ E.dirac.domain :=
    (spectralTriple_dirac_domain_eq_top E.toSpectralTriple).symm ▸ Submodule.mem_top
  change E.grading (spectralTripleDiracCLM E.toSpectralTriple v) +
      spectralTripleDiracCLM E.toSpectralTriple (E.grading v) = 0
  rw [spectralTripleDiracCLM_apply E.toSpectralTriple v hv,
    spectralTripleDiracCLM_apply E.toSpectralTriple (E.grading v) (E.grading_mem_domain ⟨v, hv⟩),
    E.dirac_grading ⟨v, hv⟩, add_neg_cancel]

/-- For ANY finite-dimensional `EvenSpectralTriple`, the positive and negative eigenspaces of
`D_F` unconditionally have equal dimension. -/
theorem finrank_posEigenSubspace_eq_negEigenSubspace_of_evenSpectralTriple
    (E : TauCeti.EvenSpectralTriple A HF) :
    Module.finrank ℂ (posEigenSubspace (spectralTripleDiracCLM E.toSpectralTriple)) =
      Module.finrank ℂ (negEigenSubspace (spectralTripleDiracCLM E.toSpectralTriple)) :=
  finrank_posEigenSubspace_eq_negEigenSubspace_of_anticommute
    (isSelfAdjoint_spectralTripleDiracCLM E.toSpectralTriple) E.grading_mul_grading
    (evenSpectralTriple_grading_anticommute E)

/-- For ANY finite-dimensional `EvenSpectralTriple` with `dim HF = 2 * n`, the ordered
eigenvalues of `D_F` are symmetric about `0`: `ev (i.rev) = -ev i` (`tracedynamics.tex:1294`). -/
theorem eigenvalues_rev_of_evenSpectralTriple (E : TauCeti.EvenSpectralTriple A HF) {n : ℕ}
    (hn : Module.finrank ℂ HF = 2 * n) (i : Fin (2 * n)) :
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
      (isSelfAdjoint_spectralTripleDiracCLM E.toSpectralTriple)).eigenvalues hn i.rev =
      -(ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
        (isSelfAdjoint_spectralTripleDiracCLM E.toSpectralTriple)).eigenvalues hn i :=
  (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    (isSelfAdjoint_spectralTripleDiracCLM E.toSpectralTriple)).eigenvalues_rev_of_anticommute
    hn (gradingEquiv E.grading_mul_grading)
    (anticommute_linearMap (evenSpectralTriple_grading_anticommute E) E.grading_mul_grading) i

/-- For ANY finite-dimensional `EvenSpectralTriple`, `D_F` is traceless
(`tracedynamics.tex:1294`). -/
theorem trace_dirac_eq_zero_of_evenSpectralTriple (E : TauCeti.EvenSpectralTriple A HF) :
    LinearMap.trace ℂ HF (spectralTripleDiracCLM E.toSpectralTriple : HF →ₗ[ℂ] HF) = 0 :=
  trace_eq_zero_of_anticommute E.grading_mul_grading (evenSpectralTriple_grading_anticommute E)

/-- For ANY finite-dimensional `EvenSpectralTriple` with `dim HF = 2 * n`, unconditionally both
`finrank (posEigenSubspace D_F) ≤ n` and `finrank (negEigenSubspace D_F) ≤ n`. -/
theorem finrank_posEigenSubspace_le_half_of_evenSpectralTriple
    (E : TauCeti.EvenSpectralTriple A HF) {n : ℕ} (hn : Module.finrank ℂ HF = 2 * n) :
    Module.finrank ℂ (posEigenSubspace (spectralTripleDiracCLM E.toSpectralTriple)) ≤ n ∧
      Module.finrank ℂ (negEigenSubspace (spectralTripleDiracCLM E.toSpectralTriple)) ≤ n :=
  finrank_posEigenSubspace_le_half_of_anticommute hn
    (isSelfAdjoint_spectralTripleDiracCLM E.toSpectralTriple) E.grading_mul_grading
    (evenSpectralTriple_grading_anticommute E)

/-- **Sharp repaired Lemma 3.3**: for any `E : TauCeti.EvenSpectralTriple A HF`
with `dim HF = 2 * n` and `ker D_F = ⊥`, `D_F` has `n` positive and `n` negative eigenvalues,
and the grading eigenspaces `ker (γ ∓ 1)` each have dimension `n`. -/
theorem lem_nn_of_ker_eq_bot (E : TauCeti.EvenSpectralTriple A HF) {n : ℕ}
    (hn : Module.finrank ℂ HF = 2 * n)
    (hker : LinearMap.ker (spectralTripleDiracCLM E.toSpectralTriple : HF →ₗ[ℂ] HF) = ⊥) :
    Module.finrank ℂ (posEigenSubspace (spectralTripleDiracCLM E.toSpectralTriple)) = n ∧
      Module.finrank ℂ (negEigenSubspace (spectralTripleDiracCLM E.toSpectralTriple)) = n ∧
      Module.finrank ℂ (Module.End.eigenspace (E.grading : HF →ₗ[ℂ] HF) 1) = n ∧
      Module.finrank ℂ (Module.End.eigenspace (E.grading : HF →ₗ[ℂ] HF) (-1)) = n :=
  lem_nn_clm_of_ker_eq_bot hn (isSelfAdjoint_spectralTripleDiracCLM E.toSpectralTriple)
    E.grading_mul_grading (evenSpectralTriple_grading_anticommute E) hker

end EvenSpectralTripleResults

end LemmaNnAndEvenSpectralTriple

section ZeroExtensionAndCorrelator

section ZeroExtension

variable {HF H : Type*} [NormedAddCommGroup HF] [InnerProductSpace ℂ HF]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Zero-extension `D_F[ξ] := ξ ∘ T ∘ ξ† : H →L[ℂ] H` acting as `T` on `ξ(HF)` and `0` on
`ξ(HF)ᗮ` (`tracedynamics.tex:1319`). -/
noncomputable def zeroExtendOp [CompleteSpace HF] [CompleteSpace H]
    (ξ : InternalEmbedding HF H) (T : HF →L[ℂ] HF) : H →L[ℂ] H :=
  ξ.toContinuousLinearMap ∘L T ∘L ξ.toContinuousLinearMap.adjoint

/-- Definitional formula for `zeroExtendOp`. -/
theorem zeroExtendOp_def [CompleteSpace HF] [CompleteSpace H]
    (ξ : InternalEmbedding HF H) (T : HF →L[ℂ] HF) :
    zeroExtendOp ξ T = ξ.toContinuousLinearMap ∘L T ∘L ξ.toContinuousLinearMap.adjoint := by rfl

/-- Evaluation formula for `zeroExtendOp`. -/
@[simp, grind =]
theorem zeroExtendOp_apply [CompleteSpace HF] [CompleteSpace H]
    (ξ : InternalEmbedding HF H) (T : HF →L[ℂ] HF) (v : H) :
    zeroExtendOp ξ T v = ξ (T (ξ.toContinuousLinearMap.adjoint v)) := by rfl

/-- For an isometric embedding `ξ : HF →ₗᵢ[ℂ] H`, `ξ† ∘ ξ = id_HF`. -/
theorem adjoint_comp_self_of_isometry [CompleteSpace HF] [CompleteSpace H]
    (ξ : InternalEmbedding HF H) :
    ξ.toContinuousLinearMap.adjoint ∘L ξ.toContinuousLinearMap = ContinuousLinearMap.id ℂ HF := by
  ext u
  refine ext_inner_left ℂ fun v ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
    ContinuousLinearMap.id_apply]
  exact ξ.inner_map_map v u

/-- `zeroExtendOp ξ T` is self-adjoint whenever `T` is self-adjoint. -/
theorem zeroExtendOp_isSelfAdjoint [CompleteSpace HF] [CompleteSpace H]
    (ξ : InternalEmbedding HF H) {T : HF →L[ℂ] HF} (hT : IsSelfAdjoint T) :
    IsSelfAdjoint (zeroExtendOp ξ T) := by
  rw [zeroExtendOp_def, IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.comp_assoc,
    (ContinuousLinearMap.star_eq_adjoint T).symm.trans hT]

/-- When `HF` is finite-dimensional, `zeroExtendOp ξ T` has finite range. -/
theorem zeroExtendOp_hasFiniteRange [FiniteDimensional ℂ HF] [CompleteSpace H]
    (ξ : InternalEmbedding HF H) (T : HF →L[ℂ] HF) :
    ((zeroExtendOp ξ T : H →L[ℂ] H) : H →ₗ[ℂ] H).HasFiniteRange := by
  rw [LinearMap.hasFiniteRange_iff_range, Submodule.fg_iff_finiteDimensional]
  have hle : LinearMap.range ((zeroExtendOp ξ T : H →L[ℂ] H) : H →ₗ[ℂ] H) ≤
      LinearMap.range ξ.toLinearMap := by
    rintro _ ⟨v, rfl⟩
    exact ⟨T (ξ.toContinuousLinearMap.adjoint v), rfl⟩
  have _ : FiniteDimensional ℂ (LinearMap.range ξ.toLinearMap) :=
    (LinearEquiv.ofInjective ξ.toLinearMap ξ.injective).finiteDimensional
  exact Submodule.finiteDimensional_of_le hle

private theorem eigenspace_zeroExtendOp [CompleteSpace HF] [CompleteSpace H]
    (ξ : InternalEmbedding HF H) (T : HF →L[ℂ] HF) {μ : ℂ} (hμ : μ ≠ 0) :
    Module.End.eigenspace ((zeroExtendOp ξ T : H →L[ℂ] H) : H →ₗ[ℂ] H) μ =
      (Module.End.eigenspace (T : HF →ₗ[ℂ] HF) μ).map ξ.toLinearMap := by
  have hξadj : ∀ u : HF, ξ.toContinuousLinearMap.adjoint (ξ u) = u := fun u ↦
    congrArg (fun L : HF →L[ℂ] HF ↦ L u) (adjoint_comp_self_of_isometry ξ)
  apply le_antisymm
  · intro w hw
    rw [Module.End.mem_eigenspace_iff] at hw
    have hw_eq : zeroExtendOp ξ T w = μ • w := hw
    let u : HF := μ⁻¹ • T (ξ.toContinuousLinearMap.adjoint w)
    have hξu : ξ u = w := by
      calc ξ u = μ⁻¹ • zeroExtendOp ξ T w := by rw [zeroExtendOp_apply, map_smul]
        _ = μ⁻¹ • (μ • w) := by rw [hw_eq]
        _ = w := by rw [smul_smul, inv_mul_cancel₀ hμ, one_smul]
    refine ⟨u, ?_, hξu⟩
    change u ∈ Module.End.eigenspace (T : HF →ₗ[ℂ] HF) μ
    rw [Module.End.mem_eigenspace_iff]
    apply ξ.injective
    have h1 : ξ (T u) = zeroExtendOp ξ T (ξ u) := by rw [zeroExtendOp_apply, hξadj]
    rw [hξu, hw_eq, ← hξu, ← map_smul] at h1
    exact h1
  · rintro _ ⟨u, hu, rfl⟩
    rw [SetLike.mem_coe, Module.End.mem_eigenspace_iff] at hu
    rw [Module.End.mem_eigenspace_iff]
    change ξ (T (ξ.toContinuousLinearMap.adjoint (ξ u))) = μ • ξ u
    rw [hξadj, show T u = μ • u from hu, map_smul]

private theorem finrank_iSup_eigenspace_zeroExtendOp [FiniteDimensional ℂ HF] [CompleteSpace H]
    (ξ : InternalEmbedding HF H) (T : HF →L[ℂ] HF) (P : ℝ → Prop) (hP : ∀ μ, P μ → μ ≠ 0) :
    Module.finrank ℂ (⨆ (μ : ℝ) (_ : P μ),
        Module.End.eigenspace ((zeroExtendOp ξ T : H →L[ℂ] H) : H →ₗ[ℂ] H)
          (μ : ℂ) : Submodule ℂ H) =
      Module.finrank ℂ (⨆ (μ : ℝ) (_ : P μ),
        Module.End.eigenspace (T : HF →ₗ[ℂ] HF) (μ : ℂ) : Submodule ℂ HF) := by
  have hmap : (⨆ (μ : ℝ) (_ : P μ),
      Module.End.eigenspace ((zeroExtendOp ξ T : H →L[ℂ] H) : H →ₗ[ℂ] H)
        (μ : ℂ) : Submodule ℂ H) =
      (⨆ (μ : ℝ) (_ : P μ),
        Module.End.eigenspace (T : HF →ₗ[ℂ] HF) (μ : ℂ) : Submodule ℂ HF).map
          ξ.toLinearMap := by
    rw [Submodule.map_iSup]
    refine iSup_congr fun μ ↦ ?_
    rw [Submodule.map_iSup]
    exact iSup_congr fun hμ ↦ eigenspace_zeroExtendOp ξ T (Complex.ofReal_ne_zero.mpr (hP μ hμ))
  rw [hmap]
  exact (Submodule.equivMapOfInjective ξ.toLinearMap ξ.injective _).finrank_eq.symm

private theorem finrank_spinSpace_zeroExtendOp [FiniteDimensional ℂ HF] [CompleteSpace H]
    (ξ : InternalEmbedding HF H) (T : HF →L[ℂ] HF) :
    Module.finrank ℂ (spinSpace (zeroExtendOp ξ T)) = Module.finrank ℂ (spinSpace T) := by
  have hmap : spinSpace (zeroExtendOp ξ T) = (spinSpace T).map ξ.toLinearMap := by
    rw [spinSpace_def, spinSpace_def]
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      exact ⟨T (ξ.toContinuousLinearMap.adjoint v), ⟨_, rfl⟩, rfl⟩
    · rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
      have hξadj : ξ.toContinuousLinearMap.adjoint (ξ u) = u :=
        congrArg (fun L : HF →L[ℂ] HF ↦ L u) (adjoint_comp_self_of_isometry ξ)
      exact ⟨ξ u, by change ξ (T (ξ.toContinuousLinearMap.adjoint (ξ u))) = ξ (T u); rw [hξadj]⟩
  rw [hmap]
  exact (Submodule.equivMapOfInjective ξ.toLinearMap ξ.injective _).finrank_eq.symm

/-- Unconditionally, for `dim HF = 2 * n` and self-adjoint `D_F` anticommuting with an
involution `γ`, the zero-extension `zeroExtendOp ξ D_F` belongs to `causalFermionSpace H n`
(`tracedynamics.tex:1319`). -/
theorem zeroExtendOp_mem_causalFermionSpace [FiniteDimensional ℂ HF] [CompleteSpace H] {n : ℕ}
    (hn : Module.finrank ℂ HF = 2 * n) (ξ : InternalEmbedding HF H) {D_F γ : HF →L[ℂ] HF}
    (hD : IsSelfAdjoint D_F) (hγγ : γ * γ = 1) (hanti : γ * D_F + D_F * γ = 0) :
    zeroExtendOp ξ D_F ∈ causalFermionSpace H n := by
  have hle := finrank_posEigenSubspace_le_half_of_anticommute hn hD hγγ hanti
  rw [mem_causalFermionSpace_iff]
  refine ⟨zeroExtendOp_isSelfAdjoint ξ hD, zeroExtendOp_hasFiniteRange ξ D_F, ?_, ?_⟩
  · rw [posEigenSubspace_def,
      finrank_iSup_eigenspace_zeroExtendOp ξ D_F (0 < ·) (fun _ h ↦ h.ne'), ← posEigenSubspace_def]
    exact hle.1
  · rw [negEigenSubspace_def,
      finrank_iSup_eigenspace_zeroExtendOp ξ D_F (· < 0) (fun _ h ↦ h.ne), ← negEigenSubspace_def]
    exact hle.2

/-- Adding `ker D_F = ⊥` makes `zeroExtendOp ξ D_F` regular of spin dimension `n`. -/
theorem isRegular_zeroExtendOp [FiniteDimensional ℂ HF] [CompleteSpace H] {n : ℕ}
    (hn : Module.finrank ℂ HF = 2 * n) (ξ : InternalEmbedding HF H) {D_F γ : HF →L[ℂ] HF}
    (hD : IsSelfAdjoint D_F) (hγγ : γ * γ = 1) (hanti : γ * D_F + D_F * γ = 0)
    (hker : LinearMap.ker (D_F : HF →ₗ[ℂ] HF) = ⊥) :
    IsRegular n (zeroExtendOp ξ D_F) := by
  rw [isRegular_iff]
  refine ⟨zeroExtendOp_mem_causalFermionSpace hn ξ hD hγγ hanti, ?_⟩
  rw [finrank_spinSpace_zeroExtendOp,
    finrank_spinSpace_eq_pos_add_neg hD (LinearMap.hasFiniteRange_iff_range.mpr
      (IsNoetherian.noetherian _))]
  have hnn := lem_nn_clm_of_ker_eq_bot hn hD hγγ hanti hker
  omega

/-- `TauCeti.EvenSpectralTriple` specialization: `zeroExtendOp ξ D_F ∈ causalFermionSpace H n`. -/
theorem zeroExtendOp_evenSpectralTriple_mem_causalFermionSpace
    {A : Type*} [NonUnitalNonAssocSemiring A] [Module ℂ A] [Star A]
    [FiniteDimensional ℂ HF] [CompleteSpace H] {n : ℕ} (hn : Module.finrank ℂ HF = 2 * n)
    (E : TauCeti.EvenSpectralTriple A HF) (ξ : InternalEmbedding HF H) :
    zeroExtendOp ξ (spectralTripleDiracCLM E.toSpectralTriple) ∈ causalFermionSpace H n :=
  zeroExtendOp_mem_causalFermionSpace hn ξ
    (isSelfAdjoint_spectralTripleDiracCLM E.toSpectralTriple) E.grading_mul_grading
    (evenSpectralTriple_grading_anticommute E)

/-- `TauCeti.EvenSpectralTriple` specialization: `IsRegular n (zeroExtendOp ξ D_F)` when
`ker D_F = ⊥`. -/
theorem isRegular_zeroExtendOp_evenSpectralTriple
    {A : Type*} [NonUnitalNonAssocSemiring A] [Module ℂ A] [Star A]
    [FiniteDimensional ℂ HF] [CompleteSpace H] {n : ℕ} (hn : Module.finrank ℂ HF = 2 * n)
    (E : TauCeti.EvenSpectralTriple A HF) (ξ : InternalEmbedding HF H)
    (hker : LinearMap.ker (spectralTripleDiracCLM E.toSpectralTriple : HF →ₗ[ℂ] HF) = ⊥) :
    IsRegular n (zeroExtendOp ξ (spectralTripleDiracCLM E.toSpectralTriple)) :=
  isRegular_zeroExtendOp hn ξ (isSelfAdjoint_spectralTripleDiracCLM E.toSpectralTriple)
    E.grading_mul_grading (evenSpectralTriple_grading_anticommute E) hker

end ZeroExtension

section CorrelatorAndSeparation

variable {HF H : Type*} [NormedAddCommGroup HF] [InnerProductSpace ℂ HF]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The NCG physical wave function `ψ^u(a) = π_a u = ξ_a(ξ_a† u)` (`tracedynamics.tex:1322`). -/
noncomputable def ncgWaveFunction [CompleteSpace HF] [CompleteSpace H]
    (ξ : InternalEmbedding HF H) (u : H) : H :=
  ξ (ξ.toContinuousLinearMap.adjoint u)

/-- Definitional formula for `ncgWaveFunction`. -/
theorem ncgWaveFunction_def [CompleteSpace HF] [CompleteSpace H]
    (ξ : InternalEmbedding HF H) (u : H) :
    ncgWaveFunction ξ u = ξ (ξ.toContinuousLinearMap.adjoint u) := by rfl

/-- When `HF` is finite-dimensional, `ncgWaveFunction ξ u` equals the orthogonal projection of
`u` onto `LinearMap.range ξ.toLinearMap`. -/
theorem ncgWaveFunction_eq_starProjection [FiniteDimensional ℂ HF] [CompleteSpace H]
    (ξ : InternalEmbedding HF H) (u : H)
    (_inst : FiniteDimensional ℂ (LinearMap.range ξ.toLinearMap) :=
      (LinearEquiv.ofInjective ξ.toLinearMap ξ.injective).finiteDimensional) :
    ncgWaveFunction ξ u = (LinearMap.range ξ.toLinearMap).starProjection u := by
  let K := LinearMap.range ξ.toLinearMap
  have hmem_diff : K.starProjection u - ncgWaveFunction ξ u ∈ K :=
    K.sub_mem (Submodule.starProjection_apply_mem K u) ⟨_, rfl⟩
  have horth_ncg : u - ncgWaveFunction ξ u ∈ Kᗮ := by
    rw [Submodule.mem_orthogonal]
    rintro _ ⟨y, rfl⟩
    rw [inner_sub_right, sub_eq_zero, ncgWaveFunction_def]
    change ⟪ξ y, u⟫_ℂ = ⟪ξ y, ξ (ξ.toContinuousLinearMap.adjoint u)⟫_ℂ
    rw [ξ.inner_map_map, ContinuousLinearMap.adjoint_inner_right]
    rfl
  have horth_diff : K.starProjection u - ncgWaveFunction ξ u ∈ Kᗮ := by
    have heq : K.starProjection u - ncgWaveFunction ξ u =
        (u - ncgWaveFunction ξ u) - (u - K.starProjection u) := by abel
    rw [heq]
    exact Kᗮ.sub_mem horth_ncg (Submodule.sub_starProjection_mem_orthogonal u)
  have h0 : K.starProjection u - ncgWaveFunction ξ u ∈ (⊥ : Submodule ℂ H) :=
    K.inf_orthogonal_eq_bot ▸ ⟨hmem_diff, horth_diff⟩
  exact (sub_eq_zero.mp ((Submodule.mem_bot ℂ).mp h0)).symm

/-- The NCG indefinite inner product `≺u | v≻_{D_F[ξ]} = ⟪u, D_F[ξ] v⟫_ℂ`
(`tracedynamics.tex:1324`). -/
noncomputable def ncgSpinInner [CompleteSpace HF] [CompleteSpace H]
    (ξ : InternalEmbedding HF H) (D_F : HF →L[ℂ] HF) (u v : H) : ℂ :=
  ⟪u, zeroExtendOp ξ D_F v⟫_ℂ

/-- Definitional formula for `ncgSpinInner`. -/
theorem ncgSpinInner_def [CompleteSpace HF] [CompleteSpace H]
    (ξ : InternalEmbedding HF H) (D_F : HF →L[ℂ] HF) (u v : H) :
    ncgSpinInner ξ D_F u v = ⟪u, zeroExtendOp ξ D_F v⟫_ℂ := by rfl

/-- `ncgSpinInner` is Hermitian whenever `D_F` is self-adjoint. -/
theorem ncgSpinInner_conj_symm [CompleteSpace HF] [CompleteSpace H]
    (ξ : InternalEmbedding HF H) {D_F : HF →L[ℂ] HF} (hD : IsSelfAdjoint D_F) (u v : H) :
    conj (ncgSpinInner ξ D_F u v) = ncgSpinInner ξ D_F v u := by
  rw [ncgSpinInner_def, ncgSpinInner_def, inner_conj_symm]
  exact ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (zeroExtendOp_isSelfAdjoint ξ hD) v u

/-- The canonical NCG two-point correlator operator `P(a, b) = π_a ∘ D_F[ξ_b]`
(`tracedynamics.tex:1326`). -/
noncomputable def ncgTwoPointCorrelator [CompleteSpace HF] [CompleteSpace H]
    (ξ_a ξ_b : InternalEmbedding HF H) (D_F : HF →L[ℂ] HF) : H →L[ℂ] H :=
  ξ_a.toContinuousLinearMap ∘L ξ_a.toContinuousLinearMap.adjoint ∘L zeroExtendOp ξ_b D_F

/-- Definitional formula for `ncgTwoPointCorrelator`. -/
theorem ncgTwoPointCorrelator_def [CompleteSpace HF] [CompleteSpace H]
    (ξ_a ξ_b : InternalEmbedding HF H) (D_F : HF →L[ℂ] HF) :
    ncgTwoPointCorrelator ξ_a ξ_b D_F =
      ξ_a.toContinuousLinearMap ∘L ξ_a.toContinuousLinearMap.adjoint ∘L zeroExtendOp ξ_b D_F := by
  rfl

/-- Sum-over-basis realization `∑_i |ψ^{u_i}(a)⟩ ⟨ψ^{u_i}(b)|_{D_F[ξ_b]}` of the NCG two-point
correlator with respect to an orthonormal basis `b` of `H` (`tracedynamics.tex:1326`). -/
noncomputable def ncgTwoPointCorrelatorOfBasis [CompleteSpace HF] [FiniteDimensional ℂ H]
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ H)
    (ξ_a ξ_b : InternalEmbedding HF H) (D_F : HF →L[ℂ] HF) : H →L[ℂ] H :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w ↦ ∑ i : ι,
        ncgSpinInner ξ_b D_F (ncgWaveFunction ξ_b (b i)) w • ncgWaveFunction ξ_a (b i)
      map_add' := fun w₁ w₂ ↦ by
        simp only [ncgSpinInner_def, inner_add_right, map_add, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c w ↦ by
        simp only [ncgSpinInner_def, map_smul, inner_smul_right, RingHom.id_apply,
          Finset.smul_sum, smul_smul] }

/-- Evaluation formula for `ncgTwoPointCorrelatorOfBasis`. -/
@[simp, grind =]
theorem ncgTwoPointCorrelatorOfBasis_apply [CompleteSpace HF] [FiniteDimensional ℂ H]
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ H)
    (ξ_a ξ_b : InternalEmbedding HF H) (D_F : HF →L[ℂ] HF) (w : H) :
    ncgTwoPointCorrelatorOfBasis b ξ_a ξ_b D_F w =
      ∑ i : ι, ncgSpinInner ξ_b D_F (ncgWaveFunction ξ_b (b i)) w • ncgWaveFunction ξ_a (b i) := by
  rfl

/-- On finite-dimensional `H`, `ncgTwoPointCorrelatorOfBasis b ξ_a ξ_b D_F` equals
`ncgTwoPointCorrelator ξ_a ξ_b D_F` and is independent of the orthonormal basis `b`. -/
theorem ncgTwoPointCorrelatorOfBasis_eq [CompleteSpace HF] [FiniteDimensional ℂ H]
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ H)
    (ξ_a ξ_b : InternalEmbedding HF H) (D_F : HF →L[ℂ] HF) :
    ncgTwoPointCorrelatorOfBasis b ξ_a ξ_b D_F = ncgTwoPointCorrelator ξ_a ξ_b D_F := by
  ext w
  rw [ncgTwoPointCorrelatorOfBasis_apply, ncgTwoPointCorrelator_def]
  have hinner : ∀ i : ι, ncgSpinInner ξ_b D_F (ncgWaveFunction ξ_b (b i)) w =
      ⟪b i, zeroExtendOp ξ_b D_F w⟫_ℂ := fun i ↦ by
    rw [ncgSpinInner_def, ncgWaveFunction_def, zeroExtendOp_apply]
    exact (ξ_b.inner_map_map _ _).trans
      (ContinuousLinearMap.adjoint_inner_left ξ_b.toContinuousLinearMap _ (b i))
  simp only [hinner]
  have hlin : ∑ i : ι, ⟪b i, zeroExtendOp ξ_b D_F w⟫_ℂ • ncgWaveFunction ξ_a (b i) =
      ξ_a (ξ_a.toContinuousLinearMap.adjoint
        (∑ i : ι, ⟪b i, zeroExtendOp ξ_b D_F w⟫_ℂ • b i)) := by
    rw [map_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, map_smul, ncgWaveFunction_def]
  rw [hlin, b.sum_repr']
  rfl

/-- Independence of `ncgTwoPointCorrelatorOfBasis` across any two orthonormal bases `b₁`, `b₂`. -/
theorem ncgTwoPointCorrelator_indep_of_basis [CompleteSpace HF] [FiniteDimensional ℂ H]
    {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (b₁ : OrthonormalBasis ι₁ ℂ H) (b₂ : OrthonormalBasis ι₂ ℂ H)
    (ξ_a ξ_b : InternalEmbedding HF H) (D_F : HF →L[ℂ] HF) :
    ncgTwoPointCorrelatorOfBasis b₁ ξ_a ξ_b D_F = ncgTwoPointCorrelatorOfBasis b₂ ξ_a ξ_b D_F := by
  rw [ncgTwoPointCorrelatorOfBasis_eq, ncgTwoPointCorrelatorOfBasis_eq]

/-- **CFS strictly generalizes embedded NCG (`tracedynamics.tex:1327-1330`)**:
on `EuclideanSpace ℂ (Fin 2)` with `n = 1`, `x = diag(2, -1)` is a regular CFS operator
(`IsRegular 1 x`), yet `spinTrace x = 1 ≠ 0` so `x` cannot anticommute with any invertible
grading `γ` (hence lies outside `\mathcal{D}_f`). -/
theorem cfs_strictly_larger_than_ncg_witness :
    ∃ x : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
      IsRegular 1 x ∧ spinTrace x ≠ 0 ∧
        ∀ γ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
          IsUnit γ → γ * x + x * γ ≠ 0 := by
  let d : Fin 2 → ℝ := ![2, -1]
  let x : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := diagOp d
  let b := EuclideanSpace.basisFun (Fin 2) ℂ
  have hdiag : ∀ i : Fin 2, x (b i) = (d i : ℂ) • b i := fun i ↦ diagOp_basisFun d i
  have hx_fin : (x : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)).HasFiniteRange :=
    LinearMap.hasFiniteRange_iff_range.mpr (IsNoetherian.noetherian _)
  have hpos : Module.finrank ℂ (posEigenSubspace x) = 1 := by
    rw [finrank_posEigenSubspace_of_onb_diag b x d hdiag,
      show {i : Fin 2 | 0 < d i} = {0} from by ext i; fin_cases i <;> simp [d],
      Set.ncard_singleton]
  have hneg : Module.finrank ℂ (negEigenSubspace x) = 1 := by
    rw [finrank_negEigenSubspace_of_onb_diag b x d hdiag,
      show {i : Fin 2 | d i < 0} = {1} from by ext i; fin_cases i <;> simp [d],
      Set.ncard_singleton]
  have hspin_top : spinSpace x = ⊤ := by
    rw [eq_top_iff]
    intro v _
    rw [← b.sum_repr' v]
    refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
    refine mem_spinSpace_iff.mpr ⟨(d i : ℂ)⁻¹ • b i, ?_⟩
    rw [map_smul, hdiag i, smul_smul, inv_mul_cancel₀ (by fin_cases i <;> norm_num [d]), one_smul]
  have hreg : IsRegular 1 x := by
    rw [isRegular_iff, mem_causalFermionSpace_iff]
    refine ⟨⟨isSelfAdjoint_diagOp d, hx_fin, by omega, by omega⟩, ?_⟩
    rw [hspin_top, finrank_top, finrank_euclideanSpace_fin]
  have htr_full : LinearMap.trace ℂ (EuclideanSpace ℂ (Fin 2))
      (x : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)) = 1 := by
    rw [LinearMap.trace_eq_matrix_trace ℂ b.toBasis, Matrix.trace]
    simp only [Fin.sum_univ_two, Matrix.diag_apply, LinearMap.toMatrix_apply,
      OrthonormalBasis.coe_toBasis, ContinuousLinearMap.coe_coe, hdiag, b.coe_toBasis_repr_apply,
      b.repr_apply_apply, inner_smul_right, b.inner_eq_ite]
    norm_num [d]
  have hspinTr : spinTrace x = 1 := by
    rw [spinTrace_of_hasFiniteRange x hx_fin]
    let e := LinearEquiv.ofTop (spinSpace x) hspin_top
    have hconj : e.conj (spinRestriction x) =
        (x : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)) := by
      ext v i
      simp [e, spinRestriction_apply]
    rw [← LinearMap.trace_conj' (spinRestriction x) e, hconj, htr_full]
  refine ⟨x, hreg, by rw [hspinTr]; norm_num, fun γ hγ hanti ↦ ?_⟩
  have htr0 := trace_eq_zero_of_isUnit_anticommute hγ hanti
  rw [htr_full] at htr0
  norm_num at htr0

end CorrelatorAndSeparation

end ZeroExtensionAndCorrelator

end Papers.arxiv_2603_05018

end
