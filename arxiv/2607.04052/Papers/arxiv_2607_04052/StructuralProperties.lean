module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonel Bixano, Victor Alberto
   Cruz-Barriguete, Guillermo López-Alvarez, V. G. Ibarra-Sierra, José Luis Cardoso, Juan Carlos
   Sandoval-Santana, Alejandro Kunold, "A Lie-Jordan Geometric Formulation of Lindblad Dynamics",
   arXiv:2607.04052 (v1), https://arxiv.org/abs/2607.04052. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_04052.LindbladDynamics
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Structural Properties of the Universal Dissipative Map

This module formalizes Section 7 of *A Lie-Jordan Geometric Formulation of Lindblad Dynamics*
(`arXiv:2607.04052v1`), establishing the Hermitian conjugation, Hermiticity preservation, real
component representation, and Hilbert–Schmidt superoperator duality properties of the universal
dissipative map $\mathcal{D}(X, Y)$, the physical dissipative blocks $\mathfrak{D}_{\alpha\beta}$,
and the complete GKLS generator.

## Main declarations

- `Papers.«arxiv-2607.04052».conjTranspose_universalDissipator`,
  `Papers.«arxiv-2607.04052».conjTranspose_elementaryDissipator`,
  `Papers.«arxiv-2607.04052».starRingEnd_universalDissipatorTensor`: Hermitian conjugation of the
  universal map $[\mathcal{D}(X, Y) Z]^\dagger = \mathcal{D}(Y^\dagger, X^\dagger) Z^\dagger$,
  elementary basis maps $[\mathcal{D}_{\mu\nu}(Z)]^\dagger = \mathcal{D}_{\nu\mu}(Z^\dagger)$, and
  complex conjugation symmetry $\overline{\mathcal{D}_{\mu\nu\sigma}{}^\delta} =
  \mathcal{D}_{\nu\mu\sigma}{}^\delta$.
- `Papers.«arxiv-2607.04052».conjTranspose_physicalDissipatorBlock`,
  `Papers.«arxiv-2607.04052».conjTranspose_gklsDissipator`,
  `Papers.«arxiv-2607.04052».isHermitian_gklsDissipator`,
  `Papers.«arxiv-2607.04052».conjTranspose_gklsFullGen`,
  `Papers.«arxiv-2607.04052».isHermitian_gklsFullGen`: Hermiticity preservation of the Kossakowski
  contracted GKLS dissipator and full GKLS generator for a Hermitian Kossakowski matrix
  $\gamma^{\alpha\beta} = \overline{\gamma^{\beta\alpha}}$.
- `Papers.«arxiv-2607.04052».dissipativeComponentMatrix`,
  `Papers.«arxiv-2607.04052».hamiltonianComponentMatrix`,
  `Papers.«arxiv-2607.04052».gklsComponentMatrix`,
  `Papers.«arxiv-2607.04052».dissipativeComponentMatrix_im_eq_zero`,
  `Papers.«arxiv-2607.04052».gklsComponentMatrix_im_eq_zero`,
  `Papers.«arxiv-2607.04052».coframe_re_gklsFullGen_of_isHermitian`: reality of the dissipative
  component matrix $K_\sigma{}^\delta$, Hamiltonian component matrix, and complete GKLS component
  matrix $\mathbb{L}_\sigma{}^\delta$ in any Hermitian Hilbert–Schmidt basis, governing the real
  coordinates of Hermitian states via a real linear system.
- `Papers.«arxiv-2607.04052».hsAdjoint`,
  `Papers.«arxiv-2607.04052».hilbertSchmidtInner_apply_eq_hsAdjoint`,
  `Papers.«arxiv-2607.04052».eq_hsAdjoint_iff`,
  `Papers.«arxiv-2607.04052».hsAdjoint_apply_eq_adjoint`: the Hilbert–Schmidt superoperator
  adjoint $\mathcal{S}^\ddagger$, its inner-product uniqueness characterization, and its agreement
  with canonical `LinearMap.adjoint` on the Frobenius inner product space.
- `Papers.«arxiv-2607.04052».hsAdjoint_universalDissipator`,
  `Papers.«arxiv-2607.04052».hsAdjoint_physicalDissipatorBlock`,
  `Papers.«arxiv-2607.04052».hsAdjoint_universalDissipator_one`,
  `Papers.«arxiv-2607.04052».hsAdjoint_physicalDissipatorBlock_one`,
  `Papers.«arxiv-2607.04052».forall_trace_eq_zero_iff_hsAdjoint_one_eq_zero`,
  `Papers.«arxiv-2607.04052».exists_hsAdjoint_universalDissipator_ne`: explicit Heisenberg dual of
  $\mathcal{D}(X, Y)$ and $\mathfrak{D}_{\alpha\beta}$, annihilation of the identity operator,
  Schrödinger–Heisenberg trace-preservation duality, and non-coincidence of
  $\mathcal{D}(X, Y)^\ddagger$ with $\mathcal{D}(Y^\dagger, X^\dagger)$.

## Source correspondence

- `paper-arxiv.tex`
  (`\label{Sec:StructuralPropertiesDissipativeMap}`):
  - Proposition Hermitian conjugation (`\eqref{eq:universal-Hermitian-conjugation}`),
    `\eqref{eq:elementary-Hermitian-conjugation}`, and `\eqref{eq:D-component-conjugation}`:
    `conjTranspose_universalDissipator`, `conjTranspose_elementaryDissipator`,
    `starRingEnd_universalDissipatorTensor`.
  - Equation `\eqref{eq:physical-block-Hermitian-conjugation}` and Proposition Hermiticity
    preservation (`\eqref{eq:full-dissipator-Hermitian-conjugation}`):
    `conjTranspose_physicalDissipatorBlock`, `conjTranspose_gklsDissipator`,
    `isHermitian_gklsDissipator`, `conjTranspose_vonNeumannGen`, `isHermitian_vonNeumannGen`,
    `conjTranspose_gklsFullGen`, `isHermitian_gklsFullGen`.
  - Equations `\eqref{eq:physical-dissipative-matrix}`,
    `\eqref{eq:physical-dissipative-matrix-real}`, and `\eqref{eq:full-real-GKLS-matrix}`:
    `dissipativeComponentMatrix`, `dissipativeComponentMatrix_eq_coframe`,
    `starRingEnd_physicalDissipatorKernel`, `starRingEnd_dissipativeComponentMatrix`,
    `dissipativeComponentMatrix_im_eq_zero`, `hamiltonianComponentMatrix`,
    `hamiltonianComponentMatrix_eq_coframe`, `starRingEnd_hamiltonianComponentMatrix`,
    `hamiltonianComponentMatrix_im_eq_zero`, `gklsComponentMatrix`,
    `gklsComponentMatrix_eq_coframe`, `coframe_gklsFullGen_eq_sum_gklsComponentMatrix`,
    `starRingEnd_gklsComponentMatrix`, `gklsComponentMatrix_im_eq_zero`,
    `coframe_re_gklsFullGen_of_isHermitian`.
  - Equation `\eqref{eq:HS-superoperator-adjoint-def}`, Proposition Hilbert–Schmidt adjoint of
    the universal map (`\eqref{eq:HS-adjoint-universal-D}`), `\eqref{eq:HS-adjoint-physical-D}`,
    `\eqref{eq:dual-annihilates-identity}`, and Remark: `hsAdjoint`,
    `hilbertSchmidtInner_apply_eq_hsAdjoint`, `eq_hsAdjoint_iff`, `hsAdjoint_apply_eq_adjoint`,
    `sandwichMap`, `hsAdjoint_sandwichMap`, `hsAdjoint_mulLeft`, `hsAdjoint_mulRight`,
    `hsAdjoint_universalDissipator`, `hsAdjoint_physicalDissipatorBlock`,
    `hsAdjoint_gklsDissipator`, `hsAdjoint_gklsDissipator_of_isHermitian`,
    `hsAdjoint_vonNeumannGen`, `hsAdjoint_gklsFullGen`, `hsAdjoint_universalDissipator_one`,
    `hsAdjoint_physicalDissipatorBlock_one`, `hsAdjoint_gklsDissipator_one`,
    `hsAdjoint_gklsFullGen_one`, `forall_trace_eq_zero_iff_hsAdjoint_one_eq_zero`,
    `isTracePreserving_iff_hsAdjoint_one_eq_one`, `exists_hsAdjoint_universalDissipator_ne`.
-/

public section

namespace Papers.arxiv_2607_04052

open scoped Matrix ComplexConjugate

section HermitianConjugation

variable {ι κ : Type*} [Fintype ι]

/-- Hermitian conjugation of the universal dissipative map:
$[\mathcal{D}(X, Y) Z]^\dagger = \mathcal{D}(Y^\dagger, X^\dagger) Z^\dagger$ for all
$X, Y, Z \in M_d(\mathbb{C})$. -/
theorem conjTranspose_universalDissipator (X Y Z : Matrix ι ι ℂ) :
    (universalDissipator X Y Z)ᴴ = universalDissipator Yᴴ Xᴴ Zᴴ := by
  have hhalf : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by
    rw [RCLike.star_def, map_div₀, map_one, map_ofNat]
  calc
    (universalDissipator X Y Z)ᴴ
      = (X * Z * Y)ᴴ - ((1 / 2 : ℂ) • opAnticomm (Y * X) Z)ᴴ := by
          rw [universalDissipator_apply, Matrix.conjTranspose_sub]
    _ = Yᴴ * Zᴴ * Xᴴ - (1 / 2 : ℂ) • opAnticomm (Y * X)ᴴ Zᴴ := by
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc,
            Matrix.conjTranspose_smul, hhalf, conjTranspose_opAnticomm]
    _ = Yᴴ * Zᴴ * Xᴴ - (1 / 2 : ℂ) • opAnticomm (Xᴴ * Yᴴ) Zᴴ := by
          rw [Matrix.conjTranspose_mul]
    _ = universalDissipator Yᴴ Xᴴ Zᴴ := by
          rw [universalDissipator_apply]

/-- In a Hermitian Hilbert–Schmidt orthonormal basis ($h_\mu^\dagger = h_\mu$), Hermitian
conjugation exchanges the two basis indices of the elementary dissipative maps:
$[\mathcal{D}_{\mu\nu}(Z)]^\dagger = \mathcal{D}_{\nu\mu}(Z^\dagger)$. -/
theorem conjTranspose_elementaryDissipator [Fintype κ] [DecidableEq κ]
    {h : κ → Matrix ι ι ℂ} (hh : IsHermitianHSBasis h) (μ ν : κ) (Z : Matrix ι ι ℂ) :
    (elementaryDissipator h μ ν Z)ᴴ = elementaryDissipator h ν μ Zᴴ := by
  have h1 : elementaryDissipator h μ ν Z = universalDissipator (h μ) (h ν) Z :=
    congrFun (congrArg DFunLike.coe (elementaryDissipator_def h μ ν)) Z
  have h2 : elementaryDissipator h ν μ Zᴴ = universalDissipator (h ν) (h μ) Zᴴ :=
    congrFun (congrArg DFunLike.coe (elementaryDissipator_def h ν μ)) Zᴴ
  rw [h1, h2, conjTranspose_universalDissipator, (hh.isHermitian ν).eq, (hh.isHermitian μ).eq]

/-- In a Hermitian Hilbert–Schmidt orthonormal basis, complex conjugation of the universal
dissipative tensor is equivalent to exchanging its first two indices:
$\overline{\mathcal{D}_{\mu\nu\sigma}{}^\delta} = \mathcal{D}_{\nu\mu\sigma}{}^\delta$. -/
theorem starRingEnd_universalDissipatorTensor [Fintype κ] [DecidableEq κ]
    {h : κ → Matrix ι ι ℂ} (hh : IsHermitianHSBasis h) (μ ν σ δ : κ) :
    starRingEnd ℂ (universalDissipatorTensor h μ ν σ δ) =
      universalDissipatorTensor h ν μ σ δ := by
  rw [universalDissipatorTensor_def, universalDissipatorTensor_def, coframe_apply, coframe_apply,
    ← hilbertSchmidtInner_conj_symm, hilbertSchmidtInner_def,
    conjTranspose_elementaryDissipator hh μ ν (h σ), (hh.isHermitian σ).eq,
    Matrix.trace_mul_comm (elementaryDissipator h ν μ (h σ)) (h δ),
    ← hilbertSchmidtInner_eq_trace_mul_of_isHermitian (hh.isHermitian δ)]

end HermitianConjugation

section HermiticityPreservation

variable {ι α : Type*} [Fintype ι]

/-- Hermitian conjugation of a physical elementary dissipative block exchanges the Lindblad
operator indices: $[\mathfrak{D}_{\alpha\beta}(Z)]^\dagger =
\mathfrak{D}_{\beta\alpha}(Z^\dagger)$. -/
theorem conjTranspose_physicalDissipatorBlock (L : α → Matrix ι ι ℂ) (a b : α)
    (Z : Matrix ι ι ℂ) :
    (physicalDissipatorBlock L a b Z)ᴴ = physicalDissipatorBlock L b a Zᴴ := by
  have h1 : physicalDissipatorBlock L a b Z = universalDissipator (L a) (L b)ᴴ Z :=
    congrFun (congrArg DFunLike.coe (physicalDissipatorBlock_def L a b)) Z
  have h2 : physicalDissipatorBlock L b a Zᴴ = universalDissipator (L b) (L a)ᴴ Zᴴ :=
    congrFun (congrArg DFunLike.coe (physicalDissipatorBlock_def L b a)) Zᴴ
  rw [h1, h2, conjTranspose_universalDissipator, Matrix.conjTranspose_conjTranspose]

/-- When the Kossakowski matrix $\gamma$ is Hermitian
($\gamma^{\alpha\beta} = \overline{\gamma^{\beta\alpha}}$), the physical GKLS dissipator commutes
with Hermitian conjugation: $[\mathcal{L}_{\mathrm{diss}}(Z)]^\dagger =
\mathcal{L}_{\mathrm{diss}}(Z^\dagger)$. -/
theorem conjTranspose_gklsDissipator [Fintype α] {γ : Matrix α α ℂ} (hγ : γ.IsHermitian)
    (L : α → Matrix ι ι ℂ) (Z : Matrix ι ι ℂ) :
    (gklsDissipator γ L Z)ᴴ = gklsDissipator γ L Zᴴ := by
  have hγ_entry (a b : α) : starRingEnd ℂ (γ b a) = γ a b := by
    simpa only [Matrix.conjTranspose_apply, RCLike.star_def] using congrFun₂ hγ.eq a b
  calc
    (gklsDissipator γ L Z)ᴴ
      = ∑ a : α, ∑ b : α, starRingEnd ℂ (γ a b) • (physicalDissipatorBlock L a b Z)ᴴ := by
          rw [gklsDissipator_apply, Matrix.conjTranspose_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Matrix.conjTranspose_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Matrix.conjTranspose_smul, RCLike.star_def]
    _ = ∑ a : α, ∑ b : α, starRingEnd ℂ (γ a b) • physicalDissipatorBlock L b a Zᴴ := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          rw [conjTranspose_physicalDissipatorBlock]
    _ = ∑ a : α, ∑ b : α, starRingEnd ℂ (γ b a) • physicalDissipatorBlock L a b Zᴴ := by
          exact Finset.sum_comm
    _ = ∑ a : α, ∑ b : α, γ a b • physicalDissipatorBlock L a b Zᴴ := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          rw [hγ_entry a b]
    _ = gklsDissipator γ L Zᴴ := by
          rw [gklsDissipator_apply]

/-- For a Hermitian Kossakowski matrix $\gamma$, the physical GKLS dissipator maps Hermitian
operators into Hermitian operators. -/
theorem isHermitian_gklsDissipator [Fintype α] {γ : Matrix α α ℂ} (hγ : γ.IsHermitian)
    (L : α → Matrix ι ι ℂ) {Z : Matrix ι ι ℂ} (hZ : Z.IsHermitian) :
    (gklsDissipator γ L Z).IsHermitian := by
  change (gklsDissipator γ L Z)ᴴ = gklsDissipator γ L Z
  rw [conjTranspose_gklsDissipator hγ L Z, hZ.eq]

/-- For a Hermitian Hamiltonian $H^\dagger = H$, the von Neumann unitary generator commutes with
Hermitian conjugation: $[\mathcal{L}_{\mathrm{vN}}(Z)]^\dagger =
\mathcal{L}_{\mathrm{vN}}(Z^\dagger)$. -/
theorem conjTranspose_vonNeumannGen (hbar : ℝ) {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (Z : Matrix ι ι ℂ) :
    (vonNeumannGen hbar H Z)ᴴ = vonNeumannGen hbar H Zᴴ := by
  have hcoef : star (-Complex.I / (hbar : ℂ)) = -(-Complex.I / (hbar : ℂ)) := by
    rw [RCLike.star_def, map_div₀, map_neg, Complex.conj_I, Complex.conj_ofReal]
    ring
  rw [vonNeumannGen_apply, vonNeumannGen_apply, Matrix.conjTranspose_smul, hcoef,
    conjTranspose_opComm, hH.eq, smul_neg, neg_smul, neg_neg]

/-- For a Hermitian Hamiltonian $H^\dagger = H$, the von Neumann generator maps Hermitian
operators into Hermitian operators. -/
theorem isHermitian_vonNeumannGen (hbar : ℝ) {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    {Z : Matrix ι ι ℂ} (hZ : Z.IsHermitian) :
    (vonNeumannGen hbar H Z).IsHermitian := by
  change (vonNeumannGen hbar H Z)ᴴ = vonNeumannGen hbar H Z
  rw [conjTranspose_vonNeumannGen hbar hH Z, hZ.eq]

/-- For a Hermitian Hamiltonian $H$ and Hermitian Kossakowski matrix $\gamma$, the full GKLS
generator commutes with Hermitian conjugation: $[\mathcal{L}_{\mathrm{GKLS}}(Z)]^\dagger =
\mathcal{L}_{\mathrm{GKLS}}(Z^\dagger)$. -/
theorem conjTranspose_gklsFullGen [Fintype α] (hbar : ℝ) {H : Matrix ι ι ℂ}
    (hH : H.IsHermitian) {γ : Matrix α α ℂ} (hγ : γ.IsHermitian)
    (L : α → Matrix ι ι ℂ) (Z : Matrix ι ι ℂ) :
    (gklsFullGen hbar H γ L Z)ᴴ = gklsFullGen hbar H γ L Zᴴ := by
  rw [gklsFullGen_apply, gklsFullGen_apply, Matrix.conjTranspose_add,
    conjTranspose_vonNeumannGen hbar hH Z, conjTranspose_gklsDissipator hγ L Z]

/-- For a Hermitian Hamiltonian $H$ and Hermitian Kossakowski matrix $\gamma$, the full GKLS
generator maps Hermitian operators into Hermitian operators. -/
theorem isHermitian_gklsFullGen [Fintype α] (hbar : ℝ) {H : Matrix ι ι ℂ}
    (hH : H.IsHermitian) {γ : Matrix α α ℂ} (hγ : γ.IsHermitian)
    (L : α → Matrix ι ι ℂ) {Z : Matrix ι ι ℂ} (hZ : Z.IsHermitian) :
    (gklsFullGen hbar H γ L Z).IsHermitian := by
  change (gklsFullGen hbar H γ L Z)ᴴ = gklsFullGen hbar H γ L Z
  rw [conjTranspose_gklsFullGen hbar hH hγ L Z, hZ.eq]

end HermiticityPreservation

section ComponentReality

variable {ι κ α : Type*} [Fintype ι]

/-- The physical dissipative component matrix
$K_\sigma{}^\delta := \sum_{\alpha,\beta} \gamma^{\alpha\beta}
\mathfrak{D}_{\alpha\beta\,\sigma}{}^\delta$ representing $\mathcal{L}_{\mathrm{diss}}$ in the
operator family $\{h_\sigma\}$. -/
noncomputable def dissipativeComponentMatrix [Fintype α] (h : κ → Matrix ι ι ℂ)
    (γ : Matrix α α ℂ) (L : α → Matrix ι ι ℂ) (σ δ : κ) : ℂ :=
  ∑ a : α, ∑ b : α, γ a b * physicalDissipatorKernel h L a b σ δ

/-- Definitional unfolding of `dissipativeComponentMatrix`. -/
lemma dissipativeComponentMatrix_def [Fintype α] (h : κ → Matrix ι ι ℂ)
    (γ : Matrix α α ℂ) (L : α → Matrix ι ι ℂ) (σ δ : κ) :
    dissipativeComponentMatrix h γ L σ δ =
      ∑ a : α, ∑ b : α, γ a b * physicalDissipatorKernel h L a b σ δ := by
  rfl

/-- Coframe representation of `dissipativeComponentMatrix`:
$K_\sigma{}^\delta = \theta^\delta(\mathcal{L}_{\mathrm{diss}}(h_\sigma))$. -/
theorem dissipativeComponentMatrix_eq_coframe [Fintype α] (h : κ → Matrix ι ι ℂ)
    (γ : Matrix α α ℂ) (L : α → Matrix ι ι ℂ) (σ δ : κ) :
    dissipativeComponentMatrix h γ L σ δ = coframe h δ (gklsDissipator γ L (h σ)) := by
  rw [dissipativeComponentMatrix_def, gklsDissipator_apply, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_smul, smul_eq_mul, physicalDissipatorKernel_def]

/-- In a Hermitian Hilbert–Schmidt orthonormal basis, complex conjugation of the physical
dissipative kernel exchanges the Lindblad indices:
$\overline{\mathfrak{D}_{\alpha\beta\,\sigma}{}^\delta} =
\mathfrak{D}_{\beta\alpha\,\sigma}{}^\delta$. -/
theorem starRingEnd_physicalDissipatorKernel [Fintype κ] [DecidableEq κ]
    {h : κ → Matrix ι ι ℂ} (hh : IsHermitianHSBasis h) (L : α → Matrix ι ι ℂ)
    (a b : α) (σ δ : κ) :
    starRingEnd ℂ (physicalDissipatorKernel h L a b σ δ) =
      physicalDissipatorKernel h L b a σ δ := by
  rw [physicalDissipatorKernel_eq_sum hh L a b σ δ,
    physicalDissipatorKernel_eq_sum hh L b a σ δ, map_sum]
  have h1 : (∑ μ : κ, starRingEnd ℂ (∑ ν : κ,
      coframe h μ (L a) * starRingEnd ℂ (coframe h ν (L b)) *
        universalDissipatorTensor h μ ν σ δ)) =
      ∑ μ : κ, ∑ ν : κ,
        coframe h ν (L b) * starRingEnd ℂ (coframe h μ (L a)) *
          universalDissipatorTensor h ν μ σ δ := by
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [map_mul, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply,
      starRingEnd_universalDissipatorTensor hh μ ν σ δ, mul_comm (starRingEnd ℂ _)]
  rw [h1, Finset.sum_comm]

/-- Conjugate invariance of the dissipative component matrix $K_\sigma{}^\delta$ in a Hermitian
Hilbert–Schmidt orthonormal basis for a Hermitian Kossakowski matrix:
$\overline{K_\sigma{}^\delta} = K_\sigma{}^\delta$. -/
theorem starRingEnd_dissipativeComponentMatrix [Fintype κ] [DecidableEq κ] [Fintype α]
    {h : κ → Matrix ι ι ℂ} (hh : IsHermitianHSBasis h) {γ : Matrix α α ℂ}
    (hγ : γ.IsHermitian) (L : α → Matrix ι ι ℂ) (σ δ : κ) :
    starRingEnd ℂ (dissipativeComponentMatrix h γ L σ δ) =
      dissipativeComponentMatrix h γ L σ δ := by
  have hγ_entry (a b : α) : starRingEnd ℂ (γ b a) = γ a b := by
    simpa only [Matrix.conjTranspose_apply, RCLike.star_def] using congrFun₂ hγ.eq a b
  calc
    starRingEnd ℂ (dissipativeComponentMatrix h γ L σ δ)
      = ∑ a : α, ∑ b : α,
          starRingEnd ℂ (γ a b) * starRingEnd ℂ (physicalDissipatorKernel h L a b σ δ) := by
          rw [dissipativeComponentMatrix_def, map_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [map_sum]
          refine Finset.sum_congr rfl fun b _ => map_mul _ _ _
    _ = ∑ a : α, ∑ b : α,
          starRingEnd ℂ (γ a b) * physicalDissipatorKernel h L b a σ δ := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          rw [starRingEnd_physicalDissipatorKernel hh L a b σ δ]
    _ = ∑ a : α, ∑ b : α,
          starRingEnd ℂ (γ b a) * physicalDissipatorKernel h L a b σ δ := by
          exact Finset.sum_comm
    _ = ∑ a : α, ∑ b : α, γ a b * physicalDissipatorKernel h L a b σ δ := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          rw [hγ_entry a b]
    _ = dissipativeComponentMatrix h γ L σ δ := by
          rw [← dissipativeComponentMatrix_def]

/-- In every Hermitian Hilbert–Schmidt orthonormal basis and for every Hermitian Kossakowski
matrix $\gamma$, all entries of the dissipative component matrix $K_\sigma{}^\delta$ are real
($\mathrm{Im}(K_\sigma{}^\delta) = 0$). -/
theorem dissipativeComponentMatrix_im_eq_zero [Fintype κ] [DecidableEq κ] [Fintype α]
    {h : κ → Matrix ι ι ℂ} (hh : IsHermitianHSBasis h) {γ : Matrix α α ℂ}
    (hγ : γ.IsHermitian) (L : α → Matrix ι ι ℂ) (σ δ : κ) :
    (dissipativeComponentMatrix h γ L σ δ).im = 0 :=
  Complex.conj_eq_iff_im.mp (starRingEnd_dissipativeComponentMatrix hh hγ L σ δ)

/-- The Hamiltonian component matrix
$(-\frac{\mathrm{i}}{\hbar}) \sum_\mu H^\mu C_{\mu\sigma}{}^\delta$ representing the unitary von
Neumann contribution in the operator family $\{h_\sigma\}$. -/
noncomputable def hamiltonianComponentMatrix [Fintype κ] (h : κ → Matrix ι ι ℂ) (hbar : ℝ)
    (H : Matrix ι ι ℂ) (σ δ : κ) : ℂ :=
  (-Complex.I / (hbar : ℂ)) * ∑ μ : κ, coframe h μ H * lieStructConst h μ σ δ

/-- Definitional unfolding of `hamiltonianComponentMatrix`. -/
lemma hamiltonianComponentMatrix_def [Fintype κ] (h : κ → Matrix ι ι ℂ) (hbar : ℝ)
    (H : Matrix ι ι ℂ) (σ δ : κ) :
    hamiltonianComponentMatrix h hbar H σ δ =
      (-Complex.I / (hbar : ℂ)) * ∑ μ : κ, coframe h μ H * lieStructConst h μ σ δ := by
  rfl

/-- Coframe representation of `hamiltonianComponentMatrix` in an orthonormal basis:
$(-\frac{\mathrm{i}}{\hbar})\sum_\mu H^\mu C_{\mu\sigma}{}^\delta =
\theta^\delta(\mathcal{L}_{\mathrm{vN}}(h_\sigma))$. -/
theorem hamiltonianComponentMatrix_eq_coframe [Fintype κ] [DecidableEq κ]
    {h : κ → Matrix ι ι ℂ} (hh : IsHSOrthonormalBasis h) (hbar : ℝ) (H : Matrix ι ι ℂ)
    (σ δ : κ) :
    hamiltonianComponentMatrix h hbar H σ δ = coframe h δ (vonNeumannGen hbar H (h σ)) := by
  rw [hamiltonianComponentMatrix_def, coframe_vonNeumannGen hh hbar H (h σ) δ]
  congr 1
  refine Finset.sum_congr rfl fun μ _ => ?_
  simp only [coframe_apply_basis hh, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]

/-- Conjugate invariance of the Hamiltonian component matrix in a Hermitian Hilbert–Schmidt basis
for a Hermitian Hamiltonian $H^\dagger = H$: since $H^\mu \in \mathbb{R}$ and
$C_{\mu\sigma}{}^\delta$ is purely imaginary, $-\frac{\mathrm{i}}{\hbar}\sum_\mu H^\mu
C_{\mu\sigma}{}^\delta$ is invariant under complex conjugation. -/
theorem starRingEnd_hamiltonianComponentMatrix [Fintype κ] [DecidableEq κ]
    {h : κ → Matrix ι ι ℂ} (hh : IsHermitianHSBasis h) (hbar : ℝ) {H : Matrix ι ι ℂ}
    (hH : H.IsHermitian) (σ δ : κ) :
    starRingEnd ℂ (hamiltonianComponentMatrix h hbar H σ δ) =
      hamiltonianComponentMatrix h hbar H σ δ := by
  rw [hamiltonianComponentMatrix_def, map_mul, map_div₀, map_neg, Complex.conj_I,
    Complex.conj_ofReal, neg_neg, map_sum]
  have hsum : (∑ μ : κ, starRingEnd ℂ (coframe h μ H * lieStructConst h μ σ δ)) =
      -(∑ μ : κ, coframe h μ H * lieStructConst h μ σ δ) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [map_mul, starRingEnd_coframe_of_isHermitian hh hH μ,
      starRingEnd_lieStructConst_of_isHermitian hh μ σ δ, mul_neg]
  rw [hsum, mul_neg, ← neg_mul, neg_div]

/-- In a Hermitian Hilbert–Schmidt basis and for a Hermitian Hamiltonian $H$, the Hamiltonian
component matrix is real ($\mathrm{Im} = 0$). -/
theorem hamiltonianComponentMatrix_im_eq_zero [Fintype κ] [DecidableEq κ]
    {h : κ → Matrix ι ι ℂ} (hh : IsHermitianHSBasis h) (hbar : ℝ) {H : Matrix ι ι ℂ}
    (hH : H.IsHermitian) (σ δ : κ) :
    (hamiltonianComponentMatrix h hbar H σ δ).im = 0 :=
  Complex.conj_eq_iff_im.mp (starRingEnd_hamiltonianComponentMatrix hh hbar hH σ δ)

/-- The complete GKLS component matrix
$\mathbb{L}_\sigma{}^\delta := -\frac{\mathrm{i}}{\hbar}\sum_\mu H^\mu C_{\mu\sigma}{}^\delta +
K_\sigma{}^\delta$. -/
noncomputable def gklsComponentMatrix [Fintype κ] [Fintype α] (h : κ → Matrix ι ι ℂ)
    (hbar : ℝ) (H : Matrix ι ι ℂ) (γ : Matrix α α ℂ) (L : α → Matrix ι ι ℂ)
    (σ δ : κ) : ℂ :=
  hamiltonianComponentMatrix h hbar H σ δ + dissipativeComponentMatrix h γ L σ δ

/-- Definitional unfolding of `gklsComponentMatrix`. -/
lemma gklsComponentMatrix_def [Fintype κ] [Fintype α] (h : κ → Matrix ι ι ℂ)
    (hbar : ℝ) (H : Matrix ι ι ℂ) (γ : Matrix α α ℂ) (L : α → Matrix ι ι ℂ)
    (σ δ : κ) :
    gklsComponentMatrix h hbar H γ L σ δ =
      hamiltonianComponentMatrix h hbar H σ δ + dissipativeComponentMatrix h γ L σ δ := by
  rfl

/-- Coframe representation of the complete GKLS component matrix in an orthonormal basis:
$\mathbb{L}_\sigma{}^\delta = \theta^\delta(\mathcal{L}_{\mathrm{GKLS}}(h_\sigma))$. -/
theorem gklsComponentMatrix_eq_coframe [Fintype κ] [DecidableEq κ] [Fintype α]
    {h : κ → Matrix ι ι ℂ} (hh : IsHSOrthonormalBasis h) (hbar : ℝ) (H : Matrix ι ι ℂ)
    (γ : Matrix α α ℂ) (L : α → Matrix ι ι ℂ) (σ δ : κ) :
    gklsComponentMatrix h hbar H γ L σ δ =
      coframe h δ (gklsFullGen hbar H γ L (h σ)) := by
  rw [gklsComponentMatrix_def, hamiltonianComponentMatrix_eq_coframe hh hbar H σ δ,
    dissipativeComponentMatrix_eq_coframe h γ L σ δ, ← map_add, ← gklsFullGen_apply]

/-- Linear component action of the full GKLS generator in an orthonormal basis:
$\theta^\delta(\mathcal{L}_{\mathrm{GKLS}}(\rho)) = \sum_\sigma \mathbb{L}_\sigma{}^\delta
\rho^\sigma$. -/
theorem coframe_gklsFullGen_eq_sum_gklsComponentMatrix [Fintype κ] [DecidableEq κ] [Fintype α]
    {h : κ → Matrix ι ι ℂ} (hh : IsHSOrthonormalBasis h) (hbar : ℝ) (H : Matrix ι ι ℂ)
    (γ : Matrix α α ℂ) (L : α → Matrix ι ι ℂ) (ρ : Matrix ι ι ℂ) (δ : κ) :
    coframe h δ (gklsFullGen hbar H γ L ρ) =
      ∑ σ : κ, gklsComponentMatrix h hbar H γ L σ δ * coframe h σ ρ := by
  conv_lhs =>
    arg 2
    arg 2
    rw [eq_sum_coframe_smul hh ρ]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [map_smul, map_smul, smul_eq_mul, ← gklsComponentMatrix_eq_coframe hh hbar H γ L σ δ,
    mul_comm]

/-- Conjugate invariance of the complete GKLS component matrix $\mathbb{L}_\sigma{}^\delta$ in a
Hermitian Hilbert–Schmidt basis for Hermitian $H$ and $\gamma$:
$\overline{\mathbb{L}_\sigma{}^\delta} = \mathbb{L}_\sigma{}^\delta$. -/
theorem starRingEnd_gklsComponentMatrix [Fintype κ] [DecidableEq κ] [Fintype α]
    {h : κ → Matrix ι ι ℂ} (hh : IsHermitianHSBasis h) (hbar : ℝ) {H : Matrix ι ι ℂ}
    (hH : H.IsHermitian) {γ : Matrix α α ℂ} (hγ : γ.IsHermitian)
    (L : α → Matrix ι ι ℂ) (σ δ : κ) :
    starRingEnd ℂ (gklsComponentMatrix h hbar H γ L σ δ) =
      gklsComponentMatrix h hbar H γ L σ δ := by
  rw [gklsComponentMatrix_def, map_add, starRingEnd_hamiltonianComponentMatrix hh hbar hH σ δ,
    starRingEnd_dissipativeComponentMatrix hh hγ L σ δ, ← gklsComponentMatrix_def]

/-- Reality of the complete GKLS component matrix $\mathbb{L}_\sigma{}^\delta$ in any Hermitian
Hilbert–Schmidt basis for Hermitian $H$ and $\gamma$ ($\mathrm{Im}(\mathbb{L}_\sigma{}^\delta) =
0$). -/
theorem gklsComponentMatrix_im_eq_zero [Fintype κ] [DecidableEq κ] [Fintype α]
    {h : κ → Matrix ι ι ℂ} (hh : IsHermitianHSBasis h) (hbar : ℝ) {H : Matrix ι ι ℂ}
    (hH : H.IsHermitian) {γ : Matrix α α ℂ} (hγ : γ.IsHermitian)
    (L : α → Matrix ι ι ℂ) (σ δ : κ) :
    (gklsComponentMatrix h hbar H γ L σ δ).im = 0 :=
  Complex.conj_eq_iff_im.mp (starRingEnd_gklsComponentMatrix hh hbar hH hγ L σ δ)

/-- In a Hermitian Hilbert–Schmidt basis, the real coordinates of a Hermitian state $\rho$ under
the full GKLS generator evolve according to a purely real linear system:
$\mathrm{Re}\,\theta^\delta(\mathcal{L}_{\mathrm{GKLS}}(\rho)) = \sum_\sigma
\mathrm{Re}(\mathbb{L}_\sigma{}^\delta)\, \mathrm{Re}(\theta^\sigma(\rho))$. -/
theorem coframe_re_gklsFullGen_of_isHermitian [Fintype κ] [DecidableEq κ] [Fintype α]
    {h : κ → Matrix ι ι ℂ} (hh : IsHermitianHSBasis h) (hbar : ℝ) {H : Matrix ι ι ℂ}
    (hH : H.IsHermitian) {γ : Matrix α α ℂ} (hγ : γ.IsHermitian)
    (L : α → Matrix ι ι ℂ) {ρ : Matrix ι ι ℂ} (hρ : ρ.IsHermitian) (δ : κ) :
    (coframe h δ (gklsFullGen hbar H γ L ρ)).re =
      ∑ σ : κ, (gklsComponentMatrix h hbar H γ L σ δ).re * (coframe h σ ρ).re := by
  rw [coframe_gklsFullGen_eq_sum_gklsComponentMatrix hh.isHSOrthonormalBasis, Complex.re_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Complex.mul_re, gklsComponentMatrix_im_eq_zero hh hbar hH hγ L σ δ,
    coframe_im_eq_zero_of_isHermitian hh hρ σ, mul_zero, sub_zero]

end ComponentReality

section HilbertSchmidtAdjoint

variable {ι α : Type*} [Fintype ι]

section FrobeniusTransfer

private lemma frobenius_smul_eq (c : ℂ) (A : Matrix ι ι ℂ) :
    @HSMul.hSMul ℂ (Matrix ι ι ℂ) (Matrix ι ι ℂ)
      (@instHSMul ℂ (Matrix ι ι ℂ) Matrix.frobeniusInnerProductSpace.toSMul) c A = c • A := by
  open scoped InnerProductSpace Matrix.Norms.Frobenius in
  refine ext_inner_right ℂ fun B => ?_
  open scoped InnerProductSpace Matrix.Norms.Frobenius in
  have h1 : ⟪@HSMul.hSMul ℂ (Matrix ι ι ℂ) (Matrix ι ι ℂ)
      (@instHSMul ℂ (Matrix ι ι ℂ) Matrix.frobeniusInnerProductSpace.toSMul) c A, B⟫_ℂ =
      starRingEnd ℂ c * ⟪A, B⟫_ℂ :=
    @inner_smul_left ℂ (Matrix ι ι ℂ) _ _ Matrix.frobeniusInnerProductSpace A B c
  open scoped InnerProductSpace Matrix.Norms.Frobenius in
  rw [h1, ← hilbertSchmidtInner_eq_frobenius_inner, ← hilbertSchmidtInner_eq_frobenius_inner,
    hilbertSchmidtInner_smul_left]

private def toFrobeniusModuleEquiv :
    @LinearEquiv ℂ ℂ _ _ (RingHom.id ℂ) (RingHom.id ℂ) _ _ (Matrix ι ι ℂ) (Matrix ι ι ℂ)
      Matrix.addCommMonoid Matrix.frobeniusNormedAddCommGroup.toAddCommMonoid
      Matrix.module Matrix.frobeniusInnerProductSpace.toModule :=
  @LinearEquiv.mk ℂ ℂ _ _ (RingHom.id ℂ) (RingHom.id ℂ) _ _ (Matrix ι ι ℂ) (Matrix ι ι ℂ)
    Matrix.addCommMonoid Matrix.frobeniusNormedAddCommGroup.toAddCommMonoid
    Matrix.module Matrix.frobeniusInnerProductSpace.toModule
    (@LinearMap.mk ℂ ℂ _ _ (RingHom.id ℂ) (Matrix ι ι ℂ) (Matrix ι ι ℂ)
      Matrix.addCommMonoid Matrix.frobeniusNormedAddCommGroup.toAddCommMonoid
      Matrix.module Matrix.frobeniusInnerProductSpace.toModule ⟨id, fun _ _ => rfl⟩
      fun c A => (frobenius_smul_eq c A).symm)
    id (fun _ => rfl) (fun _ => rfl)

/-- Finite-dimensionality of $M_d(\mathbb{C})$ over $\mathbb{C}$ equipped with the Frobenius
inner-product module structure. -/
scoped instance instFrobeniusFiniteDimensional :
    @Module.Finite ℂ (Matrix ι ι ℂ) _ Matrix.frobeniusNormedAddCommGroup.toAddCommMonoid
      Matrix.frobeniusInnerProductSpace.toModule :=
  @Module.Finite.equiv ℂ (Matrix ι ι ℂ) (Matrix ι ι ℂ) _ Matrix.addCommMonoid Matrix.module
    Matrix.frobeniusNormedAddCommGroup.toAddCommMonoid
    Matrix.frobeniusInnerProductSpace.toModule _ toFrobeniusModuleEquiv

/-- Identity linear map transfer from standard $M_d(\mathbb{C})$ endomorphisms to endomorphisms on
the Frobenius inner product space `Matrix.frobeniusInnerProductSpace`. -/
def toFrobeniusEnd (S : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) :
    @LinearMap ℂ ℂ _ _ (RingHom.id ℂ) (Matrix ι ι ℂ) (Matrix ι ι ℂ)
      Matrix.frobeniusNormedAddCommGroup.toAddCommMonoid
      Matrix.frobeniusNormedAddCommGroup.toAddCommMonoid
      Matrix.frobeniusInnerProductSpace.toModule Matrix.frobeniusInnerProductSpace.toModule :=
  @LinearMap.mk ℂ ℂ _ _ (RingHom.id ℂ) (Matrix ι ι ℂ) (Matrix ι ι ℂ)
    Matrix.frobeniusNormedAddCommGroup.toAddCommMonoid
    Matrix.frobeniusNormedAddCommGroup.toAddCommMonoid
    Matrix.frobeniusInnerProductSpace.toModule Matrix.frobeniusInnerProductSpace.toModule
    ⟨fun A => S A, fun A B => map_add S A B⟩
    fun c A => by
      change S _ = _; rw [frobenius_smul_eq, map_smul, RingHom.id_apply, ← frobenius_smul_eq]

private def ofFrobeniusEnd
    (T : @LinearMap ℂ ℂ _ _ (RingHom.id ℂ) (Matrix ι ι ℂ) (Matrix ι ι ℂ)
      Matrix.frobeniusNormedAddCommGroup.toAddCommMonoid
      Matrix.frobeniusNormedAddCommGroup.toAddCommMonoid
      Matrix.frobeniusInnerProductSpace.toModule Matrix.frobeniusInnerProductSpace.toModule) :
    Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ where
  toFun A := T.toFun A
  map_add' A B := T.map_add' A B
  map_smul' c A := by
    have hT := @LinearMap.map_smul' ℂ ℂ _ _ (RingHom.id ℂ) (Matrix ι ι ℂ) (Matrix ι ι ℂ)
      Matrix.frobeniusNormedAddCommGroup.toAddCommMonoid
      Matrix.frobeniusNormedAddCommGroup.toAddCommMonoid
      Matrix.frobeniusInnerProductSpace.toModule Matrix.frobeniusInnerProductSpace.toModule T c A
    rw [RingHom.id_apply] at hT ⊢
    change T.toFun (c • A) = c • T.toFun A
    rw [← frobenius_smul_eq c A, hT, frobenius_smul_eq]

private noncomputable def frobeniusAdjointEquiv :=
  @LinearMap.adjoint ℂ (Matrix ι ι ℂ) (Matrix ι ι ℂ) _
    Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusNormedAddCommGroup
    Matrix.frobeniusInnerProductSpace Matrix.frobeniusInnerProductSpace
    instFrobeniusFiniteDimensional instFrobeniusFiniteDimensional

private noncomputable def hsAdjointFun (S : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) :
    Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ :=
  ofFrobeniusEnd (frobeniusAdjointEquiv (toFrobeniusEnd S))

private lemma hilbertSchmidtInner_hsAdjointFun (S : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ)
    (A B : Matrix ι ι ℂ) :
    hilbertSchmidtInner A (S B) = hilbertSchmidtInner (hsAdjointFun S A) B := by
  open scoped InnerProductSpace Matrix.Norms.Frobenius in
  rw [hilbertSchmidtInner_eq_frobenius_inner, hilbertSchmidtInner_eq_frobenius_inner]
  open scoped InnerProductSpace Matrix.Norms.Frobenius in
  exact (@LinearMap.adjoint_inner_left ℂ (Matrix ι ι ℂ) (Matrix ι ι ℂ) _
    Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusNormedAddCommGroup
    Matrix.frobeniusInnerProductSpace Matrix.frobeniusInnerProductSpace
    instFrobeniusFiniteDimensional instFrobeniusFiniteDimensional (toFrobeniusEnd S) B A).symm

private lemma eq_of_hilbertSchmidtInner_left {X Y : Matrix ι ι ℂ}
    (h : ∀ B : Matrix ι ι ℂ, hilbertSchmidtInner X B = hilbertSchmidtInner Y B) : X = Y := by
  have hdiff : hilbertSchmidtInner (X - Y) (X - Y) = 0 := by
    have hsub : X - Y = X + (-1 : ℂ) • Y := by rw [neg_one_smul, sub_eq_add_neg]
    rw [hsub, hilbertSchmidtInner_add_left, hilbertSchmidtInner_smul_left, map_neg, map_one,
      neg_one_mul, ← hsub, h (X - Y), add_neg_cancel]
  exact sub_eq_zero.mp ((hilbertSchmidtInner_self_eq_zero_iff _).mp hdiff)

/-- The Hilbert–Schmidt superoperator adjoint $\mathcal{S} \mapsto \mathcal{S}^\ddagger$ on
$\mathrm{End}_{\mathbb{C}}(M_d(\mathbb{C}))$, defined as a conjugate-linear equivalence via
`LinearMap.adjoint` on the Frobenius inner product space and characterized by
$\langle A, \mathcal{S}(B) \rangle_{\mathrm{HS}} =
\langle \mathcal{S}^\ddagger(A), B \rangle_{\mathrm{HS}}$. -/
noncomputable def hsAdjoint :
    (Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) ≃ₗ⋆[ℂ] (Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) where
  toFun := hsAdjointFun
  invFun := hsAdjointFun
  map_add' S₁ S₂ := LinearMap.ext fun A => eq_of_hilbertSchmidtInner_left fun B => by
    rw [LinearMap.add_apply, hilbertSchmidtInner_add_left, ← hilbertSchmidtInner_hsAdjointFun,
      ← hilbertSchmidtInner_hsAdjointFun, ← hilbertSchmidtInner_hsAdjointFun,
      LinearMap.add_apply, hilbertSchmidtInner_add_right]
  map_smul' c S := LinearMap.ext fun A => eq_of_hilbertSchmidtInner_left fun B => by
    rw [LinearMap.smul_apply, hilbertSchmidtInner_smul_left, starRingEnd_self_apply,
      ← hilbertSchmidtInner_hsAdjointFun, ← hilbertSchmidtInner_hsAdjointFun,
      LinearMap.smul_apply, hilbertSchmidtInner_smul_right]
  left_inv S := LinearMap.ext fun A => eq_of_hilbertSchmidtInner_left fun B => by
    rw [← hilbertSchmidtInner_hsAdjointFun, hilbertSchmidtInner_conj_symm,
      ← hilbertSchmidtInner_hsAdjointFun, ← hilbertSchmidtInner_conj_symm]
  right_inv T := LinearMap.ext fun A => eq_of_hilbertSchmidtInner_left fun B => by
    rw [← hilbertSchmidtInner_hsAdjointFun, hilbertSchmidtInner_conj_symm,
      ← hilbertSchmidtInner_hsAdjointFun, ← hilbertSchmidtInner_conj_symm]

open scoped InnerProductSpace Matrix.Norms.Frobenius in
/-- Agreement of `hsAdjoint` with canonical `LinearMap.adjoint` on the Frobenius inner product
space `Matrix.frobeniusInnerProductSpace`. -/
theorem hsAdjoint_apply_eq_adjoint (S : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) (A : Matrix ι ι ℂ) :
    hsAdjoint S A = LinearMap.adjoint (𝕜 := ℂ) (toFrobeniusEnd S) A := by
  rfl

/-- Defining Hilbert–Schmidt inner-product identity of `hsAdjoint`:
$\langle A, \mathcal{S}(B) \rangle_{\mathrm{HS}} =
\langle \mathcal{S}^\ddagger(A), B \rangle_{\mathrm{HS}}$. -/
theorem hilbertSchmidtInner_apply_eq_hsAdjoint (S : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ)
    (A B : Matrix ι ι ℂ) :
    hilbertSchmidtInner A (S B) = hilbertSchmidtInner (hsAdjoint S A) B :=
  hilbertSchmidtInner_hsAdjointFun S A B

end FrobeniusTransfer

/-- Uniqueness characterization of the Hilbert–Schmidt superoperator adjoint:
$\mathcal{T} = \mathcal{S}^\ddagger$ if and only if
$\langle A, \mathcal{S}(B) \rangle_{\mathrm{HS}} =
\langle \mathcal{T}(A), B \rangle_{\mathrm{HS}}$ for all $A, B \in M_d(\mathbb{C})$. -/
theorem eq_hsAdjoint_iff (S T : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) :
    T = hsAdjoint S ↔
      ∀ A B : Matrix ι ι ℂ, hilbertSchmidtInner A (S B) = hilbertSchmidtInner (T A) B := by
  refine ⟨by rintro rfl A B; exact hilbertSchmidtInner_apply_eq_hsAdjoint S A B, fun hinner => ?_⟩
  refine LinearMap.ext fun A => eq_of_hilbertSchmidtInner_left fun B => ?_
  rw [← hinner A B, hilbertSchmidtInner_apply_eq_hsAdjoint]

/-- Involutivity of `hsAdjoint`: $(\mathcal{S}^\ddagger)^\ddagger = \mathcal{S}$. -/
@[simp]
theorem hsAdjoint_hsAdjoint (S : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) :
    hsAdjoint (hsAdjoint S) = S := by
  symm
  rw [eq_hsAdjoint_iff]
  intro A B
  rw [hilbertSchmidtInner_conj_symm, ← hilbertSchmidtInner_apply_eq_hsAdjoint,
    ← hilbertSchmidtInner_conj_symm]

/-- The Hilbert–Schmidt adjoint of the identity superoperator is the identity. -/
@[simp]
theorem hsAdjoint_id :
    hsAdjoint (LinearMap.id : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) = LinearMap.id := by
  symm; exact (eq_hsAdjoint_iff _ _).mpr fun _ _ => rfl

/-- Contravariance of `hsAdjoint` under superoperator composition:
$(\mathcal{S} \circ \mathcal{T})^\ddagger = \mathcal{T}^\ddagger \circ \mathcal{S}^\ddagger$. -/
theorem hsAdjoint_comp (S T : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) :
    hsAdjoint (S.comp T) = (hsAdjoint T).comp (hsAdjoint S) := by
  symm
  rw [eq_hsAdjoint_iff]
  intro A B
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hilbertSchmidtInner_apply_eq_hsAdjoint,
    hilbertSchmidtInner_apply_eq_hsAdjoint]

/-- The two-sided sandwich superoperator $B \mapsto X B Y$ on $M_d(\mathbb{C})$. -/
def sandwichMap (X Y : Matrix ι ι ℂ) : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ where
  toFun B := X * B * Y
  map_add' B₁ B₂ := by simp only [mul_add, add_mul]
  map_smul' c B := by simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]

/-- Definitional unfolding of `sandwichMap`. -/
lemma sandwichMap_def (X Y : Matrix ι ι ℂ) :
    ⇑(sandwichMap X Y) = fun B => X * B * Y := by
  rfl

/-- Evaluation lemma for `sandwichMap`. -/
@[simp, grind =]
lemma sandwichMap_apply (X Y B : Matrix ι ι ℂ) :
    sandwichMap X Y B = X * B * Y := by
  rfl

/-- Hilbert–Schmidt adjoint of the sandwich superoperator $B \mapsto X B Y$ is
$A \mapsto X^\dagger A Y^\dagger$. -/
theorem hsAdjoint_sandwichMap (X Y : Matrix ι ι ℂ) :
    hsAdjoint (sandwichMap X Y) = sandwichMap Xᴴ Yᴴ := by
  symm
  rw [eq_hsAdjoint_iff]
  intro A B
  calc
    hilbertSchmidtInner A (sandwichMap X Y B)
      = (Aᴴ * (X * B * Y)).trace := by rw [sandwichMap_apply, hilbertSchmidtInner_def]
    _ = (Y * Aᴴ * X * B).trace := by
          have h1 : Aᴴ * (X * B * Y) = (Aᴴ * X * B) * Y := by simp only [Matrix.mul_assoc]
          rw [h1, Matrix.trace_mul_comm (Aᴴ * X * B) Y]
          simp only [Matrix.mul_assoc]
    _ = ((Xᴴ * A * Yᴴ)ᴴ * B).trace := by
          have h2 : (Xᴴ * A * Yᴴ)ᴴ = Y * Aᴴ * X := by
            rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
              Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_conjTranspose,
              Matrix.mul_assoc]
          rw [h2]
    _ = hilbertSchmidtInner (sandwichMap Xᴴ Yᴴ A) B := by
          rw [sandwichMap_apply, hilbertSchmidtInner_def]

/-- Hilbert–Schmidt adjoint of left matrix multiplication $L_M(B) = M B$ is $L_{M^\dagger}$:
$L_M^\ddagger = L_{M^\dagger}$ (so in particular $L_{YX}^\ddagger = L_{X^\dagger Y^\dagger}$). -/
theorem hsAdjoint_mulLeft (M : Matrix ι ι ℂ) :
    hsAdjoint (LinearMap.mulLeft ℂ M) = LinearMap.mulLeft ℂ Mᴴ := by
  symm
  rw [eq_hsAdjoint_iff]
  intro A B
  simp only [LinearMap.mulLeft_apply, hilbertSchmidtInner_def, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

/-- Hilbert–Schmidt adjoint of right matrix multiplication $R_M(B) = B M$ is $R_{M^\dagger}$:
$R_M^\ddagger = R_{M^\dagger}$ (so in particular $R_{YX}^\ddagger = R_{X^\dagger Y^\dagger}$). -/
theorem hsAdjoint_mulRight (M : Matrix ι ι ℂ) :
    hsAdjoint (LinearMap.mulRight ℂ M) = LinearMap.mulRight ℂ Mᴴ := by
  symm
  rw [eq_hsAdjoint_iff]
  intro A B
  calc
    hilbertSchmidtInner A (LinearMap.mulRight ℂ M B)
      = ((Aᴴ * B) * M).trace := by
          simp only [LinearMap.mulRight_apply, hilbertSchmidtInner_def, Matrix.mul_assoc]
    _ = (M * Aᴴ * B).trace := by
          rw [Matrix.trace_mul_comm (Aᴴ * B) M, Matrix.mul_assoc]
    _ = ((A * Mᴴ)ᴴ * B).trace := by
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    _ = hilbertSchmidtInner (LinearMap.mulRight ℂ Mᴴ A) B := by
          simp only [LinearMap.mulRight_apply, hilbertSchmidtInner_def]

/-- Hilbert–Schmidt adjoint of the universal dissipative map:
$\mathcal{D}(X, Y)^\ddagger(A) = X^\dagger A Y^\dagger -
\frac{1}{2}\{X^\dagger Y^\dagger, A\}$. -/
theorem hsAdjoint_universalDissipator (X Y A : Matrix ι ι ℂ) :
    hsAdjoint (universalDissipator X Y) A =
      Xᴴ * A * Yᴴ - (1 / 2 : ℂ) • opAnticomm (Xᴴ * Yᴴ) A := by
  have hdecomp : universalDissipator X Y =
      sandwichMap X Y -
        (1 / 2 : ℂ) • (LinearMap.mulLeft ℂ (Y * X) + LinearMap.mulRight ℂ (Y * X)) := by
    refine LinearMap.ext fun B => ?_
    simp only [universalDissipator_apply, LinearMap.sub_apply, sandwichMap_apply,
      LinearMap.smul_apply, LinearMap.add_apply, LinearMap.mulLeft_apply,
      LinearMap.mulRight_apply, opAnticomm_def]
  have hhalf : starRingEnd ℂ (1 / 2 : ℂ) = (1 / 2 : ℂ) := by
    rw [map_div₀, map_one, map_ofNat]
  rw [hdecomp, map_sub, hsAdjoint.map_smulₛₗ, hhalf, map_add, hsAdjoint_sandwichMap,
    hsAdjoint_mulLeft, hsAdjoint_mulRight, Matrix.conjTranspose_mul, LinearMap.sub_apply,
    sandwichMap_apply, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.mulLeft_apply,
    LinearMap.mulRight_apply, opAnticomm_def]

/-- Hilbert–Schmidt adjoint of the physical elementary dissipative block:
$\mathfrak{D}_{\alpha\beta}^\ddagger(A) = L_\alpha^\dagger A L_\beta -
\frac{1}{2}\{L_\alpha^\dagger L_\beta, A\}$. -/
theorem hsAdjoint_physicalDissipatorBlock (L : α → Matrix ι ι ℂ) (a b : α)
    (A : Matrix ι ι ℂ) :
    hsAdjoint (physicalDissipatorBlock L a b) A =
      (L a)ᴴ * A * L b - (1 / 2 : ℂ) • opAnticomm ((L a)ᴴ * L b) A := by
  rw [physicalDissipatorBlock_def, hsAdjoint_universalDissipator,
    Matrix.conjTranspose_conjTranspose]

/-- Hilbert–Schmidt adjoint of the full GKLS dissipator for an arbitrary Kossakowski matrix
$\gamma$: $\mathcal{L}_{\mathrm{diss}}^\ddagger(A) = \sum_{\alpha,\beta}
\overline{\gamma^{\alpha\beta}} \mathfrak{D}_{\alpha\beta}^\ddagger(A)$. -/
theorem hsAdjoint_gklsDissipator [Fintype α] (γ : Matrix α α ℂ) (L : α → Matrix ι ι ℂ)
    (A : Matrix ι ι ℂ) :
    hsAdjoint (gklsDissipator γ L) A =
      ∑ a : α, ∑ b : α,
        starRingEnd ℂ (γ a b) •
          ((L a)ᴴ * A * L b - (1 / 2 : ℂ) • opAnticomm ((L a)ᴴ * L b) A) := by
  rw [gklsDissipator_def, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [hsAdjoint.map_smulₛₗ, LinearMap.smul_apply, hsAdjoint_physicalDissipatorBlock]

/-- For a Hermitian Kossakowski matrix $\gamma^{\alpha\beta} = \overline{\gamma^{\beta\alpha}}$,
the Heisenberg dual GKLS dissipator takes the standard form
$\mathcal{L}_{\mathrm{diss}}^\ddagger(A) = \sum_{\alpha,\beta} \gamma^{\alpha\beta}
\left(L_\beta^\dagger A L_\alpha - \frac{1}{2}\{L_\beta^\dagger L_\alpha, A\}\right)$. -/
theorem hsAdjoint_gklsDissipator_of_isHermitian [Fintype α] {γ : Matrix α α ℂ}
    (hγ : γ.IsHermitian) (L : α → Matrix ι ι ℂ) (A : Matrix ι ι ℂ) :
    hsAdjoint (gklsDissipator γ L) A =
      ∑ a : α, ∑ b : α,
        γ a b • ((L b)ᴴ * A * L a - (1 / 2 : ℂ) • opAnticomm ((L b)ᴴ * L a) A) := by
  have hγ_entry (a b : α) : starRingEnd ℂ (γ b a) = γ a b := by
    simpa only [Matrix.conjTranspose_apply, RCLike.star_def] using congrFun₂ hγ.eq a b
  rw [hsAdjoint_gklsDissipator, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [hγ_entry a b]

/-- Hilbert–Schmidt adjoint of the von Neumann generator:
$\mathcal{L}_{\mathrm{vN}}^\ddagger(A) = +\frac{\mathrm{i}}{\hbar}[H^\dagger, A]$. -/
theorem hsAdjoint_vonNeumannGen (hbar : ℝ) (H A : Matrix ι ι ℂ) :
    hsAdjoint (vonNeumannGen hbar H) A = (Complex.I / (hbar : ℂ)) • opComm Hᴴ A := by
  have hdecomp : vonNeumannGen hbar H =
      (-Complex.I / (hbar : ℂ)) • (LinearMap.mulLeft ℂ H - LinearMap.mulRight ℂ H) := by
    refine LinearMap.ext fun B => ?_
    simp only [vonNeumannGen_apply, opComm_def, LinearMap.smul_apply, LinearMap.sub_apply,
      LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
  have hcoef : starRingEnd ℂ (-Complex.I / (hbar : ℂ)) = Complex.I / (hbar : ℂ) := by
    rw [map_div₀, map_neg, Complex.conj_I, Complex.conj_ofReal, neg_neg]
  rw [hdecomp, hsAdjoint.map_smulₛₗ, hcoef, map_sub, hsAdjoint_mulLeft, hsAdjoint_mulRight,
    LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
    opComm_def]

/-- Hilbert–Schmidt adjoint of the full GKLS generator:
$\mathcal{L}_{\mathrm{GKLS}}^\ddagger(A) = \mathcal{L}_{\mathrm{vN}}^\ddagger(A) +
\mathcal{L}_{\mathrm{diss}}^\ddagger(A)$. -/
theorem hsAdjoint_gklsFullGen [Fintype α] (hbar : ℝ) (H : Matrix ι ι ℂ)
    (γ : Matrix α α ℂ) (L : α → Matrix ι ι ℂ) (A : Matrix ι ι ℂ) :
    hsAdjoint (gklsFullGen hbar H γ L) A =
      hsAdjoint (vonNeumannGen hbar H) A + hsAdjoint (gklsDissipator γ L) A := by
  rw [gklsFullGen_def, map_add, LinearMap.add_apply]

/-- Identity annihilation by the Heisenberg dual of the universal dissipative map:
$\mathcal{D}(X, Y)^\ddagger(\mathbb{I}) = 0$. -/
@[simp]
theorem hsAdjoint_universalDissipator_one [DecidableEq ι] (X Y : Matrix ι ι ℂ) :
    hsAdjoint (universalDissipator X Y) 1 = 0 := by
  rw [hsAdjoint_universalDissipator, mul_one, opAnticomm_one_right, smul_smul]
  norm_num

/-- Identity annihilation by the Heisenberg dual of every physical dissipative block:
$\mathfrak{D}_{\alpha\beta}^\ddagger(\mathbb{I}) = 0$. -/
@[simp]
theorem hsAdjoint_physicalDissipatorBlock_one [DecidableEq ι] (L : α → Matrix ι ι ℂ)
    (a b : α) :
    hsAdjoint (physicalDissipatorBlock L a b) 1 = 0 := by
  rw [physicalDissipatorBlock_def, hsAdjoint_universalDissipator_one]

/-- Identity annihilation by the Heisenberg dual of the GKLS dissipator:
$\mathcal{L}_{\mathrm{diss}}^\ddagger(\mathbb{I}) = 0$. -/
@[simp]
theorem hsAdjoint_gklsDissipator_one [DecidableEq ι] [Fintype α] (γ : Matrix α α ℂ)
    (L : α → Matrix ι ι ℂ) :
    hsAdjoint (gklsDissipator γ L) 1 = 0 := by
  rw [gklsDissipator_def, map_sum, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [map_sum, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun b _ => ?_
  rw [hsAdjoint.map_smulₛₗ, LinearMap.smul_apply, hsAdjoint_physicalDissipatorBlock_one,
    smul_zero]

/-- Identity annihilation by the Heisenberg dual of the full GKLS generator:
$\mathcal{L}_{\mathrm{GKLS}}^\ddagger(\mathbb{I}) = 0$. -/
@[simp]
theorem hsAdjoint_gklsFullGen_one [DecidableEq ι] [Fintype α] (hbar : ℝ)
    (H : Matrix ι ι ℂ) (γ : Matrix α α ℂ) (L : α → Matrix ι ι ℂ) :
    hsAdjoint (gklsFullGen hbar H γ L) 1 = 0 := by
  rw [hsAdjoint_gklsFullGen, hsAdjoint_vonNeumannGen, opComm_one_right, smul_zero, zero_add,
    hsAdjoint_gklsDissipator_one]

/-- Schrödinger–Heisenberg generator trace duality: a linear superoperator $\mathcal{S}$ has
traceless image ($\mathrm{Tr}(\mathcal{S}(Z)) = 0$ for all $Z$) if and only if its
Hilbert–Schmidt adjoint annihilates the identity ($\mathcal{S}^\ddagger(\mathbb{I}) = 0$). -/
theorem forall_trace_eq_zero_iff_hsAdjoint_one_eq_zero [DecidableEq ι]
    (S : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) :
    (∀ Z : Matrix ι ι ℂ, (S Z).trace = 0) ↔ hsAdjoint S 1 = 0 := by
  have htrace (Z : Matrix ι ι ℂ) : (S Z).trace = hilbertSchmidtInner (hsAdjoint S 1) Z := by
    rw [← hilbertSchmidtInner_apply_eq_hsAdjoint, hilbertSchmidtInner_def,
      Matrix.conjTranspose_one, one_mul]
  refine ⟨fun h0 => ?_, fun h1 Z => by rw [htrace, h1, hilbertSchmidtInner_zero_left]⟩
  have hself := h0 (hsAdjoint S 1); rw [htrace] at hself
  exact (hilbertSchmidtInner_self_eq_zero_iff _).mp hself

/-- Schrödinger–Heisenberg quantum-map trace duality: a linear superoperator $\Phi$ is
trace-preserving (`Matrix.IsTracePreserving Φ`) if and only if its Hilbert–Schmidt dual map is
unital ($\Phi^\ddagger(\mathbb{I}) = \mathbb{I}$). -/
theorem isTracePreserving_iff_hsAdjoint_one_eq_one [DecidableEq ι]
    (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) :
    Matrix.IsTracePreserving Φ ↔ hsAdjoint Φ 1 = 1 := by
  rw [Matrix.isTracePreserving_def]
  refine Iff.trans ?_
    (Iff.trans (forall_trace_eq_zero_iff_hsAdjoint_one_eq_zero (Φ - LinearMap.id)) ?_)
  · refine ⟨fun h Z => by simp [Matrix.trace_sub, h Z], fun h Z => ?_⟩
    simpa [Matrix.trace_sub, sub_eq_zero] using h Z
  · rw [map_sub, hsAdjoint_id, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]

/-- The Hilbert–Schmidt superoperator adjoint $\mathcal{D}(X, Y)^\ddagger$ does not in general
coincide with the Hermitian-conjugate parameter map $\mathcal{D}(Y^\dagger, X^\dagger)$: on
$M_2(\mathbb{C})$ with $X = E_{01}$ and $Y = E_{10} = X^\dagger$,
$\mathcal{D}(X, Y)^\ddagger(\mathbb{I}_2) = 0$ whereas
$\mathcal{D}(Y^\dagger, X^\dagger)(\mathbb{I}_2) = E_{00} - E_{11} \neq 0$. -/
theorem exists_hsAdjoint_universalDissipator_ne :
    ∃ X Y : Matrix (Fin 2) (Fin 2) ℂ,
      hsAdjoint (universalDissipator X Y) ≠ universalDissipator Yᴴ Xᴴ := by
  refine ⟨Matrix.single 0 1 1, Matrix.single 1 0 1, ?_⟩
  intro heq
  have h1 := congrFun₂ (congrArg (fun S => S (1 : Matrix (Fin 2) (Fin 2) ℂ)) heq) 0 0
  rw [hsAdjoint_universalDissipator_one] at h1
  simp [universalDissipator_apply, opAnticomm_def, Matrix.single, Matrix.mul_apply] at h1

end HilbertSchmidtAdjoint

end Papers.arxiv_2607_04052
