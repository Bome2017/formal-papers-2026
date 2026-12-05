module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomoki Koike, Benjamin Peherstorfer,
   Elizabeth Qian, "Greedy Orthogonal Polynomial Manifolds with Lipschitz Control for
   Dimensionality Reduction and Reduced Modeling", arXiv:2610.33784 (v1),
   https://arxiv.org/abs/2610.33784. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.TensorProduct.ModeProduct
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree

import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.LinearAlgebra.Dimension.Finrank
import TauCeti.RingTheory.MvPolynomial.Finrank

/-!
# Polynomial Space Decompositions and Empirical Orthonormality

Formalizes the polynomial encoder-decoder representation, degree-based and inner-product
orthogonal decompositions of multivariate polynomial spaces, and empirical inner-product
orthonormality on reduced coordinates for orthogonal polynomial manifolds (`arXiv:2610.33784v1`).

## Main declarations

- **Encoder-decoder maps & snapshot matrices**: `Papers.«arxiv-2610.33784».shiftedDataMatrix`,
  `Papers.«arxiv-2610.33784».linearEncoder`, `Papers.«arxiv-2610.33784».affineDecoder`,
  `Papers.«arxiv-2610.33784».linearEncoder_affineDecoder_eq`,
  `Papers.«arxiv-2610.33784».reducedDataMatrix`,
  `Papers.«arxiv-2610.33784».reducedDataMatrix_eq_transpose_mul`,
  `Papers.«arxiv-2610.33784».polyManifoldDecoder`,
  `Papers.«arxiv-2610.33784».relFrobeniusError`.
- **Multivariate polynomial subspaces & dimensions**: `Papers.«arxiv-2610.33784».polySpace`,
  `Papers.«arxiv-2610.33784».affinePolySpace`, `Papers.«arxiv-2610.33784».highDegreePolySpace`,
  `Papers.«arxiv-2610.33784».nonlinearFeatureCount`,
  `Papers.«arxiv-2610.33784».finrank_polySpace`,
  `Papers.«arxiv-2610.33784».finrank_affinePolySpace`,
  `Papers.«arxiv-2610.33784».finrank_highDegreePolySpace`,
  `Papers.«arxiv-2610.33784».isCompl_affinePolySpace_highDegreePolySpace`,
  `Papers.«arxiv-2610.33784».polyManifoldDecoder_component_mem_polySpace`.
- **Orthogonal complement decomposition**: `Papers.«arxiv-2610.33784».affineSubspaceInPoly`,
  `Papers.«arxiv-2610.33784».highDegreeSubspaceInPoly`,
  `Papers.«arxiv-2610.33784».orthoComplementPolySpace`,
  `Papers.«arxiv-2610.33784».orthoComplementPolySpace_eq_orthogonal`,
  `Papers.«arxiv-2610.33784».finrank_orthoComplementPolySpace`,
  `Papers.«arxiv-2610.33784».isCompl_affinePolySpace_orthoComplementPolySpace`,
  `Papers.«arxiv-2610.33784».polyExponentFinset`,
  `Papers.«arxiv-2610.33784».coeffInnerEquiv`,
  `Papers.«arxiv-2610.33784».orthoComplementPolySpace_coeffInnerEquiv_eq`,
  `Papers.«arxiv-2610.33784».orthonormal_union_affine_orthoComplement`,
  `Papers.«arxiv-2610.33784».span_union_affine_orthoComplement_eq_top`.
- **Empirical inner product & matrix orthogonality**:
  `Papers.«arxiv-2610.33784».empiricalInner`, `Papers.«arxiv-2610.33784».IsPolynomiallyUnisolvent`,
  `Papers.«arxiv-2610.33784».card_ge_choose_of_isPolynomiallyUnisolvent`,
  `Papers.«arxiv-2610.33784».empiricalInner_self_pos_of_unisolvent`,
  `Papers.«arxiv-2610.33784».empiricalInnerCore`,
  `Papers.«arxiv-2610.33784».featureEvalMatrix`,
  `Papers.«arxiv-2610.33784».empirical_gram_eq_one`,
  `Papers.«arxiv-2610.33784».empirical_orthog_ones`,
  `Papers.«arxiv-2610.33784».empirical_orthog_reducedData`,
  `Papers.«arxiv-2610.33784».empirical_orthog_reducedData_of_encoder`,
  `Papers.«arxiv-2610.33784».empirical_Q_orthogonality_of_orthog_affine`.

## Source correspondence

- `sections/background.tex` (`\label{sec:bg:manifold}`):
  - `\label{eq:shifted_data}`: `shiftedDataMatrix`
  - `\label{eq:encoder}`, `\label{eq:encoder_dagger}`: `linearEncoder`, `affineDecoder`,
    `linearEncoder_affineDecoder_eq`
  - `\label{eq:poly_manifold}`, `\label{eq:Prelim:PolyFeatureMap}`: `polyManifoldDecoder`,
    `nonlinearFeatureCount`
- `sections/method.tex` (`\label{sec:DegreeBasedDecomp}`, `\label{sec:opm:orthopoly}`,
  `\label{sec:opm:greedy}`):
  - `\label{eq:poly_space_split}`, `\label{eq:OMP:NonOrthoGammaRep}`:
    `isCompl_affinePolySpace_highDegreePolySpace`, `finrank_polySpace`, `finrank_affinePolySpace`,
    `finrank_highDegreePolySpace`, `polyManifoldDecoder_component_mem_polySpace`
  - `\label{sec:opm:orthopoly}`, `\label{eq:GammaBRep}`: `orthoComplementPolySpace`,
    `orthoComplementPolySpace_eq_orthogonal`, `finrank_orthoComplementPolySpace`,
    `isCompl_affinePolySpace_orthoComplementPolySpace`,
    `orthoComplementPolySpace_coeffInnerEquiv_eq`, `orthonormal_union_affine_orthoComplement`,
    `span_union_affine_orthoComplement_eq_top`
  - `\label{eq:emp_ip}`, `\label{eq:Q_orthogonality}`: `empiricalInner`,
    `IsPolynomiallyUnisolvent`, `empiricalInnerCore`, `empirical_gram_eq_one`,
    `empirical_orthog_ones`, `empirical_orthog_reducedData`,
    `empirical_orthog_reducedData_of_encoder`, `empirical_Q_orthogonality_of_orthog_affine`
- `sections/numerics.tex` (`\label{eq:rel_err}`): `relFrobeniusError`

## Formalization notes

None.
-/

public section

noncomputable section

open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2610_33784

/-! ### 1. Linear encoder, affine reconstruction, and polynomial manifold decoder -/

section EncoderDecoder

variable {N n M m : ℕ}

/-- The shifted data matrix `S ∈ ℝ^{N × M}` whose `ℓ`-th column is `s^{(ℓ)} - s_ref`. -/
def shiftedDataMatrix (sref : EuclideanSpace ℝ (Fin N))
    (s : Fin M → EuclideanSpace ℝ (Fin N)) : Matrix (Fin N) (Fin M) ℝ :=
  Matrix.of fun i ℓ ↦ (s ℓ).ofLp i - sref.ofLp i

theorem shiftedDataMatrix_def (sref : EuclideanSpace ℝ (Fin N))
    (s : Fin M → EuclideanSpace ℝ (Fin N)) :
    shiftedDataMatrix sref s = Matrix.of fun i ℓ ↦ (s ℓ).ofLp i - sref.ofLp i := by
  rfl

@[simp]
theorem shiftedDataMatrix_apply (sref : EuclideanSpace ℝ (Fin N))
    (s : Fin M → EuclideanSpace ℝ (Fin N)) (i : Fin N) (ℓ : Fin M) :
    shiftedDataMatrix sref s i ℓ = (s ℓ).ofLp i - sref.ofLp i := by
  rfl

/-- The linear encoder `Φ(s) = Vᵀ (s - s_ref)` mapping `ℝ^N` to `ℝ^n`. -/
def linearEncoder (V : Matrix (Fin N) (Fin n) ℝ) (sref : EuclideanSpace ℝ (Fin N))
    (s : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin n) :=
  Vᵀ.toEuclideanLin (s - sref)

theorem linearEncoder_def (V : Matrix (Fin N) (Fin n) ℝ) (sref s : EuclideanSpace ℝ (Fin N)) :
    linearEncoder V sref s = Vᵀ.toEuclideanLin (s - sref) := by
  rfl

@[simp]
theorem linearEncoder_apply (V : Matrix (Fin N) (Fin n) ℝ) (sref s : EuclideanSpace ℝ (Fin N)) :
    linearEncoder V sref s = Vᵀ.toEuclideanLin (s - sref) := by
  rfl

/-- The affine reconstruction map `Φ†(ŝ) = s_ref + V ŝ` mapping `ℝ^n` to `ℝ^N`. -/
def affineDecoder (V : Matrix (Fin N) (Fin n) ℝ) (sref : EuclideanSpace ℝ (Fin N))
    (shat : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin N) :=
  sref + V.toEuclideanLin shat

theorem affineDecoder_def (V : Matrix (Fin N) (Fin n) ℝ) (sref : EuclideanSpace ℝ (Fin N))
    (shat : EuclideanSpace ℝ (Fin n)) :
    affineDecoder V sref shat = sref + V.toEuclideanLin shat := by
  rfl

@[simp]
theorem affineDecoder_apply (V : Matrix (Fin N) (Fin n) ℝ) (sref : EuclideanSpace ℝ (Fin N))
    (shat : EuclideanSpace ℝ (Fin n)) :
    affineDecoder V sref shat = sref + V.toEuclideanLin shat := by
  rfl

/-- When `V` has orthonormal columns (`Vᵀ * V = 1`), `Φ` is a left inverse to `Φ†`. -/
theorem linearEncoder_affineDecoder_eq {V : Matrix (Fin N) (Fin n) ℝ}
    (hV : V.IsOrthonormalCols) (sref : EuclideanSpace ℝ (Fin N))
    (shat : EuclideanSpace ℝ (Fin n)) :
    linearEncoder V sref (affineDecoder V sref shat) = shat := by
  have hVtV : Vᵀ * V = 1 := Matrix.isOrthonormalCols_iff.mp hV
  ext r
  simp only [linearEncoder_apply, affineDecoder_apply, add_sub_cancel_left,
    Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
  rw [hVtV, Matrix.one_mulVec]

/-- The reduced coordinate matrix `Ŝ ∈ ℝ^{n × M}` whose `ℓ`-th column is `Φ(s^{(ℓ)})`. -/
def reducedDataMatrix (V : Matrix (Fin N) (Fin n) ℝ) (sref : EuclideanSpace ℝ (Fin N))
    (s : Fin M → EuclideanSpace ℝ (Fin N)) : Matrix (Fin n) (Fin M) ℝ :=
  Matrix.of fun r ℓ ↦ (linearEncoder V sref (s ℓ)).ofLp r

theorem reducedDataMatrix_def (V : Matrix (Fin N) (Fin n) ℝ) (sref : EuclideanSpace ℝ (Fin N))
    (s : Fin M → EuclideanSpace ℝ (Fin N)) :
    reducedDataMatrix V sref s = Matrix.of fun r ℓ ↦ (linearEncoder V sref (s ℓ)).ofLp r := by
  rfl

@[simp]
theorem reducedDataMatrix_apply (V : Matrix (Fin N) (Fin n) ℝ)
    (sref : EuclideanSpace ℝ (Fin N)) (s : Fin M → EuclideanSpace ℝ (Fin N))
    (r : Fin n) (ℓ : Fin M) :
    reducedDataMatrix V sref s r ℓ = (linearEncoder V sref (s ℓ)).ofLp r := by
  rfl

/-- The reduced coordinate matrix equals `Vᵀ * S`. -/
theorem reducedDataMatrix_eq_transpose_mul (V : Matrix (Fin N) (Fin n) ℝ)
    (sref : EuclideanSpace ℝ (Fin N)) (s : Fin M → EuclideanSpace ℝ (Fin N)) :
    reducedDataMatrix V sref s = Vᵀ * shiftedDataMatrix sref s := by
  ext r ℓ
  simp only [reducedDataMatrix_apply, linearEncoder_apply, Matrix.mul_apply,
    Matrix.transpose_apply, shiftedDataMatrix_apply]
  change ∑ i : Fin N, V i r * ((s ℓ).ofLp i - sref.ofLp i) = _
  rfl

/-- The polynomial manifold decoder `Γ(ŝ) = Φ†(ŝ) + B̄ q(ŝ)` combining affine reconstruction
with a nonlinear feature expansion. -/
def polyManifoldDecoder (V : Matrix (Fin N) (Fin n) ℝ) (sref : EuclideanSpace ℝ (Fin N))
    (Bbar : Matrix (Fin N) (Fin m) ℝ)
    (q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (shat : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin N) :=
  affineDecoder V sref shat + Bbar.toEuclideanLin (q shat)

theorem polyManifoldDecoder_def (V : Matrix (Fin N) (Fin n) ℝ) (sref : EuclideanSpace ℝ (Fin N))
    (Bbar : Matrix (Fin N) (Fin m) ℝ)
    (q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (shat : EuclideanSpace ℝ (Fin n)) :
    polyManifoldDecoder V sref Bbar q shat =
      affineDecoder V sref shat + Bbar.toEuclideanLin (q shat) := by
  rfl

@[simp]
theorem polyManifoldDecoder_apply (V : Matrix (Fin N) (Fin n) ℝ)
    (sref : EuclideanSpace ℝ (Fin N)) (Bbar : Matrix (Fin N) (Fin m) ℝ)
    (q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (shat : EuclideanSpace ℝ (Fin n)) :
    polyManifoldDecoder V sref Bbar q shat =
      affineDecoder V sref shat + Bbar.toEuclideanLin (q shat) := by
  rfl

/-- The relative Frobenius reconstruction error `ℰ(S)` of an encoder-decoder pair `(Φ, Γ)`
on snapshots `s^{(1)}, …, s^{(M)}` about `s_ref`. -/
def relFrobeniusError (sref : EuclideanSpace ℝ (Fin N))
    (s : Fin M → EuclideanSpace ℝ (Fin N))
    (Φ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin n))
    (Γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N)) : ℝ :=
  Real.sqrt (∑ ℓ : Fin M, ‖s ℓ - Γ (Φ (s ℓ))‖ ^ 2) / ‖shiftedDataMatrix sref s‖

theorem relFrobeniusError_def (sref : EuclideanSpace ℝ (Fin N))
    (s : Fin M → EuclideanSpace ℝ (Fin N))
    (Φ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin n))
    (Γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N)) :
    relFrobeniusError sref s Φ Γ =
      Real.sqrt (∑ ℓ : Fin M, ‖s ℓ - Γ (Φ (s ℓ))‖ ^ 2) / ‖shiftedDataMatrix sref s‖ := by
  rfl

end EncoderDecoder

/-! ### 2. Degree-based decomposition of multivariate polynomial spaces -/

section PolynomialSpaces

/-- The subspace `𝒫_p(ℝ^n)` of real polynomials in `n` variables of total degree at most `p`,
modeled on `MvPolynomial.restrictTotalDegree`. -/
abbrev polySpace (n p : ℕ) : Submodule ℝ (MvPolynomial (Fin n) ℝ) :=
  MvPolynomial.restrictTotalDegree (Fin n) ℝ p

/-- The affine polynomial subspace `𝒫_1(ℝ^n)` of polynomials of total degree at most `1`. -/
abbrev affinePolySpace (n : ℕ) : Submodule ℝ (MvPolynomial (Fin n) ℝ) :=
  polySpace n 1

/-- The nonlinear polynomial subspace `ℛ_p(ℝ^n)` spanned by monomials of total degree between
`2` and `p`. -/
abbrev highDegreePolySpace (n p : ℕ) : Submodule ℝ (MvPolynomial (Fin n) ℝ) :=
  MvPolynomial.restrictSupport ℝ { d : Fin n →₀ ℕ | 2 ≤ d.degree ∧ d.degree ≤ p }

/-- Membership in `𝒫_p(ℝ^n)` via multi-index degrees on `f.support`. -/
theorem mem_polySpace_iff {n p : ℕ} {f : MvPolynomial (Fin n) ℝ} :
    f ∈ polySpace n p ↔ ∀ d ∈ f.support, d.degree ≤ p := by
  rw [polySpace, MvPolynomial.restrictTotalDegree_eq_restrictSupport,
    MvPolynomial.mem_restrictSupport_iff, Set.subset_def]
  rfl

@[simp]
theorem mem_highDegreePolySpace_iff {n p : ℕ} {f : MvPolynomial (Fin n) ℝ} :
    f ∈ highDegreePolySpace n p ↔ ∀ d ∈ f.support, 2 ≤ d.degree ∧ d.degree ≤ p := by
  rw [highDegreePolySpace, MvPolynomial.mem_restrictSupport_iff, Set.subset_def]
  rfl

/-- The number of nonlinear polynomial features `m_n = C(n + p, p) - (n + 1)` of degree `2`
through `p` in `n` variables. -/
def nonlinearFeatureCount (n p : ℕ) : ℕ :=
  (n + p).choose p - (n + 1)

theorem nonlinearFeatureCount_def (n p : ℕ) :
    nonlinearFeatureCount n p = (n + p).choose p - (n + 1) := by
  rfl

/-- Monotonicity of `polySpace` in the degree bound. -/
theorem polySpace_mono {n p q : ℕ} (hpq : p ≤ q) : polySpace n p ≤ polySpace n q :=
  MvPolynomial.restrictTotalDegree_mono (Fin n) ℝ hpq

theorem mem_polySpace_of_mem_affinePolySpace {n p : ℕ} (hp : 1 ≤ p)
    {f : MvPolynomial (Fin n) ℝ} (hf : f ∈ affinePolySpace n) :
    f ∈ polySpace n p :=
  polySpace_mono hp hf

/-- `ℛ_p(ℝ^n)` is a submodule of `𝒫_p(ℝ^n)`. -/
theorem highDegreePolySpace_le_polySpace (n p : ℕ) : highDegreePolySpace n p ≤ polySpace n p := by
  rw [highDegreePolySpace, polySpace, MvPolynomial.restrictTotalDegree_eq_restrictSupport]
  exact MvPolynomial.restrictSupport_mono ℝ fun _ h ↦ h.2

theorem mem_polySpace_of_mem_highDegreePolySpace {n p : ℕ}
    {f : MvPolynomial (Fin n) ℝ} (hf : f ∈ highDegreePolySpace n p) :
    f ∈ polySpace n p :=
  highDegreePolySpace_le_polySpace n p hf

/-- Degree-based direct-sum decomposition `𝒫_p(ℝ^n) = 𝒫_1(ℝ^n) ⊕ ℛ_p(ℝ^n)` for `p ≥ 1`. -/
theorem isCompl_affinePolySpace_highDegreePolySpace {n p : ℕ} (hp : 1 ≤ p) :
    IsCompl (affinePolySpace n |>.comap (polySpace n p).subtype)
      (highDegreePolySpace n p |>.comap (polySpace n p).subtype) := by
  classical
  rw [isCompl_iff, disjoint_iff, codisjoint_iff]
  refine ⟨?_, ?_⟩
  · ext ⟨f, _⟩
    simp only [Submodule.mem_inf, Submodule.mem_comap, Submodule.coe_subtype, mem_polySpace_iff,
      mem_highDegreePolySpace_iff, Submodule.mem_bot]
    refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun h ↦ by cases h; simp⟩
    ext d
    by_cases hd : d ∈ f.support
    · have := h1 d hd; have := (h2 d hd).1; omega
    · simp [Finsupp.notMem_support_iff.mp hd]
  · ext ⟨f, hf⟩
    simp only [Submodule.mem_top, iff_true, Submodule.mem_sup]
    let f1 : MvPolynomial (Fin n) ℝ :=
      ∑ d ∈ f.support.filter (fun d ↦ d.degree ≤ 1), MvPolynomial.monomial d (f.coeff d)
    let f2 : MvPolynomial (Fin n) ℝ :=
      ∑ d ∈ f.support.filter (fun d ↦ ¬d.degree ≤ 1), MvPolynomial.monomial d (f.coeff d)
    have hf1 : f1 ∈ affinePolySpace n := Submodule.sum_mem _ fun d hd ↦
      MvPolynomial.monomial_mem_restrictTotalDegree (Finset.mem_filter.mp hd).2 _
    have hf2 : f2 ∈ highDegreePolySpace n p := Submodule.sum_mem _ fun d hd ↦ by
      have hd' := Finset.mem_filter.mp hd
      rw [MvPolynomial.monomial_mem_restrictSupport]
      exact Or.inl ⟨by omega, mem_polySpace_iff.mp hf d hd'.1⟩
    refine ⟨⟨f1, mem_polySpace_of_mem_affinePolySpace hp hf1⟩, hf1,
      ⟨f2, mem_polySpace_of_mem_highDegreePolySpace hf2⟩, hf2, ?_⟩
    ext1
    change f1 + f2 = f
    rw [Finset.sum_filter_add_sum_filter_not, ← MvPolynomial.as_sum f]

/-- The dimension of `𝒫_p(ℝ^n)` is `C(n + p, p)`. -/
theorem finrank_polySpace (n p : ℕ) :
    Module.finrank ℝ (polySpace n p) = (n + p).choose p := by
  rw [polySpace, TauCeti.finrank_restrictTotalDegree, Fintype.card_fin,
    add_comm p n, Nat.choose_symm_add]

/-- The dimension of `𝒫_1(ℝ^n)` is `n + 1`. -/
theorem finrank_affinePolySpace (n : ℕ) :
    Module.finrank ℝ (affinePolySpace n) = n + 1 := by
  rw [finrank_polySpace, Nat.choose_one_right, Nat.add_comm]

private theorem finrank_affine_add_highDegree {n p : ℕ} (hp : 1 ≤ p) :
    n + 1 + Module.finrank ℝ (highDegreePolySpace n p) = (n + p).choose p := by
  have : Module.Finite ℝ (affinePolySpace n) :=
    Module.Finite.of_basis (MvPolynomial.basisRestrictTotalDegree (Fin n) ℝ 1)
  have : Module.Finite ℝ (affinePolySpace n |>.comap (polySpace n p).subtype) :=
    Module.Finite.equiv (Submodule.comapSubtypeEquivOfLe (polySpace_mono hp)).symm
  have : Module.Finite ℝ (polySpace n p) :=
    Module.Finite.of_basis (MvPolynomial.basisRestrictTotalDegree (Fin n) ℝ p)
  have : Module.Finite ℝ (highDegreePolySpace n p |>.comap (polySpace n p).subtype) :=
    FiniteDimensional.finiteDimensional_submodule _
  have hcompl := isCompl_affinePolySpace_highDegreePolySpace (n := n) hp
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq
    (affinePolySpace n |>.comap (polySpace n p).subtype)
    (highDegreePolySpace n p |>.comap (polySpace n p).subtype)
  rw [hcompl.codisjoint.eq_top, hcompl.disjoint.eq_bot, finrank_top, finrank_bot, add_zero] at hsum
  have haff : Module.finrank ℝ (affinePolySpace n |>.comap (polySpace n p).subtype) = n + 1 := by
    rw [← finrank_affinePolySpace n]
    exact LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe (polySpace_mono hp))
  have hhigh :
      Module.finrank ℝ (highDegreePolySpace n p |>.comap (polySpace n p).subtype) =
        Module.finrank ℝ (highDegreePolySpace n p) :=
    LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe (highDegreePolySpace_le_polySpace n p))
  rw [haff, hhigh, finrank_polySpace] at hsum
  exact hsum.symm

/-- The dimension of `ℛ_p(ℝ^n)` is `m_n = C(n + p, p) - (n + 1)` for `p ≥ 1`. -/
theorem finrank_highDegreePolySpace {n p : ℕ} (hp : 1 ≤ p) :
    Module.finrank ℝ (highDegreePolySpace n p) = nonlinearFeatureCount n p := by
  have h := finrank_affine_add_highDegree (n := n) hp
  rw [nonlinearFeatureCount_def]
  omega

/-- Every component `Γ_i` of the polynomial manifold decoder decomposes into an affine component
in `𝒫_1(ℝ^n)` and a nonlinear component in `ℛ_p(ℝ^n)` whenever the features `q_k` lie in
`ℛ_p(ℝ^n)` and `p ≥ 1`. -/
theorem polyManifoldDecoder_component_mem_polySpace {N n m p : ℕ} (hp : 1 ≤ p)
    (V : Matrix (Fin N) (Fin n) ℝ) (sref : EuclideanSpace ℝ (Fin N))
    (Bbar : Matrix (Fin N) (Fin m) ℝ) (q : Fin m → MvPolynomial (Fin n) ℝ)
    (hq : ∀ k : Fin m, q k ∈ highDegreePolySpace n p) (i : Fin N) :
    ∃ (fAff fNonlin : MvPolynomial (Fin n) ℝ),
      fAff ∈ affinePolySpace n ∧ fNonlin ∈ highDegreePolySpace n p ∧
      fAff + fNonlin ∈ polySpace n p ∧
      ∀ shat : EuclideanSpace ℝ (Fin n),
        (polyManifoldDecoder V sref Bbar
          (fun z ↦ WithLp.toLp 2 (fun k ↦ MvPolynomial.eval z.ofLp (q k))) shat).ofLp i =
          MvPolynomial.eval shat.ofLp (fAff + fNonlin) := by
  let fAff : MvPolynomial (Fin n) ℝ :=
    MvPolynomial.C (sref.ofLp i) + ∑ r : Fin n, MvPolynomial.C (V i r) * MvPolynomial.X r
  let fNonlin : MvPolynomial (Fin n) ℝ := ∑ k : Fin m, MvPolynomial.C (Bbar i k) * q k
  have hAff : fAff ∈ affinePolySpace n := by
    refine Submodule.add_mem _ (MvPolynomial.monomial_mem_restrictTotalDegree (by simp) _)
      (Submodule.sum_mem _ fun r _ ↦ ?_)
    rw [← MvPolynomial.smul_eq_C_mul]
    exact Submodule.smul_mem _ _ (MvPolynomial.monomial_mem_restrictTotalDegree (by simp) _)
  have hNonlin : fNonlin ∈ highDegreePolySpace n p := Submodule.sum_mem _ fun k _ ↦ by
    rw [← MvPolynomial.smul_eq_C_mul]
    exact Submodule.smul_mem _ _ (hq k)
  refine ⟨fAff, fNonlin, hAff, hNonlin,
    Submodule.add_mem _ (mem_polySpace_of_mem_affinePolySpace hp hAff)
      (mem_polySpace_of_mem_highDegreePolySpace hNonlin), fun shat ↦ ?_⟩
  simp only [polyManifoldDecoder_apply, affineDecoder_apply, WithLp.ofLp_add, Pi.add_apply,
    Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    map_add, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, fAff, fNonlin]

end PolynomialSpaces

/-! ### 3. Orthogonal decomposition `𝒫_p(ℝ^n) = 𝒫_1(ℝ^n) ⊕ ℛ_p^⊥(ℝ^n)` -/

section OrthogonalDecomp

variable {n p : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `𝒫_1(ℝ^n)` viewed as a submodule of `𝒫_p(ℝ^n)`. -/
abbrev affineSubspaceInPoly (n p : ℕ) : Submodule ℝ (polySpace n p) :=
  (affinePolySpace n).comap (polySpace n p).subtype

/-- `ℛ_p(ℝ^n)` viewed as a submodule of `𝒫_p(ℝ^n)`. -/
abbrev highDegreeSubspaceInPoly (n p : ℕ) : Submodule ℝ (polySpace n p) :=
  (highDegreePolySpace n p).comap (polySpace n p).subtype

/-- Given an inner product space `E` isomorphic to `𝒫_p(ℝ^n)` via `e` such that `e(𝒫_1(ℝ^n))`
admits orthogonal projection `Π_1`, `ℛ_p^⊥(ℝ^n) = { q - Π_1 q : q ∈ ℛ_p(ℝ^n) }` is the
orthogonal projection of `e(ℛ_p(ℝ^n))` away from `e(𝒫_1(ℝ^n))`. -/
def orthoComplementPolySpace (e : polySpace n p ≃ₗ[ℝ] E)
    [((affineSubspaceInPoly n p).map e.toLinearMap).HasOrthogonalProjection] :
    Submodule ℝ E :=
  let P1 : Submodule ℝ E := (affineSubspaceInPoly n p).map e.toLinearMap
  let Rp : Submodule ℝ E := (highDegreeSubspaceInPoly n p).map e.toLinearMap
  Rp.map (LinearMap.id - P1.starProjection.toLinearMap)

theorem orthoComplementPolySpace_def (e : polySpace n p ≃ₗ[ℝ] E)
    [((affineSubspaceInPoly n p).map e.toLinearMap).HasOrthogonalProjection] :
    orthoComplementPolySpace e =
      ((highDegreeSubspaceInPoly n p).map e.toLinearMap).map
        (LinearMap.id -
          ((affineSubspaceInPoly n p).map e.toLinearMap).starProjection.toLinearMap) := by
  rfl

/-- Every element of `ℛ_p^⊥(ℝ^n)` is orthogonal to every element of `𝒫_1(ℝ^n)`, and in fact
`ℛ_p^⊥(ℝ^n)` equals the orthogonal complement `(e(𝒫_1(ℝ^n)))^⊥` inside `E` for `p ≥ 1`. -/
theorem orthoComplementPolySpace_eq_orthogonal (e : polySpace n p ≃ₗ[ℝ] E)
    [((affineSubspaceInPoly n p).map e.toLinearMap).HasOrthogonalProjection] (hp : 1 ≤ p) :
    orthoComplementPolySpace e = ((affineSubspaceInPoly n p).map e.toLinearMap)ᗮ := by
  let P1 : Submodule ℝ E := (affineSubspaceInPoly n p).map e.toLinearMap
  let Rp : Submodule ℝ E := (highDegreeSubspaceInPoly n p).map e.toLinearMap
  rw [orthoComplementPolySpace_def]
  change Rp.map (LinearMap.id - P1.starProjection.toLinearMap) = P1ᗮ
  apply le_antisymm
  · rintro _ ⟨q, _, rfl⟩
    exact Submodule.sub_starProjection_mem_orthogonal q
  · intro y hy
    have hcompl := isCompl_affinePolySpace_highDegreePolySpace (n := n) hp
    have hx_mem : e.symm y ∈ affineSubspaceInPoly n p ⊔ highDegreeSubspaceInPoly n p := by
      rw [hcompl.codisjoint.eq_top]
      trivial
    obtain ⟨u, hu, q, hq, hsum⟩ := Submodule.mem_sup.mp hx_mem
    have hy_eq : y = e u + e q := by
      calc y = e (e.symm y) := (e.apply_symm_apply y).symm
        _ = e (u + q) := by rw [← hsum]
        _ = e u + e q := map_add e u q
    refine ⟨e q, ⟨q, hq, rfl⟩, ?_⟩
    simp only [LinearMap.sub_apply, LinearMap.id_apply, ContinuousLinearMap.coe_coe]
    have hproj_q : P1.starProjection (e q) = -e u :=
      Submodule.eq_starProjection_of_mem_orthogonal' (P1.neg_mem ⟨u, hu, rfl⟩) hy
        (by rw [hy_eq]; abel)
    rw [hproj_q, sub_neg_eq_add, add_comm, hy_eq]

/-- `ℛ_p^⊥(ℝ^n)` has dimension `m_n = C(n + p, p) - (n + 1)` for `p ≥ 1`. -/
theorem finrank_orthoComplementPolySpace (e : polySpace n p ≃ₗ[ℝ] E)
    [((affineSubspaceInPoly n p).map e.toLinearMap).HasOrthogonalProjection] (hp : 1 ≤ p) :
    Module.finrank ℝ (orthoComplementPolySpace e) = nonlinearFeatureCount n p := by
  have : FiniteDimensional ℝ (polySpace n p) :=
    Module.Finite.of_basis (MvPolynomial.basisRestrictTotalDegree (Fin n) ℝ p)
  have : FiniteDimensional ℝ E := Module.Finite.equiv e
  let P1 : Submodule ℝ E := (affineSubspaceInPoly n p).map e.toLinearMap
  rw [orthoComplementPolySpace_eq_orthogonal e hp]
  have hsum : Module.finrank ℝ P1 + Module.finrank ℝ P1ᗮ = Module.finrank ℝ E :=
    Submodule.finrank_add_finrank_orthogonal P1
  have hP1 : Module.finrank ℝ P1 = n + 1 := by
    have heq : Module.finrank ℝ P1 = Module.finrank ℝ (affineSubspaceInPoly n p) :=
      LinearEquiv.finrank_eq (e.submoduleMap (affineSubspaceInPoly n p)).symm
    rw [heq, ← finrank_affinePolySpace n]
    exact LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe (polySpace_mono hp))
  have hE : Module.finrank ℝ E = (n + p).choose p := by
    rw [← finrank_polySpace n p]
    exact LinearEquiv.finrank_eq e.symm
  have hsum0 := finrank_affine_add_highDegree (n := n) hp
  rw [hP1, hE] at hsum
  dsimp only [P1] at hsum
  rw [nonlinearFeatureCount_def]
  omega

/-- Orthogonal direct-sum decomposition `E = e(𝒫_1(ℝ^n)) ⊕ ℛ_p^⊥(ℝ^n)` for `p ≥ 1`. -/
theorem isCompl_affinePolySpace_orthoComplementPolySpace (e : polySpace n p ≃ₗ[ℝ] E)
    [((affineSubspaceInPoly n p).map e.toLinearMap).HasOrthogonalProjection] (hp : 1 ≤ p) :
    IsCompl ((affineSubspaceInPoly n p).map e.toLinearMap) (orthoComplementPolySpace e) := by
  rw [orthoComplementPolySpace_eq_orthogonal e hp]
  exact ((affineSubspaceInPoly n p).map e.toLinearMap).isCompl_orthogonal

/-- Finite set of multi-indices `s : Fin n →₀ ℕ` of total degree at most `p`. -/
def polyExponentFinset (n p : ℕ) : Finset (Fin n →₀ ℕ) :=
  (Finset.range (p + 1)).biUnion ((Finset.univ : Finset (Fin n)).finsuppAntidiag ·)

theorem mem_polyExponentFinset_iff {n p : ℕ} {s : Fin n →₀ ℕ} :
    s ∈ polyExponentFinset n p ↔ s.degree ≤ p := by
  simp only [polyExponentFinset, Finset.mem_biUnion, Finset.mem_range,
    Finset.mem_finsuppAntidiag, Finsupp.degree_eq_sum, Nat.lt_succ_iff]
  constructor
  · rintro ⟨k, hk, hsum, _⟩
    exact hsum.symm ▸ hk
  · intro hdeg
    exact ⟨∑ x : Fin n, s x, hdeg, rfl, Finset.subset_univ _⟩

private def exponentSubtypeEquiv (n p : ℕ) :
    { s : Fin n →₀ ℕ // s.degree ≤ p } ≃ polyExponentFinset n p where
  toFun s := ⟨s.1, mem_polyExponentFinset_iff.mpr s.2⟩
  invFun s := ⟨s.1, mem_polyExponentFinset_iff.mp s.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The linear equivalence identifying `𝒫_p(ℝ^n)` with Euclidean monomial-coefficient vectors,
inducing the coefficient inner product on `𝒫_p(ℝ^n)`. -/
def coeffInnerEquiv (n p : ℕ) :
    polySpace n p ≃ₗ[ℝ] EuclideanSpace ℝ (polyExponentFinset n p) :=
  (MvPolynomial.basisRestrictTotalDegree (Fin n) ℝ p).repr.trans
    ((Finsupp.linearEquivFunOnFinite ℝ ℝ _).trans
      ((LinearEquiv.funCongrLeft ℝ ℝ (exponentSubtypeEquiv n p).symm).trans
        (EuclideanSpace.equiv (polyExponentFinset n p) ℝ).toLinearEquiv.symm))

@[simp]
theorem coeffInnerEquiv_apply (n p : ℕ) (f : polySpace n p)
    (s : polyExponentFinset n p) :
    (coeffInnerEquiv n p f).ofLp s = f.1.coeff s.1 := by
  simp [coeffInnerEquiv, exponentSubtypeEquiv]

private lemma inner_coeffInnerEquiv_eq_zero {n p : ℕ}
    {u : polySpace n p} (hu : u ∈ affineSubspaceInPoly n p)
    {q : polySpace n p} (hq : q ∈ highDegreeSubspaceInPoly n p) :
    ⟪coeffInnerEquiv n p u, coeffInnerEquiv n p q⟫_ℝ = 0 := by
  rw [PiLp.inner_apply]
  refine Finset.sum_eq_zero fun s _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial, coeffInnerEquiv_apply]
  by_cases hs : s.1.degree ≤ 1
  · have hq0 : q.1.coeff s.1 = 0 := by
      by_contra hne
      have h2 := (mem_highDegreePolySpace_iff.mp hq s.1 (Finsupp.mem_support_iff.mpr hne)).1
      omega
    simp [hq0]
  · have hu0 : u.1.coeff s.1 = 0 := by
      by_contra hne
      have h1 := mem_polySpace_iff.mp hu s.1 (Finsupp.mem_support_iff.mpr hne)
      omega
    simp [hu0]

/-- Under the monomial coefficient inner product, the orthogonal complement `ℛ_p^⊥(ℝ^n)` coincides
with the degree-based nonlinear subspace `ℛ_p(ℝ^n)`. -/
theorem orthoComplementPolySpace_coeffInnerEquiv_eq {n p : ℕ} (hp : 1 ≤ p) :
    orthoComplementPolySpace (coeffInnerEquiv n p) =
      (highDegreeSubspaceInPoly n p).map (coeffInnerEquiv n p).toLinearMap := by
  let e := coeffInnerEquiv n p
  let P1 : Submodule ℝ (EuclideanSpace ℝ (polyExponentFinset n p)) :=
    (affineSubspaceInPoly n p).map e.toLinearMap
  rw [orthoComplementPolySpace_eq_orthogonal e hp]
  apply le_antisymm
  · intro y hy
    have hmem : e.symm y ∈ affineSubspaceInPoly n p ⊔ highDegreeSubspaceInPoly n p := by
      rw [(isCompl_affinePolySpace_highDegreePolySpace (n := n) hp).codisjoint.eq_top]
      trivial
    obtain ⟨u, hu, q, hq, hsum⟩ := Submodule.mem_sup.mp hmem
    have hy_eq : y = e u + e q := by
      calc y = e (e.symm y) := (e.apply_symm_apply y).symm
        _ = e (u + q) := by rw [← hsum]
        _ = e u + e q := map_add e u q
    have hq_orth : e q ∈ P1ᗮ := by
      rintro _ ⟨w, hw, rfl⟩
      exact inner_coeffInnerEquiv_eq_zero hw hq
    have hu_orth : e u ∈ P1ᗮ := by
      have : e u = y - e q := by rw [hy_eq]; abel
      rw [this]
      exact P1ᗮ.sub_mem hy hq_orth
    have heu0 : e u = 0 := by
      have := hu_orth (e u) ⟨u, hu, rfl⟩
      rw [real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at this
      exact this
    rw [hy_eq, heu0, zero_add]
    exact ⟨q, hq, rfl⟩
  · rintro _ ⟨q, hq, rfl⟩ _ ⟨u, hu, rfl⟩
    exact inner_coeffInnerEquiv_eq_zero hu hq

/-- Combining an orthonormal family `φ` in `e(𝒫_1(ℝ^n))` and an orthonormal family `q` in
`ℛ_p^⊥(ℝ^n)` produces an orthonormal family in `E`. -/
theorem orthonormal_union_affine_orthoComplement {ι₁ ι₂ : Type*}
    (e : polySpace n p ≃ₗ[ℝ] E)
    [((affineSubspaceInPoly n p).map e.toLinearMap).HasOrthogonalProjection] (hp : 1 ≤ p)
    {φ : ι₁ → ((affineSubspaceInPoly n p).map e.toLinearMap)}
    (hφ : Orthonormal ℝ (fun i ↦ (φ i : E)))
    {q : ι₂ → orthoComplementPolySpace e} (hq : Orthonormal ℝ (fun k ↦ (q k : E))) :
    Orthonormal ℝ (Sum.elim (fun i ↦ (φ i : E)) (fun k ↦ (q k : E))) := by
  classical
  rw [orthonormal_iff_ite]
  rintro (i₁ | k₁) (i₂ | k₂)
  · simp only [Sum.elim_inl, Sum.inl.injEq]
    simpa using (orthonormal_iff_ite.mp hφ) i₁ i₂
  · have hmem : (q k₂ : E) ∈ ((affineSubspaceInPoly n p).map e.toLinearMap)ᗮ := by
      rw [← orthoComplementPolySpace_eq_orthogonal e hp]
      exact (q k₂).2
    simp [Submodule.inner_right_of_mem_orthogonal (φ i₁).2 hmem]
  · have hmem : (q k₁ : E) ∈ ((affineSubspaceInPoly n p).map e.toLinearMap)ᗮ := by
      rw [← orthoComplementPolySpace_eq_orthogonal e hp]
      exact (q k₁).2
    simp [Submodule.inner_left_of_mem_orthogonal (φ i₂).2 hmem]
  · simp only [Sum.elim_inr, Sum.inr.injEq]
    simpa using (orthonormal_iff_ite.mp hq) k₁ k₂

/-- If `φ` spans `e(𝒫_1(ℝ^n))` and `q` spans `ℛ_p^⊥(ℝ^n)`, their union spans all of `E`. -/
theorem span_union_affine_orthoComplement_eq_top {ι₁ ι₂ : Type*}
    (e : polySpace n p ≃ₗ[ℝ] E)
    [((affineSubspaceInPoly n p).map e.toLinearMap).HasOrthogonalProjection] (hp : 1 ≤ p)
    {φ : ι₁ → ((affineSubspaceInPoly n p).map e.toLinearMap)}
    (hφ_span : Submodule.span ℝ (Set.range (fun i ↦ (φ i : E))) =
      (affineSubspaceInPoly n p).map e.toLinearMap)
    {q : ι₂ → orthoComplementPolySpace e}
    (hq_span : Submodule.span ℝ (Set.range (fun k ↦ (q k : E))) =
      orthoComplementPolySpace e) :
    Submodule.span ℝ (Set.range (Sum.elim (fun i ↦ (φ i : E)) (fun k ↦ (q k : E)))) = ⊤ := by
  rw [Set.Sum.elim_range, Submodule.span_union, hφ_span, hq_span]
  exact (isCompl_affinePolySpace_orthoComplementPolySpace e hp).codisjoint.eq_top

end OrthogonalDecomp

/-! ### 4. Empirical inner product, unisolvency, and matrix orthogonality -/

section EmpiricalInner

variable {n p M m : ℕ}

/-- The empirical bilinear pairing `⟨f, g⟩_M = (1/M) ∑_{ℓ=1}^M f(ŝ^{(ℓ)}) g(ŝ^{(ℓ)})` on
`𝒫_p(ℝ^n)` induced by reduced training coordinates `ŝ^{(1)}, …, ŝ^{(M)}`. -/
def empiricalInner (shat : Fin M → EuclideanSpace ℝ (Fin n))
    (f g : polySpace n p) : ℝ :=
  (1 / (M : ℝ)) *
    ∑ ℓ : Fin M, MvPolynomial.eval (shat ℓ).ofLp f.1 * MvPolynomial.eval (shat ℓ).ofLp g.1

theorem empiricalInner_def (shat : Fin M → EuclideanSpace ℝ (Fin n))
    (f g : polySpace n p) :
    empiricalInner shat f g =
      (1 / (M : ℝ)) *
        ∑ ℓ : Fin M,
          MvPolynomial.eval (shat ℓ).ofLp f.1 * MvPolynomial.eval (shat ℓ).ofLp g.1 := by
  rfl

theorem empiricalInner_comm (shat : Fin M → EuclideanSpace ℝ (Fin n))
    (f g : polySpace n p) :
    empiricalInner shat f g = empiricalInner shat g f := by
  simp only [empiricalInner_def, mul_comm]

theorem empiricalInner_add_left (shat : Fin M → EuclideanSpace ℝ (Fin n))
    (f₁ f₂ g : polySpace n p) :
    empiricalInner shat (f₁ + f₂) g = empiricalInner shat f₁ g + empiricalInner shat f₂ g := by
  rw [empiricalInner_def, empiricalInner_def, empiricalInner_def]
  have hsum :
      ∑ ℓ : Fin M, MvPolynomial.eval (shat ℓ).ofLp (f₁ + f₂).1 *
        MvPolynomial.eval (shat ℓ).ofLp g.1 =
      (∑ ℓ : Fin M, MvPolynomial.eval (shat ℓ).ofLp f₁.1 *
        MvPolynomial.eval (shat ℓ).ofLp g.1) +
        (∑ ℓ : Fin M, MvPolynomial.eval (shat ℓ).ofLp f₂.1 *
          MvPolynomial.eval (shat ℓ).ofLp g.1) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    change MvPolynomial.eval (shat ℓ).ofLp (f₁.1 + f₂.1) *
      MvPolynomial.eval (shat ℓ).ofLp g.1 = _
    rw [map_add, add_mul]
  rw [hsum, mul_add]

theorem empiricalInner_smul_left (shat : Fin M → EuclideanSpace ℝ (Fin n))
    (c : ℝ) (f g : polySpace n p) :
    empiricalInner shat (c • f) g = c * empiricalInner shat f g := by
  rw [empiricalInner_def, empiricalInner_def]
  have hsum :
      ∑ ℓ : Fin M, MvPolynomial.eval (shat ℓ).ofLp (c • f).1 *
        MvPolynomial.eval (shat ℓ).ofLp g.1 =
      c * ∑ ℓ : Fin M, MvPolynomial.eval (shat ℓ).ofLp f.1 *
        MvPolynomial.eval (shat ℓ).ofLp g.1 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    change MvPolynomial.eval (shat ℓ).ofLp (c • f.1) * MvPolynomial.eval (shat ℓ).ofLp g.1 = _
    rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul, MvPolynomial.eval_C]
    ring
  rw [hsum]
  ring

theorem empiricalInner_self_nonneg (shat : Fin M → EuclideanSpace ℝ (Fin n))
    (f : polySpace n p) :
    0 ≤ empiricalInner shat f f := by
  rw [empiricalInner_def]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun ℓ _ ↦ mul_self_nonneg _)

/-- A point set `ŝ^{(1)}, …, ŝ^{(M)}` is unisolvent for `𝒫_p(ℝ^n)` if no nonzero polynomial of
degree at most `p` vanishes on all `M` points. -/
def IsPolynomiallyUnisolvent (p : ℕ) (shat : Fin M → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ f : polySpace n p, (∀ ℓ : Fin M, MvPolynomial.eval (shat ℓ).ofLp f.1 = 0) → f = 0

theorem isPolynomiallyUnisolvent_def (p : ℕ) (shat : Fin M → EuclideanSpace ℝ (Fin n)) :
    IsPolynomiallyUnisolvent p shat ↔
      ∀ f : polySpace n p, (∀ ℓ : Fin M, MvPolynomial.eval (shat ℓ).ofLp f.1 = 0) → f = 0 := by
  exact Iff.rfl

/-- Polynomial unisolvency requires at least `C(n + p, p)` sample points. -/
theorem card_ge_choose_of_isPolynomiallyUnisolvent
    {shat : Fin M → EuclideanSpace ℝ (Fin n)} (hu : IsPolynomiallyUnisolvent p shat) :
    (n + p).choose p ≤ M := by
  let ev : polySpace n p →ₗ[ℝ] (Fin M → ℝ) :=
    { toFun := fun f ℓ ↦ MvPolynomial.eval (shat ℓ).ofLp f.1
      map_add' := fun f g ↦ by ext ℓ; simp
      map_smul' := fun c f ↦ by
        ext ℓ
        change MvPolynomial.eval (shat ℓ).ofLp (c • f.1) = _
        rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul, MvPolynomial.eval_C]
        simp }
  have hinj : Function.Injective ev := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro f hf
    exact hu f (fun ℓ ↦ congr_fun hf ℓ)
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  simpa [finrank_polySpace] using hle

/-- Under unisolvency and `M > 0`, `⟨f, f⟩_M > 0` for every nonzero `f ∈ 𝒫_p(ℝ^n)`. -/
theorem empiricalInner_self_pos_of_unisolvent (hM : 0 < M)
    {shat : Fin M → EuclideanSpace ℝ (Fin n)} (hu : IsPolynomiallyUnisolvent p shat)
    {f : polySpace n p} (hf : f ≠ 0) :
    0 < empiricalInner shat f f := by
  have hne : ¬∀ ℓ : Fin M, MvPolynomial.eval (shat ℓ).ofLp f.1 = 0 := fun h ↦ hf (hu f h)
  push Not at hne
  obtain ⟨ℓ₀, hℓ₀⟩ := hne
  rw [empiricalInner_def]
  refine mul_pos (by positivity) ?_
  refine Finset.sum_pos' (fun ℓ _ ↦ mul_self_nonneg _) ⟨ℓ₀, Finset.mem_univ ℓ₀, ?_⟩
  exact mul_self_pos.mpr hℓ₀

/-- Under unisolvency and `M > 0`, the empirical bilinear pairing `⟨·, ·⟩_M` defines a genuine
`InnerProductSpace.Core` on `𝒫_p(ℝ^n)`. -/
@[instance_reducible]
def empiricalInnerCore (hM : 0 < M) {shat : Fin M → EuclideanSpace ℝ (Fin n)}
    (hu : IsPolynomiallyUnisolvent p shat) :
    InnerProductSpace.Core ℝ (polySpace n p) where
  inner f g := empiricalInner shat f g
  conj_inner_symm f g := by
    simp only [RCLike.conj_to_real]
    exact empiricalInner_comm shat g f
  re_inner_nonneg f := empiricalInner_self_nonneg shat f
  add_left f₁ f₂ g := empiricalInner_add_left shat f₁ f₂ g
  smul_left f g c := by
    simp only [RCLike.conj_to_real]
    exact empiricalInner_smul_left shat c f g
  definite f hf := by
    by_contra hne
    have hpos := empiricalInner_self_pos_of_unisolvent hM hu hne
    linarith

/-- The feature evaluation matrix `Q ∈ ℝ^{m × M}` with entries `Q_{k, ℓ} = q_k(ŝ^{(ℓ)})`. -/
def featureEvalMatrix (q : Fin m → polySpace n p)
    (shat : Fin M → EuclideanSpace ℝ (Fin n)) : Matrix (Fin m) (Fin M) ℝ :=
  Matrix.of fun k ℓ ↦ MvPolynomial.eval (shat ℓ).ofLp (q k).1

theorem featureEvalMatrix_def (q : Fin m → polySpace n p)
    (shat : Fin M → EuclideanSpace ℝ (Fin n)) :
    featureEvalMatrix q shat = Matrix.of fun k ℓ ↦ MvPolynomial.eval (shat ℓ).ofLp (q k).1 := by
  rfl

@[simp]
theorem featureEvalMatrix_apply (q : Fin m → polySpace n p)
    (shat : Fin M → EuclideanSpace ℝ (Fin n)) (k : Fin m) (ℓ : Fin M) :
    featureEvalMatrix q shat k ℓ = MvPolynomial.eval (shat ℓ).ofLp (q k).1 := by
  rfl

/-- Empirical orthonormality `⟨q_k, q_{k'}⟩_M = δ_{k, k'}` implies `(1/M) Q Qᵀ = I_m`. -/
theorem empirical_gram_eq_one {q : Fin m → polySpace n p}
    {shat : Fin M → EuclideanSpace ℝ (Fin n)}
    (horth : ∀ k k', empiricalInner shat (q k) (q k') = if k = k' then 1 else 0) :
    (1 / (M : ℝ)) • (featureEvalMatrix q shat * (featureEvalMatrix q shat)ᵀ) = 1 := by
  ext k k'
  simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply,
    featureEvalMatrix_apply, smul_eq_mul, Matrix.one_apply]
  exact horth k k'

private def oneInPolySpace (n p : ℕ) : polySpace n p :=
  ⟨1, MvPolynomial.monomial_mem_restrictTotalDegree (by simp) _⟩

private def coordInPolySpace {n p : ℕ} (hp : 1 ≤ p) (r : Fin n) : polySpace n p :=
  ⟨MvPolynomial.X r, MvPolynomial.monomial_mem_restrictTotalDegree (by simp [hp]) _⟩

/-- Orthogonality of `q_k` to the constant polynomial `1` under `⟨·, ·⟩_M` implies `Q 1_M = 0`
whenever `M > 0`. -/
theorem empirical_orthog_ones (hM : 0 < M) {q : Fin m → polySpace n p}
    {shat : Fin M → EuclideanSpace ℝ (Fin n)}
    (horth1 : ∀ k, empiricalInner shat (q k)
      ⟨1, MvPolynomial.monomial_mem_restrictTotalDegree (by simp) _⟩ = 0) :
    (featureEvalMatrix q shat) *ᵥ (fun _ ↦ 1) = 0 := by
  have hMne : (1 / (M : ℝ)) ≠ 0 := by positivity
  ext k
  have hk := horth1 k
  simp only [empiricalInner_def, map_one, mul_one] at hk
  have hsum : ∑ ℓ : Fin M, MvPolynomial.eval (shat ℓ).ofLp (q k).1 = 0 :=
    (mul_eq_zero.mp hk).resolve_left hMne
  simpa [Matrix.mulVec, dotProduct, featureEvalMatrix_apply] using hsum

/-- Orthogonality of `q_k` to the coordinate polynomials `X_r` under `⟨·, ·⟩_M` implies
`Q Ŝᵀ = 0` whenever `M > 0` and `1 ≤ p`. -/
theorem empirical_orthog_reducedData (hM : 0 < M) (hp : 1 ≤ p) {q : Fin m → polySpace n p}
    {shat : Fin M → EuclideanSpace ℝ (Fin n)}
    (horthX : ∀ (k : Fin m) (r : Fin n),
      empiricalInner shat (q k)
        ⟨MvPolynomial.X r, MvPolynomial.monomial_mem_restrictTotalDegree (by simp [hp]) _⟩ = 0) :
    featureEvalMatrix q shat * (Matrix.of fun r ℓ ↦ (shat ℓ).ofLp r)ᵀ = 0 := by
  have hMne : (1 / (M : ℝ)) ≠ 0 := by positivity
  ext k r
  have hkr := horthX k r
  simp only [empiricalInner_def, MvPolynomial.eval_X] at hkr
  have hsum : ∑ ℓ : Fin M, MvPolynomial.eval (shat ℓ).ofLp (q k).1 * (shat ℓ).ofLp r = 0 :=
    (mul_eq_zero.mp hkr).resolve_left hMne
  simpa [Matrix.mul_apply, Matrix.transpose_apply, featureEvalMatrix_apply] using hsum

/-- When `ŝ^{(ℓ)} = Φ(s^{(ℓ)})` is generated by `linearEncoder`, orthogonality of `q_k` to the
coordinate polynomials `X_r` under `⟨·, ·⟩_M` yields `Q Ŝᵀ = 0` for `Ŝ = reducedDataMatrix`. -/
theorem empirical_orthog_reducedData_of_encoder {N : ℕ} (hM : 0 < M) (hp : 1 ≤ p)
    {q : Fin m → polySpace n p}
    (V : Matrix (Fin N) (Fin n) ℝ) (sref : EuclideanSpace ℝ (Fin N))
    (s : Fin M → EuclideanSpace ℝ (Fin N))
    (horthX : ∀ (k : Fin m) (r : Fin n),
      empiricalInner (fun ℓ ↦ linearEncoder V sref (s ℓ)) (q k)
        ⟨MvPolynomial.X r, MvPolynomial.monomial_mem_restrictTotalDegree (by simp [hp]) _⟩ = 0) :
    featureEvalMatrix q (fun ℓ ↦ linearEncoder V sref (s ℓ)) *
      (reducedDataMatrix V sref s)ᵀ = 0 := by
  simpa [reducedDataMatrix_def] using empirical_orthog_reducedData hM hp horthX

/-- Combined matrix orthogonality (`\label{eq:Q_orthogonality}`): if `q_1, …, q_m ∈ 𝒫_p(ℝ^n)` are
empirically orthonormal and orthogonal to every affine polynomial in `𝒫_1(ℝ^n)` under `⟨·, ·⟩_M`,
then `(1/M) Q Qᵀ = I_m`, `Q 1_M = 0`, and `Q Ŝᵀ = 0`. -/
theorem empirical_Q_orthogonality_of_orthog_affine {N : ℕ} (hM : 0 < M) (hp : 1 ≤ p)
    {q : Fin m → polySpace n p}
    (V : Matrix (Fin N) (Fin n) ℝ) (sref : EuclideanSpace ℝ (Fin N))
    (s : Fin M → EuclideanSpace ℝ (Fin N))
    (horth : ∀ k k', empiricalInner (fun ℓ ↦ linearEncoder V sref (s ℓ)) (q k) (q k') =
      if k = k' then 1 else 0)
    (horthAff : ∀ (k : Fin m) (u : affinePolySpace n),
      empiricalInner (fun ℓ ↦ linearEncoder V sref (s ℓ)) (q k)
        ⟨u.1, polySpace_mono hp u.2⟩ = 0) :
    (1 / (M : ℝ)) •
        (featureEvalMatrix q (fun ℓ ↦ linearEncoder V sref (s ℓ)) *
          (featureEvalMatrix q (fun ℓ ↦ linearEncoder V sref (s ℓ)))ᵀ) = 1 ∧
      (featureEvalMatrix q (fun ℓ ↦ linearEncoder V sref (s ℓ))) *ᵥ (fun _ ↦ 1) = 0 ∧
      featureEvalMatrix q (fun ℓ ↦ linearEncoder V sref (s ℓ)) *
        (reducedDataMatrix V sref s)ᵀ = 0 := by
  refine ⟨empirical_gram_eq_one horth,
    empirical_orthog_ones hM fun k ↦ horthAff k ⟨1, oneInPolySpace n 1 |>.2⟩,
    empirical_orthog_reducedData_of_encoder hM hp V sref s fun k r ↦
      horthAff k ⟨MvPolynomial.X r, (coordInPolySpace le_rfl r).2⟩⟩

end EmpiricalInner

end Papers.arxiv_2610_33784
