module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kennon Stewart, "Geometric Factorization of
   Sufficient Harmonic Representations", arXiv:2606.07346, https://arxiv.org/abs/2606.07346v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_07346.HarmonicDefs
public import TauCeti.RepresentationTheory.Compact.FourierPeterWeyl
public import TauCeti.RepresentationTheory.Compact.Invariants
public import TauCeti.RepresentationTheory.Compact.Intertwiner.Dimension
public import TauCeti.RepresentationTheory.Continuous.TensorProduct
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.RepresentationTheory.Compact.Character.Basis
import TauCeti.RepresentationTheory.Compact.SchurOrthogonality

/-!
# Clebsch–Gordan Normalization of Finite-Band Harmonic Partition Functions

This module formalizes the Clebsch–Gordan partition-function normalization theorem from Kennon
Stewart, *Geometric Factorization of Sufficient Harmonic Representations* (`arXiv:2606.07346`), on
a compact group `G` using canonical `TauCeti` and `Mathlib` carriers under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2606_07346.trivialCoeff`, `Papers.arxiv_2606_07346.trivialCoeffCont`:
  trivial-representation Peter–Weyl coefficient `Coeff_1(f)`.
* `Papers.arxiv_2606_07346.TensorListSpace`, `Papers.arxiv_2606_07346.tensorListSpace`,
  `Papers.arxiv_2606_07346.TensorListCarrier`, `Papers.arxiv_2606_07346.tensorListRep`:
  iterated `k`-fold Hilbert tensor products of irreducible unitary models.
* `Papers.arxiv_2606_07346.harmonicEnergyComplex`, `Papers.arxiv_2606_07346.bandModelFamily`,
  `Papers.arxiv_2606_07346.bandTensorSpan`: complexified finite-band energy and its `k`-fold
  tensor-product matrix-coefficient span.

## Main results

* `Papers.arxiv_2606_07346.clebschGordan_decomposition`: orthogonal irreducible decomposition of
  any finite-dimensional unitary representation (and `tensorListRep L`) with exact Clebsch–Gordan
  multiplicities `Module.finrank ℂ (ContIntertwiningMap μ.model.rep π)`.
* `Papers.arxiv_2606_07346.clebschGordan_matrixCoeff_expansion`: decomposition of matrix
  coefficients into irreducible blocks and extraction of the trivial component via Haar averaging.
* `Papers.arxiv_2606_07346.clebschGordan_normalization`: exact series expansion
  `exp(A(θ)) = ∑' k, (k!)⁻¹ * Coeff_1(E_θ^k)`.
* Non-vacuous concrete witness on `Multiplicative (AddCircle (1 : ℝ))`.
-/

public section

open MeasureTheory ContinuousMap
open scoped InnerProductSpace Matrix TensorProduct

namespace Papers.arxiv_2606_07346

private theorem integrable_of_continuous_haar {G E : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [NormedAddCommGroup E] {f : G → E} (hf : Continuous f) :
    Integrable f (TauCeti.haarProb G) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-! ### Trivial-representation Peter–Weyl coefficient -/

section TrivialCoeff

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

/-- The trivial-representation Peter–Weyl coefficient `Coeff_1(f)` of an `L²` function on `G`. -/
noncomputable def trivialCoeff (f : Lp ℂ 2 (TauCeti.haarProb G)) : ℂ :=
  fourierCoeff f (trivialIrrepClass G) ⟨0, by simp⟩ ⟨0, by simp⟩

/-- Definitional expansion of `trivialCoeff`. -/
theorem trivialCoeff_def (f : Lp ℂ 2 (TauCeti.haarProb G)) :
    trivialCoeff f = fourierCoeff f (trivialIrrepClass G) ⟨0, by simp⟩ ⟨0, by simp⟩ := by rfl

/-- The trivial-representation Peter–Weyl coefficient `Coeff_1(f)` of `f : C(G, ℂ)`. -/
noncomputable def trivialCoeffCont (f : C(G, ℂ)) : ℂ :=
  trivialCoeff (ContinuousMap.toLp 2 (TauCeti.haarProb G) ℂ f)

/-- Definitional expansion of `trivialCoeffCont`. -/
theorem trivialCoeffCont_def (f : C(G, ℂ)) :
    trivialCoeffCont f = trivialCoeff (ContinuousMap.toLp 2 (TauCeti.haarProb G) ℂ f) := by rfl

/-- `trivialCoeff f` equals the trivial-representation coefficient in the conjugate Peter–Weyl
Hilbert basis. -/
theorem trivialCoeff_eq_peterWeylCoeff (f : Lp ℂ 2 (TauCeti.haarProb G)) :
    trivialCoeff f =
      TauCeti.peterWeylCoeff (fun μ : TauCeti.IrrepClass ℂ G ↦ conjIrrepModel μ.model) f
        ⟨trivialIrrepClass G, ⟨0, by simp⟩, ⟨0, by simp⟩⟩ := by
  have h := fourierCoeff_eq_peterWeylCoeff f (trivialIrrepClass G) ⟨0, by simp⟩ ⟨0, by simp⟩
  have hsqrt : (Real.sqrt (trivialIrrepClass G).model.dim : ℂ) = 1 := by
    rw [trivialIrrepClass_model_dim]; simp
  rw [hsqrt, one_mul] at h; exact h

/-- The trivial-representation coefficient of an `L²` function equals its Haar integral. -/
theorem trivialCoeff_eq_integral (f : Lp ℂ 2 (TauCeti.haarProb G)) :
    trivialCoeff f = ∫ g, f g ∂TauCeti.haarProb G := by
  rw [trivialCoeff_def, fourierCoeff_trivialIrrepClass]

/-- The trivial-representation coefficient of a continuous function equals its Haar integral. -/
theorem trivialCoeffCont_eq_integral (f : C(G, ℂ)) :
    trivialCoeffCont f = ∫ g, f g ∂TauCeti.haarProb G := by
  rw [trivialCoeffCont_def, trivialCoeff_eq_integral]
  exact MeasureTheory.integral_congr_ae
    (ContinuousMap.coeFn_toLp (p := 2) (μ := TauCeti.haarProb G) (𝕜 := ℂ) f)

/-- `trivialCoeffCont` vanishes at `0`. -/
@[simp]
theorem trivialCoeffCont_zero : trivialCoeffCont (0 : C(G, ℂ)) = 0 := by
  rw [trivialCoeffCont_eq_integral]; simp

/-- `trivialCoeffCont` preserves constant functions. -/
@[simp]
theorem trivialCoeffCont_const (c : ℂ) : trivialCoeffCont (ContinuousMap.const G c) = c := by
  rw [trivialCoeffCont_eq_integral]; simp

/-- `trivialCoeffCont` is additive. -/
theorem trivialCoeffCont_add (f₁ f₂ : C(G, ℂ)) :
    trivialCoeffCont (f₁ + f₂) = trivialCoeffCont f₁ + trivialCoeffCont f₂ := by
  rw [trivialCoeffCont_eq_integral, trivialCoeffCont_eq_integral, trivialCoeffCont_eq_integral]
  exact MeasureTheory.integral_add (integrable_of_continuous_haar f₁.continuous)
    (integrable_of_continuous_haar f₂.continuous)

/-- `trivialCoeffCont` is `ℂ`-homogeneous. -/
theorem trivialCoeffCont_smul (c : ℂ) (f : C(G, ℂ)) :
    trivialCoeffCont (c • f) = c * trivialCoeffCont f := by
  rw [trivialCoeffCont_eq_integral, trivialCoeffCont_eq_integral]
  simpa [smul_eq_mul] using MeasureTheory.integral_const_mul c (fun g ↦ f g)

/-- `trivialCoeffCont` commutes with finite sums. -/
theorem trivialCoeffCont_sum {ι : Type*} (s : Finset ι) (f : ι → C(G, ℂ)) :
    trivialCoeffCont (∑ i ∈ s, f i) = ∑ i ∈ s, trivialCoeffCont (f i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih => rw [Finset.sum_cons, trivialCoeffCont_add, Finset.sum_cons, ih]

/-- For `f : C(G, ℝ)`, `trivialCoeffCont` of its complexification equals the complexified Haar
integral of `f`. -/
theorem trivialCoeffCont_ofReal (f : C(G, ℝ)) :
    trivialCoeffCont (ContinuousMap.comp ⟨Complex.ofReal, Complex.continuous_ofReal⟩ f) =
      ((∫ g, f g ∂TauCeti.haarProb G : ℝ) : ℂ) := by
  rw [trivialCoeffCont_eq_integral]
  exact Complex.ofRealCLM.integral_comp_comm (integrable_of_continuous_haar f.continuous)

/-- The real part of `trivialCoeffCont` for `f : C(G, ℝ)` recovers its real Haar integral. -/
theorem trivialCoeffCont_ofReal_re (f : C(G, ℝ)) :
    (trivialCoeffCont (ContinuousMap.comp ⟨Complex.ofReal, Complex.continuous_ofReal⟩ f)).re =
      ∫ g, f g ∂TauCeti.haarProb G := by
  rw [trivialCoeffCont_ofReal, Complex.ofReal_re]

end TrivialCoeff

/-! ### Iterated tensor products and Clebsch–Gordan decomposition -/

section TensorProducts

/-- Bundled finite-dimensional complex Hilbert space carrier for iterated tensor products of
irreducible unitary models. -/
structure TensorListSpace where
  /-- Underlying complex vector space carrier. -/
  carrier : Type
  /-- Normed additive commutative group structure on `carrier`. -/
  [normed : NormedAddCommGroup carrier]
  /-- Complex inner product space structure on `carrier`. -/
  [inner : InnerProductSpace ℂ carrier]
  /-- Finite-dimensionality over `ℂ`. -/
  [finDim : FiniteDimensional ℂ carrier]

/-- Normed additive commutative group instance on `TensorListSpace.carrier`. -/
scoped instance instNormedAddCommGroupTensorListSpace (S : TensorListSpace) :
    NormedAddCommGroup S.carrier := S.normed

/-- Complex inner product space instance on `TensorListSpace.carrier`. -/
scoped instance instInnerProductSpaceTensorListSpace (S : TensorListSpace) :
    InnerProductSpace ℂ S.carrier := S.inner

/-- Finite-dimensionality instance on `TensorListSpace.carrier`. -/
scoped instance instFiniteDimensionalTensorListSpace (S : TensorListSpace) :
    FiniteDimensional ℂ S.carrier := S.finDim

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- Inductive Hilbert tensor product space `V_{m₁} ⊗ ⋯ ⊗ V_{m_k}` associated to a finite list of
irreducible unitary models. -/
@[expose] noncomputable def tensorListSpace : List (TauCeti.IrrepModel ℂ G) → TensorListSpace
  | [] => { carrier := EuclideanSpace ℂ (Fin 1) }
  | m :: ms => { carrier := EuclideanSpace ℂ (Fin m.dim) ⊗[ℂ] (tensorListSpace ms).carrier }

/-- Carrier type of the iterated tensor product space for a finite list of irreducible models. -/
abbrev TensorListCarrier (L : List (TauCeti.IrrepModel ℂ G)) : Type :=
  (tensorListSpace L).carrier

/-- Iterated tensor product representation `m₁ ⊗ ⋯ ⊗ m_k` on `TensorListCarrier L`. -/
noncomputable def tensorListRep :
    (L : List (TauCeti.IrrepModel ℂ G)) → ContRepresentation ℂ G (TensorListCarrier L)
  | [] => ContRepresentation.trivial ℂ G (EuclideanSpace ℂ (Fin 1))
  | m :: ms => m.rep.tprod (tensorListRep ms)

/-- Empty list yields the trivial representation on `EuclideanSpace ℂ (Fin 1)`. -/
theorem tensorListRep_nil :
    tensorListRep ([] : List (TauCeti.IrrepModel ℂ G)) =
      ContRepresentation.trivial ℂ G (EuclideanSpace ℂ (Fin 1)) := by rfl

/-- Prepending a model `m` forms the Hilbert tensor product with `m.rep`. -/
theorem tensorListRep_cons (m : TauCeti.IrrepModel ℂ G) (ms : List (TauCeti.IrrepModel ℂ G)) :
    tensorListRep (m :: ms) = m.rep.tprod (tensorListRep ms) := by rfl

/-- The iterated tensor product representation `tensorListRep L` is operator-norm continuous. -/
theorem continuous_tensorListRep (L : List (TauCeti.IrrepModel ℂ G)) :
    Continuous (tensorListRep L) := by
  induction L with
  | nil => exact continuous_const
  | cons m ms ih =>
      exact ContRepresentation.continuous_tprod m.rep (tensorListRep ms) m.continuous_rep ih

/-- The iterated tensor product representation `tensorListRep L` is unitary. -/
theorem isUnitary_tensorListRep (L : List (TauCeti.IrrepModel ℂ G)) :
    (tensorListRep L).IsUnitary := by
  induction L with
  | nil => exact (ContRepresentation.isUnitary_iff_norm_map _).mpr fun _ _ ↦ rfl
  | cons m ms ih => exact m.isUnitary.tprod ih

/-- Matrix coefficients of the empty tensor product are constant functions. -/
theorem matrixCoeff_tensorListRep_nil
    (v w : TensorListCarrier ([] : List (TauCeti.IrrepModel ℂ G))) :
    ContRepresentation.matrixCoeff (tensorListRep []) (continuous_tensorListRep []) v w =
      ContinuousMap.const G ⟪v, w⟫_ℂ :=
  ContRepresentation.matrixCoeff_trivial v w

/-- A product of a matrix coefficient of `m.rep` and a matrix coefficient of `tensorListRep ms`
is a matrix coefficient of `tensorListRep (m :: ms)`. -/
theorem matrixCoeff_tensorListRep_cons (m : TauCeti.IrrepModel ℂ G)
    (ms : List (TauCeti.IrrepModel ℂ G)) (v w : EuclideanSpace ℂ (Fin m.dim))
    (u z : TensorListCarrier ms) :
    ContRepresentation.matrixCoeff (tensorListRep (m :: ms))
        (continuous_tensorListRep (m :: ms)) (v ⊗ₜ[ℂ] u) (w ⊗ₜ[ℂ] z) =
      ContRepresentation.matrixCoeff m.rep m.continuous_rep v w *
        ContRepresentation.matrixCoeff (tensorListRep ms) (continuous_tensorListRep ms) u z :=
  ContRepresentation.matrixCoeff_tprod m.rep (tensorListRep ms) m.continuous_rep
    (continuous_tensorListRep ms) v w u z

end TensorProducts

section ClebschGordanDecomp

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

/-- By Schur orthogonality, every matrix coefficient of a nontrivial irreducible representation
class has zero Haar integral. -/
theorem integral_matrixCoeff_eq_zero_of_ne_trivial {μ : TauCeti.IrrepClass ℂ G}
    (hne : μ ≠ trivialIrrepClass G) (v w : EuclideanSpace ℂ (Fin μ.model.dim)) :
    ∫ g, ContRepresentation.matrixCoeff μ.model.rep μ.model.continuous_rep v w g
      ∂TauCeti.haarProb G = 0 := by
  let e₀ : EuclideanSpace ℂ (Fin (trivialIrrepClass G).model.dim) :=
    (trivialIrrepClass G).model.basis ⟨0, by simp⟩
  have hschur := ContRepresentation.schur_orthogonality
    (trivialIrrepClass G).model.rep (trivialIrrepClass G).model.continuous_rep
    μ.model.rep μ.model.continuous_rep μ.model.isUnitary
    (trivialIrrepClass G).model.isIrreducible μ.model.isIrreducible
    ((TauCeti.isIrrepSkeleton_model ℂ G).pairwise_isEmpty_equiv hne.symm) e₀ e₀ v w
  rw [ContRepresentation.inner_matrixCoeffLp] at hschur
  have hconst : ∀ g : G,
      ⟪μ.model.rep g v, w⟫_ℂ *
          (starRingEnd ℂ) ⟪(trivialIrrepClass G).model.rep g e₀, e₀⟫_ℂ =
        ContRepresentation.matrixCoeff μ.model.rep μ.model.continuous_rep v w g := fun g ↦ by
    rw [trivialIrrepClass_model_rep, ContinuousLinearMap.id_apply,
      ContRepresentation.matrixCoeff_apply]
    have hnorm : ⟪e₀, e₀⟫_ℂ = 1 := by simp [e₀]
    rw [hnorm, map_one, mul_one]
  simpa only [hconst] using hschur

/-- Every matrix entry `irrepMatrix μ g a b` of a nontrivial irreducible class integrates to `0`
against Haar measure. -/
theorem integral_irrepMatrix_eq_zero_of_ne_trivial {μ : TauCeti.IrrepClass ℂ G}
    (hne : μ ≠ trivialIrrepClass G) (a b : Fin μ.model.dim) :
    ∫ g, irrepMatrix μ g a b ∂TauCeti.haarProb G = 0 := by
  have hconj : ∀ g : G, irrepMatrix μ g a b =
      starRingEnd ℂ (ContRepresentation.matrixCoeff μ.model.rep μ.model.continuous_rep
        (μ.model.basis b) (μ.model.basis a) g) := fun g ↦ by
    rw [← conj_irrepMatrix_apply, Complex.conj_conj]
  simp_rw [hconj]
  rw [integral_conj, integral_matrixCoeff_eq_zero_of_ne_trivial hne, map_zero]

/-- For the trivial representation class, the Haar integral of a matrix coefficient equals the
inner product of its vectors. -/
private theorem integral_matrixCoeff_eq_inner_of_eq_trivial {μ : TauCeti.IrrepClass ℂ G}
    (hμ : μ = trivialIrrepClass G) (v w : EuclideanSpace ℂ (Fin μ.model.dim)) :
    ∫ g, ContRepresentation.matrixCoeff μ.model.rep μ.model.continuous_rep v w g
      ∂TauCeti.haarProb G = ⟪v, w⟫_ℂ := by
  have hconst : ∀ g : G, ContRepresentation.matrixCoeff μ.model.rep μ.model.continuous_rep
      v w g = ⟪v, w⟫_ℂ := fun g ↦ by
    rw [ContRepresentation.matrixCoeff_apply, (eq_trivialIrrepClass_iff G).mp hμ g,
      ContinuousLinearMap.id_apply]
  simp_rw [hconst]; simp

omit [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
/-- The finite set of indices `j : Fin r` whose Clebsch–Gordan summand `ν j` is the trivial
representation class `trivialIrrepClass G`. -/
noncomputable def trivialSummands {r : ℕ} (ν : Fin r → TauCeti.IrrepClass ℂ G) :
    Finset (Fin r) :=
  (Set.toFinite { j : Fin r | ν j = trivialIrrepClass G }).toFinset

omit [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
/-- Membership characterization of `trivialSummands`. -/
@[simp]
theorem mem_trivialSummands {r : ℕ} (ν : Fin r → TauCeti.IrrepClass ℂ G) (j : Fin r) :
    j ∈ trivialSummands ν ↔ ν j = trivialIrrepClass G := by
  simp [trivialSummands]

/-- Haar integration of a matrix coefficient equals the inner product with the Haar averaging
projection onto the invariant subspace. -/
theorem trivialCoeffCont_matrixCoeff_eq_haarAverageMap {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (π : ContRepresentation ℂ G V) (hπ : Continuous π) (v w : V) :
    trivialCoeffCont (ContRepresentation.matrixCoeff π hπ v w) =
      ⟪ContRepresentation.haarAverageMap π hπ v, w⟫_ℂ := by
  rw [trivialCoeffCont_eq_integral, ContRepresentation.haarAverageMap_apply]
  let L : V →L[ℝ] ℂ :=
    { toFun := fun x ↦ ⟪x, w⟫_ℂ
      map_add' := fun x y ↦ inner_add_left x y w
      map_smul' := fun r x ↦ by
        simp only [RingHom.id_apply]; rw [← Complex.coe_smul, inner_smul_left]
        simp [Complex.real_smul]
      cont := continuous_id.inner continuous_const }
  have hint :=
    integrable_of_continuous_haar ((ContinuousLinearMap.apply ℂ V v).continuous.comp hπ)
  simpa [L, ContRepresentation.matrixCoeff_apply] using L.integral_comp_comm hint

private noncomputable def adaptedOrthonormalBasis {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] {π : ContRepresentation ℂ G V}
    {r : ℕ} (U : Fin r → Subrepresentation π.toRepresentation)
    (ν : Fin r → TauCeti.IrrepClass ℂ G)
    (e : ∀ j : Fin r, (U j).toSubmodule ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (ν j).model.dim))
    (horth : OrthogonalFamily ℂ (fun j ↦ (U j).toSubmodule)
      (fun j ↦ (U j).toSubmodule.subtypeₗᵢ))
    (hint : DirectSum.IsInternal (fun j ↦ (U j).toSubmodule)) :
    OrthonormalBasis (Σ j : Fin r, Fin (ν j).model.dim) ℂ V := by
  classical
  let vec : (Σ j : Fin r, Fin (ν j).model.dim) → V :=
    fun p ↦ ((e p.1).symm ((ν p.1).model.basis p.2) : V)
  have horth_vec : Orthonormal ℂ vec := by
    rw [orthonormal_iff_ite]
    rintro ⟨j, a⟩ ⟨k, b⟩
    by_cases hjk : j = k
    · subst hjk
      have hin : ⟪vec ⟨j, a⟩, vec ⟨j, b⟩⟫_ℂ = ⟪(ν j).model.basis a, (ν j).model.basis b⟫_ℂ := by
        change ⟪((e j).symm ((ν j).model.basis a) : V),
            ((e j).symm ((ν j).model.basis b) : V)⟫_ℂ = _
        rw [← Submodule.coe_inner, (e j).symm.inner_map_map]
      rw [hin, orthonormal_iff_ite.mp (ν j).model.basis.orthonormal a b]
      by_cases hab : a = b
      · subst hab; simp
      · have hne : (⟨j, a⟩ : Σ j : Fin r, Fin (ν j).model.dim) ≠ ⟨j, b⟩ := fun h ↦
          hab (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
        simp [hab, hne]
    · have hzero : ⟪vec ⟨j, a⟩, vec ⟨k, b⟩⟫_ℂ = 0 :=
        horth hjk ((e j).symm ((ν j).model.basis a)) ((e k).symm ((ν k).model.basis b))
      have hne : (⟨j, a⟩ : Σ j : Fin r, Fin (ν j).model.dim) ≠ ⟨k, b⟩ :=
        fun h ↦ hjk (congrArg Sigma.fst h)
      simp [hzero, hne]
  have hspan : (⊤ : Submodule ℂ V) ≤ Submodule.span ℂ (Set.range vec) := by
    rw [← hint.submodule_iSup_eq_top]
    refine iSup_le fun j x hx ↦ ?_
    have hsym := congrArg (e j).symm ((ν j).model.basis.sum_repr (e j ⟨x, hx⟩))
    simp only [map_sum, map_smul, LinearIsometryEquiv.symm_apply_apply] at hsym
    have hxV : x = ∑ a : Fin (ν j).model.dim,
        ((ν j).model.basis.repr (e j ⟨x, hx⟩) a) • vec ⟨j, a⟩ := by
      simpa [vec] using (congrArg Subtype.val hsym).symm
    rw [hxV]
    exact Submodule.sum_mem _ fun a _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨j, a⟩, rfl⟩)
  exact OrthonormalBasis.mk horth_vec hspan

private theorem sum_orthogonalProjectionOnto_eq_self {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] {r : ℕ} (W : Fin r → Submodule ℂ V)
    (horth : OrthogonalFamily ℂ (fun j ↦ W j) (fun j ↦ (W j).subtypeₗᵢ))
    (hint : DirectSum.IsInternal W) (v : V) :
    ∑ j : Fin r, ((W j).orthogonalProjectionOnto v : V) = v := by
  have hsub : v - ∑ j : Fin r, ((W j).orthogonalProjectionOnto v : V) ∈
      (⨆ k : Fin r, W k)ᗮ := by
    rw [Submodule.mem_orthogonal]
    have hle : (⨆ k : Fin r, W k) ≤ Submodule.span ℂ (⋃ k : Fin r, (W k : Set V)) :=
      iSup_le fun k _ hx ↦ Submodule.subset_span (Set.mem_iUnion.mpr ⟨k, hx⟩)
    intro u hu
    refine Submodule.span_induction ?_ (by simp)
      (fun _ _ _ _ hx hy ↦ by rw [inner_add_left, hx, hy, add_zero])
      (fun _ _ _ hx ↦ by rw [inner_smul_left, hx, mul_zero]) (hle hu)
    rintro x hx; rcases Set.mem_iUnion.mp hx with ⟨k, hxk⟩
    rw [inner_sub_right, inner_sum]
    have hsum : ∑ j : Fin r, ⟪x, ((W j).orthogonalProjectionOnto v : V)⟫_ℂ =
        ⟪x, ((W k).orthogonalProjectionOnto v : V)⟫_ℂ :=
      Finset.sum_eq_single k (fun j _ hjk ↦ horth (Ne.symm hjk) ⟨x, hxk⟩
        ((W j).orthogonalProjectionOnto v)) (fun hk ↦ (hk (Finset.mem_univ k)).elim)
    rw [hsum, ← Submodule.coe_inner (W := W k) ⟨x, hxk⟩ ((W k).orthogonalProjectionOnto v),
      Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left ⟨x, hxk⟩ v, sub_self]
  rw [hint.submodule_iSup_eq_top, Submodule.top_orthogonal_eq_bot, Submodule.mem_bot] at hsub
  exact (sub_eq_zero.mp hsub).symm

/-- **Clebsch–Gordan Decomposition** for any finite-dimensional continuous unitary representation
`π` of `G`: `π` splits into an orthogonal internal direct sum of irreducible subrepresentations
unitarily equivalent to `(ν j).model.rep`, and the count of blocks isomorphic to each class `μ`
equals `Module.finrank ℂ (ContIntertwiningMap μ.model.rep π)`. -/
theorem clebschGordan_decomposition {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (π : ContRepresentation ℂ G V) (hπ : Continuous π) (hu : π.IsUnitary) :
    ∃ (r : ℕ) (U : Fin r → Subrepresentation π.toRepresentation)
      (ν : Fin r → TauCeti.IrrepClass ℂ G)
      (e : ∀ j : Fin r, (U j).toSubmodule ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (ν j).model.dim)),
      (∀ j, (U j).toRepresentation.IsIrreducible) ∧
      OrthogonalFamily ℂ (fun j ↦ (U j).toSubmodule)
        (fun j ↦ (U j).toSubmodule.subtypeₗᵢ) ∧
      DirectSum.IsInternal (fun j ↦ (U j).toSubmodule) ∧
      (∀ j, ContinuousLinearEquiv.congr (e j).toContinuousLinearEquiv
        (π.subrepresentation (U j).toSubmodule
          (fun g _ hv ↦ (U j).apply_mem_toSubmodule g hv)) = (ν j).model.rep) ∧
      (∀ μ : TauCeti.IrrepClass ℂ G,
        Nat.card { j : Fin r // ν j = μ } =
          Module.finrank ℂ (ContIntertwiningMap μ.model.rep π)) := by
  classical
  obtain ⟨r, U, hirr, horth, hint, -⟩ := hu.exists_orthogonal_irreducible_decomposition
  have hblock : ∀ j : Fin r,
      ∃ (μ : TauCeti.IrrepClass ℂ G)
        (ej : (U j).toSubmodule ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin μ.model.dim)),
        ContinuousLinearEquiv.congr ej.toContinuousLinearEquiv
          (π.subrepresentation (U j).toSubmodule
            (fun g _ hv ↦ (U j).apply_mem_toSubmodule g hv)) = μ.model.rep := fun j ↦ by
    let hU : ∀ g, ∀ v ∈ (U j).toSubmodule, π g v ∈ (U j).toSubmodule :=
      fun g _ hv ↦ (U j).apply_mem_toSubmodule g hv
    let πj := π.subrepresentation (U j).toSubmodule hU
    let e0 := (stdOrthonormalBasis ℂ (U j).toSubmodule).repr
    have hirr' : πj.toRepresentation.IsIrreducible := by
      rw [ContRepresentation.toRepresentation_subrepresentation]; exact hirr j
    have hcont' : Continuous πj := ContRepresentation.continuous_subrepresentation hπ
    obtain ⟨μ, e1, he1⟩ := (TauCeti.isIrrepSkeleton_model ℂ G).exists_congr_eq _
      (ContinuousLinearEquiv.congr e0.toContinuousLinearEquiv πj)
      (ContinuousLinearEquiv.continuous_congr _ hcont') ((hu.subrepresentation hU).congr e0)
      (ContinuousLinearEquiv.isIrreducible_congr _ hirr')
    refine ⟨μ, e0.trans e1, ?_⟩
    rw [← he1, ContinuousLinearEquiv.congr_congr]; rfl
  choose ν e he using hblock
  refine ⟨r, U, ν, e, hirr, horth, hint, he, fun μ ↦ ?_⟩
  let B := adaptedOrthonormalBasis U ν e horth hint
  have hchar : ContRepresentation.character π hπ =
      ∑ j : Fin r, ContRepresentation.character (ν j).model.rep (ν j).model.continuous_rep := by
    ext g
    rw [ContRepresentation.character_apply_eq_sum_inner π hπ B g, ContinuousMap.coe_sum,
      Finset.sum_apply, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ContRepresentation.character_apply_eq_sum_inner (ν j).model.rep (ν j).model.continuous_rep
      (ν j).model.basis g]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hB : B ⟨j, a⟩ = ((e j).symm ((ν j).model.basis a) : V) := by
      simp [B, adaptedOrthonormalBasis]
    have hact : π g ((e j).symm ((ν j).model.basis a) : V) =
        ((e j).symm ((ν j).model.rep g ((ν j).model.basis a)) : V) := by
      have hg := congrArg (fun ρ ↦ ρ g ((ν j).model.basis a)) (he j)
      rw [ContinuousLinearEquiv.congr_apply] at hg
      have hsymm := congrArg (e j).symm hg
      simp only [LinearIsometryEquiv.coe_toContinuousLinearEquiv,
        LinearIsometryEquiv.symm_apply_apply] at hsymm
      rw [← ContRepresentation.coe_subrepresentation_apply
        (hW := fun g' _ hv ↦ (U j).apply_mem_toSubmodule g' hv)]
      exact congrArg Subtype.val hsymm
    rw [hB, hact, ← Submodule.coe_inner, (e j).symm.inner_map_map]
  have hcharLp : ContRepresentation.characterLp π hπ =
      ∑ j : Fin r, ContRepresentation.characterLp (ν j).model.rep (ν j).model.continuous_rep := by
    rw [ContRepresentation.characterLp_def, hchar, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ (ContRepresentation.characterLp_def _ _).symm
  have hinner : ⟪ContRepresentation.characterLp μ.model.rep μ.model.continuous_rep,
      ContRepresentation.characterLp π hπ⟫_ℂ =
      ((Finset.univ.filter fun j : Fin r ↦ ν j = μ).card : ℂ) := by
    rw [hcharLp, inner_sum]
    have hterm : ∀ j : Fin r,
        ⟪ContRepresentation.characterLp μ.model.rep μ.model.continuous_rep,
          ContRepresentation.characterLp (ν j).model.rep (ν j).model.continuous_rep⟫_ℂ =
        if ν j = μ then 1 else 0 := fun j ↦ by
      by_cases hj : ν j = μ
      · simp only [hj, ↓reduceIte]
        have hself := ContRepresentation.character_orthonormal_self (ν j).model.rep
          (ν j).model.continuous_rep (ν j).model.isIrreducible
        cases hj; exact hself
      · simp only [hj, ↓reduceIte]
        exact ContRepresentation.character_orthonormal_distinct μ.model.rep μ.model.continuous_rep
          (ν j).model.rep (ν j).model.continuous_rep
          (fun f ↦ congrArg ContIntertwiningMap.toContinuousLinearMap
            (ContRepresentation.eq_zero_of_isEmpty_equiv (ν j).model.isIrreducible
              μ.model.isIrreducible
              ((TauCeti.isIrrepSkeleton_model ℂ G).pairwise_isEmpty_equiv hj) f))
    simp_rw [hterm]; simp
  rw [ContRepresentation.inner_characterLp_eq_finrank_contIntertwiningMap μ.model.rep π
    μ.model.continuous_rep hπ μ.model.isUnitary] at hinner
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact (Nat.cast_injective (R := ℂ) hinner).symm

/-- Clebsch–Gordan decomposition specialized to any iterated tensor product `tensorListRep L`. -/
theorem clebschGordan_decomposition_tensorList (L : List (TauCeti.IrrepModel ℂ G)) :
    ∃ (r : ℕ) (U : Fin r → Subrepresentation (tensorListRep L).toRepresentation)
      (ν : Fin r → TauCeti.IrrepClass ℂ G)
      (e : ∀ j : Fin r, (U j).toSubmodule ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (ν j).model.dim)),
      (∀ j, (U j).toRepresentation.IsIrreducible) ∧
      OrthogonalFamily ℂ (fun j ↦ (U j).toSubmodule)
        (fun j ↦ (U j).toSubmodule.subtypeₗᵢ) ∧
      DirectSum.IsInternal (fun j ↦ (U j).toSubmodule) ∧
      (∀ j, ContinuousLinearEquiv.congr (e j).toContinuousLinearEquiv
        ((tensorListRep L).subrepresentation (U j).toSubmodule
          (fun g _ hv ↦ (U j).apply_mem_toSubmodule g hv)) = (ν j).model.rep) ∧
      (∀ μ : TauCeti.IrrepClass ℂ G,
        Nat.card { j : Fin r // ν j = μ } =
          Module.finrank ℂ (ContIntertwiningMap μ.model.rep (tensorListRep L))) :=
  clebschGordan_decomposition (tensorListRep L) (continuous_tensorListRep L)
    (isUnitary_tensorListRep L)

omit [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
/-- Along an orthogonal Clebsch–Gordan decomposition, every matrix coefficient of `π` expands as a
finite sum of matrix coefficients of the irreducible summands `(ν j).model.rep`. -/
theorem clebschGordan_matrixCoeff_eq_sum {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (π : ContRepresentation ℂ G V) (hπ : Continuous π)
    {r : ℕ} (U : Fin r → Subrepresentation π.toRepresentation)
    (ν : Fin r → TauCeti.IrrepClass ℂ G)
    (e : ∀ j : Fin r, (U j).toSubmodule ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (ν j).model.dim))
    (horth : OrthogonalFamily ℂ (fun j ↦ (U j).toSubmodule)
      (fun j ↦ (U j).toSubmodule.subtypeₗᵢ))
    (hint : DirectSum.IsInternal (fun j ↦ (U j).toSubmodule))
    (he : ∀ j, ContinuousLinearEquiv.congr (e j).toContinuousLinearEquiv
      (π.subrepresentation (U j).toSubmodule
        (fun g _ hv ↦ (U j).apply_mem_toSubmodule g hv)) = (ν j).model.rep)
    (v w : V) :
    ContRepresentation.matrixCoeff π hπ v w =
      ∑ j : Fin r,
        ContRepresentation.matrixCoeff (ν j).model.rep (ν j).model.continuous_rep
          (e j ((U j).toSubmodule.orthogonalProjectionOnto v))
          (e j ((U j).toSubmodule.orthogonalProjectionOnto w)) := by
  ext g
  rw [ContRepresentation.matrixCoeff_apply, ContinuousMap.coe_sum, Finset.sum_apply]
  conv_lhs =>
    rw [← sum_orthogonalProjectionOnto_eq_self (fun j ↦ (U j).toSubmodule) horth hint v]
  rw [map_sum, sum_inner]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let pv : (U j).toSubmodule := (U j).toSubmodule.orthogonalProjectionOnto v
  let hU : ∀ g', ∀ x ∈ (U j).toSubmodule, π g' x ∈ (U j).toSubmodule :=
    fun g' _ hx ↦ (U j).apply_mem_toSubmodule g' hx
  have hsub : (⟨π g (pv : V), hU g pv pv.2⟩ : (U j).toSubmodule) =
      π.subrepresentation (U j).toSubmodule hU g pv :=
    Subtype.ext (ContRepresentation.coe_subrepresentation_apply g pv).symm
  have hact : (ν j).model.rep g (e j pv) =
      e j (π.subrepresentation (U j).toSubmodule hU g pv) := by
    have hg := congrArg (fun ρ ↦ ρ g (e j pv)) (he j)
    rw [ContinuousLinearEquiv.congr_apply] at hg
    simpa [LinearIsometryEquiv.coe_toContinuousLinearEquiv] using hg.symm
  rw [ContRepresentation.matrixCoeff_apply, hact, (e j).inner_map_map, ← hsub,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]

/-- Integrating the Clebsch–Gordan expansion of a matrix coefficient annihilates all nontrivial
irreducible blocks and retains only the trivial summands `j ∈ trivialSummands ν`. -/
theorem clebschGordan_trivialCoeffCont_eq_sum {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (π : ContRepresentation ℂ G V) (hπ : Continuous π)
    {r : ℕ} (U : Fin r → Subrepresentation π.toRepresentation)
    (ν : Fin r → TauCeti.IrrepClass ℂ G)
    (e : ∀ j : Fin r, (U j).toSubmodule ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (ν j).model.dim))
    (horth : OrthogonalFamily ℂ (fun j ↦ (U j).toSubmodule)
      (fun j ↦ (U j).toSubmodule.subtypeₗᵢ))
    (hint : DirectSum.IsInternal (fun j ↦ (U j).toSubmodule))
    (he : ∀ j, ContinuousLinearEquiv.congr (e j).toContinuousLinearEquiv
      (π.subrepresentation (U j).toSubmodule
        (fun g _ hv ↦ (U j).apply_mem_toSubmodule g hv)) = (ν j).model.rep)
    (v w : V) :
    trivialCoeffCont (ContRepresentation.matrixCoeff π hπ v w) =
      ∑ j ∈ trivialSummands ν,
        ⟪e j ((U j).toSubmodule.orthogonalProjectionOnto v),
          e j ((U j).toSubmodule.orthogonalProjectionOnto w)⟫_ℂ := by
  rw [clebschGordan_matrixCoeff_eq_sum π hπ U ν e horth hint he v w, trivialCoeffCont_sum]
  rw [← Finset.sum_subset (Finset.subset_univ (trivialSummands ν)) (fun j _ hj ↦ by
    rw [trivialCoeffCont_eq_integral]
    exact integral_matrixCoeff_eq_zero_of_ne_trivial
      ((mem_trivialSummands ν j).not.mp hj) _ _)]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [trivialCoeffCont_eq_integral]
  exact integral_matrixCoeff_eq_inner_of_eq_trivial ((mem_trivialSummands ν j).mp hj) _ _

/-- **Clebsch–Gordan matrix-coefficient expansion and trivial-component extraction**: every
finite-dimensional unitary representation `π` admits a Clebsch–Gordan decomposition along which
every matrix coefficient expands into irreducible blocks, and its trivial-representation
coefficient equals its invariant projection `⟪haarAverageMap π hπ v, w⟫_ℂ` and the sum over only
the trivial Clebsch–Gordan summands `trivialSummands ν`. -/
theorem clebschGordan_matrixCoeff_expansion {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (π : ContRepresentation ℂ G V) (hπ : Continuous π) (hu : π.IsUnitary) :
    ∃ (r : ℕ) (U : Fin r → Subrepresentation π.toRepresentation)
      (ν : Fin r → TauCeti.IrrepClass ℂ G)
      (e : ∀ j : Fin r, (U j).toSubmodule ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (ν j).model.dim)),
      (∀ v w : V,
        ContRepresentation.matrixCoeff π hπ v w =
          ∑ j : Fin r,
            ContRepresentation.matrixCoeff (ν j).model.rep (ν j).model.continuous_rep
              (e j ((U j).toSubmodule.orthogonalProjectionOnto v))
              (e j ((U j).toSubmodule.orthogonalProjectionOnto w))) ∧
      (∀ v w : V,
        trivialCoeffCont (ContRepresentation.matrixCoeff π hπ v w) =
          ⟪ContRepresentation.haarAverageMap π hπ v, w⟫_ℂ ∧
        trivialCoeffCont (ContRepresentation.matrixCoeff π hπ v w) =
          ∑ j ∈ trivialSummands ν,
            ⟪e j ((U j).toSubmodule.orthogonalProjectionOnto v),
              e j ((U j).toSubmodule.orthogonalProjectionOnto w)⟫_ℂ) := by
  obtain ⟨r, U, ν, e, -, horth, hint, he, -⟩ := clebschGordan_decomposition π hπ hu
  exact ⟨r, U, ν, e,
    fun v w ↦ clebschGordan_matrixCoeff_eq_sum π hπ U ν e horth hint he v w,
    fun v w ↦ ⟨trivialCoeffCont_matrixCoeff_eq_haarAverageMap π hπ v w,
      clebschGordan_trivialCoeffCont_eq_sum π hπ U ν e horth hint he v w⟩⟩

end ClebschGordanDecomp

/-! ### Finite Peter–Weyl expansion of `E_θ^k` and Clebsch–Gordan normalization -/

section Normalization

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- Complexification of the finite-band harmonic energy `E_θ : C(G, ℝ)` in `C(G, ℂ)`. -/
noncomputable def harmonicEnergyComplex (S : Finset (TauCeti.IrrepClass ℂ G))
    (θ : HarmonicParam S) : C(G, ℂ) where
  toFun g := (harmonicEnergy S θ g : ℂ)
  continuous_toFun := Complex.continuous_ofReal.comp (harmonicEnergy S θ).continuous

/-- Pointwise evaluation of `harmonicEnergyComplex S θ`. -/
@[simp]
theorem harmonicEnergyComplex_apply (S : Finset (TauCeti.IrrepClass ℂ G))
    (θ : HarmonicParam S) (g : G) :
    harmonicEnergyComplex S θ g = (harmonicEnergy S θ g : ℂ) := by rfl

/-- Indexed family `{μ.model, conjIrrepModel μ.model | μ ∈ S}` of irreducible unitary models
supporting the finite-band harmonic energy `harmonicEnergyComplex S θ`. -/
noncomputable def bandModelFamily (S : Finset (TauCeti.IrrepClass ℂ G)) :
    S × Bool → TauCeti.IrrepModel ℂ G
  | (μ, false) => μ.1.model
  | (μ, true) => conjIrrepModel μ.1.model

/-- Evaluation of `bandModelFamily S` on the `false` branch returns `μ.1.model`. -/
@[simp]
theorem bandModelFamily_false (S : Finset (TauCeti.IrrepClass ℂ G)) (μ : S) :
    bandModelFamily S (μ, false) = μ.1.model := by rfl

/-- Evaluation of `bandModelFamily S` on the `true` branch returns `conjIrrepModel μ.1.model`. -/
@[simp]
theorem bandModelFamily_true (S : Finset (TauCeti.IrrepClass ℂ G)) (μ : S) :
    bandModelFamily S (μ, true) = conjIrrepModel μ.1.model := by rfl

private theorem harmonicEnergyComplex_eq_sum (S : Finset (TauCeti.IrrepClass ℂ G))
    (θ : HarmonicParam S) :
    harmonicEnergyComplex S θ =
      ∑ μ ∈ S.attach,
        ((μ.1.model.dim : ℂ) * (2 : ℂ)⁻¹) •
          ∑ a : Fin μ.1.model.dim, ∑ b : Fin μ.1.model.dim,
            (((θ μ)ᴴ a b) •
                ContRepresentation.matrixCoeff (bandModelFamily S (μ, true)).rep
                  (bandModelFamily S (μ, true)).continuous_rep
                  ((bandModelFamily S (μ, true)).basis a)
                  ((bandModelFamily S (μ, true)).basis b) +
              (θ μ b a) •
                ContRepresentation.matrixCoeff (bandModelFamily S (μ, false)).rep
                  (bandModelFamily S (μ, false)).continuous_rep
                  ((bandModelFamily S (μ, false)).basis a)
                  ((bandModelFamily S (μ, false)).basis b)) := by
  ext g
  simp only [harmonicEnergyComplex_apply, harmonicEnergy_apply, ContinuousMap.coe_sum,
    ContinuousMap.coe_smul, ContinuousMap.add_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [Complex.re_eq_add_conj, div_eq_mul_inv]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, map_sum, map_mul,
    Matrix.conjTranspose_apply, RCLike.star_def, Complex.conj_conj, ← Finset.sum_add_distrib]
  have hrhs :
      ∑ a : Fin μ.1.model.dim, ∑ b : Fin μ.1.model.dim,
          ((starRingEnd ℂ) (θ μ b a) *
              ContRepresentation.matrixCoeff (bandModelFamily S (μ, true)).rep
                (bandModelFamily S (μ, true)).continuous_rep
                ((bandModelFamily S (μ, true)).basis a)
                ((bandModelFamily S (μ, true)).basis b) g +
            θ μ b a *
              ContRepresentation.matrixCoeff (bandModelFamily S (μ, false)).rep
                (bandModelFamily S (μ, false)).continuous_rep
                ((bandModelFamily S (μ, false)).basis a)
                ((bandModelFamily S (μ, false)).basis b) g) =
        ∑ a : Fin μ.1.model.dim, ∑ b : Fin μ.1.model.dim,
          ((starRingEnd ℂ) (θ μ b a) * irrepMatrix μ.1 g b a +
            θ μ b a * (starRingEnd ℂ) (irrepMatrix μ.1 g b a)) := by
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    change (starRingEnd ℂ) (θ μ b a) *
        ContRepresentation.matrixCoeff (conjIrrepModel μ.1.model).rep
          (conjIrrepModel μ.1.model).continuous_rep
          ((conjIrrepModel μ.1.model).basis a) ((conjIrrepModel μ.1.model).basis b) g +
      θ μ b a *
        ContRepresentation.matrixCoeff μ.1.model.rep μ.1.model.continuous_rep
          (μ.1.model.basis a) (μ.1.model.basis b) g = _
    rw [matrixCoeff_conjIrrepModel_basis μ.1 g a b, ← conj_irrepMatrix_apply μ.1 g a b]
  rw [hrhs]; ring

/-- `harmonicEnergyComplex S θ` is a finite `ℂ`-linear combination of matrix coefficients of
`{μ.model, conjIrrepModel μ.model | μ ∈ S}`. -/
theorem harmonicEnergyComplex_mem_modelSubmodule (S : Finset (TauCeti.IrrepClass ℂ G))
    (θ : HarmonicParam S) :
    harmonicEnergyComplex S θ ∈ TauCeti.modelSubmodule (bandModelFamily S) := by
  rw [harmonicEnergyComplex_eq_sum]
  refine Submodule.sum_mem _ fun μ _ ↦ Submodule.smul_mem _ _ ?_
  refine Submodule.sum_mem _ fun a _ ↦ Submodule.sum_mem _ fun b _ ↦ Submodule.add_mem _
    (Submodule.smul_mem _ _ (TauCeti.matrixCoeff_mem_modelSubmodule (bandModelFamily S)
      (μ, true) _ _))
    (Submodule.smul_mem _ _ (TauCeti.matrixCoeff_mem_modelSubmodule (bandModelFamily S)
      (μ, false) _ _))

/-- The `ℂ`-linear span in `C(G, ℂ)` of all matrix coefficients of `k`-fold tensor products
`tensorListRep L` whose factors lie in `{μ.model, conjIrrepModel μ.model | μ ∈ S}`. -/
noncomputable def bandTensorSpan (S : Finset (TauCeti.IrrepClass ℂ G)) (k : ℕ) :
    Submodule ℂ C(G, ℂ) :=
  Submodule.span ℂ
    { f : C(G, ℂ) |
      ∃ (L : List (TauCeti.IrrepModel ℂ G)),
        L.length = k ∧
        (∀ m ∈ L, ∃ i : S × Bool, m = bandModelFamily S i) ∧
        ∃ (v w : TensorListCarrier L),
          f = ContRepresentation.matrixCoeff (tensorListRep L)
                (continuous_tensorListRep L) v w }

/-- Definitional expansion of `bandTensorSpan`. -/
theorem bandTensorSpan_def (S : Finset (TauCeti.IrrepClass ℂ G)) (k : ℕ) :
    bandTensorSpan S k =
      Submodule.span ℂ
        { f : C(G, ℂ) |
          ∃ (L : List (TauCeti.IrrepModel ℂ G)),
            L.length = k ∧
            (∀ m ∈ L, ∃ i : S × Bool, m = bandModelFamily S i) ∧
            ∃ (v w : TensorListCarrier L),
              f = ContRepresentation.matrixCoeff (tensorListRep L)
                    (continuous_tensorListRep L) v w } := by rfl

/-- The constant function `1` lies in the `0`-fold tensor span `bandTensorSpan S 0`. -/
theorem one_mem_bandTensorSpan_zero (S : Finset (TauCeti.IrrepClass ℂ G)) :
    (1 : C(G, ℂ)) ∈ bandTensorSpan S 0 := by
  rw [bandTensorSpan_def]
  refine Submodule.subset_span ⟨[], rfl, fun _ hm ↦ (List.not_mem_nil hm).elim, ?_⟩
  let e₀ : TensorListCarrier ([] : List (TauCeti.IrrepModel ℂ G)) :=
    EuclideanSpace.basisFun (Fin 1) ℂ 0
  refine ⟨e₀, e₀, ?_⟩
  rw [matrixCoeff_tensorListRep_nil]
  have hnorm : ⟪e₀, e₀⟫_ℂ = 1 := by
    change ⟪EuclideanSpace.basisFun (Fin 1) ℂ 0, EuclideanSpace.basisFun (Fin 1) ℂ 0⟫_ℂ = 1
    simpa only [↓reduceIte] using
      orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Fin 1) ℂ).orthonormal 0 0
  rw [hnorm]; ext g; simp

private theorem matrixCoeff_mul_mem_bandTensorSpan_succ (S : Finset (TauCeti.IrrepClass ℂ G))
    {k : ℕ} (i : S × Bool) (v w : EuclideanSpace ℂ (Fin (bandModelFamily S i).dim))
    {h : C(G, ℂ)} (hh : h ∈ bandTensorSpan S k) :
    ContRepresentation.matrixCoeff (bandModelFamily S i).rep
        (bandModelFamily S i).continuous_rep v w * h ∈ bandTensorSpan S (k + 1) := by
  rw [bandTensorSpan_def] at hh ⊢
  refine Submodule.span_induction ?_ (by simp)
    (fun _ _ _ _ hh₁ hh₂ ↦ by rw [mul_add]; exact Submodule.add_mem _ hh₁ hh₂)
    (fun c _ _ hh₁ ↦ by rw [mul_smul_comm]; exact Submodule.smul_mem _ c hh₁) hh
  rintro _ ⟨L, hlen, hmem, u, z, rfl⟩
  refine Submodule.subset_span ⟨bandModelFamily S i :: L, by simp [hlen], fun m hm ↦ ?_,
    v ⊗ₜ[ℂ] u, w ⊗ₜ[ℂ] z, (matrixCoeff_tensorListRep_cons (bandModelFamily S i) L v w u z).symm⟩
  rcases List.mem_cons.mp hm with rfl | hms
  · exact ⟨i, rfl⟩
  · exact hmem m hms

/-- Every power `(harmonicEnergyComplex S θ) ^ k` is a finite `ℂ`-linear combination of matrix
coefficients of `k`-fold tensor products from `{μ.model, conjIrrepModel μ.model | μ ∈ S}`. -/
theorem harmonicEnergyComplex_pow_mem_tensorSpan (S : Finset (TauCeti.IrrepClass ℂ G))
    (θ : HarmonicParam S) (k : ℕ) :
    (harmonicEnergyComplex S θ) ^ k ∈ bandTensorSpan S k := by
  induction k with
  | zero => rw [pow_zero]; exact one_mem_bandTensorSpan_zero S
  | succ k ih =>
      rw [pow_succ']
      nth_rw 1 [harmonicEnergyComplex_eq_sum]
      rw [Finset.sum_mul]
      refine Submodule.sum_mem _ fun μ _ ↦ ?_
      rw [smul_mul_assoc, Finset.sum_mul]
      refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun a _ ↦ ?_)
      rw [Finset.sum_mul]
      refine Submodule.sum_mem _ fun b _ ↦ ?_
      rw [add_mul, smul_mul_assoc, smul_mul_assoc]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (matrixCoeff_mul_mem_bandTensorSpan_succ S (μ, true) _ _ ih))
        (Submodule.smul_mem _ _ (matrixCoeff_mul_mem_bandTensorSpan_succ S (μ, false) _ _ ih))

variable [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- Via Clebsch–Gordan decomposition of each `k`-fold tensor product,
`(harmonicEnergyComplex S θ)^k` lies in the finite Peter–Weyl span of irreducible matrix
coefficients. -/
theorem harmonicEnergyComplex_pow_mem_peterWeylSpan (S : Finset (TauCeti.IrrepClass ℂ G))
    (θ : HarmonicParam S) (k : ℕ) :
    (harmonicEnergyComplex S θ) ^ k ∈
      TauCeti.modelSubmodule (TauCeti.IrrepClass.model (𝕜 := ℂ) (G := G)) := by
  have hmem := harmonicEnergyComplex_pow_mem_tensorSpan S θ k
  rw [bandTensorSpan_def] at hmem
  refine Submodule.span_induction ?_ (Submodule.zero_mem _)
    (fun _ _ _ _ ha hb ↦ Submodule.add_mem _ ha hb)
    (fun c _ _ ha ↦ Submodule.smul_mem _ c ha) hmem
  rintro _ ⟨L, -, -, v, w, rfl⟩
  obtain ⟨r, U, ν, e, hexp, -⟩ :=
    clebschGordan_matrixCoeff_expansion (tensorListRep L) (continuous_tensorListRep L)
      (isUnitary_tensorListRep L)
  rw [hexp v w]
  exact Submodule.sum_mem _ fun j _ ↦
    TauCeti.matrixCoeff_mem_modelSubmodule (TauCeti.IrrepClass.model (𝕜 := ℂ) (G := G))
      (ν j) _ _

/-- Integrating any element of the `k`-fold tensor span extracts its trivial-representation
Peter–Weyl coefficient via Clebsch–Gordan decomposition and Schur orthogonality. -/
theorem integral_eq_trivialCoeffCont_of_mem_bandTensorSpan
    (S : Finset (TauCeti.IrrepClass ℂ G)) {k : ℕ} {f : C(G, ℂ)} (hf : f ∈ bandTensorSpan S k) :
    ∫ g, f g ∂TauCeti.haarProb G = trivialCoeffCont f := by
  rw [bandTensorSpan_def] at hf
  refine Submodule.span_induction ?_ (by simp) (fun f₁ f₂ _ _ hf₁ hf₂ ↦ ?_)
    (fun c f₁ _ hf₁ ↦ ?_) hf
  · rintro _ ⟨L, -, -, v, w, rfl⟩
    obtain ⟨r, U, ν, e, -, horth, hint, he, -⟩ := clebschGordan_decomposition_tensorList L
    rw [clebschGordan_trivialCoeffCont_eq_sum (tensorListRep L) (continuous_tensorListRep L)
      U ν e horth hint he v w,
      clebschGordan_matrixCoeff_eq_sum (tensorListRep L) (continuous_tensorListRep L)
      U ν e horth hint he v w]
    have hsum_int : ∀ (s : Finset (Fin r)) (F : Fin r → C(G, ℂ)),
        ∫ g, (∑ j ∈ s, F j) g ∂TauCeti.haarProb G =
          ∑ j ∈ s, ∫ g, F j g ∂TauCeti.haarProb G := fun s F ↦ by
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s _ ih =>
          rw [Finset.sum_cons, Finset.sum_cons, ← ih]
          exact MeasureTheory.integral_add (integrable_of_continuous_haar (F a).continuous)
            (integrable_of_continuous_haar (∑ j ∈ s, F j).continuous)
    rw [hsum_int, ← Finset.sum_subset (Finset.subset_univ (trivialSummands ν)) (fun j _ hj ↦
      integral_matrixCoeff_eq_zero_of_ne_trivial ((mem_trivialSummands ν j).not.mp hj) _ _)]
    exact Finset.sum_congr rfl fun j hj ↦
      integral_matrixCoeff_eq_inner_of_eq_trivial ((mem_trivialSummands ν j).mp hj) _ _
  · rw [trivialCoeffCont_add, ← hf₁, ← hf₂]
    exact MeasureTheory.integral_add (integrable_of_continuous_haar f₁.continuous)
      (integrable_of_continuous_haar f₂.continuous)
  · rw [trivialCoeffCont_smul, ← hf₁]
    simpa [smul_eq_mul] using MeasureTheory.integral_const_mul c (fun g ↦ f₁ g)

/-- The complexified Haar integral of `E_θ^k` equals
`trivialCoeffCont ((harmonicEnergyComplex S θ)^k)`. -/
theorem integral_harmonicEnergy_pow_eq_trivialCoeffCont
    (S : Finset (TauCeti.IrrepClass ℂ G)) (θ : HarmonicParam S) (k : ℕ) :
    ((∫ g, (harmonicEnergy S θ g) ^ k ∂TauCeti.haarProb G : ℝ) : ℂ) =
      trivialCoeffCont ((harmonicEnergyComplex S θ) ^ k) := by
  have hcg := integral_eq_trivialCoeffCont_of_mem_bandTensorSpan S
    (harmonicEnergyComplex_pow_mem_tensorSpan S θ k)
  rw [← hcg]
  have hint := integrable_of_continuous_haar ((harmonicEnergy S θ).continuous.pow k)
  simpa [ContinuousMap.pow_apply, harmonicEnergyComplex_apply] using
    (Complex.ofRealCLM.integral_comp_comm hint).symm

/-- The real Haar integral of `E_θ^k` equals the real part of
`trivialCoeffCont ((harmonicEnergyComplex S θ)^k)`. -/
theorem integral_harmonicEnergy_pow_eq_re_trivialCoeffCont
    (S : Finset (TauCeti.IrrepClass ℂ G)) (θ : HarmonicParam S) (k : ℕ) :
    ∫ g, (harmonicEnergy S θ g) ^ k ∂TauCeti.haarProb G =
      (trivialCoeffCont ((harmonicEnergyComplex S θ) ^ k)).re := by
  rw [← integral_harmonicEnergy_pow_eq_trivialCoeffCont, Complex.ofReal_re]

/-- Interchange of Haar integration and the uniformly convergent exponential power series on the
compact group `G`. -/
theorem hasSum_partitionFunction_integral_pow (S : Finset (TauCeti.IrrepClass ℂ G))
    (θ : HarmonicParam S) :
    HasSum
      (fun k : ℕ ↦ (k.factorial : ℝ)⁻¹ * ∫ g, (harmonicEnergy S θ g) ^ k ∂TauCeti.haarProb G)
      (partitionFunction S θ) := by
  rw [partitionFunction_def]
  obtain ⟨g₀, -, hg₀⟩ := isCompact_univ.exists_isMaxOn ⟨(1 : G), Set.mem_univ _⟩
    (harmonicEnergy S θ).continuous.norm.continuousOn
  set M : ℝ := ‖harmonicEnergy S θ g₀‖
  have hM : ∀ g : G, ‖harmonicEnergy S θ g‖ ≤ M := fun g ↦ hg₀ (Set.mem_univ g)
  let F : ℕ → G → ℝ := fun k g ↦ (k.factorial : ℝ)⁻¹ * (harmonicEnergy S θ g) ^ k
  let bound : ℕ → G → ℝ := fun k _ ↦ M ^ k / (k.factorial : ℝ)
  have hF_meas : ∀ k : ℕ, AEStronglyMeasurable (F k) (TauCeti.haarProb G) := fun k ↦
    (continuous_const.mul ((harmonicEnergy S θ).continuous.pow k)).aestronglyMeasurable
  have h_bound : ∀ k : ℕ, ∀ᵐ g ∂TauCeti.haarProb G, ‖F k g‖ ≤ bound k g := fun k ↦
    Filter.Eventually.of_forall fun g ↦ by
      simp only [F, bound, norm_mul, norm_inv, Real.norm_natCast, norm_pow, div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hM g) k)
        (inv_nonneg.mpr (Nat.cast_nonneg _))
  have h_summable : ∀ᵐ g ∂TauCeti.haarProb G, Summable (fun k ↦ bound k g) :=
    Filter.Eventually.of_forall fun _ ↦ (NormedSpace.expSeries_div_hasSum_exp M).summable
  have h_int_tsum : Integrable (fun g : G ↦ ∑' k, bound k g) (TauCeti.haarProb G) := by
    have hconst : (fun g : G ↦ ∑' k, bound k g) = fun _ ↦ Real.exp M := by
      funext _; have hexp := NormedSpace.expSeries_div_hasSum_exp M
      rw [← Real.exp_eq_exp_ℝ] at hexp; exact hexp.tsum_eq
    rw [hconst]; exact integrable_const _
  have h_lim : ∀ᵐ g ∂TauCeti.haarProb G,
      HasSum (fun k ↦ F k g) (Real.exp (harmonicEnergy S θ g)) :=
    Filter.Eventually.of_forall fun g ↦ by
      have hexp := NormedSpace.expSeries_div_hasSum_exp (harmonicEnergy S θ g)
      rw [← Real.exp_eq_exp_ℝ] at hexp
      simpa only [F, div_eq_inv_mul] using hexp
  have hsum := MeasureTheory.hasSum_integral_of_dominated_convergence bound hF_meas h_bound
    h_summable h_int_tsum h_lim
  refine hsum.congr_fun fun k ↦
    (MeasureTheory.integral_const_mul (k.factorial : ℝ)⁻¹
      (fun g ↦ (harmonicEnergy S θ g) ^ k)).symm

/-- **Clebsch–Gordan Normalization (`HasSum` form over `ℂ`)**: the exponentiated log-partition
function equals the infinite series of trivial-representation Peter–Weyl coefficients of powers
of the finite-band energy. -/
theorem clebschGordan_normalization_hasSum (S : Finset (TauCeti.IrrepClass ℂ G))
    (θ : HarmonicParam S) :
    HasSum
      (fun k : ℕ ↦ (k.factorial : ℂ)⁻¹ * trivialCoeffCont ((harmonicEnergyComplex S θ) ^ k))
      (Real.exp (logPartition S θ) : ℂ) := by
  have hreal := hasSum_partitionFunction_integral_pow S θ
  rw [← exp_logPartition S θ] at hreal
  refine (Complex.ofRealCLM.hasSum hreal).congr_fun fun k ↦ ?_
  simp only [Complex.ofRealCLM_apply, Complex.ofReal_mul, Complex.ofReal_inv,
    Complex.ofReal_natCast, integral_harmonicEnergy_pow_eq_trivialCoeffCont]

/-- **Clebsch–Gordan Normalization (`tsum` form over `ℂ`)**:
`exp(A(θ)) = ∑' k, (k!)⁻¹ * Coeff_1(E_θ^k)`. -/
theorem clebschGordan_normalization (S : Finset (TauCeti.IrrepClass ℂ G))
    (θ : HarmonicParam S) :
    (Real.exp (logPartition S θ) : ℂ) =
      ∑' k : ℕ, (k.factorial : ℂ)⁻¹ * trivialCoeffCont ((harmonicEnergyComplex S θ) ^ k) :=
  (clebschGordan_normalization_hasSum S θ).tsum_eq.symm

/-- **Clebsch–Gordan Normalization (`HasSum` form over `ℝ`)**. -/
theorem clebschGordan_normalization_real_hasSum (S : Finset (TauCeti.IrrepClass ℂ G))
    (θ : HarmonicParam S) :
    HasSum
      (fun k : ℕ ↦
        (k.factorial : ℝ)⁻¹ * (trivialCoeffCont ((harmonicEnergyComplex S θ) ^ k)).re)
      (Real.exp (logPartition S θ)) := by
  have hreal := hasSum_partitionFunction_integral_pow S θ
  rw [← exp_logPartition S θ] at hreal
  refine hreal.congr_fun fun k ↦ by rw [integral_harmonicEnergy_pow_eq_re_trivialCoeffCont]

/-- **Clebsch–Gordan Normalization (`tsum` form over `ℝ`)**. -/
theorem clebschGordan_normalization_real (S : Finset (TauCeti.IrrepClass ℂ G))
    (θ : HarmonicParam S) :
    Real.exp (logPartition S θ) =
      ∑' k : ℕ, (k.factorial : ℝ)⁻¹ * (trivialCoeffCont ((harmonicEnergyComplex S θ) ^ k)).re :=
  (clebschGordan_normalization_real_hasSum S θ).tsum_eq.symm

end Normalization

/-! ### Non-vacuous concrete witness on the circle group `S¹` -/

section CircleWitness

/-- The compact Lie group `S¹ = Multiplicative (AddCircle (1 : ℝ))`. -/
abbrev CircleGroup : Type := Multiplicative (AddCircle (1 : ℝ))

private local instance instFactZeroLtOneReal : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩

/-- The fundamental frequency-`1` irreducible representation class on `S¹`. -/
noncomputable def circleFundamentalClass : TauCeti.IrrepClass ℂ CircleGroup :=
  let m := TauCeti.fourierIrrepModel (1 : ℝ) 1
  ((TauCeti.isIrrepSkeleton_model ℂ CircleGroup).exists_congr_eq
    m.dim m.rep m.continuous_rep m.isUnitary m.isIrreducible).choose

private theorem exists_congr_circleFundamentalClass :
    ∃ e : EuclideanSpace ℂ (Fin (TauCeti.fourierIrrepModel (1 : ℝ) 1).dim) ≃ₗᵢ[ℂ]
        EuclideanSpace ℂ (Fin circleFundamentalClass.model.dim),
      ContinuousLinearEquiv.congr e.toContinuousLinearEquiv
        (TauCeti.fourierIrrepModel (1 : ℝ) 1).rep = circleFundamentalClass.model.rep :=
  let m := TauCeti.fourierIrrepModel (1 : ℝ) 1
  ((TauCeti.isIrrepSkeleton_model ℂ CircleGroup).exists_congr_eq
    m.dim m.rep m.continuous_rep m.isUnitary m.isIrreducible).choose_spec

/-- Single-frequency band `{ρ_1}` on `S¹`. -/
noncomputable def circleFundamentalBand : Finset (TauCeti.IrrepClass ℂ CircleGroup) :=
  {circleFundamentalClass}

/-- Unit natural parameter `θ_{ρ_1} = 1` on `circleFundamentalBand`, giving energy
`E_θ(e^{2πit}) = cos(2πt)`. -/
noncomputable def circleFundamentalParam : HarmonicParam circleFundamentalBand :=
  fun _ ↦ 1

private theorem circleFundamentalClass_dim : circleFundamentalClass.model.dim = 1 := by
  obtain ⟨e, -⟩ := exists_congr_circleFundamentalClass
  simpa [finrank_euclideanSpace_fin, TauCeti.fourierIrrepModel_dim] using
    e.symm.toLinearEquiv.finrank_eq

private theorem circleFundamentalClass_rep_apply (g : CircleGroup)
    (v : EuclideanSpace ℂ (Fin circleFundamentalClass.model.dim)) :
    circleFundamentalClass.model.rep g v = fourier 1 (Multiplicative.toAdd g) • v := by
  obtain ⟨e, he⟩ := exists_congr_circleFundamentalClass
  rw [← he, ContinuousLinearEquiv.congr_apply, TauCeti.fourierIrrepModel_rep_apply]; simp

/-- Evaluation of the fundamental harmonic energy on `S¹`: `E_θ(g) = Re(fourier 1 (toAdd g))`. -/
theorem circleFundamental_harmonicEnergy_apply (g : CircleGroup) :
    harmonicEnergy circleFundamentalBand circleFundamentalParam g =
      (fourier 1 (Multiplicative.toAdd g)).re := by
  rw [harmonicEnergy_apply]
  have hcard : circleFundamentalBand.attach =
      {⟨circleFundamentalClass, Finset.mem_singleton_self _⟩} := by
    ext ⟨μ, hμ⟩
    simp only [Finset.mem_attach, Finset.mem_singleton, true_iff]
    exact Subtype.ext (Finset.mem_singleton.mp hμ)
  rw [hcard, Finset.sum_singleton]
  simp only [circleFundamentalClass_dim, Nat.cast_one, one_mul, circleFundamentalParam,
    Matrix.conjTranspose_one, one_mul, Matrix.trace, Matrix.diag_apply]
  let i0 : Fin circleFundamentalClass.model.dim := ⟨0, by rw [circleFundamentalClass_dim]; simp⟩
  have huniv : (Finset.univ : Finset (Fin circleFundamentalClass.model.dim)) = {i0} := by
    ext i; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact Fin.ext (by
      have hi : i.1 < 1 := circleFundamentalClass_dim ▸ i.2
      change i.1 = 0; omega)
  rw [huniv, Finset.sum_singleton, irrepMatrix_apply, circleFundamentalClass_rep_apply,
    inner_smul_right]
  have hnorm : ⟪circleFundamentalClass.model.basis i0,
      circleFundamentalClass.model.basis i0⟫_ℂ = 1 := by simp
  rw [hnorm, mul_one]

private theorem integral_fourier_circleGroup_eq_zero {n : ℤ} (hn : n ≠ 0) :
    ∫ g : CircleGroup, (fourier n (Multiplicative.toAdd g) : ℂ) ∂TauCeti.haarProb CircleGroup =
      0 := by
  have hinner := TauCeti.inner_characterLp_fourierRep (T := (1 : ℝ)) 0 n
  simp only [hn.symm, ↓reduceIte] at hinner
  rw [ContRepresentation.characterLp_def, ContRepresentation.characterLp_def,
    ContinuousMap.inner_toLp, TauCeti.character_fourierRep,
    TauCeti.character_fourierRep] at hinner
  rw [← hinner]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)
  change (fourier n (Multiplicative.toAdd g) : ℂ) =
    (fourier n (Multiplicative.toAdd g) : ℂ) *
      (starRingEnd ℂ) (fourier 0 (Multiplicative.toAdd g))
  rw [fourier_zero]; simp

private theorem circleFundamental_harmonicEnergyComplex_apply (g : CircleGroup) :
    harmonicEnergyComplex circleFundamentalBand circleFundamentalParam g =
      (2 : ℂ)⁻¹ *
        (fourier 1 (Multiplicative.toAdd g) + fourier (-1) (Multiplicative.toAdd g)) := by
  rw [harmonicEnergyComplex_apply, circleFundamental_harmonicEnergy_apply, Complex.re_eq_add_conj,
    div_eq_inv_mul, ← fourier_neg]

private theorem integrable_fourier_circleGroup (n : ℤ) :
    Integrable (fun g : CircleGroup ↦ (fourier n (Multiplicative.toAdd g) : ℂ))
      (TauCeti.haarProb CircleGroup) :=
  integrable_of_continuous_haar ((fourier (T := (1 : ℝ)) n).continuous.comp continuous_toAdd)

/-- The `k = 0` trivial-representation coefficient for the fundamental circle model equals `1`. -/
theorem circleFundamental_trivialCoeffCont_pow_zero :
    trivialCoeffCont ((harmonicEnergyComplex circleFundamentalBand circleFundamentalParam) ^ 0) =
      1 := by
  rw [pow_zero]; exact trivialCoeffCont_const 1

/-- The `k = 1` trivial-representation coefficient for the fundamental circle model equals `0`. -/
theorem circleFundamental_trivialCoeffCont_pow_one :
    trivialCoeffCont ((harmonicEnergyComplex circleFundamentalBand circleFundamentalParam) ^ 1) =
      0 := by
  rw [pow_one, trivialCoeffCont_eq_integral]
  simp_rw [circleFundamental_harmonicEnergyComplex_apply]
  rw [MeasureTheory.integral_const_mul,
    MeasureTheory.integral_add (integrable_fourier_circleGroup 1)
      (integrable_fourier_circleGroup (-1)),
    integral_fourier_circleGroup_eq_zero (by decide),
    integral_fourier_circleGroup_eq_zero (by decide)]
  simp

/-- The `k = 2` trivial-representation coefficient for the fundamental circle model equals `1/2`,
reflecting the `S¹` Clebsch–Gordan fusion rule `ρ_1 ⊗ ρ_{-1} = 1`. -/
theorem circleFundamental_trivialCoeffCont_pow_two :
    trivialCoeffCont ((harmonicEnergyComplex circleFundamentalBand circleFundamentalParam) ^ 2) =
      (2 : ℂ)⁻¹ := by
  rw [trivialCoeffCont_eq_integral]
  have hsq : ∀ g : CircleGroup,
      ((harmonicEnergyComplex circleFundamentalBand circleFundamentalParam) ^ 2) g =
        (4 : ℂ)⁻¹ * ((fourier 2 (Multiplicative.toAdd g) + (2 : ℂ)) +
          fourier (-2) (Multiplicative.toAdd g)) := fun g ↦ by
    rw [ContinuousMap.pow_apply, circleFundamental_harmonicEnergyComplex_apply]
    have h11 : (fourier (T := (1 : ℝ)) 1 (Multiplicative.toAdd g) : ℂ) *
        fourier 1 (Multiplicative.toAdd g) = fourier 2 (Multiplicative.toAdd g) :=
      (fourier_add (m := 1) (n := 1)).symm
    have h1m1 : (fourier (T := (1 : ℝ)) 1 (Multiplicative.toAdd g) : ℂ) *
        fourier (-1) (Multiplicative.toAdd g) = 1 := by
      have h := (fourier_add (T := (1 : ℝ)) (m := 1) (n := -1) (x := Multiplicative.toAdd g)).symm
      rw [show (1 : ℤ) + -1 = 0 by decide, fourier_zero] at h; exact h
    have hm1m1 : (fourier (T := (1 : ℝ)) (-1) (Multiplicative.toAdd g) : ℂ) *
        fourier (-1) (Multiplicative.toAdd g) = fourier (-2) (Multiplicative.toAdd g) :=
      (fourier_add (m := -1) (n := -1)).symm
    calc ((2 : ℂ)⁻¹ * (fourier 1 (Multiplicative.toAdd g) +
            fourier (-1) (Multiplicative.toAdd g))) ^ 2
        = (4 : ℂ)⁻¹ * (fourier 1 (Multiplicative.toAdd g) * fourier 1 (Multiplicative.toAdd g) +
            2 * (fourier 1 (Multiplicative.toAdd g) * fourier (-1) (Multiplicative.toAdd g)) +
            fourier (-1) (Multiplicative.toAdd g) * fourier (-1) (Multiplicative.toAdd g)) := by
            ring
      _ = (4 : ℂ)⁻¹ * ((fourier 2 (Multiplicative.toAdd g) + (2 : ℂ)) +
            fourier (-2) (Multiplicative.toAdd g)) := by rw [h11, h1m1, hm1m1]; ring
  simp_rw [hsq]
  have hint2c : Integrable (fun g : CircleGroup ↦ (fourier 2 (Multiplicative.toAdd g) : ℂ) + 2)
      (TauCeti.haarProb CircleGroup) :=
    (integrable_fourier_circleGroup 2).add (integrable_const _)
  rw [MeasureTheory.integral_const_mul,
    MeasureTheory.integral_add hint2c (integrable_fourier_circleGroup (-2)),
    MeasureTheory.integral_add (integrable_fourier_circleGroup 2) (integrable_const _),
    integral_fourier_circleGroup_eq_zero (by decide),
    integral_fourier_circleGroup_eq_zero (by decide)]
  simp; norm_num

/-- The partition function of the fundamental circle model satisfies `1 < Z(θ)`, establishing
non-vacuity on an infinite compact Lie group. -/
theorem circleFundamental_partitionFunction_gt_one :
    1 < partitionFunction circleFundamentalBand circleFundamentalParam := by
  let E := harmonicEnergy circleFundamentalBand circleFundamentalParam
  let h : CircleGroup :=
    Multiplicative.ofAdd ((((1 : ℝ) / 2 / ((1 : ℤ) : ℝ) : ℝ) : AddCircle (1 : ℝ)))
  have hneg : ∀ g : CircleGroup, E (g * h) = -E g := fun g ↦ by
    rw [circleFundamental_harmonicEnergy_apply, circleFundamental_harmonicEnergy_apply,
      toAdd_mul, toAdd_ofAdd, fourier_add_half_inv_index one_ne_zero one_pos, Complex.neg_re]
  have hint_shift :
      ∫ g : CircleGroup, Real.exp (-E g) ∂TauCeti.haarProb CircleGroup =
        partitionFunction circleFundamentalBand circleFundamentalParam := by
    simp_rw [← hneg]
    rw [MeasureTheory.integral_mul_right_eq_self (fun g ↦ Real.exp (E g)) h,
      partitionFunction_def]
  have hpt : ∀ x : ℝ, 2 + x ^ 2 / 2 ≤ Real.exp x + Real.exp (-x) := fun x ↦ by
    have hnonneg : ∀ y : ℝ, 0 ≤ y → 2 + y ^ 2 / 2 ≤ Real.exp y + Real.exp (-y) := fun y hy ↦ by
      have hs := Real.sum_le_exp_of_nonneg hy 3
      simp [Finset.sum_range_succ, Nat.factorial] at hs
      linarith [Real.add_one_le_exp (-y)]
    rcases le_total 0 x with hx | hx
    · exact hnonneg x hx
    · have := hnonneg (-x) (neg_nonneg.mpr hx); rw [neg_sq, neg_neg] at this; linarith
  have hint_pos : Integrable (fun g : CircleGroup ↦ Real.exp (E g))
      (TauCeti.haarProb CircleGroup) :=
    integrable_of_continuous_haar (Real.continuous_exp.comp E.continuous)
  have hint_neg : Integrable (fun g : CircleGroup ↦ Real.exp (-E g))
      (TauCeti.haarProb CircleGroup) :=
    integrable_of_continuous_haar (Real.continuous_exp.comp E.continuous.neg)
  have hint_sq : Integrable (fun g : CircleGroup ↦ (E g) ^ 2)
      (TauCeti.haarProb CircleGroup) :=
    integrable_of_continuous_haar (E.continuous.pow 2)
  have hsq_val : ∫ g : CircleGroup, (E g) ^ 2 ∂TauCeti.haarProb CircleGroup = 1 / 2 := by
    rw [integral_harmonicEnergy_pow_eq_re_trivialCoeffCont,
      circleFundamental_trivialCoeffCont_pow_two]; norm_num
  have hineq := MeasureTheory.integral_mono
    ((integrable_const (2 : ℝ)).add (hint_sq.div_const 2)) (hint_pos.add hint_neg)
    (fun g ↦ hpt (E g))
  simp only [Pi.add_apply] at hineq
  rw [MeasureTheory.integral_add (integrable_const (2 : ℝ)) (hint_sq.div_const 2),
    MeasureTheory.integral_div, hsq_val, MeasureTheory.integral_add hint_pos hint_neg,
    ← partitionFunction_def, hint_shift] at hineq
  simp only [MeasureTheory.integral_const, probReal_univ, one_smul] at hineq
  linarith

end CircleWitness

end Papers.arxiv_2606_07346
