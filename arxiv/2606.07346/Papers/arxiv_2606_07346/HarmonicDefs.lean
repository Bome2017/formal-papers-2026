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

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.RepresentationTheory.Compact.Haar
public import TauCeti.RepresentationTheory.Compact.PeterWeyl
public import TauCeti.RepresentationTheory.Continuous.Conjugate
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.MeasureTheory.Measure.PiWithDensity

/-!
# Harmonic Representation Definitions on Compact Groups

This module defines the matrix representations, conjugate representation skeleton, trivial
representation class, generalized Fourier coefficients, empirical Fourier estimates, finite-band
Peter–Weyl projections, and finite-band harmonic exponential family on a compact group `G`,
following Kennon Stewart, *Geometric Factorization of Sufficient Harmonic Representations*
(`arXiv:2606.07346`), using canonical `TauCeti` and `Mathlib` compact-group carriers under
standard Lean axioms.

## Main definitions

* `Papers.arxiv_2606_07346.irrepMatrix`: unitary matrix representation `ρ_μ(g) ∈ U(d_μ)`.
* `Papers.arxiv_2606_07346.conjIrrepModel`: conjugate irreducible model whose matrix
  coefficients align with the entries of `irrepMatrix`.
* `Papers.arxiv_2606_07346.trivialIrrepModel`, `Papers.arxiv_2606_07346.trivialIrrepClass`:
  one-dimensional trivial representation class.
* `Papers.arxiv_2606_07346.fourierCoeff`, `Papers.arxiv_2606_07346.empiricalFourierCoeff`,
  `Papers.arxiv_2606_07346.peterWeylProj`, `Papers.arxiv_2606_07346.peterWeylProjLp`:
  generalized Fourier coefficients, empirical estimates, and finite-band Peter–Weyl projection.
* `Papers.arxiv_2606_07346.HarmonicParam`, `Papers.arxiv_2606_07346.harmonicEnergy`,
  `Papers.arxiv_2606_07346.partitionFunction`, `Papers.arxiv_2606_07346.logPartition`,
  `Papers.arxiv_2606_07346.harmonicDensity`, `Papers.arxiv_2606_07346.harmonicMeasure`,
  `Papers.arxiv_2606_07346.harmonicJointDensity`,
  `Papers.arxiv_2606_07346.harmonicJointMeasure`,
  `Papers.arxiv_2606_07346.harmonicSufficientStat`: finite-band harmonic exponential family.
-/

public section

open MeasureTheory ContinuousMap
open scoped InnerProductSpace Matrix ENNReal

namespace Papers.arxiv_2606_07346

/-! ### Unitary representation matrices -/

section IrrepMatrix

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- The unitary matrix representation `ρ_μ(g) ∈ U(d_μ)` associated to an equivalence class `μ`
of irreducible unitary representations of `G`, expressed in the canonical orthonormal basis of
`μ.model`. -/
noncomputable def irrepMatrix (μ : TauCeti.IrrepClass ℂ G) (g : G) :
    Matrix (Fin μ.model.dim) (Fin μ.model.dim) ℂ :=
  Matrix.of fun i j ↦ ⟪μ.model.basis i, μ.model.rep g (μ.model.basis j)⟫_ℂ

/-- Definitional expansion of `irrepMatrix`. -/
theorem irrepMatrix_def (μ : TauCeti.IrrepClass ℂ G) (g : G) :
    irrepMatrix μ g =
      Matrix.of fun i j ↦ ⟪μ.model.basis i, μ.model.rep g (μ.model.basis j)⟫_ℂ := by rfl

/-- Matrix entry of `irrepMatrix μ g` in the canonical orthonormal basis of `μ.model`. -/
@[simp]
theorem irrepMatrix_apply (μ : TauCeti.IrrepClass ℂ G) (g : G) (i j : Fin μ.model.dim) :
    irrepMatrix μ g i j = ⟪μ.model.basis i, μ.model.rep g (μ.model.basis j)⟫_ℂ := by rfl

/-- Evaluating `irrepMatrix μ` at the group identity yields the identity matrix. -/
@[simp]
theorem irrepMatrix_one (μ : TauCeti.IrrepClass ℂ G) : irrepMatrix μ 1 = 1 := by
  ext i j
  simp only [irrepMatrix_apply, map_one, ContinuousLinearMap.one_def,
    ContinuousLinearMap.id_apply, Matrix.one_apply]
  exact orthonormal_iff_ite.mp μ.model.basis.orthonormal i j

/-- `irrepMatrix μ` is multiplicative in the group argument. -/
@[simp]
theorem irrepMatrix_mul (μ : TauCeti.IrrepClass ℂ G) (g h : G) :
    irrepMatrix μ (g * h) = irrepMatrix μ g * irrepMatrix μ h := by
  ext i j
  rw [irrepMatrix_apply, map_mul, Matrix.mul_apply]
  change ⟪μ.model.basis i, μ.model.rep g (μ.model.rep h (μ.model.basis j))⟫_ℂ = _
  conv_lhs => rw [← μ.model.basis.sum_repr (μ.model.rep h (μ.model.basis j))]
  simp only [OrthonormalBasis.repr_apply_apply, map_sum, map_smul, inner_sum,
    inner_smul_right, irrepMatrix_apply]
  exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

/-- The conjugate transpose of `irrepMatrix μ g` is `irrepMatrix μ g⁻¹`. -/
@[simp]
theorem irrepMatrix_conjTranspose (μ : TauCeti.IrrepClass ℂ G) (g : G) :
    (irrepMatrix μ g)ᴴ = irrepMatrix μ g⁻¹ := by
  ext i j
  rw [Matrix.conjTranspose_apply, irrepMatrix_apply, irrepMatrix_apply,
    RCLike.star_def, inner_conj_symm]
  have h1 := μ.model.isUnitary.inner_map_map g⁻¹ (μ.model.rep g (μ.model.basis i))
    (μ.model.basis j)
  have hcancel : μ.model.rep g⁻¹ (μ.model.rep g (μ.model.basis i)) = μ.model.basis i := by
    change (μ.model.rep g⁻¹ * μ.model.rep g) (μ.model.basis i) = μ.model.basis i
    rw [← map_mul, inv_mul_cancel, map_one, ContinuousLinearMap.one_def,
      ContinuousLinearMap.id_apply]
  rw [hcancel] at h1; exact h1.symm

/-- Multiplying `irrepMatrix μ g⁻¹` on the right by `irrepMatrix μ g` yields `1`. -/
@[simp]
theorem irrepMatrix_inv_mul_self (μ : TauCeti.IrrepClass ℂ G) (g : G) :
    irrepMatrix μ g⁻¹ * irrepMatrix μ g = 1 := by
  rw [← irrepMatrix_mul, inv_mul_cancel, irrepMatrix_one]

/-- Multiplying `irrepMatrix μ g` on the right by `irrepMatrix μ g⁻¹` yields `1`. -/
@[simp]
theorem irrepMatrix_mul_inv_self (μ : TauCeti.IrrepClass ℂ G) (g : G) :
    irrepMatrix μ g * irrepMatrix μ g⁻¹ = 1 := by
  rw [← irrepMatrix_mul, mul_inv_cancel, irrepMatrix_one]

/-- Left unitarity of `irrepMatrix μ g`. -/
theorem irrepMatrix_conjTranspose_mul (μ : TauCeti.IrrepClass ℂ G) (g : G) :
    (irrepMatrix μ g)ᴴ * irrepMatrix μ g = 1 := by
  rw [irrepMatrix_conjTranspose, irrepMatrix_inv_mul_self]

/-- Right unitarity of `irrepMatrix μ g`. -/
theorem irrepMatrix_mul_conjTranspose (μ : TauCeti.IrrepClass ℂ G) (g : G) :
    irrepMatrix μ g * (irrepMatrix μ g)ᴴ = 1 := by
  rw [irrepMatrix_conjTranspose, irrepMatrix_mul_inv_self]

/-- Every `irrepMatrix μ g` belongs to the unitary group `U(d_μ)`. -/
theorem irrepMatrix_mem_unitaryGroup (μ : TauCeti.IrrepClass ℂ G) (g : G) :
    irrepMatrix μ g ∈ Matrix.unitaryGroup (Fin μ.model.dim) ℂ :=
  Matrix.mem_unitaryGroup_iff'.mpr (irrepMatrix_conjTranspose_mul μ g)

/-- Every matrix entry `g ↦ irrepMatrix μ g i j` is continuous. -/
@[fun_prop]
theorem continuous_irrepMatrix_entry (μ : TauCeti.IrrepClass ℂ G) (i j : Fin μ.model.dim) :
    Continuous (fun g ↦ irrepMatrix μ g i j) := by
  have heval : Continuous fun g : G ↦ μ.model.rep g (μ.model.basis j) :=
    (ContinuousLinearMap.apply ℂ _ (μ.model.basis j)).continuous.comp μ.model.continuous_rep
  simpa only [irrepMatrix_apply] using continuous_const.inner heval

/-- The matrix-valued representation `g ↦ irrepMatrix μ g` is continuous. -/
@[fun_prop]
theorem continuous_irrepMatrix (μ : TauCeti.IrrepClass ℂ G) : Continuous (irrepMatrix μ) :=
  continuous_pi fun i ↦ continuous_pi fun j ↦ continuous_irrepMatrix_entry μ i j

/-- The matrix-valued representation `g ↦ irrepMatrix μ g` is Borel measurable. -/
theorem measurable_irrepMatrix [MeasurableSpace G] [BorelSpace G] (μ : TauCeti.IrrepClass ℂ G) :
    Measurable (irrepMatrix μ) := (continuous_irrepMatrix μ).measurable

/-- Each matrix entry of `irrepMatrix μ g` has modulus at most `1`. -/
theorem norm_irrepMatrix_entry_le_one (μ : TauCeti.IrrepClass ℂ G) (g : G)
    (i j : Fin μ.model.dim) : ‖irrepMatrix μ g i j‖ ≤ 1 := by
  rw [irrepMatrix_apply]
  calc ‖⟪μ.model.basis i, μ.model.rep g (μ.model.basis j)⟫_ℂ‖
      ≤ ‖μ.model.basis i‖ * ‖μ.model.rep g (μ.model.basis j)‖ := norm_inner_le_norm _ _
    _ = 1 * 1 := by
      rw [μ.model.isUnitary.norm_map, μ.model.basis.orthonormal.1 i, μ.model.basis.orthonormal.1 j]
    _ = 1 := one_mul 1

/-- Complex conjugation of `(irrepMatrix μ g) b a` recovers the `TauCeti` matrix coefficient. -/
theorem conj_irrepMatrix_apply (μ : TauCeti.IrrepClass ℂ G) (g : G) (a b : Fin μ.model.dim) :
    starRingEnd ℂ (irrepMatrix μ g b a) =
      ContRepresentation.matrixCoeff μ.model.rep μ.model.continuous_rep
        (μ.model.basis a) (μ.model.basis b) g := by
  rw [irrepMatrix_apply, ContRepresentation.matrixCoeff_apply, inner_conj_symm]

end IrrepMatrix

/-! ### Conjugate model skeleton -/

section ConjugateModel

variable {G : Type*} [Group G] [TopologicalSpace G]

omit [TopologicalSpace G] in
/-- Conjugating a continuous representation in an orthonormal basis preserves irreducibility. -/
theorem isIrreducible_conjugate {ι V : Type*} [Fintype ι] [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] (e : OrthonormalBasis ι ℂ V) {π : ContRepresentation ℂ G V}
    (h : π.toRepresentation.IsIrreducible) :
    (e.conjugate π).toRepresentation.IsIrreducible := by
  have := h.nontrivial
  let c : V →ₗ⋆[ℂ] V := e.conjugation.toLinearEquiv.toLinearMap
  have hc_surj : Function.Surjective c := e.conjugation.surjective
  refine ⟨fun τ ↦ ?_⟩
  let τ' : Subrepresentation π.toRepresentation :=
    { toSubmodule := τ.toSubmodule.comap c
      apply_mem_toSubmodule g v hv := by
        simp only [Submodule.mem_comap] at hv ⊢
        have hstep : e.conjugate π g (e.conjugation v) ∈ τ.toSubmodule :=
          τ.apply_mem_toSubmodule g hv
        change e.conjugation (π g v) ∈ τ.toSubmodule
        simpa [OrthonormalBasis.conjugate_apply, OrthonormalBasis.conjCLM_apply] using hstep }
  have hmap : τ'.toSubmodule.map c = τ.toSubmodule :=
    Submodule.map_comap_eq_of_surjective hc_surj _
  refine (eq_bot_or_eq_top τ').imp (fun hτ ↦ ?_) (fun hτ ↦ ?_)
  · refine Subrepresentation.toSubmodule_injective ?_
    rw [← hmap, hτ, Subrepresentation.toSubmodule_bot, Submodule.map_bot,
      Subrepresentation.toSubmodule_bot]
  · refine Subrepresentation.toSubmodule_injective ?_
    rw [← hmap, hτ, Subrepresentation.toSubmodule_top, Submodule.map_top,
      LinearMap.range_eq_top.mpr hc_surj, Subrepresentation.toSubmodule_top]

/-- The conjugate irreducible model of `m`, obtained by conjugating the representation operators
in the canonical basis of `m`. Its matrix coefficients match the entries of `irrepMatrix`. -/
noncomputable abbrev conjIrrepModel (m : TauCeti.IrrepModel ℂ G) : TauCeti.IrrepModel ℂ G where
  dim := m.dim
  rep := m.basis.conjugate m.rep
  continuous_rep := m.basis.continuous_conjugate m.rep m.continuous_rep
  isUnitary := m.basis.isUnitary_conjugate m.isUnitary
  isIrreducible := isIrreducible_conjugate m.basis m.isIrreducible

/-- The conjugate model has the same dimension as the original model. -/
@[simp]
theorem conjIrrepModel_dim (m : TauCeti.IrrepModel ℂ G) : (conjIrrepModel m).dim = m.dim := by rfl

/-- Evaluating `(conjIrrepModel m).rep g` conjugates `m.rep g` by `m.basis.conjugation`. -/
theorem conjIrrepModel_rep_apply (m : TauCeti.IrrepModel ℂ G) (g : G)
    (v : EuclideanSpace ℂ (Fin m.dim)) :
    (conjIrrepModel m).rep g v = m.basis.conjugation (m.rep g (m.basis.conjugation v)) := by
  change (m.basis.conjugate m.rep) g v = _
  rw [OrthonormalBasis.conjugate_apply, OrthonormalBasis.conjCLM_apply]

/-- The canonical basis of `conjIrrepModel m` coincides with that of `m`. -/
@[simp]
theorem conjIrrepModel_basis (m : TauCeti.IrrepModel ℂ G) :
    (conjIrrepModel m).basis = m.basis := by
  rw [TauCeti.IrrepModel.basis_def, TauCeti.IrrepModel.basis_def]

/-- The matrix coefficients of `conjIrrepModel μ.model` agree with the transposed entries of
`irrepMatrix μ`. -/
theorem matrixCoeff_conjIrrepModel_basis (μ : TauCeti.IrrepClass ℂ G) (g : G)
    (a b : Fin μ.model.dim) :
    ContRepresentation.matrixCoeff (conjIrrepModel μ.model).rep
        (conjIrrepModel μ.model).continuous_rep
        ((conjIrrepModel μ.model).basis a) ((conjIrrepModel μ.model).basis b) g =
      irrepMatrix μ g b a := by
  have hstar := congrArg (fun f : C(G, ℂ) ↦ f g)
    (μ.model.basis.star_matrixCoeff_eq_matrixCoeff_conjugate μ.model.rep
      μ.model.continuous_rep (μ.model.basis a) (μ.model.basis b))
  simp only [ContinuousMap.coe_star, Pi.star_apply, OrthonormalBasis.conjugation_basis] at hstar
  rw [conjIrrepModel_basis]
  change ContRepresentation.matrixCoeff (μ.model.basis.conjugate μ.model.rep)
      (μ.model.basis.continuous_conjugate μ.model.rep μ.model.continuous_rep)
      (μ.model.basis a) (μ.model.basis b) g = irrepMatrix μ g b a
  rw [← hstar, ContRepresentation.matrixCoeff_apply, RCLike.star_def, inner_conj_symm,
    irrepMatrix_apply]

/-- The family of conjugate models `μ ↦ conjIrrepModel μ.model` forms a skeleton of the unitary
dual of `G`. -/
theorem isIrrepSkeleton_conjIrrepModel :
    TauCeti.IsIrrepSkeleton (fun μ : TauCeti.IrrepClass ℂ G ↦ conjIrrepModel μ.model) where
  pairwise_isEmpty_equiv μ ν hne := by
    refine ⟨fun φ ↦ ?_⟩
    let cμ := LinearIsometryEquiv.toContinuousLinearEquiv μ.model.basis.conjugation
    let cν := LinearIsometryEquiv.toContinuousLinearEquiv ν.model.basis.conjugation
    let ψ₁ : EuclideanSpace ℂ (Fin μ.model.dim) ≃SL[starRingEnd ℂ]
        EuclideanSpace ℂ (Fin ν.model.dim) := cμ.trans φ.toContinuousLinearEquiv
    let ψ : EuclideanSpace ℂ (Fin μ.model.dim) ≃L[ℂ] EuclideanSpace ℂ (Fin ν.model.dim) :=
      ψ₁.trans cν
    have hψ : ∀ g, ψ.toContinuousLinearMap ∘L μ.model.rep g =
        ν.model.rep g ∘L ψ.toContinuousLinearMap := by
      intro g
      refine ContinuousLinearMap.ext fun v ↦ ?_
      have hmap : φ ((conjIrrepModel μ.model).rep g (μ.model.basis.conjugation v)) =
          (conjIrrepModel ν.model).rep g (φ (μ.model.basis.conjugation v)) :=
        congrArg (· (μ.model.basis.conjugation v)) (φ.isIntertwining g)
      rw [conjIrrepModel_rep_apply, OrthonormalBasis.conjugation_conjugation,
        conjIrrepModel_rep_apply] at hmap
      change ν.model.basis.conjugation (φ (μ.model.basis.conjugation (μ.model.rep g v))) =
        ν.model.rep g (ν.model.basis.conjugation (φ (μ.model.basis.conjugation v)))
      rw [hmap, OrthonormalBasis.conjugation_conjugation]
    exact ((TauCeti.isIrrepSkeleton_model ℂ G).pairwise_isEmpty_equiv hne).false
      (ContRepresentation.Equiv.mk ψ hψ)
  exists_congr_eq n π hπ hu hirr := by
    let e₀ := EuclideanSpace.basisFun (Fin n) ℂ
    obtain ⟨μ, f, hf⟩ := (TauCeti.isIrrepSkeleton_model ℂ G).exists_congr_eq n
      (e₀.conjugate π) (e₀.continuous_conjugate π hπ) (e₀.isUnitary_conjugate hu)
      (isIrreducible_conjugate e₀ hirr)
    let f₁ : EuclideanSpace ℂ (Fin n) ≃ₗᵢ⋆[ℂ] EuclideanSpace ℂ (Fin μ.model.dim) :=
      e₀.conjugation.trans f
    let f' : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ]
        EuclideanSpace ℂ (Fin (conjIrrepModel μ.model).dim) :=
      f₁.trans μ.model.basis.conjugation
    refine ⟨μ, f', DFunLike.ext _ _ fun g ↦ ContinuousLinearMap.ext fun y ↦ ?_⟩
    have hfg : f (e₀.conjugate π g (f.symm (μ.model.basis.conjugation y))) =
        μ.model.rep g (μ.model.basis.conjugation y) := by
      simpa [ContinuousLinearEquiv.congr_apply] using
        congrArg (fun ρ ↦ ρ g (μ.model.basis.conjugation y)) hf
    rw [ContinuousLinearEquiv.congr_apply, conjIrrepModel_rep_apply]
    simp [f', f₁, ← hfg, OrthonormalBasis.conjCLM_apply]

end ConjugateModel

/-! ### Trivial irreducible representation class -/

section TrivialIrrep

variable (G : Type*) [Group G] [TopologicalSpace G]

/-- The canonical one-dimensional trivial irreducible unitary model of `G`. -/
noncomputable def trivialIrrepModel : TauCeti.IrrepModel ℂ G where
  dim := 1
  rep := ContRepresentation.trivial ℂ G (EuclideanSpace ℂ (Fin 1))
  continuous_rep := continuous_const
  isUnitary := (ContRepresentation.isUnitary_iff_norm_map _).mpr fun _ _ ↦ rfl
  isIrreducible := Representation.isIrreducible_of_finrank_eq_one _
    (finrank_euclideanSpace_fin (𝕜 := ℂ) (n := 1))

/-- Dimension of `trivialIrrepModel G`. -/
@[simp]
theorem trivialIrrepModel_dim : (trivialIrrepModel G).dim = 1 := by rfl

/-- Representation action of `trivialIrrepModel G`. -/
@[simp]
theorem trivialIrrepModel_rep (g : G) :
    (trivialIrrepModel G).rep g = ContinuousLinearMap.id ℂ _ := by rfl

/-- The equivalence class in `TauCeti.IrrepClass ℂ G` of the trivial representation of `G`. -/
noncomputable def trivialIrrepClass : TauCeti.IrrepClass ℂ G :=
  ((TauCeti.isIrrepSkeleton_model ℂ G).exists_congr_eq
    (trivialIrrepModel G).dim (trivialIrrepModel G).rep
    (trivialIrrepModel G).continuous_rep (trivialIrrepModel G).isUnitary
    (trivialIrrepModel G).isIrreducible).choose

/-- Unitary equivalence transporting `trivialIrrepModel G` onto `(trivialIrrepClass G).model`. -/
theorem exists_congr_trivialIrrepClass :
    ∃ e : EuclideanSpace ℂ (Fin (trivialIrrepModel G).dim) ≃ₗᵢ[ℂ]
        EuclideanSpace ℂ (Fin (trivialIrrepClass G).model.dim),
      ContinuousLinearEquiv.congr e.toContinuousLinearEquiv (trivialIrrepModel G).rep =
        (trivialIrrepClass G).model.rep :=
  ((TauCeti.isIrrepSkeleton_model ℂ G).exists_congr_eq
    (trivialIrrepModel G).dim (trivialIrrepModel G).rep
    (trivialIrrepModel G).continuous_rep (trivialIrrepModel G).isUnitary
    (trivialIrrepModel G).isIrreducible).choose_spec

/-- The chosen model of `trivialIrrepClass G` has dimension `1`. -/
@[simp]
theorem trivialIrrepClass_model_dim : (trivialIrrepClass G).model.dim = 1 := by
  obtain ⟨e, -⟩ := exists_congr_trivialIrrepClass G
  simpa only [finrank_euclideanSpace_fin, trivialIrrepModel_dim] using
    e.symm.toLinearEquiv.finrank_eq

/-- The chosen model of `trivialIrrepClass G` acts by the identity operator for every `g : G`. -/
@[simp]
theorem trivialIrrepClass_model_rep (g : G) :
    (trivialIrrepClass G).model.rep g = ContinuousLinearMap.id ℂ _ := by
  obtain ⟨e, he⟩ := exists_congr_trivialIrrepClass G
  rw [← he]
  ext x
  simp [trivialIrrepModel_rep]

/-- An irreducible class `μ` equals `trivialIrrepClass G` if and only if its model acts
trivially on every element of `G`. -/
theorem eq_trivialIrrepClass_iff {μ : TauCeti.IrrepClass ℂ G} :
    μ = trivialIrrepClass G ↔ ∀ g : G, μ.model.rep g = ContinuousLinearMap.id ℂ _ := by
  constructor
  · rintro rfl g
    exact trivialIrrepClass_model_rep G g
  · intro htriv
    by_contra hne
    have hdim : μ.model.dim = 1 := by
      by_contra hd1
      have hgt : 1 < μ.model.dim := lt_of_le_of_ne μ.model.dim_pos (Ne.symm hd1)
      let e0 : Fin μ.model.dim := ⟨0, μ.model.dim_pos⟩
      have := μ.model.isIrreducible
      let W : Subrepresentation μ.model.rep.toRepresentation :=
        { toSubmodule := Submodule.span ℂ {μ.model.basis e0}
          apply_mem_toSubmodule g v hv := by
            change μ.model.rep g v ∈ Submodule.span ℂ {μ.model.basis e0}
            rw [htriv g, ContinuousLinearMap.id_apply]
            exact hv }
      rcases eq_bot_or_eq_top W with hbot | htop
      · have hmem : μ.model.basis e0 ∈ W.toSubmodule :=
          Submodule.subset_span (Set.mem_singleton _)
        rw [hbot, Subrepresentation.toSubmodule_bot, Submodule.mem_bot] at hmem
        exact (μ.model.basis.orthonormal.ne_zero e0) hmem
      · let e1 : Fin μ.model.dim := ⟨1, hgt⟩
        have he1 : μ.model.basis e1 ∈ W.toSubmodule := by
          rw [htop, Subrepresentation.toSubmodule_top]
          exact Submodule.mem_top
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp he1
        have h01 : ⟪μ.model.basis e0, μ.model.basis e1⟫_ℂ = 0 := by
          rw [orthonormal_iff_ite.mp μ.model.basis.orthonormal e0 e1]
          exact ite_eq_right_iff.mpr fun h ↦ (Nat.zero_ne_one (congrArg Fin.val h)).elim
        rw [← hc, inner_smul_right,
          orthonormal_iff_ite.mp μ.model.basis.orthonormal e0 e0] at h01
        simp only [↓reduceIte, mul_one] at h01
        rw [h01, zero_smul] at hc
        exact (μ.model.basis.orthonormal.ne_zero e1) hc.symm
    let eDim : Fin μ.model.dim ≃ Fin (trivialIrrepClass G).model.dim :=
      finCongr (hdim.trans (trivialIrrepClass_model_dim G).symm)
    let iso := μ.model.basis.equiv (trivialIrrepClass G).model.basis eDim
    have hiso : ∀ g, iso.toContinuousLinearEquiv.toContinuousLinearMap ∘L μ.model.rep g =
        (trivialIrrepClass G).model.rep g ∘L
          iso.toContinuousLinearEquiv.toContinuousLinearMap := fun g ↦ by
      ext v
      simp [htriv g, trivialIrrepClass_model_rep G g]
    exact ((TauCeti.isIrrepSkeleton_model ℂ G).pairwise_isEmpty_equiv hne).false
      (ContRepresentation.Equiv.mk iso.toContinuousLinearEquiv hiso)

/-- The unitary matrix of the trivial representation class is the identity matrix. -/
@[simp]
theorem irrepMatrix_trivialIrrepClass (g : G) : irrepMatrix (trivialIrrepClass G) g = 1 := by
  ext i j
  rw [irrepMatrix_apply, trivialIrrepClass_model_rep, ContinuousLinearMap.id_apply,
    Matrix.one_apply]
  exact orthonormal_iff_ite.mp (trivialIrrepClass G).model.basis.orthonormal i j

/-- Every entry of the unitary matrix of the trivial representation class equals `1`. -/
theorem irrepMatrix_trivialIrrepClass_apply (g : G)
    (i j : Fin (trivialIrrepClass G).model.dim) :
    irrepMatrix (trivialIrrepClass G) g i j = 1 := by
  have hsub : Subsingleton (Fin (trivialIrrepClass G).model.dim) := by
    rw [trivialIrrepClass_model_dim]; infer_instance
  rw [irrepMatrix_trivialIrrepClass, Matrix.one_apply,
    ite_eq_left_iff.mpr fun h ↦ (h (Subsingleton.elim i j)).elim]

end TrivialIrrep

/-! ### Generalized Fourier coefficients and finite-band Peter–Weyl projection -/

section FourierStats

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- Empirical generalized Fourier coefficient `p̂_emp(μ) = n⁻¹ ∑ᵢ ρ_μ(Xᵢ)ᴴ` from `n` samples. -/
noncomputable def empiricalFourierCoeff {n : ℕ} (X : Fin n → G) (μ : TauCeti.IrrepClass ℂ G) :
    Matrix (Fin μ.model.dim) (Fin μ.model.dim) ℂ :=
  ((n : ℂ)⁻¹) • ∑ i : Fin n, (irrepMatrix μ (X i))ᴴ

/-- Definitional expansion of `empiricalFourierCoeff`. -/
theorem empiricalFourierCoeff_def {n : ℕ} (X : Fin n → G) (μ : TauCeti.IrrepClass ℂ G) :
    empiricalFourierCoeff X μ = ((n : ℂ)⁻¹) • ∑ i : Fin n, (irrepMatrix μ (X i))ᴴ := by rfl

/-- Matrix entry of the empirical generalized Fourier coefficient. -/
@[simp]
theorem empiricalFourierCoeff_apply {n : ℕ} (X : Fin n → G) (μ : TauCeti.IrrepClass ℂ G)
    (a b : Fin μ.model.dim) :
    empiricalFourierCoeff X μ a b = (n : ℂ)⁻¹ * ∑ i : Fin n, (irrepMatrix μ (X i))ᴴ a b := by
  simp only [empiricalFourierCoeff_def, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]

variable [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- Generalized Fourier coefficient `p̂(μ) = ∫_G p(g) ρ_μ(g)ᴴ dg` of an `L²` function on `G`. -/
noncomputable def fourierCoeff (p : Lp ℂ 2 (TauCeti.haarProb G)) (μ : TauCeti.IrrepClass ℂ G) :
    Matrix (Fin μ.model.dim) (Fin μ.model.dim) ℂ :=
  Matrix.of fun a b ↦ ∫ g, p g * (irrepMatrix μ g)ᴴ a b ∂TauCeti.haarProb G

/-- Definitional expansion of `fourierCoeff`. -/
theorem fourierCoeff_def (p : Lp ℂ 2 (TauCeti.haarProb G)) (μ : TauCeti.IrrepClass ℂ G) :
    fourierCoeff p μ =
      Matrix.of fun a b ↦ ∫ g, p g * (irrepMatrix μ g)ᴴ a b ∂TauCeti.haarProb G := by rfl

/-- Matrix entry of the generalized Fourier coefficient `fourierCoeff p μ`. -/
@[simp]
theorem fourierCoeff_apply (p : Lp ℂ 2 (TauCeti.haarProb G)) (μ : TauCeti.IrrepClass ℂ G)
    (a b : Fin μ.model.dim) :
    fourierCoeff p μ a b = ∫ g, p g * (irrepMatrix μ g)ᴴ a b ∂TauCeti.haarProb G := by rfl

/-- Rescaling `fourierCoeff p μ a b` by `√d_μ` produces the exact `TauCeti.peterWeylCoeff` in
the conjugate model skeleton. -/
theorem fourierCoeff_eq_peterWeylCoeff (p : Lp ℂ 2 (TauCeti.haarProb G))
    (μ : TauCeti.IrrepClass ℂ G) (a b : Fin μ.model.dim) :
    (Real.sqrt μ.model.dim : ℂ) * fourierCoeff p μ a b =
      TauCeti.peterWeylCoeff (fun ν : TauCeti.IrrepClass ℂ G ↦ conjIrrepModel ν.model) p
        ⟨μ, a, b⟩ := by
  rw [fourierCoeff_apply, TauCeti.peterWeylCoeff_def, ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)
  have hmc := matrixCoeff_conjIrrepModel_basis μ g a b
  simp only [Matrix.conjTranspose_apply, RCLike.star_def, map_mul, RCLike.conj_ofReal]
  rw [hmc]
  simp only [Algebra.algebraMap_eq_smul_one, Complex.real_smul, mul_one]
  ring

/-- The Fourier coefficient at the trivial representation class is the Haar integral of `p`. -/
theorem fourierCoeff_trivialIrrepClass (p : Lp ℂ 2 (TauCeti.haarProb G))
    (i j : Fin (trivialIrrepClass G).model.dim) :
    fourierCoeff p (trivialIrrepClass G) i j = ∫ g, p g ∂TauCeti.haarProb G := by
  rw [fourierCoeff_apply]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)
  simp only [Matrix.conjTranspose_apply, irrepMatrix_trivialIrrepClass_apply, star_one, mul_one]

/-- Finite-band Peter–Weyl projection `(𝒯_S p)(g) = ∑_{μ ∈ S} d_μ Tr(p̂(μ) ρ_μ(g))` as a
continuous function on `G`. -/
noncomputable def peterWeylProj (S : Finset (TauCeti.IrrepClass ℂ G))
    (p : Lp ℂ 2 (TauCeti.haarProb G)) : C(G, ℂ) where
  toFun g := ∑ μ ∈ S, (μ.model.dim : ℂ) * Matrix.trace (fourierCoeff p μ * irrepMatrix μ g)
  continuous_toFun := by simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]; fun_prop

/-- Pointwise evaluation of the finite-band Peter–Weyl projection. -/
@[simp]
theorem peterWeylProj_apply (S : Finset (TauCeti.IrrepClass ℂ G))
    (p : Lp ℂ 2 (TauCeti.haarProb G)) (g : G) :
    peterWeylProj S p g =
      ∑ μ ∈ S, (μ.model.dim : ℂ) * Matrix.trace (fourierCoeff p μ * irrepMatrix μ g) := by rfl

/-- The finite-band Peter–Weyl projection viewed in `L²(G, haarProb G)`. -/
noncomputable def peterWeylProjLp (S : Finset (TauCeti.IrrepClass ℂ G))
    (p : Lp ℂ 2 (TauCeti.haarProb G)) : Lp ℂ 2 (TauCeti.haarProb G) :=
  ContinuousMap.toLp 2 (TauCeti.haarProb G) ℂ (peterWeylProj S p)

/-- Definitional expansion of `peterWeylProjLp`. -/
theorem peterWeylProjLp_def (S : Finset (TauCeti.IrrepClass ℂ G))
    (p : Lp ℂ 2 (TauCeti.haarProb G)) :
    peterWeylProjLp S p = ContinuousMap.toLp 2 (TauCeti.haarProb G) ℂ (peterWeylProj S p) := by rfl

/-- `peterWeylProjLp S p` is the exact finite orthogonal expansion of `p` along the conjugate
Peter–Weyl Hilbert basis indexed by `S`. -/
theorem peterWeylProjLp_eq_sum_peterWeylFamily (S : Finset (TauCeti.IrrepClass ℂ G))
    (p : Lp ℂ 2 (TauCeti.haarProb G)) :
    peterWeylProjLp S p =
      ∑ μ ∈ S, ∑ ab : Fin μ.model.dim × Fin μ.model.dim,
        TauCeti.peterWeylCoeff (fun ν : TauCeti.IrrepClass ℂ G ↦ conjIrrepModel ν.model) p
          ⟨μ, ab⟩ •
          TauCeti.peterWeylFamily (fun ν : TauCeti.IrrepClass ℂ G ↦ conjIrrepModel ν.model)
            ⟨μ, ab⟩ := by
  rw [peterWeylProjLp_def]; simp_rw [TauCeti.peterWeylFamily_eq_toLp, ← map_smul, ← map_sum]
  congr 1; ext g
  simp only [peterWeylProj_apply, ContinuousMap.coe_sum, ContinuousMap.coe_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [Fintype.sum_prod_type]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  rw [← fourierCoeff_eq_peterWeylCoeff p μ a b, matrixCoeff_conjIrrepModel_basis μ g a b]
  have hsqrt : (Real.sqrt μ.model.dim : ℂ) * (Real.sqrt μ.model.dim : ℂ) = (μ.model.dim : ℂ) := by
    norm_cast; exact Real.mul_self_sqrt (Nat.cast_nonneg _)
  calc (μ.model.dim : ℂ) * (fourierCoeff p μ a b * irrepMatrix μ g b a)
      = ((Real.sqrt μ.model.dim : ℂ) * (Real.sqrt μ.model.dim : ℂ)) *
          (fourierCoeff p μ a b * irrepMatrix μ g b a) := by rw [hsqrt]
    _ = (Real.sqrt μ.model.dim : ℂ) * fourierCoeff p μ a b *
          ((Real.sqrt μ.model.dim : ℂ) * irrepMatrix μ g b a) := by ring

end FourierStats

/-! ### Finite-band harmonic exponential family -/

section HarmonicFamily

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- Natural parameter space of the finite-band harmonic exponential family supported on `S`. -/
abbrev HarmonicParam (S : Finset (TauCeti.IrrepClass ℂ G)) :=
  (μ : S) → Matrix (Fin μ.1.model.dim) (Fin μ.1.model.dim) ℂ

/-- The finite-band harmonic energy function
`E_θ(g) = ∑_{μ ∈ S} d_μ Re Tr(θ_μᴴ ρ_μ(g))` as a continuous real-valued function on `G`. -/
noncomputable def harmonicEnergy (S : Finset (TauCeti.IrrepClass ℂ G))
    (θ : HarmonicParam S) : C(G, ℝ) where
  toFun g := ∑ μ ∈ S.attach, (μ.1.model.dim : ℝ) * (Matrix.trace ((θ μ)ᴴ * irrepMatrix μ.1 g)).re
  continuous_toFun := by simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]; fun_prop

/-- Pointwise evaluation of the finite-band harmonic energy function. -/
@[simp]
theorem harmonicEnergy_apply (S : Finset (TauCeti.IrrepClass ℂ G))
    (θ : HarmonicParam S) (g : G) :
    harmonicEnergy S θ g =
      ∑ μ ∈ S.attach, (μ.1.model.dim : ℝ) * (Matrix.trace ((θ μ)ᴴ * irrepMatrix μ.1 g)).re := by rfl

/-- Finite-band harmonic sufficient statistic `T_S(x) = (∑ᵢ ρ_μ(xᵢ)ᴴ)_{μ ∈ S}` for `n` samples. -/
noncomputable def harmonicSufficientStat (S : Finset (TauCeti.IrrepClass ℂ G)) (n : ℕ)
    (x : Fin n → G) : HarmonicParam S :=
  fun μ ↦ ∑ i : Fin n, (irrepMatrix μ.1 (x i))ᴴ

/-- Definitional expansion of `harmonicSufficientStat`. -/
theorem harmonicSufficientStat_def (S : Finset (TauCeti.IrrepClass ℂ G)) (n : ℕ)
    (x : Fin n → G) :
    harmonicSufficientStat S n x = fun μ ↦ ∑ i : Fin n, (irrepMatrix μ.1 (x i))ᴴ := by rfl

/-- Coordinate evaluation of the finite-band harmonic sufficient statistic. -/
@[simp]
theorem harmonicSufficientStat_apply (S : Finset (TauCeti.IrrepClass ℂ G)) (n : ℕ)
    (x : Fin n → G) (μ : S) :
    harmonicSufficientStat S n x μ = ∑ i : Fin n, (irrepMatrix μ.1 (x i))ᴴ := by rfl

/-- Sample sum of the harmonic energy expressed through `harmonicSufficientStat`. -/
theorem sum_harmonicEnergy_eq (S : Finset (TauCeti.IrrepClass ℂ G)) (n : ℕ)
    (θ : HarmonicParam S) (x : Fin n → G) :
    ∑ i : Fin n, harmonicEnergy S θ (x i) =
      ∑ μ ∈ S.attach,
        (μ.1.model.dim : ℝ) * (Matrix.trace ((θ μ)ᴴ * (harmonicSufficientStat S n x μ)ᴴ)).re := by
  simp_rw [harmonicEnergy_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [← Finset.mul_sum, harmonicSufficientStat_apply, Matrix.conjTranspose_sum]
  simp only [Matrix.conjTranspose_conjTranspose, Finset.mul_sum, Matrix.trace_sum,
    Complex.re_sum]

/-- The finite-band harmonic sufficient statistic is continuous in the sample tuple. -/
theorem continuous_harmonicSufficientStat (S : Finset (TauCeti.IrrepClass ℂ G)) (n : ℕ) :
    Continuous (harmonicSufficientStat S n) := by
  refine continuous_pi fun μ ↦ continuous_pi fun a ↦ continuous_pi fun b ↦ ?_
  simp only [harmonicSufficientStat_apply, Matrix.sum_apply, Matrix.conjTranspose_apply]
  fun_prop

/-- The finite-band harmonic sufficient statistic is measurable in the sample tuple. -/
theorem measurable_harmonicSufficientStat [MeasurableSpace G] [BorelSpace G]
    (S : Finset (TauCeti.IrrepClass ℂ G)) (n : ℕ) :
    Measurable (harmonicSufficientStat S n) := by
  refine Measurable.of_eval fun μ ↦ Measurable.of_eval_matrix _ fun a b ↦ ?_
  simp only [harmonicSufficientStat_apply, Matrix.sum_apply, Matrix.conjTranspose_apply]
  refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
  exact continuous_star.measurable.comp
    ((continuous_irrepMatrix_entry μ.1 b a).measurable.comp (measurable_pi_apply i))

/-- For nonzero sample size `n`, the sufficient statistic equals `n` times the empirical Fourier
coefficient at every frequency `μ ∈ S`. -/
theorem harmonicSufficientStat_eq_smul_empirical (S : Finset (TauCeti.IrrepClass ℂ G))
    {n : ℕ} (hn : n ≠ 0) (x : Fin n → G) (μ : S) :
    harmonicSufficientStat S n x μ = (n : ℂ) • empiricalFourierCoeff x μ.1 := by
  rw [harmonicSufficientStat_apply, empiricalFourierCoeff_def, smul_smul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn), one_smul]

variable [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- The partition function `Z(θ) = ∫_G exp(E_θ(g)) dg` of the finite-band harmonic exponential
family. -/
noncomputable def partitionFunction (S : Finset (TauCeti.IrrepClass ℂ G)) (θ : HarmonicParam S) :
    ℝ := ∫ g, Real.exp (harmonicEnergy S θ g) ∂TauCeti.haarProb G

/-- Definitional expansion of `partitionFunction`. -/
theorem partitionFunction_def (S : Finset (TauCeti.IrrepClass ℂ G)) (θ : HarmonicParam S) :
    partitionFunction S θ = ∫ g, Real.exp (harmonicEnergy S θ g) ∂TauCeti.haarProb G := by rfl

/-- The partition function `partitionFunction S θ` is strictly positive. -/
theorem partitionFunction_pos (S : Finset (TauCeti.IrrepClass ℂ G)) (θ : HarmonicParam S) :
    0 < partitionFunction S θ := by
  rw [partitionFunction_def]
  have hcont : Continuous fun g : G ↦ Real.exp (harmonicEnergy S θ g) :=
    Real.continuous_exp.comp (harmonicEnergy S θ).continuous
  obtain ⟨g₀, -, hg₀⟩ := isCompact_univ.exists_isMinOn ⟨(1 : G), Set.mem_univ _⟩ hcont.continuousOn
  have hle : ∀ g : G, Real.exp (harmonicEnergy S θ g₀) ≤ Real.exp (harmonicEnergy S θ g) :=
    fun g ↦ hg₀ (Set.mem_univ g)
  have hint : Integrable (fun g : G ↦ Real.exp (harmonicEnergy S θ g)) (TauCeti.haarProb G) :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hconst : ∫ _g : G, Real.exp (harmonicEnergy S θ g₀) ∂TauCeti.haarProb G =
      Real.exp (harmonicEnergy S θ g₀) := by simp
  calc
    0 < Real.exp (harmonicEnergy S θ g₀) := Real.exp_pos _
    _ = ∫ _g : G, Real.exp (harmonicEnergy S θ g₀) ∂TauCeti.haarProb G := hconst.symm
    _ ≤ ∫ g : G, Real.exp (harmonicEnergy S θ g) ∂TauCeti.haarProb G :=
      MeasureTheory.integral_mono (integrable_const _) hint hle

/-- The log-partition function `A(θ) = log Z(θ)` of the finite-band harmonic exponential family. -/
noncomputable def logPartition (S : Finset (TauCeti.IrrepClass ℂ G)) (θ : HarmonicParam S) : ℝ :=
  Real.log (partitionFunction S θ)

/-- Definitional expansion of `logPartition`. -/
theorem logPartition_def (S : Finset (TauCeti.IrrepClass ℂ G)) (θ : HarmonicParam S) :
    logPartition S θ = Real.log (partitionFunction S θ) := by rfl

/-- Exponentiating `logPartition S θ` recovers `partitionFunction S θ`. -/
@[simp]
theorem exp_logPartition (S : Finset (TauCeti.IrrepClass ℂ G)) (θ : HarmonicParam S) :
    Real.exp (logPartition S θ) = partitionFunction S θ :=
  Real.exp_log (partitionFunction_pos S θ)

/-- The density `p_θ(g) = exp(E_θ(g) - A(θ))` of the finite-band harmonic exponential family. -/
noncomputable def harmonicDensity (S : Finset (TauCeti.IrrepClass ℂ G))
    (θ : HarmonicParam S) (g : G) : ℝ :=
  Real.exp (harmonicEnergy S θ g - logPartition S θ)

/-- Definitional expansion of `harmonicDensity`. -/
theorem harmonicDensity_def (S : Finset (TauCeti.IrrepClass ℂ G)) (θ : HarmonicParam S) (g : G) :
    harmonicDensity S θ g = Real.exp (harmonicEnergy S θ g - logPartition S θ) := by rfl

/-- The harmonic density is strictly positive at every point of `G`. -/
theorem harmonicDensity_pos (S : Finset (TauCeti.IrrepClass ℂ G)) (θ : HarmonicParam S) (g : G) :
    0 < harmonicDensity S θ g := Real.exp_pos _

/-- The harmonic density is nonnegative at every point of `G`. -/
theorem harmonicDensity_nonneg (S : Finset (TauCeti.IrrepClass ℂ G))
    (θ : HarmonicParam S) (g : G) : 0 ≤ harmonicDensity S θ g :=
  (harmonicDensity_pos S θ g).le

/-- The harmonic density is continuous on `G`. -/
@[fun_prop]
theorem continuous_harmonicDensity (S : Finset (TauCeti.IrrepClass ℂ G)) (θ : HarmonicParam S) :
    Continuous (harmonicDensity S θ) :=
  Real.continuous_exp.comp ((harmonicEnergy S θ).continuous.sub continuous_const)

/-- The harmonic density is Borel measurable on `G`. -/
theorem measurable_harmonicDensity (S : Finset (TauCeti.IrrepClass ℂ G)) (θ : HarmonicParam S) :
    Measurable (harmonicDensity S θ) := (continuous_harmonicDensity S θ).measurable

/-- The harmonic density integrates to `1` with respect to normalized Haar measure on `G`. -/
theorem integral_harmonicDensity_eq_one (S : Finset (TauCeti.IrrepClass ℂ G))
    (θ : HarmonicParam S) : ∫ g, harmonicDensity S θ g ∂TauCeti.haarProb G = 1 := by
  have hrew : (fun g ↦ harmonicDensity S θ g) =
      fun g ↦ Real.exp (harmonicEnergy S θ g) / partitionFunction S θ := by
    funext g; rw [harmonicDensity_def, Real.exp_sub, exp_logPartition]
  rw [hrew, MeasureTheory.integral_div, ← partitionFunction_def,
    div_self (partitionFunction_pos S θ).ne']

/-- The Lebesgue integral of `ENNReal.ofReal ∘ harmonicDensity S θ` against normalized Haar
measure equals `1`. -/
theorem lintegral_ofReal_harmonicDensity_eq_one (S : Finset (TauCeti.IrrepClass ℂ G))
    (θ : HarmonicParam S) :
    ∫⁻ g, ENNReal.ofReal (harmonicDensity S θ g) ∂TauCeti.haarProb G = 1 := by
  have hint : Integrable (harmonicDensity S θ) (TauCeti.haarProb G) :=
    (continuous_harmonicDensity S θ).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall (harmonicDensity_nonneg S θ)),
    integral_harmonicDensity_eq_one, ENNReal.ofReal_one]

/-- The probability measure on `G` with density `harmonicDensity S θ` relative to Haar measure. -/
noncomputable def harmonicMeasure (S : Finset (TauCeti.IrrepClass ℂ G)) (θ : HarmonicParam S) :
    Measure G := (TauCeti.haarProb G).withDensity fun g ↦ ENNReal.ofReal (harmonicDensity S θ g)

/-- Definitional expansion of `harmonicMeasure`. -/
theorem harmonicMeasure_def (S : Finset (TauCeti.IrrepClass ℂ G)) (θ : HarmonicParam S) :
    harmonicMeasure S θ =
      (TauCeti.haarProb G).withDensity fun g ↦ ENNReal.ofReal (harmonicDensity S θ g) := by rfl

/-- `harmonicMeasure S θ` is a probability measure on `G`. -/
instance isProbabilityMeasure_harmonicMeasure (S : Finset (TauCeti.IrrepClass ℂ G))
    (θ : HarmonicParam S) : IsProbabilityMeasure (harmonicMeasure S θ) where
  measure_univ := by
    rw [harmonicMeasure_def, MeasureTheory.withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ, lintegral_ofReal_harmonicDensity_eq_one]

/-- The joint density `∏ᵢ p_θ(xᵢ)` of `n` i.i.d. observations from the harmonic family. -/
noncomputable def harmonicJointDensity (S : Finset (TauCeti.IrrepClass ℂ G)) (n : ℕ)
    (θ : HarmonicParam S) (x : Fin n → G) : ℝ := ∏ i : Fin n, harmonicDensity S θ (x i)

/-- Definitional expansion of `harmonicJointDensity`. -/
theorem harmonicJointDensity_def (S : Finset (TauCeti.IrrepClass ℂ G)) (n : ℕ)
    (θ : HarmonicParam S) (x : Fin n → G) :
    harmonicJointDensity S n θ x = ∏ i : Fin n, harmonicDensity S θ (x i) := by rfl

/-- The joint harmonic density is strictly positive at every sample tuple. -/
theorem harmonicJointDensity_pos (S : Finset (TauCeti.IrrepClass ℂ G)) (n : ℕ)
    (θ : HarmonicParam S) (x : Fin n → G) : 0 < harmonicJointDensity S n θ x :=
  Finset.prod_pos fun i _ ↦ harmonicDensity_pos S θ (x i)

/-- The joint harmonic density is nonnegative at every sample tuple. -/
theorem harmonicJointDensity_nonneg (S : Finset (TauCeti.IrrepClass ℂ G)) (n : ℕ)
    (θ : HarmonicParam S) (x : Fin n → G) : 0 ≤ harmonicJointDensity S n θ x :=
  (harmonicJointDensity_pos S n θ x).le

/-- The joint harmonic density is continuous on `Fin n → G`. -/
theorem continuous_harmonicJointDensity (S : Finset (TauCeti.IrrepClass ℂ G)) (n : ℕ)
    (θ : HarmonicParam S) : Continuous (harmonicJointDensity S n θ) := by
  rw [funext (harmonicJointDensity_def S n θ)]; fun_prop

/-- The joint harmonic density is Borel measurable on `Fin n → G`. -/
theorem measurable_harmonicJointDensity (S : Finset (TauCeti.IrrepClass ℂ G)) (n : ℕ)
    (θ : HarmonicParam S) : Measurable (harmonicJointDensity S n θ) := by
  rw [funext (harmonicJointDensity_def S n θ)]
  exact Finset.measurable_prod Finset.univ fun i _ ↦
    (measurable_harmonicDensity S θ).comp (measurable_pi_apply i)

/-- The joint law of `n` i.i.d. observations from `harmonicMeasure S θ`. -/
noncomputable def harmonicJointMeasure (S : Finset (TauCeti.IrrepClass ℂ G)) (n : ℕ)
    (θ : HarmonicParam S) : Measure (Fin n → G) := Measure.pi fun _ : Fin n ↦ harmonicMeasure S θ

/-- Definitional expansion of `harmonicJointMeasure`. -/
theorem harmonicJointMeasure_def (S : Finset (TauCeti.IrrepClass ℂ G)) (n : ℕ)
    (θ : HarmonicParam S) :
    harmonicJointMeasure S n θ = Measure.pi fun _ : Fin n ↦ harmonicMeasure S θ := by rfl

/-- `harmonicJointMeasure S n θ` is a probability measure on `Fin n → G`. -/
instance isProbabilityMeasure_harmonicJointMeasure (S : Finset (TauCeti.IrrepClass ℂ G))
    (n : ℕ) (θ : HarmonicParam S) : IsProbabilityMeasure (harmonicJointMeasure S n θ) := by
  rw [harmonicJointMeasure_def]; infer_instance

/-- The joint measure equals the product Haar measure weighted by `harmonicJointDensity S n θ`. -/
theorem harmonicJointMeasure_eq_withDensity (S : Finset (TauCeti.IrrepClass ℂ G)) (n : ℕ)
    (θ : HarmonicParam S) :
    harmonicJointMeasure S n θ =
      (Measure.pi fun _ : Fin n ↦ TauCeti.haarProb G).withDensity
        fun x ↦ ENNReal.ofReal (harmonicJointDensity S n θ x) := by
  have : ∀ _ : Fin n, SigmaFinite ((TauCeti.haarProb G).withDensity
      fun g ↦ ENNReal.ofReal (harmonicDensity S θ g)) := fun _ ↦ by
    rw [← harmonicMeasure_def]; infer_instance
  rw [harmonicJointMeasure_def]; simp_rw [harmonicMeasure_def]
  rw [TauCeti.pi_withDensity (f := fun _ g ↦ ENNReal.ofReal (harmonicDensity S θ g))
    (fun _ : Fin n ↦ TauCeti.haarProb G) (fun _ ↦ (measurable_harmonicDensity S θ).ennreal_ofReal)]
  congr 1; funext x
  rw [harmonicJointDensity_def,
    ENNReal.ofReal_prod_of_nonneg fun i _ ↦ harmonicDensity_nonneg S θ (x i)]

end HarmonicFamily

end Papers.arxiv_2606_07346
