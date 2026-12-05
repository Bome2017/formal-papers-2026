module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Kulpe, Giulio Malavolta, Simon
   Schmidt, Michael Walter, "The Grothendieck Game and Self-Testing Continuous Groups",
   arXiv:2610.06755 (v1), https://arxiv.org/abs/2610.06755. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Papers.arxiv_2610_06755.StateSeminorm
public import TauCeti.RepresentationTheory.Compact.IsotypicBlock.Basic

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.RepresentationTheory.Compact.Finite

/-!
# Effective Gowers–Hatami Theorem for Compact Groups

This module formalizes Section 6 (Effective Gowers–Hatami Theorem for Compact Groups) of Kulpe,
Malavolta, Schmidt, and Walter, *The Grothendieck Game and Self-Testing Continuous Groups*
(arXiv:2610.06755v1), under standard Lean axioms.

The general rounding theorem (`thm_gowers_hatami`) embeds a finite-dimensional Hilbert space
`ℋ = EuclideanSpace ℂ dH` isometrically into the Hilbert space `L²(G, ℋ)` with respect to the
normalized Haar probability measure `TauCeti.haarProb G` on any compact topological group `G`,
intertwining an approximate unitary representation `f : G → U(ℋ)` with the right regular action
`R(h)` on `L²(G, ℋ)` with exact state-dependent seminorm defect.

The irreducible-representation extraction theorem (`thm_gowers_hatami_irrep`) uses the Peter–Weyl
isotypic block decomposition (`TauCeti.peterWeylBlock`, `TauCeti.peterWeylBlockAveraging`,
`TauCeti.peterWeylBlockOrthonormalBasis`) to show that when `f` satisfies the character projection
condition `d_λ 𝔼_{h ∈ G} conj(χ_λ(h)) f(g h) = f(g)`, the image of `V` lies in the `λ`-isotypic
subspace and the Fourier-restricted explicit matrix `V_λ` is an exact finite-dimensional isometry
satisfying the same state-dependent seminorm defect identity. We also provide matrix-representation
and finite-group specializations (`thm_gowers_hatami_matrix_irrep`, `thm_gowers_hatami_irrep_fin`).

## Main declarations

* `Papers.arxiv_2610_06755.memLp_ghEmbedFun`, `Papers.arxiv_2610_06755.ghEmbed`: the
  Gowers–Hatami isometric embedding
  `V : EuclideanSpace ℂ dH →L[ℂ] Lp (EuclideanSpace ℂ dH) 2 (TauCeti.haarProb G)` sending
  `ψ ↦ (g ↦ f(g) ψ)`.
* `Papers.arxiv_2610_06755.ghRightAct`: the unitary right regular action
  `(R(h) φ)(g) = φ(g h)` on `Lp (EuclideanSpace ℂ dH) 2 (TauCeti.haarProb G)`.
* `Papers.arxiv_2610_06755.ghEmbed_isometry`, `Papers.arxiv_2610_06755.thm_gowers_hatami`:
  Theorem 6.1.
* `Papers.arxiv_2610_06755.irrepModelMatrix`, `Papers.arxiv_2610_06755.conjIrrepModel`,
  `Papers.arxiv_2610_06755.ghCoord`, `Papers.arxiv_2610_06755.ghFourierMap`:
  the matrix realization of a `TauCeti.IrrepModel ℂ G`, its conjugate model, coordinate projections
  from `L²(G, ℋ)` to `L²(G)`, and the Peter–Weyl Fourier projection onto the `λ`-isotypic block.
* `Papers.arxiv_2610_06755.ghIrrepIsometry`,
  `Papers.arxiv_2610_06755.ghEmbed_coord_mem_peterWeylBlock`,
  `Papers.arxiv_2610_06755.ghIrrepIsometry_isComplexIsometry`,
  `Papers.arxiv_2610_06755.thm_gowers_hatami_irrep`: Theorem 6.2.
* `Papers.arxiv_2610_06755.matrixRepresentation`,
  `Papers.arxiv_2610_06755.ghMatrixIrrepIsometry`,
  `Papers.arxiv_2610_06755.ghMatrixIrrepIsometry_isComplexIsometry`,
  `Papers.arxiv_2610_06755.thm_gowers_hatami_matrix_irrep`: compact-group specialization for
  continuous unitary irreducible matrix homomorphisms on an arbitrary finite index type `dRep`.
* `Papers.arxiv_2610_06755.ghIrrepIsometryFin`,
  `Papers.arxiv_2610_06755.ghIrrepIsometryFin_isComplexIsometry`,
  `Papers.arxiv_2610_06755.thm_gowers_hatami_irrep_fin`: finite-group specialization with
  explicit uniform group averages.

## Source correspondence

* `main.tex`:
  - Section 6, Theorem 6.1 (, lines 590–609) ↔ `ghEmbed`, `ghRightAct`,
    `ghEmbed_isometry`, `thm_gowers_hatami`.
  - Section 6, Theorem 6.2 (, lines 632–664) ↔ `irrepModelMatrix`,
    `ghFourierMap`, `ghEmbed_coord_mem_peterWeylBlock`, `ghIrrepIsometry`,
    `ghIrrepIsometry_isComplexIsometry`, `thm_gowers_hatami_irrep`,
    `ghMatrixIrrepIsometry_isComplexIsometry`, `thm_gowers_hatami_matrix_irrep`,
    `ghIrrepIsometryFin_isComplexIsometry`, `thm_gowers_hatami_irrep_fin`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal InnerProductSpace Kronecker

namespace Papers.arxiv_2610_06755

/-! ### Unitary matrix helpers -/

section UnitaryHelpers

private lemma toEuclideanLin_mul_apply {d₁ d₂ d₃ : Type*} [Fintype d₂] [Fintype d₃]
    [DecidableEq d₂] [DecidableEq d₃]
    (A : Matrix d₁ d₂ ℂ) (B : Matrix d₂ d₃ ℂ) (ψ : EuclideanSpace ℂ d₃) :
    Matrix.toEuclideanLin (A * B) ψ = Matrix.toEuclideanLin A (Matrix.toEuclideanLin B ψ) := by
  ext i; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

private lemma toEuclideanLin_sub_apply {d₁ d₂ : Type*} [Fintype d₂] [DecidableEq d₂]
    (A B : Matrix d₁ d₂ ℂ) (ψ : EuclideanSpace ℂ d₂) :
    Matrix.toEuclideanLin (A - B) ψ =
      Matrix.toEuclideanLin A ψ - Matrix.toEuclideanLin B ψ := by
  ext i; simp [Matrix.toLpLin_apply]

private lemma inner_toEuclideanLin_unitary {dH : Type*} [Fintype dH] [DecidableEq dH]
    {U : Matrix dH dH ℂ} (hU : U ∈ Matrix.unitaryGroup dH ℂ)
    (ψ₁ ψ₂ : EuclideanSpace ℂ dH) :
    ⟪Matrix.toEuclideanLin U ψ₁, Matrix.toEuclideanLin U ψ₂⟫_ℂ = ⟪ψ₁, ψ₂⟫_ℂ := by
  have hUU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct_comm, dotProduct_comm ψ₂.ofLp]
  simp only [Matrix.toLpLin_apply, Matrix.star_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_vecMul, hUU, Matrix.vecMul_one]

private lemma norm_toEuclideanLin_unitary {dH : Type*} [Fintype dH] [DecidableEq dH]
    {U : Matrix dH dH ℂ} (hU : U ∈ Matrix.unitaryGroup dH ℂ) (ψ : EuclideanSpace ℂ dH) :
    ‖Matrix.toEuclideanLin U ψ‖ = ‖ψ‖ := by
  have hsq : (‖Matrix.toEuclideanLin U ψ‖ : ℂ) ^ 2 = (‖ψ‖ : ℂ) ^ 2 := by
    simpa using inner_toEuclideanLin_unitary hU ψ ψ
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by exact_mod_cast hsq)

private lemma measurable_toEuclideanLin_apply {G dH : Type*} [MeasurableSpace G]
    [Fintype dH] [DecidableEq dH]
    {f : G → Matrix dH dH ℂ} (hf : Measurable f) (ψ : EuclideanSpace ℂ dH) :
    Measurable (fun g : G ↦ Matrix.toEuclideanLin (f g) ψ) := by
  have hcoord : Measurable (fun g : G ↦ fun k : dH ↦ ∑ j : dH, f g k j * ψ.ofLp j) :=
    Measurable.of_eval fun k ↦ Finset.measurable_sum Finset.univ fun j _ ↦
      (hf.eval_matrix (i := k) (j := j)).mul measurable_const
  have heq : (fun g : G ↦ Matrix.toEuclideanLin (f g) ψ) =
      (EuclideanSpace.equiv dH ℂ).symm ∘ (fun g k ↦ ∑ j : dH, f g k j * ψ.ofLp j) := by
    ext g k; simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  rw [heq]; exact (EuclideanSpace.equiv dH ℂ).symm.continuous.measurable.comp hcoord

end UnitaryHelpers

/-! ### Section 6, Theorem 6.1: Effective Gowers–Hatami theorem -/

section TheoremGH

variable {G dH : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [Fintype dH] [DecidableEq dH]

/-- For a measurable unitary-valued function `f : G → U(ℋ)` and any vector `ψ : ℋ`, the orbit
`g ↦ f(g) ψ` lies in `L²(G, ℋ)`. -/
theorem memLp_ghEmbedFun (f : G → Matrix dH dH ℂ) (hf_meas : Measurable f)
    (hf_unitary : ∀ g, f g ∈ Matrix.unitaryGroup dH ℂ) (ψ : EuclideanSpace ℂ dH) :
    MemLp (fun g : G ↦ Matrix.toEuclideanLin (f g) ψ) 2 (TauCeti.haarProb G) :=
  MemLp.of_bound (measurable_toEuclideanLin_apply hf_meas ψ).aestronglyMeasurable ‖ψ‖
    (ae_of_all _ fun g ↦ by rw [norm_toEuclideanLin_unitary (hf_unitary g)])

private lemma inner_ghEmbedFun (f : G → Matrix dH dH ℂ) (hf_meas : Measurable f)
    (hf_unitary : ∀ g, f g ∈ Matrix.unitaryGroup dH ℂ) (ψ₁ ψ₂ : EuclideanSpace ℂ dH) :
    ⟪(memLp_ghEmbedFun f hf_meas hf_unitary ψ₁).toLp _,
      (memLp_ghEmbedFun f hf_meas hf_unitary ψ₂).toLp _⟫_ℂ = ⟪ψ₁, ψ₂⟫_ℂ := by
  rw [L2.inner_def]
  have hae : (fun g : G ↦
      ⟪(memLp_ghEmbedFun f hf_meas hf_unitary ψ₁).toLp _ g,
        (memLp_ghEmbedFun f hf_meas hf_unitary ψ₂).toLp _ g⟫_ℂ) =ᵐ[TauCeti.haarProb G]
      fun _ ↦ ⟪ψ₁, ψ₂⟫_ℂ := by
    filter_upwards [(memLp_ghEmbedFun f hf_meas hf_unitary ψ₁).coeFn_toLp,
      (memLp_ghEmbedFun f hf_meas hf_unitary ψ₂).coeFn_toLp] with g h₁ h₂
    rw [h₁, h₂, inner_toEuclideanLin_unitary (hf_unitary g)]
  rw [integral_congr_ae hae, integral_const]
  simp

/-- The Gowers–Hatami isometric embedding
`V : EuclideanSpace ℂ dH →L[ℂ] Lp (EuclideanSpace ℂ dH) 2 (TauCeti.haarProb G)` sending
`ψ ↦ (g ↦ f(g) ψ)` for a measurable unitary-valued function `f : G → U(ℋ)`. -/
noncomputable def ghEmbed (f : G → Matrix dH dH ℂ) (hf_meas : Measurable f)
    (hf_unitary : ∀ g, f g ∈ Matrix.unitaryGroup dH ℂ) :
    EuclideanSpace ℂ dH →L[ℂ] Lp (EuclideanSpace ℂ dH) 2 (TauCeti.haarProb G) :=
  LinearMap.mkContinuous
    { toFun := fun ψ ↦ (memLp_ghEmbedFun f hf_meas hf_unitary ψ).toLp _
      map_add' := fun ψ₁ ψ₂ ↦ by
        apply Lp.ext
        filter_upwards [(memLp_ghEmbedFun f hf_meas hf_unitary (ψ₁ + ψ₂)).coeFn_toLp,
          Lp.coeFn_add ((memLp_ghEmbedFun f hf_meas hf_unitary ψ₁).toLp _)
            ((memLp_ghEmbedFun f hf_meas hf_unitary ψ₂).toLp _),
          (memLp_ghEmbedFun f hf_meas hf_unitary ψ₁).coeFn_toLp,
          (memLp_ghEmbedFun f hf_meas hf_unitary ψ₂).coeFn_toLp] with g h12 hadd h1 h2
        rw [h12, hadd, Pi.add_apply, h1, h2, map_add]
      map_smul' := fun c ψ ↦ by
        apply Lp.ext
        filter_upwards [(memLp_ghEmbedFun f hf_meas hf_unitary (c • ψ)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_ghEmbedFun f hf_meas hf_unitary ψ).toLp _),
          (memLp_ghEmbedFun f hf_meas hf_unitary ψ).coeFn_toLp] with g hc hsmul hψ
        rw [hc, RingHom.id_apply, hsmul, Pi.smul_apply, hψ, map_smul] }
    1
    (fun ψ ↦ by
      have hsq : (‖(memLp_ghEmbedFun f hf_meas hf_unitary ψ).toLp _‖ : ℂ) ^ 2 = (‖ψ‖ : ℂ) ^ 2 := by
        simpa using inner_ghEmbedFun f hf_meas hf_unitary ψ ψ
      have hnorm : ‖(memLp_ghEmbedFun f hf_meas hf_unitary ψ).toLp _‖ = ‖ψ‖ :=
        (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by exact_mod_cast hsq)
      simp [hnorm])

/-- Almost-everywhere evaluation of the Gowers–Hatami embedding `ghEmbed`. -/
theorem coeFn_ghEmbed (f : G → Matrix dH dH ℂ) (hf_meas : Measurable f)
    (hf_unitary : ∀ g, f g ∈ Matrix.unitaryGroup dH ℂ) (ψ : EuclideanSpace ℂ dH) :
    ghEmbed f hf_meas hf_unitary ψ =ᵐ[TauCeti.haarProb G]
      fun g ↦ Matrix.toEuclideanLin (f g) ψ :=
  (memLp_ghEmbedFun f hf_meas hf_unitary ψ).coeFn_toLp

/-- The Gowers–Hatami embedding `ghEmbed` preserves inner products. -/
theorem ghEmbed_inner (f : G → Matrix dH dH ℂ) (hf_meas : Measurable f)
    (hf_unitary : ∀ g, f g ∈ Matrix.unitaryGroup dH ℂ) (ψ₁ ψ₂ : EuclideanSpace ℂ dH) :
    ⟪ghEmbed f hf_meas hf_unitary ψ₁, ghEmbed f hf_meas hf_unitary ψ₂⟫_ℂ = ⟪ψ₁, ψ₂⟫_ℂ :=
  inner_ghEmbedFun f hf_meas hf_unitary ψ₁ ψ₂

/-- The Gowers–Hatami embedding `ghEmbed` preserves norms. -/
theorem ghEmbed_norm (f : G → Matrix dH dH ℂ) (hf_meas : Measurable f)
    (hf_unitary : ∀ g, f g ∈ Matrix.unitaryGroup dH ℂ) (ψ : EuclideanSpace ℂ dH) :
    ‖ghEmbed f hf_meas hf_unitary ψ‖ = ‖ψ‖ := by
  have hsq : (‖ghEmbed f hf_meas hf_unitary ψ‖ : ℂ) ^ 2 = (‖ψ‖ : ℂ) ^ 2 := by
    simpa using ghEmbed_inner f hf_meas hf_unitary ψ ψ
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by exact_mod_cast hsq)

/-- The Gowers–Hatami embedding `ghEmbed` is an isometry. -/
theorem ghEmbed_isometry (f : G → Matrix dH dH ℂ) (hf_meas : Measurable f)
    (hf_unitary : ∀ g, f g ∈ Matrix.unitaryGroup dH ℂ) :
    Isometry (ghEmbed f hf_meas hf_unitary) :=
  (AddMonoidHomClass.isometry_iff_norm (ghEmbed f hf_meas hf_unitary)).mpr
    (ghEmbed_norm f hf_meas hf_unitary)

omit [DecidableEq dH] in
/-- The unitary right regular action `(R(h) φ)(g) = φ(g * h)` on
`Lp (EuclideanSpace ℂ dH) 2 (TauCeti.haarProb G)`. -/
noncomputable def ghRightAct (h : G) :
    Lp (EuclideanSpace ℂ dH) 2 (TauCeti.haarProb G) →L[ℂ]
      Lp (EuclideanSpace ℂ dH) 2 (TauCeti.haarProb G) :=
  (Lp.compMeasurePreservingₗᵢ ℂ (· * h)
    (measurePreserving_mul_right (TauCeti.haarProb G) h)).toContinuousLinearMap

omit [DecidableEq dH] in
/-- Almost-everywhere evaluation of the right regular action `ghRightAct`. -/
theorem coeFn_ghRightAct (h : G) (φ : Lp (EuclideanSpace ℂ dH) 2 (TauCeti.haarProb G)) :
    ghRightAct h φ =ᵐ[TauCeti.haarProb G] fun g ↦ φ (g * h) :=
  Lp.coeFn_compMeasurePreserving φ (measurePreserving_mul_right (TauCeti.haarProb G) h)

omit [DecidableEq dH] in
/-- The right regular action at `1 : G` is the identity operator. -/
@[simp, grind =]
theorem ghRightAct_one :
    ghRightAct (G := G) (dH := dH) 1 = ContinuousLinearMap.id ℂ _ := by
  ext1 φ
  apply Lp.ext
  filter_upwards [coeFn_ghRightAct 1 φ] with g hg
  simpa using hg

omit [DecidableEq dH] in
/-- The right regular action is multiplicative: `R(h₁ * h₂) = R(h₁) ∘ R(h₂)`. -/
theorem ghRightAct_mul (h₁ h₂ : G) :
    ghRightAct (dH := dH) (h₁ * h₂) = (ghRightAct h₁).comp (ghRightAct h₂) := by
  ext1 φ
  have hfun : (fun y : G ↦ y * (h₁ * h₂)) = (fun y : G ↦ y * h₂) ∘ (fun y : G ↦ y * h₁) :=
    funext fun y ↦ (mul_assoc y h₁ h₂).symm
  change Lp.compMeasurePreserving (· * (h₁ * h₂)) _ φ =
    Lp.compMeasurePreserving (· * h₁) _ (Lp.compMeasurePreserving (· * h₂) _ φ)
  simpa only [hfun] using
    Lp.compMeasurePreserving_comp_apply φ (measurePreserving_mul_right (TauCeti.haarProb G) h₂)
      (measurePreserving_mul_right (TauCeti.haarProb G) h₁)

omit [DecidableEq dH] in
/-- The right regular action `ghRightAct h` preserves norms on `L²(G, ℋ)`. -/
theorem ghRightAct_norm (h : G) (φ : Lp (EuclideanSpace ℂ dH) 2 (TauCeti.haarProb G)) :
    ‖ghRightAct h φ‖ = ‖φ‖ :=
  Lp.norm_compMeasurePreserving φ (measurePreserving_mul_right (TauCeti.haarProb G) h)

omit [DecidableEq dH] in
/-- The right regular action `ghRightAct h` preserves inner products on `L²(G, ℋ)`. -/
theorem ghRightAct_inner (h : G) (φ₁ φ₂ : Lp (EuclideanSpace ℂ dH) 2 (TauCeti.haarProb G)) :
    ⟪ghRightAct h φ₁, ghRightAct h φ₂⟫_ℂ = ⟪φ₁, φ₂⟫_ℂ :=
  (Lp.compMeasurePreservingₗᵢ ℂ (· * h)
    (measurePreserving_mul_right (TauCeti.haarProb G) h)).inner_map_map φ₁ φ₂

/-- **Effective Gowers–Hatami Theorem for Compact Groups**: for any compact
topological group `G`, measurable unitary-valued map `f : G → U(ℋ)`, element `h ∈ G`, and matrix
`ρ` on `ℋ`, the Gowers–Hatami embedding `V = ghEmbed f` and right regular action `R(h) = ghRightAct`
satisfy `‖V f(h) - R(h) V‖_ρ^2 = 𝔼_{g ∈ G} ‖f(g) f(h) - f(g h)‖_ρ^2`. -/
theorem thm_gowers_hatami
    (f : G → Matrix dH dH ℂ) (hf_meas : Measurable f)
    (hf_unitary : ∀ g, f g ∈ Matrix.unitaryGroup dH ℂ)
    (h : G) (ρ : Matrix dH dH ℂ) :
    opStateSeminormSq ρ
        ((ghEmbed f hf_meas hf_unitary).comp
            (Matrix.toEuclideanLin (f h)).toContinuousLinearMap -
          (ghRightAct h).comp (ghEmbed f hf_meas hf_unitary)) =
      ∫ g : G, stateSeminormSq ρ (f g * f h - f (g * h)) ∂TauCeti.haarProb G := by
  let D : EuclideanSpace ℂ dH →L[ℂ] Lp (EuclideanSpace ℂ dH) 2 (TauCeti.haarProb G) :=
    (ghEmbed f hf_meas hf_unitary).comp (Matrix.toEuclideanLin (f h)).toContinuousLinearMap -
      (ghRightAct h).comp (ghEmbed f hf_meas hf_unitary)
  let M : G → Matrix dH dH ℂ := fun g ↦ f g * f h - f (g * h)
  have hD_apply (ψ : EuclideanSpace ℂ dH) :
      D ψ = ghEmbed f hf_meas hf_unitary (Matrix.toEuclideanLin (f h) ψ) -
        ghRightAct h (ghEmbed f hf_meas hf_unitary ψ) := rfl
  have hD_ae (ψ : EuclideanSpace ℂ dH) :
      D ψ =ᵐ[TauCeti.haarProb G] fun g ↦ Matrix.toEuclideanLin (M g) ψ := by
    have hcomp :=
      (measurePreserving_mul_right (TauCeti.haarProb G) h).quasiMeasurePreserving.ae_eq_comp
        (coeFn_ghEmbed f hf_meas hf_unitary ψ)
    filter_upwards [Lp.coeFn_sub
        (ghEmbed f hf_meas hf_unitary (Matrix.toEuclideanLin (f h) ψ))
        (ghRightAct h (ghEmbed f hf_meas hf_unitary ψ)),
      coeFn_ghEmbed f hf_meas hf_unitary (Matrix.toEuclideanLin (f h) ψ),
      coeFn_ghRightAct h (ghEmbed f hf_meas hf_unitary ψ), hcomp] with g hsub h1 h2 h3
    dsimp only [Function.comp_def] at h3
    rw [hD_apply ψ, hsub, Pi.sub_apply, h1, h2, h3]
    simp only [M, toEuclideanLin_sub_apply, toEuclideanLin_mul_apply]
  have hD_inner (ψ₁ ψ₂ : EuclideanSpace ℂ dH) :
      ⟪D ψ₁, D ψ₂⟫_ℂ =
        ∫ g : G, ⟪Matrix.toEuclideanLin (M g) ψ₁, Matrix.toEuclideanLin (M g) ψ₂⟫_ℂ
          ∂TauCeti.haarProb G := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hD_ae ψ₁, hD_ae ψ₂] with g h₁ h₂
    rw [h₁, h₂]
  have hM_meas : Measurable M := by
    refine Matrix.measurable_iff.mpr fun i j ↦ ?_
    have hmul : Measurable (fun g : G ↦ (f g * f h) i j) := by
      simp only [Matrix.mul_apply]
      exact Finset.measurable_sum Finset.univ fun k _ ↦
        (hf_meas.eval_matrix (i := i) (j := k)).mul measurable_const
    have hshift : Measurable (fun g : G ↦ f (g * h) i j) :=
      (hf_meas.comp (continuous_mul_const h).measurable).eval_matrix (i := i) (j := j)
    exact hmul.sub hshift
  have hint (i : dH) :
      Integrable (fun g : G ↦
        ⟪Matrix.toEuclideanLin (M g) (EuclideanSpace.single i (1 : ℂ)),
          Matrix.toEuclideanLin (M g)
            (Matrix.toEuclideanLin ρ (EuclideanSpace.single i (1 : ℂ)))⟫_ℂ)
        (TauCeti.haarProb G) := by
    have hmeas1 := measurable_toEuclideanLin_apply hM_meas (EuclideanSpace.single i (1 : ℂ))
    have hmeas2 := measurable_toEuclideanLin_apply hM_meas
      (Matrix.toEuclideanLin ρ (EuclideanSpace.single i (1 : ℂ)))
    have hmeas_inner : Measurable (fun g : G ↦
        ⟪Matrix.toEuclideanLin (M g) (EuclideanSpace.single i (1 : ℂ)),
          Matrix.toEuclideanLin (M g)
            (Matrix.toEuclideanLin ρ (EuclideanSpace.single i (1 : ℂ)))⟫_ℂ) :=
      continuous_inner.measurable.comp (hmeas1.prodMk hmeas2)
    refine Integrable.of_bound hmeas_inner.aestronglyMeasurable
      (4 * ‖EuclideanSpace.single i (1 : ℂ)‖ *
        ‖Matrix.toEuclideanLin ρ (EuclideanSpace.single i (1 : ℂ))‖)
      (ae_of_all _ fun g ↦ ?_)
    have hbound (ψ : EuclideanSpace ℂ dH) : ‖Matrix.toEuclideanLin (M g) ψ‖ ≤ 2 * ‖ψ‖ := by
      have hsplit : Matrix.toEuclideanLin (M g) ψ =
          Matrix.toEuclideanLin (f g) (Matrix.toEuclideanLin (f h) ψ) -
            Matrix.toEuclideanLin (f (g * h)) ψ := by
        simp only [M, toEuclideanLin_sub_apply, toEuclideanLin_mul_apply]
      rw [hsplit]
      calc
        ‖Matrix.toEuclideanLin (f g) (Matrix.toEuclideanLin (f h) ψ) -
            Matrix.toEuclideanLin (f (g * h)) ψ‖
          ≤ ‖Matrix.toEuclideanLin (f g) (Matrix.toEuclideanLin (f h) ψ)‖ +
              ‖Matrix.toEuclideanLin (f (g * h)) ψ‖ := norm_sub_le _ _
        _ = ‖ψ‖ + ‖ψ‖ := by
          rw [norm_toEuclideanLin_unitary (hf_unitary g),
            norm_toEuclideanLin_unitary (hf_unitary h),
            norm_toEuclideanLin_unitary (hf_unitary (g * h))]
        _ = 2 * ‖ψ‖ := by ring
    calc
      ‖⟪Matrix.toEuclideanLin (M g) (EuclideanSpace.single i (1 : ℂ)),
          Matrix.toEuclideanLin (M g)
            (Matrix.toEuclideanLin ρ (EuclideanSpace.single i (1 : ℂ)))⟫_ℂ‖
        ≤ ‖Matrix.toEuclideanLin (M g) (EuclideanSpace.single i (1 : ℂ))‖ *
            ‖Matrix.toEuclideanLin (M g)
              (Matrix.toEuclideanLin ρ (EuclideanSpace.single i (1 : ℂ)))‖ :=
        norm_inner_le_norm _ _
      _ ≤ (2 * ‖EuclideanSpace.single i (1 : ℂ)‖) *
            (2 * ‖Matrix.toEuclideanLin ρ (EuclideanSpace.single i (1 : ℂ))‖) :=
        mul_le_mul (hbound _) (hbound _) (norm_nonneg _) (by positivity)
      _ = 4 * ‖EuclideanSpace.single i (1 : ℂ)‖ *
            ‖Matrix.toEuclideanLin ρ (EuclideanSpace.single i (1 : ℂ))‖ := by ring
  have hsum :
      (∑ i : dH,
          ⟪D (EuclideanSpace.single i (1 : ℂ)),
            D (Matrix.toEuclideanLin ρ (EuclideanSpace.single i (1 : ℂ)))⟫_ℂ) =
        ∫ g : G,
          (∑ i : dH,
            ⟪Matrix.toEuclideanLin (M g) (EuclideanSpace.single i (1 : ℂ)),
              Matrix.toEuclideanLin (M g)
                (Matrix.toEuclideanLin ρ (EuclideanSpace.single i (1 : ℂ)))⟫_ℂ)
          ∂TauCeti.haarProb G := by
    simp_rw [hD_inner]
    exact (integral_finsetSum Finset.univ fun i _ ↦ hint i).symm
  have hre :
      (∫ g : G,
          (∑ i : dH,
            ⟪Matrix.toEuclideanLin (M g) (EuclideanSpace.single i (1 : ℂ)),
              Matrix.toEuclideanLin (M g)
                (Matrix.toEuclideanLin ρ (EuclideanSpace.single i (1 : ℂ)))⟫_ℂ)
          ∂TauCeti.haarProb G).re =
        ∫ g : G,
          (∑ i : dH,
            ⟪Matrix.toEuclideanLin (M g) (EuclideanSpace.single i (1 : ℂ)),
              Matrix.toEuclideanLin (M g)
                (Matrix.toEuclideanLin ρ (EuclideanSpace.single i (1 : ℂ)))⟫_ℂ).re
          ∂TauCeti.haarProb G :=
    (Complex.reCLM.integral_comp_comm
      (integrable_finsetSum Finset.univ fun i _ ↦ hint i)).symm
  calc
    opStateSeminormSq ρ D
      = (∑ i : dH,
          ⟪D (EuclideanSpace.single i (1 : ℂ)),
            D (Matrix.toEuclideanLin ρ (EuclideanSpace.single i (1 : ℂ)))⟫_ℂ).re :=
      opStateSeminormSq_def ρ D
    _ = ∫ g : G,
          (∑ i : dH,
            ⟪Matrix.toEuclideanLin (M g) (EuclideanSpace.single i (1 : ℂ)),
              Matrix.toEuclideanLin (M g)
                (Matrix.toEuclideanLin ρ (EuclideanSpace.single i (1 : ℂ)))⟫_ℂ).re
          ∂TauCeti.haarProb G := by rw [hsum, hre]
    _ = ∫ g : G, stateSeminormSq ρ (M g) ∂TauCeti.haarProb G := by
      refine integral_congr_ae (ae_of_all _ fun g ↦ ?_)
      exact opStateSeminormSq_toEuclideanLin ρ (M g)

end TheoremGH

/-! ### Section 6, Theorem 6.2: Irreducible representation extraction -/

section IrrepModelTools

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- The unitary matrix realization `λ(g) ∈ M_d(ℂ)` of an irreducible unitary model
`lam : TauCeti.IrrepModel ℂ G` in its canonical orthonormal basis `lam.basis`. -/
noncomputable def irrepModelMatrix (lam : TauCeti.IrrepModel ℂ G) (g : G) :
    Matrix (Fin lam.dim) (Fin lam.dim) ℂ :=
  Matrix.of fun a b ↦ ⟪lam.basis a, lam.rep g (lam.basis b)⟫_ℂ

theorem irrepModelMatrix_apply (lam : TauCeti.IrrepModel ℂ G) (g : G)
    (a b : Fin lam.dim) :
    irrepModelMatrix lam g a b = ⟪lam.basis a, lam.rep g (lam.basis b)⟫_ℂ :=
  rfl

/-- Applying `Matrix.toEuclideanLin (irrepModelMatrix lam g)` reproduces `lam.rep g`. -/
theorem toEuclideanLin_irrepModelMatrix (lam : TauCeti.IrrepModel ℂ G) (g : G)
    (v : EuclideanSpace ℂ (Fin lam.dim)) :
    Matrix.toEuclideanLin (irrepModelMatrix lam g) v = lam.rep g v := by
  ext a
  have hv : v = ∑ b : Fin lam.dim, v.ofLp b • lam.basis b := by
    ext j
    simp [TauCeti.IrrepModel.basis_def, EuclideanSpace.basisFun_apply, PiLp.ofLp_single,
      Pi.single_apply]
  have hcoord (w : EuclideanSpace ℂ (Fin lam.dim)) :
      w.ofLp a = ⟪lam.basis a, w⟫_ℂ := by
    simp [TauCeti.IrrepModel.basis_def, EuclideanSpace.basisFun_apply,
      EuclideanSpace.inner_single_left]
  rw [hcoord (lam.rep g v)]
  conv_rhs => rw [hv, map_sum, inner_sum]
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, irrepModelMatrix_apply, map_smul,
    inner_smul_right, mul_comm]

/-- The matrix realization sends `1 : G` to the identity matrix. -/
@[simp, grind =]
theorem irrepModelMatrix_one (lam : TauCeti.IrrepModel ℂ G) :
    irrepModelMatrix lam 1 = 1 := by
  ext a b
  rw [irrepModelMatrix_apply, map_one, one_apply_eq_self,
    orthonormal_iff_ite.mp lam.basis.orthonormal]
  simp [Matrix.one_apply]

/-- The matrix realization is multiplicative: `λ(g * h) = λ(g) * λ(h)`. -/
@[simp, grind =]
theorem irrepModelMatrix_mul (lam : TauCeti.IrrepModel ℂ G) (g h : G) :
    irrepModelMatrix lam (g * h) = irrepModelMatrix lam g * irrepModelMatrix lam h := by
  ext a b
  rw [irrepModelMatrix_apply, Matrix.mul_apply, map_mul, mul_apply_eq_comp]
  have hexp : lam.rep h (lam.basis b) =
      ∑ k : Fin lam.dim, ⟪lam.basis k, lam.rep h (lam.basis b)⟫_ℂ • lam.basis k :=
    (lam.basis.sum_repr' _).symm
  conv_lhs => rw [hexp, map_sum, inner_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, inner_smul_right, irrepModelMatrix_apply, irrepModelMatrix_apply, mul_comm]

/-- The matrix realization sends inverses to conjugate transposes: `λ(g⁻¹) = λ(g)ᴴ`. -/
@[simp, grind =]
theorem irrepModelMatrix_inv (lam : TauCeti.IrrepModel ℂ G) (g : G) :
    irrepModelMatrix lam g⁻¹ = (irrepModelMatrix lam g)ᴴ := by
  ext a b
  rw [irrepModelMatrix_apply, Matrix.conjTranspose_apply, irrepModelMatrix_apply]
  have h := lam.isUnitary.inner_map_map g (lam.basis a) (lam.rep g⁻¹ (lam.basis b))
  rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self] at h
  rw [← h, Complex.star_def, inner_conj_symm]

/-- Every matrix `irrepModelMatrix lam g` lies in the unitary group. -/
theorem irrepModelMatrix_mem_unitaryGroup (lam : TauCeti.IrrepModel ℂ G) (g : G) :
    irrepModelMatrix lam g ∈ Matrix.unitaryGroup (Fin lam.dim) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  change irrepModelMatrix lam g * (irrepModelMatrix lam g)ᴴ = 1
  rw [← irrepModelMatrix_inv, ← irrepModelMatrix_mul, mul_inv_cancel, irrepModelMatrix_one]

/-- Each entry of `irrepModelMatrix lam` is continuous on `G`. -/
theorem continuous_irrepModelMatrix_entry (lam : TauCeti.IrrepModel ℂ G) (a b : Fin lam.dim) :
    Continuous (fun g : G ↦ irrepModelMatrix lam g a b) :=
  continuous_const.inner (lam.continuous_rep.clm_apply continuous_const)

/-- The trace of `irrepModelMatrix lam g` equals the character `χ_λ(g)`. -/
@[simp, grind =]
theorem trace_irrepModelMatrix (lam : TauCeti.IrrepModel ℂ G) (g : G) :
    (irrepModelMatrix lam g).trace =
      ContRepresentation.character lam.rep lam.continuous_rep g := by
  rw [ContRepresentation.character_apply_eq_sum_inner lam.rep lam.continuous_rep lam.basis g,
    Matrix.trace]
  rfl

private noncomputable def conjSubmodule (lam : TauCeti.IrrepModel ℂ G)
    (W : Submodule ℂ (EuclideanSpace ℂ (Fin lam.dim))) :
    Submodule ℂ (EuclideanSpace ℂ (Fin lam.dim)) where
  carrier := lam.basis.conjugation ⁻¹' (W : Set _)
  zero_mem' := by simp
  add_mem' hx hy := by
    change lam.basis.conjugation (_ + _) ∈ W
    rw [map_add]; exact W.add_mem hx hy
  smul_mem' c x hx := by
    change lam.basis.conjugation (c • x) ∈ W
    rw [map_smulₛₗ]; exact W.smul_mem _ hx

/-- The conjugate irreducible unitary model `λ̄` obtained by entrywise complex conjugation of
`lam : TauCeti.IrrepModel ℂ G` in its canonical orthonormal basis. -/
noncomputable def conjIrrepModel (lam : TauCeti.IrrepModel ℂ G) : TauCeti.IrrepModel ℂ G where
  dim := lam.dim
  rep := lam.basis.conjugate lam.rep
  continuous_rep := lam.basis.continuous_conjugate lam.rep lam.continuous_rep
  isUnitary := lam.basis.isUnitary_conjugate lam.isUnitary
  isIrreducible := by
    let toSub (W : Subrepresentation (lam.basis.conjugate lam.rep).toRepresentation) :
        Subrepresentation lam.rep.toRepresentation :=
      ⟨conjSubmodule lam W.toSubmodule, fun g x hx ↦ by
        change lam.basis.conjugation (lam.rep g x) ∈ W.toSubmodule
        have hgx : lam.basis.conjugation (lam.rep g x) =
            (lam.basis.conjugate lam.rep) g (lam.basis.conjugation x) := by
          simp [OrthonormalBasis.conjugate_apply, OrthonormalBasis.conjCLM_apply]
        rw [hgx]; exact W.apply_mem_toSubmodule g hx⟩
    let invSub (W : Subrepresentation lam.rep.toRepresentation) :
        Subrepresentation (lam.basis.conjugate lam.rep).toRepresentation :=
      ⟨conjSubmodule lam W.toSubmodule, fun g x hx ↦ by
        change lam.basis.conjugation ((lam.basis.conjugate lam.rep) g x) ∈ W.toSubmodule
        simp only [OrthonormalBasis.conjugate_apply, OrthonormalBasis.conjCLM_apply,
          OrthonormalBasis.conjugation_conjugation]
        exact W.apply_mem_toSubmodule g hx⟩
    let e : Subrepresentation (lam.basis.conjugate lam.rep).toRepresentation ≃o
        Subrepresentation lam.rep.toRepresentation :=
      { toFun := toSub
        invFun := invSub
        left_inv := fun W ↦ by
          ext x; change lam.basis.conjugation (lam.basis.conjugation x) ∈ W.toSubmodule ↔ _
          simp
        right_inv := fun W ↦ by
          ext x; change lam.basis.conjugation (lam.basis.conjugation x) ∈ W.toSubmodule ↔ _
          simp
        map_rel_iff' := fun {W₁ W₂} ↦ ⟨fun h x hx ↦ by
          have hx' : lam.basis.conjugation x ∈ toSub W₁ := by
            change lam.basis.conjugation (lam.basis.conjugation x) ∈ W₁.toSubmodule; simpa using hx
          have h2 := h hx'
          change lam.basis.conjugation (lam.basis.conjugation x) ∈ W₂.toSubmodule at h2
          simpa using h2, fun h x hx ↦ h hx⟩ }
    exact (OrderIso.isSimpleOrder_iff e).mpr lam.isIrreducible

@[simp, grind =]
theorem conjIrrepModel_dim (lam : TauCeti.IrrepModel ℂ G) :
    (conjIrrepModel lam).dim = lam.dim :=
  rfl

private lemma conjIrrepModel_basis (lam : TauCeti.IrrepModel ℂ G) :
    (conjIrrepModel lam).basis = lam.basis := by
  rw [TauCeti.IrrepModel.basis_def, TauCeti.IrrepModel.basis_def]; rfl

/-- The character of `conjIrrepModel lam` is the complex conjugate of the character of `lam`. -/
theorem character_conjIrrepModel (lam : TauCeti.IrrepModel ℂ G) (g : G) :
    ContRepresentation.character (conjIrrepModel lam).rep (conjIrrepModel lam).continuous_rep g =
      star (ContRepresentation.character lam.rep lam.continuous_rep g) := by
  rw [ContRepresentation.character_apply_eq_sum_inner _ _ (conjIrrepModel lam).basis g,
    ContRepresentation.character_apply_eq_sum_inner _ _ lam.basis g, star_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  let a' : Fin lam.dim := a
  have hbas : (conjIrrepModel lam).basis a = lam.basis a' := by
    rw [TauCeti.IrrepModel.basis_def, TauCeti.IrrepModel.basis_def]; rfl
  rw [hbas]
  change ⟪lam.basis a', lam.basis.conjugate lam.rep g (lam.basis a')⟫_ℂ =
    star ⟪lam.basis a', lam.rep g (lam.basis a')⟫_ℂ
  rw [OrthonormalBasis.conjugate_apply, OrthonormalBasis.conjCLM_apply,
    OrthonormalBasis.conjugation_basis]
  have hconj := OrthonormalBasis.inner_conjugation_conjugation lam.basis
    (lam.basis a') (lam.rep g (lam.basis a'))
  rw [OrthonormalBasis.conjugation_basis] at hconj
  rw [hconj, Complex.star_def, inner_conj_symm]

end IrrepModelTools

section CoordinateAndFourier

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- Coordinate extraction `φ ↦ (g ↦ (φ g).ofLp c)` from `L²(G, ℋ)` to `L²(G)`. -/
noncomputable def ghCoord {dH : Type*} [Fintype dH] (c : dH) :
    Lp (EuclideanSpace ℂ dH) 2 (TauCeti.haarProb G) →L[ℂ] Lp ℂ 2 (TauCeti.haarProb G) :=
  (EuclideanSpace.proj (𝕜 := ℂ) c).compLpL 2 (TauCeti.haarProb G)

/-- Almost-everywhere evaluation of the coordinate projection `ghCoord c`. -/
theorem coeFn_ghCoord {dH : Type*} [Fintype dH] (c : dH)
    (φ : Lp (EuclideanSpace ℂ dH) 2 (TauCeti.haarProb G)) :
    ghCoord c φ =ᵐ[TauCeti.haarProb G] fun g ↦ (φ g).ofLp c :=
  (EuclideanSpace.proj (𝕜 := ℂ) c).coeFn_compLpL φ

/-- Coordinate projection intertwines `ghRightAct` with `TauCeti.rightRegularLp`. -/
theorem ghCoord_ghRightAct {dH : Type*} [Fintype dH] (c : dH) (h : G)
    (φ : Lp (EuclideanSpace ℂ dH) 2 (TauCeti.haarProb G)) :
    ghCoord c (ghRightAct h φ) = TauCeti.rightRegularLp ℂ G h (ghCoord c φ) := by
  apply Lp.ext
  have hcomp :=
    (measurePreserving_mul_right (TauCeti.haarProb G) h).quasiMeasurePreserving.ae_eq_comp
      (coeFn_ghCoord c φ)
  filter_upwards [coeFn_ghCoord c (ghRightAct h φ), coeFn_ghRightAct h φ,
    TauCeti.coeFn_rightRegularLp (𝕜 := ℂ) h (ghCoord c φ), hcomp] with g h1 h2 h3 h4
  dsimp only [Function.comp_def] at h4
  rw [h1, h2, h3, h4]

/-- The `L²(G, ℋ)` inner product decomposes as the sum of coordinate `L²(G)` inner products. -/
theorem inner_eq_sum_inner_ghCoord {dH : Type*} [Fintype dH]
    (φ₁ φ₂ : Lp (EuclideanSpace ℂ dH) 2 (TauCeti.haarProb G)) :
    ⟪φ₁, φ₂⟫_ℂ = ∑ c : dH, ⟪ghCoord c φ₁, ghCoord c φ₂⟫_ℂ := by
  have hint (c : dH) : Integrable (fun g : G ↦ ⟪(φ₁ g).ofLp c, (φ₂ g).ofLp c⟫_ℂ)
      (TauCeti.haarProb G) := by
    refine (L2.integrable_inner (𝕜 := ℂ) (ghCoord c φ₁) (ghCoord c φ₂)).congr ?_
    filter_upwards [coeFn_ghCoord c φ₁, coeFn_ghCoord c φ₂] with g h1 h2
    rw [h1, h2]
  rw [L2.inner_def]
  have hpt : (fun g : G ↦ ⟪φ₁ g, φ₂ g⟫_ℂ) =
      fun g : G ↦ ∑ c : dH, ⟪(φ₁ g).ofLp c, (φ₂ g).ofLp c⟫_ℂ := by
    funext g
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  rw [hpt, integral_finsetSum Finset.univ fun c _ ↦ hint c]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_ghCoord c φ₁, coeFn_ghCoord c φ₂] with g h1 h2
  rw [h1, h2]

private lemma peterWeylBlockAveraging_mem_peterWeylBlock_any
    (model : TauCeti.IrrepModel ℂ G) (φ : Lp ℂ 2 (TauCeti.haarProb G)) :
    TauCeti.peterWeylBlockAveraging model φ ∈ TauCeti.peterWeylBlock model := by
  obtain ⟨i, e, he⟩ := (TauCeti.isIrrepSkeleton_model ℂ G).exists_congr_eq
    model.dim model.rep model.continuous_rep model.isUnitary model.isIrreducible
  have hEq : ContRepresentation.Equiv model.rep (TauCeti.IrrepClass.model i).rep :=
    { toContinuousLinearEquiv := e.toContinuousLinearEquiv
      isIntertwining' := fun g ↦ by
        ext v
        have hg : (TauCeti.IrrepClass.model i).rep g =
            ContinuousLinearEquiv.congr e.toContinuousLinearEquiv model.rep g := by rw [he]
        simp [hg] }
  rw [TauCeti.peterWeylBlock_eq_of_equiv hEq, TauCeti.peterWeylBlockAveraging_eq_of_equiv hEq]
  exact TauCeti.peterWeylBlockAveraging_apply_mem_peterWeylBlock
    (TauCeti.isIrrepSkeleton_model ℂ G) i φ

private lemma mem_peterWeylBlock_conjIrrepModel_of_char_proj
    (lam : TauCeti.IrrepModel ℂ G) {u : G → ℂ} (hu : MemLp u 2 (TauCeti.haarProb G))
    (hchar : ∀ g : G,
      (lam.dim : ℂ) * ∫ h : G,
        star (ContRepresentation.character lam.rep lam.continuous_rep h) * u (g * h)
          ∂TauCeti.haarProb G = u g) :
    hu.toLp u ∈ TauCeti.peterWeylBlock (conjIrrepModel lam) := by
  have hfix : TauCeti.peterWeylBlockAveraging (conjIrrepModel lam) (hu.toLp u) = hu.toLp u := by
    let k : C(G, ℂ) := ((conjIrrepModel lam).dim : ℂ) •
      star (ContRepresentation.character (conjIrrepModel lam).rep
        (conjIrrepModel lam).continuous_rep)
    have hk_apply (z : G) : k z = (lam.dim : ℂ) *
        ContRepresentation.character lam.rep lam.continuous_rep z := by
      change ((conjIrrepModel lam).dim : ℂ) •
          star (ContRepresentation.character (conjIrrepModel lam).rep
            (conjIrrepModel lam).continuous_rep z) = _
      rw [smul_eq_mul, character_conjIrrepModel, star_star, conjIrrepModel_dim]
    apply Lp.ext
    rw [TauCeti.peterWeylBlockAveraging_def, TauCeti.convolutionOperator_apply]
    filter_upwards [ContinuousMap.coeFn_toLp (E := ℂ) (p := 2) (TauCeti.haarProb G) (𝕜 := ℂ)
        (TauCeti.convolutionCLM k (hu.toLp u)), hu.coeFn_toLp] with x hx1 hx2
    rw [hx1, hx2, TauCeti.convolutionCLM_apply_eq_integral_inv_mul]
    have hmp := (measurePreserving_mul_right (TauCeti.haarProb G) x).comp
      (Measure.measurePreserving_inv (TauCeti.haarProb G))
    have hae := hmp.quasiMeasurePreserving.ae_eq_comp hu.coeFn_toLp
    have hstep1 :
        (∫ z : G, k z * (hu.toLp u) (z⁻¹ * x) ∂TauCeti.haarProb G) =
          ∫ z : G, k z * u (z⁻¹ * x) ∂TauCeti.haarProb G := by
      refine integral_congr_ae (by filter_upwards [hae] with z hz; exact congrArg (k z * ·) hz)
    rw [hstep1]
    have hinv :
        (∫ z : G, k z * u (z⁻¹ * x) ∂TauCeti.haarProb G) =
          ∫ z : G, k z⁻¹ * u (z * x) ∂TauCeti.haarProb G := by
      rw [← integral_inv_eq_self (fun z ↦ k z * u (z⁻¹ * x)) (TauCeti.haarProb G)]; simp
    have hconj :
        (∫ z : G, k z⁻¹ * u (z * x) ∂TauCeti.haarProb G) =
          ∫ h : G, k (x * h * x⁻¹)⁻¹ * u (x * h) ∂TauCeti.haarProb G := by
      rw [← integral_mul_left_eq_self (fun z ↦ k z⁻¹ * u (z * x)) x,
        ← integral_mul_right_eq_self (fun h ↦ k (x * h)⁻¹ * u (x * h * x)) x⁻¹]
      simp [mul_assoc]
    rw [hinv, hconj]
    have hintegrand :
        (fun h : G ↦ k (x * h * x⁻¹)⁻¹ * u (x * h)) =
          fun h : G ↦ (lam.dim : ℂ) *
            (star (ContRepresentation.character lam.rep lam.continuous_rep h) * u (x * h)) := by
      funext h
      rw [hk_apply,
        ContRepresentation.character_apply_inv lam.rep lam.continuous_rep lam.isUnitary,
        ContRepresentation.character_conj lam.rep lam.continuous_rep h x, ← Complex.star_def,
        mul_assoc]
    rw [hintegrand, integral_const_mul, hchar x]
  rw [← hfix]
  exact peterWeylBlockAveraging_mem_peterWeylBlock_any (conjIrrepModel lam) (hu.toLp u)

private lemma inner_peterWeylBlockOrthonormalBasis_conjIrrepModel
    (lam : TauCeti.IrrepModel ℂ G) (a b : Fin lam.dim) (φ : Lp ℂ 2 (TauCeti.haarProb G)) :
    ⟪(TauCeti.peterWeylBlockOrthonormalBasis (conjIrrepModel lam) (a, b) :
        Lp ℂ 2 (TauCeti.haarProb G)), φ⟫_ℂ =
      (Real.sqrt lam.dim : ℂ) *
        ∫ g : G, (irrepModelMatrix lam g)ᴴ a b * φ g ∂TauCeti.haarProb G := by
  have hcoe : (TauCeti.peterWeylBlockOrthonormalBasis (conjIrrepModel lam) (a, b) :
      Lp ℂ 2 (TauCeti.haarProb G)) =
      TauCeti.peterWeylFamily (fun _ : Unit ↦ conjIrrepModel lam) ⟨(), (a, b)⟩ :=
    TauCeti.coe_peterWeylBlockOrthonormalBasis (fun _ : Unit ↦ conjIrrepModel lam) () (a, b)
  rw [hcoe, L2.inner_def, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [TauCeti.coeFn_peterWeylFamily (fun _ : Unit ↦ conjIrrepModel lam)
      ⟨(), (a, b)⟩] with g hg
  have hmc : ⟪(conjIrrepModel lam).rep g ((conjIrrepModel lam).basis a),
      (conjIrrepModel lam).basis b⟫_ℂ = irrepModelMatrix lam g b a := by
    rw [conjIrrepModel_basis, irrepModelMatrix_apply]
    change ⟪lam.basis.conjugate lam.rep g (lam.basis a), lam.basis b⟫_ℂ =
      ⟪lam.basis b, lam.rep g (lam.basis a)⟫_ℂ
    rw [OrthonormalBasis.conjugate_apply, OrthonormalBasis.conjCLM_apply,
      OrthonormalBasis.conjugation_basis]
    conv_lhs => rw [← OrthonormalBasis.conjugation_basis lam.basis b]
    rw [OrthonormalBasis.inner_conjugation_conjugation, inner_conj_symm]
  rw [hg, RCLike.inner_apply, hmc, conjIrrepModel_dim, map_mul]
  have hc : (starRingEnd ℂ) (Real.sqrt lam.dim : ℂ) = (Real.sqrt lam.dim : ℂ) :=
    Complex.conj_ofReal _
  change (φ g : ℂ) * ((starRingEnd ℂ) (Real.sqrt lam.dim : ℂ) *
      (starRingEnd ℂ) (irrepModelMatrix lam g b a)) =
    (Real.sqrt lam.dim : ℂ) * ((starRingEnd ℂ) (irrepModelMatrix lam g b a) * (φ g : ℂ))
  rw [hc]; ring

/-- The Peter–Weyl Fourier projection onto the `λ`-isotypic summand
`End(ℋ_λ) ⊗ ℋ ≅ ℋ_λ ⊗ ℋ_λ* ⊗ ℋ` (indexed as `Fin lam.dim × (Fin lam.dim × dH)`), mapping
`φ ∈ L²(G, ℋ)` to `((a, (b, c)) ↦ √d_λ ∫ g, λ(g)ᴴ_{ab} φ(g)_c dg)`. -/
noncomputable def ghFourierMap {dH : Type*} [Fintype dH] (lam : TauCeti.IrrepModel ℂ G) :
    Lp (EuclideanSpace ℂ dH) 2 (TauCeti.haarProb G) →L[ℂ]
      EuclideanSpace ℂ (Fin lam.dim × (Fin lam.dim × dH)) :=
  (EuclideanSpace.equiv (Fin lam.dim × (Fin lam.dim × dH)) ℂ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun p : Fin lam.dim × (Fin lam.dim × dH) ↦
      (innerSL ℂ (TauCeti.peterWeylBlockOrthonormalBasis (conjIrrepModel lam) (p.1, p.2.1) :
        Lp ℂ 2 (TauCeti.haarProb G))).comp (ghCoord p.2.2))

/-- Coordinate formula for the Fourier projection `ghFourierMap`. -/
theorem ghFourierMap_apply_ofLp {dH : Type*} [Fintype dH] (lam : TauCeti.IrrepModel ℂ G)
    (φ : Lp (EuclideanSpace ℂ dH) 2 (TauCeti.haarProb G))
    (a b : Fin lam.dim) (c : dH) :
    (ghFourierMap lam φ).ofLp (a, (b, c)) =
      (Real.sqrt lam.dim : ℂ) *
        ∫ g : G, (irrepModelMatrix lam g)ᴴ a b * (φ g).ofLp c ∂TauCeti.haarProb G := by
  have h1 : (ghFourierMap lam φ).ofLp (a, (b, c)) =
      ⟪(TauCeti.peterWeylBlockOrthonormalBasis (conjIrrepModel lam) (a, b) :
        Lp ℂ 2 (TauCeti.haarProb G)), ghCoord c φ⟫_ℂ := rfl
  rw [h1, inner_peterWeylBlockOrthonormalBasis_conjIrrepModel]
  congr 1
  refine integral_congr_ae (by filter_upwards [coeFn_ghCoord c φ] with g hg; rw [hg])

/-- On functions in `L²(G, ℋ)` whose coordinate components lie in the `λ`-isotypic Peter–Weyl block,
the Fourier projection `ghFourierMap lam` preserves inner products. -/
theorem ghFourierMap_inner_of_mem {dH : Type*} [Fintype dH] (lam : TauCeti.IrrepModel ℂ G)
    {φ₁ φ₂ : Lp (EuclideanSpace ℂ dH) 2 (TauCeti.haarProb G)}
    (h₁ : ∀ c : dH, ghCoord c φ₁ ∈ TauCeti.peterWeylBlock (conjIrrepModel lam))
    (h₂ : ∀ c : dH, ghCoord c φ₂ ∈ TauCeti.peterWeylBlock (conjIrrepModel lam)) :
    ⟪ghFourierMap lam φ₁, ghFourierMap lam φ₂⟫_ℂ = ⟪φ₁, φ₂⟫_ℂ := by
  let B := TauCeti.peterWeylBlockOrthonormalBasis (conjIrrepModel lam)
  rw [inner_eq_sum_inner_ghCoord, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, Pi.star_apply]
  have hcoord (φ : Lp (EuclideanSpace ℂ dH) 2 (TauCeti.haarProb G))
      (hφ : ∀ c : dH, ghCoord c φ ∈ TauCeti.peterWeylBlock (conjIrrepModel lam))
      (a b : Fin lam.dim) (c : dH) :
      (ghFourierMap lam φ).ofLp (a, (b, c)) = (B.repr ⟨ghCoord c φ, hφ c⟩).ofLp (a, b) := by
    rw [OrthonormalBasis.repr_apply_apply, Submodule.coe_inner]; rfl
  calc
    ∑ p : Fin lam.dim × (Fin lam.dim × dH),
        (ghFourierMap lam φ₂).ofLp p * star ((ghFourierMap lam φ₁).ofLp p)
      = ∑ a : Fin lam.dim, ∑ b : Fin lam.dim, ∑ c : dH,
          (ghFourierMap lam φ₂).ofLp (a, (b, c)) *
            star ((ghFourierMap lam φ₁).ofLp (a, (b, c))) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ ↦ Fintype.sum_prod_type _
    _ = ∑ a : Fin lam.dim, ∑ c : dH, ∑ b : Fin lam.dim,
          (ghFourierMap lam φ₂).ofLp (a, (b, c)) *
            star ((ghFourierMap lam φ₁).ofLp (a, (b, c))) := by
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
    _ = ∑ c : dH, ∑ a : Fin (conjIrrepModel lam).dim, ∑ b : Fin (conjIrrepModel lam).dim,
          (B.repr ⟨ghCoord c φ₂, h₂ c⟩).ofLp (a, b) *
            star ((B.repr ⟨ghCoord c φ₁, h₁ c⟩).ofLp (a, b)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun a _ ↦
        Finset.sum_congr rfl fun b _ ↦ ?_
      rw [hcoord φ₂ h₂ a b c, hcoord φ₁ h₁ a b c]
    _ = ∑ c : dH, ∑ q : Fin (conjIrrepModel lam).dim × Fin (conjIrrepModel lam).dim,
          (B.repr ⟨ghCoord c φ₂, h₂ c⟩).ofLp q * star ((B.repr ⟨ghCoord c φ₁, h₁ c⟩).ofLp q) := by
      refine Finset.sum_congr rfl fun c _ ↦
        (Fintype.sum_prod_type fun q : Fin (conjIrrepModel lam).dim × Fin (conjIrrepModel lam).dim ↦
          (B.repr ⟨ghCoord c φ₂, h₂ c⟩).ofLp q *
            star ((B.repr ⟨ghCoord c φ₁, h₁ c⟩).ofLp q)).symm
    _ = ∑ c : dH, ⟪ghCoord c φ₁, ghCoord c φ₂⟫_ℂ := by
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      have hinner := B.repr.inner_map_map ⟨ghCoord c φ₁, h₁ c⟩ ⟨ghCoord c φ₂, h₂ c⟩
      rw [EuclideanSpace.inner_eq_star_dotProduct, Submodule.coe_inner] at hinner
      simpa only [dotProduct, Pi.star_apply] using hinner

/-- The explicit irreducible Gowers–Hatami extraction matrix
`V_λ : Matrix (Fin lam.dim × (Fin lam.dim × dH)) dH ℂ` defined by
`(V_λ)_{(a, (b, c)), c'} = √d_λ ∫ g, λ(g)ᴴ_{ab} f(g)_{c, c'} dg`. -/
noncomputable def ghIrrepIsometry {dH : Type*} (lam : TauCeti.IrrepModel ℂ G)
    (f : G → Matrix dH dH ℂ) :
    Matrix (Fin lam.dim × (Fin lam.dim × dH)) dH ℂ :=
  Matrix.of fun p c' ↦
    (Real.sqrt lam.dim : ℂ) *
      ∫ g : G, (irrepModelMatrix lam g)ᴴ p.1 p.2.1 * f g p.2.2 c' ∂TauCeti.haarProb G

theorem ghIrrepIsometry_apply {dH : Type*} (lam : TauCeti.IrrepModel ℂ G)
    (f : G → Matrix dH dH ℂ) (a b : Fin lam.dim) (c c' : dH) :
    ghIrrepIsometry lam f (a, (b, c)) c' =
      (Real.sqrt lam.dim : ℂ) *
        ∫ g : G, (irrepModelMatrix lam g)ᴴ a b * f g c c' ∂TauCeti.haarProb G :=
  rfl

end CoordinateAndFourier

section TheoremGHIrrep

variable {G dH : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [Fintype dH] [DecidableEq dH]

/-- The Fourier projection `ghFourierMap lam` intertwines the right regular action `ghRightAct h`
with left multiplication by `λ(h) ⊗ I`. -/
theorem ghFourierMap_ghRightAct (lam : TauCeti.IrrepModel ℂ G) (h : G)
    (φ : Lp (EuclideanSpace ℂ dH) 2 (TauCeti.haarProb G)) :
    ghFourierMap lam (ghRightAct h φ) =
      Matrix.toEuclideanLin
        (irrepModelMatrix lam h ⊗ₖ (1 : Matrix (Fin lam.dim × dH) (Fin lam.dim × dH) ℂ))
        (ghFourierMap lam φ) := by
  ext ⟨a, b, c⟩
  rw [ghFourierMap_apply_ofLp]
  have hshift :
      (∫ g : G, (irrepModelMatrix lam g)ᴴ a b * (ghRightAct h φ g).ofLp c ∂TauCeti.haarProb G) =
        ∫ g : G, (irrepModelMatrix lam g)ᴴ a b * (φ (g * h)).ofLp c ∂TauCeti.haarProb G := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_ghRightAct h φ] with g hg
    rw [hg]
  rw [hshift]
  have hsubst :
      (∫ g : G, (irrepModelMatrix lam g)ᴴ a b * (φ (g * h)).ofLp c ∂TauCeti.haarProb G) =
        ∫ g : G, (irrepModelMatrix lam (g * h⁻¹))ᴴ a b * (φ g).ofLp c ∂TauCeti.haarProb G := by
    rw [← integral_mul_right_eq_self
      (fun g ↦ (irrepModelMatrix lam (g * h⁻¹))ᴴ a b * (φ g).ofLp c) h]
    simp
  rw [hsubst]
  have hmul : ∀ g : G,
      (irrepModelMatrix lam (g * h⁻¹))ᴴ a b =
        ∑ a' : Fin lam.dim, irrepModelMatrix lam h a a' * (irrepModelMatrix lam g)ᴴ a' b := by
    intro g
    rw [irrepModelMatrix_mul, irrepModelMatrix_inv, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_apply]
  have hint (a' : Fin lam.dim) :
      Integrable (fun g : G ↦
        irrepModelMatrix lam h a a' * ((irrepModelMatrix lam g)ᴴ a' b * (φ g).ofLp c))
        (TauCeti.haarProb G) := by
    have hcont : Continuous (fun g : G ↦ (irrepModelMatrix lam g)ᴴ a' b) :=
      continuous_star.comp (continuous_irrepModelMatrix_entry lam b a')
    have hmem1 : MemLp (fun g : G ↦ (irrepModelMatrix lam g)ᴴ a' b) 2 (TauCeti.haarProb G) :=
      ContinuousMap.memLp (TauCeti.haarProb G) ℂ (⟨_, hcont⟩ : C(G, ℂ))
    have hmem2 : MemLp (fun g : G ↦ (φ g).ofLp c) 2 (TauCeti.haarProb G) :=
      (Lp.memLp (ghCoord c φ)).ae_eq (coeFn_ghCoord c φ)
    exact (hmem1.integrable_mul hmem2).const_mul _
  have hLHS :
      (Real.sqrt lam.dim : ℂ) *
          ∫ g : G, (irrepModelMatrix lam (g * h⁻¹))ᴴ a b * (φ g).ofLp c ∂TauCeti.haarProb G =
        ∑ a' : Fin lam.dim, irrepModelMatrix lam h a a' *
          (ghFourierMap lam φ).ofLp (a', (b, c)) := by
    have hrew :
        (fun g : G ↦ (irrepModelMatrix lam (g * h⁻¹))ᴴ a b * (φ g).ofLp c) =
          fun g : G ↦ ∑ a' : Fin lam.dim,
            irrepModelMatrix lam h a a' * ((irrepModelMatrix lam g)ᴴ a' b * (φ g).ofLp c) := by
      funext g
      rw [hmul g, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a' _ ↦ mul_assoc _ _ _
    rw [hrew, integral_finsetSum Finset.univ fun a' _ ↦ hint a', Finset.mul_sum]
    refine Finset.sum_congr rfl fun a' _ ↦ ?_
    rw [integral_const_mul, ghFourierMap_apply_ofLp]
    ring
  rw [hLHS]
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a' _ ↦ ?_
  rw [Finset.sum_eq_single (b, c)]
  · simp
  · intro bc _ hne
    simp [Matrix.one_apply_ne (Ne.symm hne)]
  · intro hmem
    exact (hmem (Finset.mem_univ _)).elim

/-- Composing the Fourier projection `ghFourierMap lam` with `ghEmbed f` yields the explicit
matrix operator `Matrix.toEuclideanLin (ghIrrepIsometry lam f)`. -/
theorem ghFourierMap_ghEmbed (lam : TauCeti.IrrepModel ℂ G)
    (f : G → Matrix dH dH ℂ) (hf_meas : Measurable f)
    (hf_unitary : ∀ g, f g ∈ Matrix.unitaryGroup dH ℂ) (ψ : EuclideanSpace ℂ dH) :
    ghFourierMap lam (ghEmbed f hf_meas hf_unitary ψ) =
      Matrix.toEuclideanLin (ghIrrepIsometry lam f) ψ := by
  ext ⟨a, b, c⟩
  rw [ghFourierMap_apply_ofLp]
  have hint (c' : dH) :
      Integrable (fun g : G ↦ (irrepModelMatrix lam g)ᴴ a b * (f g c c' * ψ.ofLp c'))
        (TauCeti.haarProb G) := by
    have hcont : Continuous (fun g : G ↦ (irrepModelMatrix lam g)ᴴ a b) :=
      continuous_star.comp (continuous_irrepModelMatrix_entry lam b a)
    have hmeas : Measurable (fun g : G ↦ (irrepModelMatrix lam g)ᴴ a b * (f g c c' * ψ.ofLp c')) :=
      hcont.measurable.mul ((hf_meas.eval_matrix (i := c) (j := c')).mul measurable_const)
    refine Integrable.of_bound hmeas.aestronglyMeasurable ‖ψ.ofLp c'‖ (ae_of_all _ fun g ↦ ?_)
    have h1 : ‖(irrepModelMatrix lam g)ᴴ a b‖ ≤ 1 := by
      rw [Matrix.conjTranspose_apply, norm_star]
      exact entry_norm_bound_of_unitary (irrepModelMatrix_mem_unitaryGroup lam g) b a
    have h2 : ‖f g c c'‖ ≤ 1 := entry_norm_bound_of_unitary (hf_unitary g) c c'
    calc
      ‖(irrepModelMatrix lam g)ᴴ a b * (f g c c' * ψ.ofLp c')‖
        = ‖(irrepModelMatrix lam g)ᴴ a b‖ * (‖f g c c'‖ * ‖ψ.ofLp c'‖) := by simp
      _ ≤ 1 * (1 * ‖ψ.ofLp c'‖) := by gcongr
      _ = ‖ψ.ofLp c'‖ := by ring
  have h1 :
      (∫ g : G, (irrepModelMatrix lam g)ᴴ a b *
          (ghEmbed f hf_meas hf_unitary ψ g).ofLp c ∂TauCeti.haarProb G) =
        ∫ g : G, ∑ c' : dH, (irrepModelMatrix lam g)ᴴ a b * (f g c c' * ψ.ofLp c')
          ∂TauCeti.haarProb G := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_ghEmbed f hf_meas hf_unitary ψ] with g hg
    rw [hg]
    simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
  rw [h1, integral_finsetSum Finset.univ fun c' _ ↦ hint c', Finset.mul_sum]
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, ghIrrepIsometry_apply]
  refine Finset.sum_congr rfl fun c' _ ↦ ?_
  have hpull :
      (∫ g : G, (irrepModelMatrix lam g)ᴴ a b * (f g c c' * ψ.ofLp c') ∂TauCeti.haarProb G) =
        (∫ g : G, (irrepModelMatrix lam g)ᴴ a b * f g c c' ∂TauCeti.haarProb G) * ψ.ofLp c' := by
    have hrew : (fun g : G ↦ (irrepModelMatrix lam g)ᴴ a b * (f g c c' * ψ.ofLp c')) =
        fun g : G ↦ ((irrepModelMatrix lam g)ᴴ a b * f g c c') * ψ.ofLp c' := by
      funext g; ring
    rw [hrew, integral_mul_const]
  rw [hpull]
  ring

/-- Under the character projection condition `d_λ 𝔼_{h ∈ G} conj(χ_λ(h)) f(g h) = f(g)`, every
coordinate function of `ghEmbed f ψ` lies in the `λ`-isotypic Peter–Weyl block. -/
theorem ghEmbed_coord_mem_peterWeylBlock (lam : TauCeti.IrrepModel ℂ G)
    (f : G → Matrix dH dH ℂ) (hf_meas : Measurable f)
    (hf_unitary : ∀ g, f g ∈ Matrix.unitaryGroup dH ℂ)
    (hchar : ∀ (g : G) (c c' : dH),
      (lam.dim : ℂ) * ∫ h : G,
        star (ContRepresentation.character lam.rep lam.continuous_rep h) * f (g * h) c c'
          ∂TauCeti.haarProb G = f g c c')
    (ψ : EuclideanSpace ℂ dH) (c : dH) :
    ghCoord c (ghEmbed f hf_meas hf_unitary ψ) ∈ TauCeti.peterWeylBlock (conjIrrepModel lam) := by
  let u : G → ℂ := fun g ↦ ∑ c' : dH, f g c c' * ψ.ofLp c'
  have hu_mem : MemLp u 2 (TauCeti.haarProb G) := by
    have hmeas : Measurable u := Finset.measurable_sum Finset.univ fun c' _ ↦
      (hf_meas.eval_matrix (i := c) (j := c')).mul measurable_const
    refine MemLp.of_bound hmeas.aestronglyMeasurable (∑ c' : dH, ‖ψ.ofLp c'‖)
      (ae_of_all _ fun g ↦ ?_)
    calc
      ‖u g‖ ≤ ∑ c' : dH, ‖f g c c' * ψ.ofLp c'‖ := norm_sum_le _ _
      _ ≤ ∑ c' : dH, ‖ψ.ofLp c'‖ := by
        refine Finset.sum_le_sum fun c' _ ↦ ?_
        rw [norm_mul]
        calc
          ‖f g c c'‖ * ‖ψ.ofLp c'‖ ≤ 1 * ‖ψ.ofLp c'‖ := by
            gcongr
            exact entry_norm_bound_of_unitary (hf_unitary g) c c'
          _ = ‖ψ.ofLp c'‖ := one_mul _
  have heq : ghCoord c (ghEmbed f hf_meas hf_unitary ψ) = hu_mem.toLp u := by
    apply Lp.ext
    filter_upwards [coeFn_ghCoord c (ghEmbed f hf_meas hf_unitary ψ),
      coeFn_ghEmbed f hf_meas hf_unitary ψ, hu_mem.coeFn_toLp] with g h1 h2 h3
    rw [h1, h2, h3]
    simp [u, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  rw [heq]
  refine mem_peterWeylBlock_conjIrrepModel_of_char_proj lam hu_mem fun g ↦ ?_
  have hint (c' : dH) :
      Integrable (fun h : G ↦
        (star (ContRepresentation.character lam.rep lam.continuous_rep h) * f (g * h) c c') *
          ψ.ofLp c') (TauCeti.haarProb G) := by
    have hmeas : Measurable (fun h : G ↦
        (star (ContRepresentation.character lam.rep lam.continuous_rep h) * f (g * h) c c') *
          ψ.ofLp c') :=
      ((continuous_star.comp (ContRepresentation.character lam.rep lam.continuous_rep).continuous
        ).measurable.mul
        ((hf_meas.comp (continuous_const_mul g).measurable).eval_matrix (i := c) (j := c'))).mul
        measurable_const
    refine Integrable.of_bound hmeas.aestronglyMeasurable
      ((lam.dim : ℝ) * ‖ψ.ofLp c'‖) (ae_of_all _ fun h ↦ ?_)
    have hχ : ‖star (ContRepresentation.character lam.rep lam.continuous_rep h)‖ ≤ lam.dim := by
      rw [norm_star]
      simpa [finrank_euclideanSpace_fin] using
        ContRepresentation.norm_character_apply_le lam.rep lam.continuous_rep lam.isUnitary h
    have hf1 : ‖f (g * h) c c'‖ ≤ 1 := entry_norm_bound_of_unitary (hf_unitary (g * h)) c c'
    calc
      ‖(star (ContRepresentation.character lam.rep lam.continuous_rep h) * f (g * h) c c') *
          ψ.ofLp c'‖
        = ‖star (ContRepresentation.character lam.rep lam.continuous_rep h)‖ * ‖f (g * h) c c'‖ *
            ‖ψ.ofLp c'‖ := by simp
      _ ≤ (lam.dim : ℝ) * 1 * ‖ψ.ofLp c'‖ := by gcongr
      _ = (lam.dim : ℝ) * ‖ψ.ofLp c'‖ := by ring
  have hrew :
      (fun h : G ↦ star (ContRepresentation.character lam.rep lam.continuous_rep h) * u (g * h)) =
        fun h : G ↦ ∑ c' : dH,
          (star (ContRepresentation.character lam.rep lam.continuous_rep h) * f (g * h) c c') *
            ψ.ofLp c' := by
    funext h
    simp only [u, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c' _ ↦ by ring
  rw [hrew, integral_finsetSum Finset.univ fun c' _ ↦ hint c', Finset.mul_sum]
  refine Finset.sum_congr rfl fun c' _ ↦ ?_
  rw [integral_mul_const, ← mul_assoc, hchar g c c']

/-- Under the character projection condition, the explicit Fourier-restricted matrix
`ghIrrepIsometry lam f` is a complex isometry (`V_λᴴ * V_λ = 1`). -/
theorem ghIrrepIsometry_isComplexIsometry (lam : TauCeti.IrrepModel ℂ G)
    (f : G → Matrix dH dH ℂ) (hf_meas : Measurable f)
    (hf_unitary : ∀ g, f g ∈ Matrix.unitaryGroup dH ℂ)
    (hchar : ∀ (g : G) (c c' : dH),
      (lam.dim : ℂ) * ∫ h : G,
        star (ContRepresentation.character lam.rep lam.continuous_rep h) * f (g * h) c c'
          ∂TauCeti.haarProb G = f g c c') :
    IsComplexIsometry (ghIrrepIsometry lam f) := by
  rw [isComplexIsometry_iff]
  ext c₁ c₂
  have hinner :
      ⟪Matrix.toEuclideanLin (ghIrrepIsometry lam f) (EuclideanSpace.single c₁ (1 : ℂ)),
        Matrix.toEuclideanLin (ghIrrepIsometry lam f) (EuclideanSpace.single c₂ (1 : ℂ))⟫_ℂ =
        ⟪EuclideanSpace.single c₁ (1 : ℂ), EuclideanSpace.single c₂ (1 : ℂ)⟫_ℂ := by
    rw [← ghFourierMap_ghEmbed lam f hf_meas hf_unitary,
      ← ghFourierMap_ghEmbed lam f hf_meas hf_unitary,
      ghFourierMap_inner_of_mem lam
        (ghEmbed_coord_mem_peterWeylBlock lam f hf_meas hf_unitary hchar _)
        (ghEmbed_coord_mem_peterWeylBlock lam f hf_meas hf_unitary hchar _),
      ghEmbed_inner]
  have hLHS :
      ⟪Matrix.toEuclideanLin (ghIrrepIsometry lam f) (EuclideanSpace.single c₁ (1 : ℂ)),
        Matrix.toEuclideanLin (ghIrrepIsometry lam f) (EuclideanSpace.single c₂ (1 : ℂ))⟫_ℂ =
        ((ghIrrepIsometry lam f)ᴴ * ghIrrepIsometry lam f) c₁ c₂ := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply, Matrix.mulVec,
      dotProduct, Pi.star_apply, PiLp.ofLp_single, Matrix.mul_apply, Matrix.conjTranspose_apply]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp [Pi.single_apply, mul_comm]
  have hRHS :
      ⟪EuclideanSpace.single c₁ (1 : ℂ), EuclideanSpace.single c₂ (1 : ℂ)⟫_ℂ =
        (1 : Matrix dH dH ℂ) c₁ c₂ := by
    simp [EuclideanSpace.inner_single_left, Matrix.one_apply]
  rw [← hLHS, hinner, hRHS]

/-- **Irreducible Gowers–Hatami Theorem for Compact Groups**: under the
character projection condition `d_λ 𝔼_{h ∈ G} conj(χ_λ(h)) f(g h) = f(g)`, the explicit isometry
`V_λ = ghIrrepIsometry lam f` satisfies
`‖V_λ f(h) - (λ(h) ⊗ I) V_λ‖_ρ^2 = 𝔼_{g ∈ G} ‖f(g) f(h) - f(g h)‖_ρ^2`. -/
theorem thm_gowers_hatami_irrep (lam : TauCeti.IrrepModel ℂ G)
    (f : G → Matrix dH dH ℂ) (hf_meas : Measurable f)
    (hf_unitary : ∀ g, f g ∈ Matrix.unitaryGroup dH ℂ)
    (hchar : ∀ (g : G) (c c' : dH),
      (lam.dim : ℂ) * ∫ h : G,
        star (ContRepresentation.character lam.rep lam.continuous_rep h) * f (g * h) c c'
          ∂TauCeti.haarProb G = f g c c')
    (h : G) (ρ : Matrix dH dH ℂ) :
    stateSeminormSq ρ
        (ghIrrepIsometry lam f * f h -
          (irrepModelMatrix lam h ⊗ₖ (1 : Matrix (Fin lam.dim × dH) (Fin lam.dim × dH) ℂ)) *
            ghIrrepIsometry lam f) =
      ∫ g : G, stateSeminormSq ρ (f g * f h - f (g * h)) ∂TauCeti.haarProb G := by
  let D : EuclideanSpace ℂ dH →L[ℂ] Lp (EuclideanSpace ℂ dH) 2 (TauCeti.haarProb G) :=
    (ghEmbed f hf_meas hf_unitary).comp (Matrix.toEuclideanLin (f h)).toContinuousLinearMap -
      (ghRightAct h).comp (ghEmbed f hf_meas hf_unitary)
  let W : Matrix (Fin lam.dim × (Fin lam.dim × dH)) dH ℂ :=
    ghIrrepIsometry lam f * f h -
      (irrepModelMatrix lam h ⊗ₖ (1 : Matrix (Fin lam.dim × dH) (Fin lam.dim × dH) ℂ)) *
        ghIrrepIsometry lam f
  have hcomp : (ghFourierMap lam).comp D = (Matrix.toEuclideanLin W).toContinuousLinearMap := by
    ext1 ψ
    change ghFourierMap lam
        (ghEmbed f hf_meas hf_unitary (Matrix.toEuclideanLin (f h) ψ) -
          ghRightAct h (ghEmbed f hf_meas hf_unitary ψ)) =
      Matrix.toEuclideanLin W ψ
    rw [map_sub, ghFourierMap_ghEmbed, ghFourierMap_ghRightAct, ghFourierMap_ghEmbed]
    simp only [W, toEuclideanLin_sub_apply, toEuclideanLin_mul_apply]
  have hmem (ψ : EuclideanSpace ℂ dH) (c : dH) :
      ghCoord c (D ψ) ∈ TauCeti.peterWeylBlock (conjIrrepModel lam) := by
    change ghCoord c
        (ghEmbed f hf_meas hf_unitary (Matrix.toEuclideanLin (f h) ψ) -
          ghRightAct h (ghEmbed f hf_meas hf_unitary ψ)) ∈
      TauCeti.peterWeylBlock (conjIrrepModel lam)
    rw [map_sub, ghCoord_ghRightAct]
    exact Submodule.sub_mem _
      (ghEmbed_coord_mem_peterWeylBlock lam f hf_meas hf_unitary hchar _ c)
      (TauCeti.rightRegularLp_mem_peterWeylBlock (conjIrrepModel lam) h
        (ghEmbed_coord_mem_peterWeylBlock lam f hf_meas hf_unitary hchar ψ c))
  have hsem : opStateSeminormSq ρ ((ghFourierMap lam).comp D) = opStateSeminormSq ρ D := by
    simp only [opStateSeminormSq_def, ContinuousLinearMap.comp_apply]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact ghFourierMap_inner_of_mem lam (hmem _) (hmem _)
  rw [← opStateSeminormSq_toEuclideanLin ρ W, ← hcomp, hsem]
  exact thm_gowers_hatami f hf_meas hf_unitary h ρ

end TheoremGHIrrep

/-! ### Matrix-representation and finite-group specializations -/

section MatrixIrrepSpecialization

/-- The complex representation `G →* Module.End ℂ (EuclideanSpace ℂ dRep)` induced by a matrix
group homomorphism `lam : G →* Matrix dRep dRep ℂ`. -/
noncomputable def matrixRepresentation {G dRep : Type*} [Group G] [Fintype dRep] [DecidableEq dRep]
    (lam : G →* Matrix dRep dRep ℂ) :
    Representation ℂ G (EuclideanSpace ℂ dRep) where
  toFun g := Matrix.toEuclideanLin (lam g)
  map_one' := by
    ext v
    simp
  map_mul' g h := by
    ext v
    simp only [map_mul, mul_apply_eq_comp, toEuclideanLin_mul_apply]

/-- The explicit irreducible Gowers–Hatami extraction matrix on an arbitrary finite representation
index type `dRep` for a compact topological group `G`. -/
noncomputable def ghMatrixIrrepIsometry {G dRep dH : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [Fintype dRep]
    (lam : G → Matrix dRep dRep ℂ) (f : G → Matrix dH dH ℂ) :
    Matrix (dRep × (dRep × dH)) dH ℂ :=
  Matrix.of fun p c' ↦
    (Real.sqrt (Fintype.card dRep) : ℂ) *
      ∫ g : G, (lam g)ᴴ p.1 p.2.1 * f g p.2.2 c' ∂TauCeti.haarProb G

theorem ghMatrixIrrepIsometry_apply {G dRep dH : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [Fintype dRep]
    (lam : G → Matrix dRep dRep ℂ) (f : G → Matrix dH dH ℂ) (a b : dRep) (c c' : dH) :
    ghMatrixIrrepIsometry lam f (a, (b, c)) c' =
      (Real.sqrt (Fintype.card dRep) : ℂ) *
        ∫ g : G, (lam g)ᴴ a b * f g c c' ∂TauCeti.haarProb G :=
  rfl

private noncomputable def reindexedRep {G dRep : Type*} [Group G]
    [Fintype dRep] [DecidableEq dRep]
    (lam : G →* Matrix dRep dRep ℂ) (e : dRep ≃ Fin (Fintype.card dRep)) :
    ContRepresentation ℂ G (EuclideanSpace ℂ (Fin (Fintype.card dRep))) :=
  ContRepresentation.ofMonoidHom
    { toFun := fun g ↦ (Matrix.toEuclideanLin (Matrix.reindex e e (lam g))).toContinuousLinearMap
      map_one' := by ext1 v; simp
      map_mul' := fun g h ↦ by
        ext1 v
        change Matrix.toEuclideanLin (Matrix.reindex e e (lam (g * h))) v =
          Matrix.toEuclideanLin (Matrix.reindex e e (lam g))
            (Matrix.toEuclideanLin (Matrix.reindex e e (lam h)) v)
        rw [map_mul, ← toEuclideanLin_mul_apply, Matrix.reindex_apply, Matrix.reindex_apply,
          Matrix.reindex_apply, Matrix.submatrix_mul_equiv] }

private lemma reindexedRep_conj {G dRep : Type*} [Group G]
    [Fintype dRep] [DecidableEq dRep]
    (lam : G →* Matrix dRep dRep ℂ) (e : dRep ≃ Fin (Fintype.card dRep)) (g : G)
    (v : EuclideanSpace ℂ dRep) :
    reindexedRep lam e g (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e v) =
      LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e (matrixRepresentation lam g v) := by
  ext i
  change (Matrix.toEuclideanLin (Matrix.reindex e e (lam g))
      (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e v)).ofLp i =
    (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e (Matrix.toEuclideanLin (lam g) v)).ofLp i
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.reindex_apply,
    Matrix.submatrix_apply, LinearIsometryEquiv.piLpCongrLeft_apply]
  exact Fintype.sum_equiv e.symm _ _ fun j ↦ rfl

private noncomputable def irrepModelOfMatrixHom {G dRep : Type*} [Group G] [TopologicalSpace G]
    [Fintype dRep] [DecidableEq dRep]
    (lam : G →* Matrix dRep dRep ℂ)
    (hlam_cont : Continuous lam)
    (hlam_unitary : ∀ g, lam g ∈ Matrix.unitaryGroup dRep ℂ)
    (hlam_irred : (matrixRepresentation lam).IsIrreducible)
    (e : dRep ≃ Fin (Fintype.card dRep)) :
    TauCeti.IrrepModel ℂ G where
  dim := Fintype.card dRep
  rep := reindexedRep lam e
  continuous_rep := by
    let L : Matrix (Fin (Fintype.card dRep)) (Fin (Fintype.card dRep)) ℂ →ₗ[ℂ]
        (EuclideanSpace ℂ (Fin (Fintype.card dRep)) →L[ℂ]
          EuclideanSpace ℂ (Fin (Fintype.card dRep))) :=
      { toFun := fun M ↦ (Matrix.toEuclideanLin M).toContinuousLinearMap
        map_add' := fun M N ↦ by ext1 v; simp
        map_smul' := fun c M ↦ by ext1 v; simp }
    have hreidx_cont : Continuous (fun g : G ↦ Matrix.reindex e e (lam g)) :=
      continuous_pi fun i ↦ continuous_pi fun j ↦
        (continuous_apply (e.symm j)).comp ((continuous_apply (e.symm i)).comp hlam_cont)
    exact L.continuous_of_finiteDimensional.comp hreidx_cont
  isUnitary := by
    let reidx := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e
    rw [ContRepresentation.isUnitary_iff_norm_map]
    intro g v
    have hv : v = reidx (reidx.symm v) := (reidx.apply_symm_apply v).symm
    rw [hv, reindexedRep_conj, reidx.norm_map, reidx.norm_map]
    exact norm_toEuclideanLin_unitary (hlam_unitary g) (reidx.symm v)
  isIrreducible := by
    let reidx := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e
    exact Representation.isIrreducible_of_linearEquiv reidx.toLinearEquiv
      (fun g v ↦ (reindexedRep_conj lam e g v).symm) hlam_irred

private lemma irrepModelMatrix_irrepModelOfMatrixHom_apply {G dRep : Type*}
    [Group G] [TopologicalSpace G] [Fintype dRep] [DecidableEq dRep]
    (lam : G →* Matrix dRep dRep ℂ) (hlam_cont : Continuous lam)
    (hlam_unitary : ∀ g, lam g ∈ Matrix.unitaryGroup dRep ℂ)
    (hlam_irred : (matrixRepresentation lam).IsIrreducible)
    (e : dRep ≃ Fin (Fintype.card dRep)) (g : G) (a b : Fin (Fintype.card dRep)) :
    irrepModelMatrix (irrepModelOfMatrixHom lam hlam_cont hlam_unitary hlam_irred e) g a b =
      Matrix.reindex e e (lam g) a b := by
  change ⟪(irrepModelOfMatrixHom lam hlam_cont hlam_unitary hlam_irred e).basis a,
      (irrepModelOfMatrixHom lam hlam_cont hlam_unitary hlam_irred e).rep g
        ((irrepModelOfMatrixHom lam hlam_cont hlam_unitary hlam_irred e).basis b)⟫_ℂ =
    Matrix.reindex e e (lam g) a b
  rw [TauCeti.IrrepModel.basis_def]
  change ⟪EuclideanSpace.basisFun (Fin (Fintype.card dRep)) ℂ a,
      Matrix.toEuclideanLin (Matrix.reindex e e (lam g))
        (EuclideanSpace.basisFun (Fin (Fintype.card dRep)) ℂ b)⟫_ℂ =
    Matrix.reindex e e (lam g) a b
  rw [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_apply,
    EuclideanSpace.inner_single_left]
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, PiLp.ofLp_single, Pi.single_apply,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, map_one, one_mul]

private lemma character_irrepModelOfMatrixHom {G dRep : Type*} [Group G] [TopologicalSpace G]
    [Fintype dRep] [DecidableEq dRep]
    (lam : G →* Matrix dRep dRep ℂ) (hlam_cont : Continuous lam)
    (hlam_unitary : ∀ g, lam g ∈ Matrix.unitaryGroup dRep ℂ)
    (hlam_irred : (matrixRepresentation lam).IsIrreducible)
    (e : dRep ≃ Fin (Fintype.card dRep)) (g : G) :
    ContRepresentation.character (irrepModelOfMatrixHom lam hlam_cont hlam_unitary hlam_irred e).rep
        (irrepModelOfMatrixHom lam hlam_cont hlam_unitary hlam_irred e).continuous_rep g =
      (lam g).trace := by
  rw [← trace_irrepModelMatrix]; simp only [Matrix.trace, Matrix.diag_apply]
  trans ∑ a : Fin (Fintype.card dRep), Matrix.reindex e e (lam g) a a
  · exact Finset.sum_congr rfl fun a _ ↦
      irrepModelMatrix_irrepModelOfMatrixHom_apply lam hlam_cont hlam_unitary hlam_irred e g a a
  · simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
    exact Fintype.sum_equiv e.symm _ _ fun a ↦ rfl

private lemma char_proj_irrepModelOfMatrixHom {G dRep dH : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [Fintype dRep] [DecidableEq dRep]
    (lam : G →* Matrix dRep dRep ℂ) (hlam_cont : Continuous lam)
    (hlam_unitary : ∀ g, lam g ∈ Matrix.unitaryGroup dRep ℂ)
    (hlam_irred : (matrixRepresentation lam).IsIrreducible)
    (e : dRep ≃ Fin (Fintype.card dRep)) (f : G → Matrix dH dH ℂ)
    (hchar : ∀ (g : G) (c c' : dH),
      (Fintype.card dRep : ℂ) * ∫ h : G,
        star (lam h).trace * f (g * h) c c' ∂TauCeti.haarProb G = f g c c') :
    let M := irrepModelOfMatrixHom lam hlam_cont hlam_unitary hlam_irred e
    ∀ (g : G) (c₁ c₂ : dH),
      (M.dim : ℂ) * ∫ h : G,
        star (ContRepresentation.character M.rep M.continuous_rep h) * f (g * h) c₁ c₂
          ∂TauCeti.haarProb G = f g c₁ c₂ := by
  intro M g c₁ c₂
  have hpt : (fun h : G ↦
      star (ContRepresentation.character M.rep M.continuous_rep h) * f (g * h) c₁ c₂) =
      fun h : G ↦ star (lam h).trace * f (g * h) c₁ c₂ :=
    funext fun h ↦ congrArg (fun z ↦ star z * f (g * h) c₁ c₂)
      (character_irrepModelOfMatrixHom lam hlam_cont hlam_unitary hlam_irred e h)
  rw [hpt]; exact hchar g c₁ c₂

private lemma ghMatrixIrrepIsometry_entry_eq {G dRep dH : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [Fintype dRep] [DecidableEq dRep]
    (lam : G →* Matrix dRep dRep ℂ) (hlam_cont : Continuous lam)
    (hlam_unitary : ∀ g, lam g ∈ Matrix.unitaryGroup dRep ℂ)
    (hlam_irred : (matrixRepresentation lam).IsIrreducible)
    (e : dRep ≃ Fin (Fintype.card dRep)) (f : G → Matrix dH dH ℂ)
    (p : dRep × (dRep × dH)) (c' : dH) :
    let M := irrepModelOfMatrixHom lam hlam_cont hlam_unitary hlam_irred e
    ghMatrixIrrepIsometry lam f p c' =
      ghIrrepIsometry M f (e p.1, (e p.2.1, p.2.2)) c' := by
  rcases p with ⟨a, b, c⟩; dsimp only; rw [ghMatrixIrrepIsometry_apply]
  change (Real.sqrt (Fintype.card dRep) : ℂ) *
      ∫ g : G, (lam g)ᴴ a b * f g c c' ∂TauCeti.haarProb G =
    (Real.sqrt (Fintype.card dRep) : ℂ) *
      ∫ g : G, (irrepModelMatrix (irrepModelOfMatrixHom lam hlam_cont hlam_unitary hlam_irred e)
        g)ᴴ (e a) (e b) * f g c c' ∂TauCeti.haarProb G
  congr 1; refine integral_congr_ae (ae_of_all _ fun g ↦ ?_)
  change star (lam g b a) * f g c c' =
    star (irrepModelMatrix (irrepModelOfMatrixHom lam hlam_cont hlam_unitary hlam_irred e)
      g (e b) (e a)) * f g c c'
  rw [irrepModelMatrix_irrepModelOfMatrixHom_apply]; simp [Matrix.reindex_apply]

/-- Compact-group irreducible Gowers–Hatami isometry theorem for a continuous unitary irreducible
matrix representation `lam : G →* Matrix dRep dRep ℂ` on an arbitrary finite index type `dRep`. -/
theorem ghMatrixIrrepIsometry_isComplexIsometry {G dRep dH : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [Fintype dRep] [DecidableEq dRep] [Fintype dH] [DecidableEq dH]
    (lam : G →* Matrix dRep dRep ℂ) (hlam_cont : Continuous lam)
    (hlam_unitary : ∀ g, lam g ∈ Matrix.unitaryGroup dRep ℂ)
    (hlam_irred : (matrixRepresentation lam).IsIrreducible)
    (f : G → Matrix dH dH ℂ) (hf_meas : Measurable f)
    (hf_unitary : ∀ g, f g ∈ Matrix.unitaryGroup dH ℂ)
    (hchar : ∀ (g : G) (c c' : dH),
      (Fintype.card dRep : ℂ) * ∫ h : G,
        star (lam h).trace * f (g * h) c c' ∂TauCeti.haarProb G = f g c c') :
    IsComplexIsometry (ghMatrixIrrepIsometry lam f) := by
  let e : dRep ≃ Fin (Fintype.card dRep) := Fintype.equivFin dRep
  let M := irrepModelOfMatrixHom lam hlam_cont hlam_unitary hlam_irred e
  have hiso := ghIrrepIsometry_isComplexIsometry M f hf_meas hf_unitary
    (char_proj_irrepModelOfMatrixHom lam hlam_cont hlam_unitary hlam_irred e f hchar)
  let eRow : dRep × (dRep × dH) ≃ Fin M.dim × (Fin M.dim × dH) :=
    e.prodCongr (e.prodCongr (Equiv.refl dH))
  have hentry (p : dRep × (dRep × dH)) (c' : dH) :
      ghMatrixIrrepIsometry lam f p c' = ghIrrepIsometry M f (eRow p) c' :=
    ghMatrixIrrepIsometry_entry_eq lam hlam_cont hlam_unitary hlam_irred e f p c'
  rw [isComplexIsometry_iff] at hiso ⊢; ext c₁ c₂
  rw [← hiso, Matrix.mul_apply, Matrix.mul_apply]; simp only [Matrix.conjTranspose_apply]
  exact Fintype.sum_equiv eRow _ _ fun p ↦ by rw [hentry p c₁, hentry p c₂]

/-- Compact-group irreducible Gowers–Hatami defect identity for a continuous unitary irreducible
matrix representation `lam : G →* Matrix dRep dRep ℂ` on an arbitrary finite index type `dRep`. -/
theorem thm_gowers_hatami_matrix_irrep {G dRep dH : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [Fintype dRep] [DecidableEq dRep] [Fintype dH] [DecidableEq dH]
    (lam : G →* Matrix dRep dRep ℂ) (hlam_cont : Continuous lam)
    (hlam_unitary : ∀ g, lam g ∈ Matrix.unitaryGroup dRep ℂ)
    (hlam_irred : (matrixRepresentation lam).IsIrreducible)
    (f : G → Matrix dH dH ℂ) (hf_meas : Measurable f)
    (hf_unitary : ∀ g, f g ∈ Matrix.unitaryGroup dH ℂ)
    (hchar : ∀ (g : G) (c c' : dH),
      (Fintype.card dRep : ℂ) * ∫ h : G,
        star (lam h).trace * f (g * h) c c' ∂TauCeti.haarProb G = f g c c')
    (h : G) (ρ : Matrix dH dH ℂ) :
    stateSeminormSq ρ
        (ghMatrixIrrepIsometry lam f * f h -
          (lam h ⊗ₖ (1 : Matrix (dRep × dH) (dRep × dH) ℂ)) * ghMatrixIrrepIsometry lam f) =
      ∫ g : G, stateSeminormSq ρ (f g * f h - f (g * h)) ∂TauCeti.haarProb G := by
  let e : dRep ≃ Fin (Fintype.card dRep) := Fintype.equivFin dRep
  let M := irrepModelOfMatrixHom lam hlam_cont hlam_unitary hlam_irred e
  let eRow : dRep × (dRep × dH) ≃ Fin M.dim × (Fin M.dim × dH) :=
    e.prodCongr (e.prodCongr (Equiv.refl dH))
  have hentry (p : dRep × (dRep × dH)) (c' : dH) :
      ghMatrixIrrepIsometry lam f p c' = ghIrrepIsometry M f (eRow p) c' :=
    ghMatrixIrrepIsometry_entry_eq lam hlam_cont hlam_unitary hlam_irred e f p c'
  let A : Matrix (dRep × (dRep × dH)) dH ℂ :=
    ghMatrixIrrepIsometry lam f * f h -
      (lam h ⊗ₖ (1 : Matrix (dRep × dH) (dRep × dH) ℂ)) * ghMatrixIrrepIsometry lam f
  let B : Matrix (Fin M.dim × (Fin M.dim × dH)) dH ℂ :=
    ghIrrepIsometry M f * f h -
      (irrepModelMatrix M h ⊗ₖ (1 : Matrix (Fin M.dim × dH) (Fin M.dim × dH) ℂ)) *
        ghIrrepIsometry M f
  have hAB (p : dRep × (dRep × dH)) (c' : dH) : A p c' = B (eRow p) c' := by
    rcases p with ⟨a, b, c⟩; simp only [A, B, Matrix.sub_apply, Matrix.mul_apply]; congr 1
    · exact Finset.sum_congr rfl fun k _ ↦ by rw [hentry]
    · refine Fintype.sum_equiv eRow _ _ fun q ↦ ?_
      rcases q with ⟨a', b', c''⟩
      have hlam_eq : lam h a a' = irrepModelMatrix M h (e a) (e a') := by
        rw [irrepModelMatrix_irrepModelOfMatrixHom_apply]; simp [Matrix.reindex_apply]
      have hone_eq : (1 : Matrix (dRep × dH) (dRep × dH) ℂ) (b, c) (b', c'') =
          (1 : Matrix (Fin M.dim × dH) (Fin M.dim × dH) ℂ) (e b, c) (e b', c'') := by
        rw [Matrix.one_apply, Matrix.one_apply]
        exact if_congr ⟨fun h ↦ by cases h; rfl,
          fun h ↦ Prod.ext (e.injective (Prod.mk.inj h).1) (Prod.mk.inj h).2⟩ rfl rfl
      exact congrArg₂ (· * ·) (congrArg₂ (· * ·) hlam_eq hone_eq) (hentry (a', (b', c'')) c')
  have hmul_eq : Aᴴ * A = Bᴴ * B := by
    ext c₁ c₂; rw [Matrix.mul_apply, Matrix.mul_apply]; simp only [Matrix.conjTranspose_apply]
    exact Fintype.sum_equiv eRow _ _ fun p ↦ by rw [hAB p c₁, hAB p c₂]
  have hsem : stateSeminormSq ρ A = stateSeminormSq ρ B := by
    rw [stateSeminormSq_def, stateSeminormSq_def, hmul_eq]
  rw [hsem]
  exact thm_gowers_hatami_irrep M f hf_meas hf_unitary
    (char_proj_irrepModelOfMatrixHom lam hlam_cont hlam_unitary hlam_irred e f hchar) h ρ

/-- The explicit finite-group irreducible Gowers–Hatami extraction matrix
`V_λ : Matrix (dRep × (dRep × dH)) dH ℂ` defined by
`(V_λ)_{(a, (b, c)), c'} = √|dRep| * |G|⁻¹ * ∑_{g ∈ G} λ(g)ᴴ_{ab} f(g)_{c, c'}`. -/
noncomputable def ghIrrepIsometryFin {G dRep dH : Type*} [Fintype G] [Fintype dRep]
    (lam : G → Matrix dRep dRep ℂ) (f : G → Matrix dH dH ℂ) :
    Matrix (dRep × (dRep × dH)) dH ℂ :=
  Matrix.of fun p c' ↦
    (Real.sqrt (Fintype.card dRep) : ℂ) *
      ((Fintype.card G : ℂ)⁻¹ * ∑ g : G, (lam g)ᴴ p.1 p.2.1 * f g p.2.2 c')

theorem ghIrrepIsometryFin_apply {G dRep dH : Type*} [Fintype G] [Fintype dRep]
    (lam : G → Matrix dRep dRep ℂ) (f : G → Matrix dH dH ℂ) (a b : dRep) (c c' : dH) :
    ghIrrepIsometryFin lam f (a, (b, c)) c' =
      (Real.sqrt (Fintype.card dRep) : ℂ) *
        ((Fintype.card G : ℂ)⁻¹ * ∑ g : G, (lam g)ᴴ a b * f g c c') :=
  rfl

private lemma ghMatrixIrrepIsometry_eq_fin {G dRep dH : Type*} [Group G] [Fintype G]
    [TopologicalSpace G] [DiscreteTopology G] [MeasurableSpace G] [BorelSpace G]
    [Fintype dRep] (lam : G → Matrix dRep dRep ℂ) (f : G → Matrix dH dH ℂ) :
    ghMatrixIrrepIsometry lam f = ghIrrepIsometryFin lam f := by
  ext ⟨a, b, c⟩ c'
  rw [ghMatrixIrrepIsometry_apply, ghIrrepIsometryFin_apply,
    TauCeti.integral_haarProb_eq_inv_mul_sum, Nat.card_eq_fintype_card]

private lemma char_proj_haar_of_fin {G dRep dH : Type*} [Group G] [Fintype G]
    [TopologicalSpace G] [DiscreteTopology G] [MeasurableSpace G] [BorelSpace G]
    [Fintype dRep] (lam : G → Matrix dRep dRep ℂ) (f : G → Matrix dH dH ℂ)
    (hchar : ∀ g : G,
      (Fintype.card dRep : ℂ) •
        ((Fintype.card G : ℂ)⁻¹ • ∑ h : G, star (lam h).trace • f (g * h)) = f g) :
    ∀ (g : G) (c c' : dH),
      (Fintype.card dRep : ℂ) * ∫ h : G,
        star (lam h).trace * f (g * h) c c' ∂TauCeti.haarProb G = f g c c' := by
  intro g c c'
  rw [TauCeti.integral_haarProb_eq_inv_mul_sum, Nat.card_eq_fintype_card]
  have hpt := congrFun (congrFun (hchar g) c) c'
  simpa [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul] using hpt

/-- Finite-group specialization of the irreducible Gowers–Hatami isometry theorem: for a finite
group `G`, unitary irreducible matrix representation `lam : G →* Matrix dRep dRep ℂ`, and
unitary-valued `f : G → Matrix dH dH ℂ` satisfying the finite character projection condition,
`ghIrrepIsometryFin lam f` is a complex isometry. -/
theorem ghIrrepIsometryFin_isComplexIsometry {G dRep dH : Type*} [Group G] [Fintype G]
    [Fintype dRep] [DecidableEq dRep] [Fintype dH] [DecidableEq dH]
    (lam : G →* Matrix dRep dRep ℂ)
    (hlam_unitary : ∀ g, lam g ∈ Matrix.unitaryGroup dRep ℂ)
    (hlam_irred : (matrixRepresentation lam).IsIrreducible)
    (f : G → Matrix dH dH ℂ)
    (hf_unitary : ∀ g, f g ∈ Matrix.unitaryGroup dH ℂ)
    (hchar : ∀ g : G,
      (Fintype.card dRep : ℂ) •
        ((Fintype.card G : ℂ)⁻¹ • ∑ h : G, star (lam h).trace • f (g * h)) = f g) :
    IsComplexIsometry (ghIrrepIsometryFin lam f) := by
  let : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  let : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  rw [← ghMatrixIrrepIsometry_eq_fin lam f]
  exact ghMatrixIrrepIsometry_isComplexIsometry lam continuous_of_discreteTopology hlam_unitary
    hlam_irred f continuous_of_discreteTopology.measurable hf_unitary
    (char_proj_haar_of_fin lam f hchar)

/-- Finite-group specialization of the irreducible Gowers–Hatami defect identity:
`‖V_λ f(h) - (λ(h) ⊗ I) V_λ‖_ρ^2 = |G|⁻¹ ∑_{g ∈ G} ‖f(g) f(h) - f(g h)‖_ρ^2`. -/
theorem thm_gowers_hatami_irrep_fin {G dRep dH : Type*} [Group G] [Fintype G]
    [Fintype dRep] [DecidableEq dRep] [Fintype dH] [DecidableEq dH]
    (lam : G →* Matrix dRep dRep ℂ)
    (hlam_unitary : ∀ g, lam g ∈ Matrix.unitaryGroup dRep ℂ)
    (hlam_irred : (matrixRepresentation lam).IsIrreducible)
    (f : G → Matrix dH dH ℂ)
    (hf_unitary : ∀ g, f g ∈ Matrix.unitaryGroup dH ℂ)
    (hchar : ∀ g : G,
      (Fintype.card dRep : ℂ) •
        ((Fintype.card G : ℂ)⁻¹ • ∑ h : G, star (lam h).trace • f (g * h)) = f g)
    (h : G) (ρ : Matrix dH dH ℂ) :
    stateSeminormSq ρ
        (ghIrrepIsometryFin lam f * f h -
          (lam h ⊗ₖ (1 : Matrix (dRep × dH) (dRep × dH) ℂ)) * ghIrrepIsometryFin lam f) =
      (Fintype.card G : ℝ)⁻¹ * ∑ g : G, stateSeminormSq ρ (f g * f h - f (g * h)) := by
  let : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  let : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  rw [← ghMatrixIrrepIsometry_eq_fin lam f]
  have hthm := thm_gowers_hatami_matrix_irrep lam continuous_of_discreteTopology hlam_unitary
    hlam_irred f continuous_of_discreteTopology.measurable hf_unitary
    (char_proj_haar_of_fin lam f hchar) h ρ
  rw [TauCeti.integral_haarProb_eq_inv_mul_sum, Nat.card_eq_fintype_card] at hthm
  exact hthm

end MatrixIrrepSpecialization

end Papers.arxiv_2610_06755
