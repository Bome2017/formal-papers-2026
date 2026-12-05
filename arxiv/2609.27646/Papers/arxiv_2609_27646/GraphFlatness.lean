module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bang-Yen Chen, Sharief Deshmukh, Nasser Bin
   Turki, Alina-Daniela Vîlcu, Gabriel-Eduard Vîlcu, "A Rigidity Theorem for Flat Graph
   Hypersurfaces of Variable-Returns-to-Scale Cobb--Douglas Production Functions",
   arXiv:2609.27646, https://arxiv.org/abs/2609.27646. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain
public import PaperLib.Geometry.MeanCurvatureBernstein.GraphicalHypersurface

import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Geometric Characterization of Flat Graph Hypersurfaces

Formalization of Section 4 of Chen–Deshmukh–Turki–Vîlcu–Vîlcu (*A Rigidity Theorem
for Flat Graph Hypersurfaces of Variable-Returns-to-Scale Cobb--Douglas Production Functions*,
`arXiv:2609.27646`):

1. Gauss-equation Riemann curvature tensor `Papers.arxiv_2609_27646.graphRiemannCurvature`,
   flatness predicate `Papers.arxiv_2609_27646.IsFlatGraphOn`, and Euclidean Hessian matrix
   `TauCeti.PDE.hessianMatrix`.
2. Explicit Hessian formula for the graphical Riemann curvature tensor (`\eqref{Rijkl}`).
3. Rank-one Hessian characterization of flatness and its two-dimensional
   determinant specialization.
4. Stability of Hessian rank `≤ 1` and graph flatness under affine restrictions, together with
positive and negative quadratic witnesses.

## Main declarations
- `Papers.arxiv_2609_27646.graphRiemannCurvature`, `Papers.arxiv_2609_27646.IsFlatGraphOn`.
- `Papers.arxiv_2609_27646.graphRiemannCurvature_eq_hessian`,
  `Papers.arxiv_2609_27646.graphRiemannCurvature_basis_eq`,
  `Papers.arxiv_2609_27646.graphRiemannCurvature_basis_swap_eq`.
- `Papers.arxiv_2609_27646.isFlatGraphOn_iff_rank_hessianMatrix_le_one`,
  `Papers.arxiv_2609_27646.isFlatGraphOn_fin_two_iff_det_hessianMatrix_eq_zero`.
- `Papers.arxiv_2609_27646.hessianMatrix_comp_affine`,
  `Papers.arxiv_2609_27646.rank_hessianMatrix_comp_affine_le_one`,
  `Papers.arxiv_2609_27646.isFlatGraphOn_comp_affine`.
- `Papers.arxiv_2609_27646.isFlatGraphOn_rankOneQuad_univ`,
  `Papers.arxiv_2609_27646.not_isFlatGraphOn_sumSq_univ`.

## Source correspondence
- `A_Rigidity_Theorem_for_Flat_Graph_Hypersurfaces.tex`:
  - `\eqref{Rijkl}`: `Papers.arxiv_2609_27646.graphRiemannCurvature`,
    `Papers.arxiv_2609_27646.IsFlatGraphOn`,
    `Papers.arxiv_2609_27646.graphRiemannCurvature_eq_hessian`,
    `Papers.arxiv_2609_27646.graphRiemannCurvature_basis_eq`,
    `Papers.arxiv_2609_27646.graphRiemannCurvature_basis_swap_eq`.
  - `\label{prop:flatness}`: `TauCeti.PDE.hessianMatrix`, `TauCeti.PDE.hessianMatrix_isSymm`,
    `Papers.arxiv_2609_27646.isFlatGraphOn_iff_rank_hessianMatrix_le_one`,
    `Papers.arxiv_2609_27646.isFlatGraphOn_fin_two_iff_det_hessianMatrix_eq_zero`.
  - `\label{lem:affine}`: `Papers.arxiv_2609_27646.hessianMatrix_comp_affine`,
    `Papers.arxiv_2609_27646.rank_hessianMatrix_comp_affine_le_one`,
    `Papers.arxiv_2609_27646.isFlatGraphOn_comp_affine`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2609_27646

open Function InnerProductSpace Matrix
open TauCeti.PDE (hessianMatrix hessianMatrix_apply hessianMatrix_isSymm)
open scoped ContDiff Gradient RealInnerProductSpace

/-! ### Part 1: Graph Riemann curvature and flatness -/

section BasicDefs

/-- The Gauss-equation Riemann curvature `(0, 4)`-form of the graphical immersion
`TauCeti.graphImmersion Z` at `x : ℝⁿ`:
`Rm(u, v, w, z) = ⟪B(u, z), B(v, w)⟫_ℝ - ⟪B(u, w), B(v, z)⟫_ℝ`,
where `B = TauCeti.secondFundamentalForm ℝ (TauCeti.graphImmersion Z) x`. -/
noncomputable def graphRiemannCurvature {n : ℕ} (Z : EuclideanSpace ℝ (Fin n) → ℝ)
    (x u v w z : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ⟪TauCeti.secondFundamentalForm ℝ (TauCeti.graphImmersion Z) x u z,
    TauCeti.secondFundamentalForm ℝ (TauCeti.graphImmersion Z) x v w⟫_ℝ -
    ⟪TauCeti.secondFundamentalForm ℝ (TauCeti.graphImmersion Z) x u w,
      TauCeti.secondFundamentalForm ℝ (TauCeti.graphImmersion Z) x v z⟫_ℝ

/-- Unfolding identity for `Papers.arxiv_2609_27646.graphRiemannCurvature`. -/
theorem graphRiemannCurvature_def {n : ℕ} (Z : EuclideanSpace ℝ (Fin n) → ℝ) :
    graphRiemannCurvature Z = fun x u v w z ↦
      ⟪TauCeti.secondFundamentalForm ℝ (TauCeti.graphImmersion Z) x u z,
        TauCeti.secondFundamentalForm ℝ (TauCeti.graphImmersion Z) x v w⟫_ℝ -
        ⟪TauCeti.secondFundamentalForm ℝ (TauCeti.graphImmersion Z) x u w,
          TauCeti.secondFundamentalForm ℝ (TauCeti.graphImmersion Z) x v z⟫_ℝ := by
  rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2609_27646.graphRiemannCurvature`. -/
theorem graphRiemannCurvature_apply {n : ℕ} (Z : EuclideanSpace ℝ (Fin n) → ℝ)
    (x u v w z : EuclideanSpace ℝ (Fin n)) :
    graphRiemannCurvature Z x u v w z =
      ⟪TauCeti.secondFundamentalForm ℝ (TauCeti.graphImmersion Z) x u z,
        TauCeti.secondFundamentalForm ℝ (TauCeti.graphImmersion Z) x v w⟫_ℝ -
        ⟪TauCeti.secondFundamentalForm ℝ (TauCeti.graphImmersion Z) x u w,
          TauCeti.secondFundamentalForm ℝ (TauCeti.graphImmersion Z) x v z⟫_ℝ := by
  rfl

/-- A height function `Z : ℝⁿ → ℝ` has a **flat graph hypersurface** on `U ⊆ ℝⁿ` if its
Gauss-equation Riemann curvature tensor vanishes identically at every point of `U`. -/
def IsFlatGraphOn {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (Z : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ x ∈ U, ∀ u v w z : EuclideanSpace ℝ (Fin n), graphRiemannCurvature Z x u v w z = 0

/-- Unfolding identity for `Papers.arxiv_2609_27646.IsFlatGraphOn`. -/
theorem isFlatGraphOn_def {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (Z : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsFlatGraphOn U Z =
      ∀ x ∈ U, ∀ u v w z : EuclideanSpace ℝ (Fin n), graphRiemannCurvature Z x u v w z = 0 := by
  rfl

/-- Definitional equivalence for `Papers.arxiv_2609_27646.IsFlatGraphOn`. -/
@[simp, grind =] theorem isFlatGraphOn_iff {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {Z : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsFlatGraphOn U Z ↔
      ∀ x ∈ U, ∀ u v w z : EuclideanSpace ℝ (Fin n), graphRiemannCurvature Z x u v w z = 0 :=
  Iff.rfl

/-- Restriction of `Papers.arxiv_2609_27646.IsFlatGraphOn` to a subset `U₁ ⊆ U₂`. -/
theorem IsFlatGraphOn.mono_set {n : ℕ} {U₁ U₂ : Set (EuclideanSpace ℝ (Fin n))}
    {Z : EuclideanSpace ℝ (Fin n) → ℝ} (hZ : IsFlatGraphOn U₂ Z) (hsub : U₁ ⊆ U₂) :
    IsFlatGraphOn U₁ Z :=
  fun x hx ↦ hZ x (hsub hx)

end BasicDefs

/-! ### Part 2: Explicit Hessian curvature formula -/

section CurvatureFormula

private lemma inner_secondFundamentalForm_graphImmersion {n : ℕ}
    {Z : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hZ : ContDiffAt ℝ 2 Z x) (a b c d : EuclideanSpace ℝ (Fin n)) :
    ⟪TauCeti.secondFundamentalForm ℝ (TauCeti.graphImmersion Z) x a b,
      TauCeti.secondFundamentalForm ℝ (TauCeti.graphImmersion Z) x c d⟫_ℝ =
      (fderiv ℝ (fderiv ℝ Z) x a b * fderiv ℝ (fderiv ℝ Z) x c d) / (1 + ‖∇ Z x‖ ^ 2) := by
  have hdiff : DifferentiableAt ℝ Z x := hZ.differentiableAt (by norm_num)
  have hab : TauCeti.secondFundamentalForm ℝ (TauCeti.graphImmersion Z) x a b =
      ⟪TauCeti.graphUpwardNormal Z x,
          TauCeti.secondFundamentalForm ℝ (TauCeti.graphImmersion Z) x a b⟫_ℝ •
        TauCeti.graphUpwardNormal Z x :=
    (TauCeti.mem_orthogonal_fderiv_graphImmersion_iff hdiff).mp
      (TauCeti.secondFundamentalForm_apply_mem_orthogonal (TauCeti.graphImmersion Z) x a b)
  have hcd : TauCeti.secondFundamentalForm ℝ (TauCeti.graphImmersion Z) x c d =
      ⟪TauCeti.graphUpwardNormal Z x,
          TauCeti.secondFundamentalForm ℝ (TauCeti.graphImmersion Z) x c d⟫_ℝ •
        TauCeti.graphUpwardNormal Z x :=
    (TauCeti.mem_orthogonal_fderiv_graphImmersion_iff hdiff).mp
      (TauCeti.secondFundamentalForm_apply_mem_orthogonal (TauCeti.graphImmersion Z) x c d)
  rw [hab, hcd, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, TauCeti.norm_graphUpwardNormal_eq_one, one_pow, mul_one,
    TauCeti.inner_graphUpwardNormal_secondFundamentalForm hZ,
    TauCeti.inner_graphUpwardNormal_secondFundamentalForm hZ,
    ← TauCeti.sq_graphAreaElement Z x, div_eq_mul_inv]
  ring

/-- **Gauss equation for graphical hypersurfaces**: for `Z` of class `C²` at `x`,
`graphRiemannCurvature Z x u v w z =
  (D²Z(x)(u, z) * D²Z(x)(v, w) - D²Z(x)(u, w) * D²Z(x)(v, z)) / (1 + ‖∇ Z x‖²)`. -/
theorem graphRiemannCurvature_eq_hessian {n : ℕ} {Z : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hZ : ContDiffAt ℝ 2 Z x)
    (u v w z : EuclideanSpace ℝ (Fin n)) :
    graphRiemannCurvature Z x u v w z =
      (fderiv ℝ (fderiv ℝ Z) x u z * fderiv ℝ (fderiv ℝ Z) x v w -
        fderiv ℝ (fderiv ℝ Z) x u w * fderiv ℝ (fderiv ℝ Z) x v z) / (1 + ‖∇ Z x‖ ^ 2) := by
  rw [graphRiemannCurvature_apply, inner_secondFundamentalForm_graphImmersion hZ,
    inner_secondFundamentalForm_graphImmersion hZ, sub_div]

/-- **Coordinate formula for the graphical Riemann curvature tensor**: on standard basis vectors
`eᵢ, eⱼ, eₖ, eₗ`, `Rm(eᵢ, eⱼ, eₖ, eₗ) = (Z_{il} Z_{jk} - Z_{ik} Z_{jl}) / (1 + ‖∇ Z x‖²)`. -/
theorem graphRiemannCurvature_basis_eq {n : ℕ} {Z : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hZ : ContDiffAt ℝ 2 Z x) (i j k l : Fin n) :
    graphRiemannCurvature Z x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
        (EuclideanSpace.single k 1) (EuclideanSpace.single l 1) =
      (hessianMatrix Z x i l * hessianMatrix Z x j k -
        hessianMatrix Z x i k * hessianMatrix Z x j l) / (1 + ‖∇ Z x‖ ^ 2) := by
  rw [graphRiemannCurvature_eq_hessian hZ]
  simp only [hessianMatrix_apply]

/-- **Coordinate formula with last-pair convention**: swapping the last two basis arguments gives
`Rm(eᵢ, eⱼ, eₗ, eₖ) = (Z_{ik} Z_{jl} - Z_{il} Z_{jk}) / (1 + ‖∇ Z x‖²)`. -/
theorem graphRiemannCurvature_basis_swap_eq {n : ℕ} {Z : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hZ : ContDiffAt ℝ 2 Z x) (i j k l : Fin n) :
    graphRiemannCurvature Z x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
        (EuclideanSpace.single l 1) (EuclideanSpace.single k 1) =
      (hessianMatrix Z x i k * hessianMatrix Z x j l -
        hessianMatrix Z x i l * hessianMatrix Z x j k) / (1 + ‖∇ Z x‖ ^ 2) := by
  simpa using graphRiemannCurvature_basis_eq hZ i j l k

end CurvatureFormula

/-! ### Part 3: Rank-one Hessian flatness characterization -/

section PropositionFlatness

private lemma basis_expand_euclidean {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    v = ∑ i : Fin n, v i • EuclideanSpace.single i (1 : ℝ) := by
  ext i
  simp [Pi.single_apply]

private lemma fderiv_fderiv_expand {n : ℕ} (Z : EuclideanSpace ℝ (Fin n) → ℝ)
    (x a b : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fderiv ℝ Z) x a b =
      ∑ i : Fin n, ∑ j : Fin n, a i * b j * hessianMatrix Z x i j := by
  have ha : fderiv ℝ (fderiv ℝ Z) x a =
      ∑ i : Fin n, a i • fderiv ℝ (fderiv ℝ Z) x (EuclideanSpace.single i 1) := by
    conv_lhs => rw [basis_expand_euclidean a]
    simp only [map_sum, map_smul]
  rw [ha]
  simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hb : fderiv ℝ (fderiv ℝ Z) x (EuclideanSpace.single i 1) b =
      ∑ j : Fin n, b j * hessianMatrix Z x i j := by
    conv_lhs => rw [basis_expand_euclidean b]
    simp only [map_sum, map_smul, smul_eq_mul, hessianMatrix_apply]
  rw [hb, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

private lemma hessian_minor_pair_eq_zero_of_rank_le_one {n : ℕ}
    {H : Matrix (Fin n) (Fin n) ℝ} (hr : H.rank ≤ 1) (i j k l : Fin n) :
    H i l * H j k - H i k * H j l = 0 := by
  by_cases hij : i = j
  · subst hij; ring
  by_cases hkl : k = l
  · subst hkl; ring
  let r : Fin 2 ↪ Fin n :=
    ⟨fun a ↦ if a = 0 then i else j, fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;> simp_all⟩
  let c : Fin 2 ↪ Fin n :=
    ⟨fun a ↦ if a = 0 then l else k, fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;> simp_all⟩
  have hminor := Matrix.rank_le_iff_forall_det_submatrix_eq_zero.mp hr r c
  have hr0 : r 0 = i := rfl
  have hr1 : r 1 = j := rfl
  have hc0 : c 0 = l := rfl
  have hc1 : c 1 = k := rfl
  rw [Matrix.det_fin_two, Matrix.submatrix_apply, Matrix.submatrix_apply,
    Matrix.submatrix_apply, Matrix.submatrix_apply, hr0, hr1, hc0, hc1] at hminor
  exact hminor

/-- **Rank-one Hessian flatness characterization**: for `U ⊆ ℝⁿ` open and `Z ∈ C²(U)`, the
graph hypersurface of `Z` is flat on `U` if and only if `rank (D²Z(x)) ≤ 1` for every `x ∈ U`. -/
theorem isFlatGraphOn_iff_rank_hessianMatrix_le_one {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {Z : EuclideanSpace ℝ (Fin n) → ℝ}
    (hU : IsOpen U) (hZ : ContDiffOn ℝ 2 Z U) :
    IsFlatGraphOn U Z ↔ ∀ x ∈ U, (hessianMatrix Z x).rank ≤ 1 := by
  constructor
  · intro hflat x hxU
    have hx : ContDiffAt ℝ 2 Z x := hZ.contDiffAt (hU.mem_nhds hxU)
    rw [Matrix.rank_le_iff_forall_det_submatrix_eq_zero]
    intro r c
    have hcurv := hflat x hxU (EuclideanSpace.single (r 0) 1) (EuclideanSpace.single (r 1) 1)
      (EuclideanSpace.single (c 1) 1) (EuclideanSpace.single (c 0) 1)
    rw [graphRiemannCurvature_basis_eq hx] at hcurv
    have hden : (1 + ‖∇ Z x‖ ^ 2) ≠ 0 := by positivity
    have hnum : hessianMatrix Z x (r 0) (c 0) * hessianMatrix Z x (r 1) (c 1) -
        hessianMatrix Z x (r 0) (c 1) * hessianMatrix Z x (r 1) (c 0) = 0 :=
      (div_eq_zero_iff.mp hcurv).resolve_right hden
    simpa [Matrix.det_fin_two] using hnum
  · intro hrank x hxU u v w z
    have hx : ContDiffAt ℝ 2 Z x := hZ.contDiffAt (hU.mem_nhds hxU)
    rw [graphRiemannCurvature_eq_hessian hx, div_eq_zero_iff]
    left
    rw [fderiv_fderiv_expand Z x u z, fderiv_fderiv_expand Z x v w,
      fderiv_fderiv_expand Z x u w, fderiv_fderiv_expand Z x v z]
    have h1 :
        (∑ i, ∑ l, u i * z l * hessianMatrix Z x i l) *
            (∑ j, ∑ k, v j * w k * hessianMatrix Z x j k) =
          ∑ i, ∑ j, ∑ k, ∑ l, u i * v j * w k * z l *
            (hessianMatrix Z x i l * hessianMatrix Z x j k) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ ↦ by ring
    have h2 :
        (∑ i, ∑ k, u i * w k * hessianMatrix Z x i k) *
            (∑ j, ∑ l, v j * z l * hessianMatrix Z x j l) =
          ∑ i, ∑ j, ∑ k, ∑ l, u i * v j * w k * z l *
            (hessianMatrix Z x i k * hessianMatrix Z x j l) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ by ring
    rw [h1, h2]
    simp_rw [← Finset.sum_sub_distrib, ← mul_sub]
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦
      Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_
    rw [hessian_minor_pair_eq_zero_of_rank_le_one (hrank x hxU) i j k l, mul_zero]

/-- Two-dimensional flatness characterization: for `V ⊆ ℝ²` open and `G ∈ C²(V)`,
`Papers.arxiv_2609_27646.IsFlatGraphOn V G` holds if and only if `det (D²G(p)) = 0` for all
`p ∈ V`. -/
theorem isFlatGraphOn_fin_two_iff_det_hessianMatrix_eq_zero
    {V : Set (EuclideanSpace ℝ (Fin 2))} {G : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hV : IsOpen V) (hG : ContDiffOn ℝ 2 G V) :
    IsFlatGraphOn V G ↔ ∀ p ∈ V, (hessianMatrix G p).det = 0 := by
  rw [isFlatGraphOn_iff_rank_hessianMatrix_le_one hV hG]
  refine forall₂_congr fun p _ ↦ ?_
  rw [Matrix.rank_le_iff_forall_det_submatrix_eq_zero]
  constructor
  · intro h
    have h0 := h (Function.Embedding.refl (Fin 2)) (Function.Embedding.refl (Fin 2))
    simpa [Matrix.det_fin_two] using h0
  · intro hdet r c
    let σ : Equiv.Perm (Fin 2) :=
      Equiv.ofBijective r ((Fintype.bijective_iff_injective_and_card r).mpr ⟨r.injective, rfl⟩)
    let τ : Equiv.Perm (Fin 2) :=
      Equiv.ofBijective c ((Fintype.bijective_iff_injective_and_card c).mpr ⟨c.injective, rfl⟩)
    have heq : (hessianMatrix G p).submatrix r c =
        ((hessianMatrix G p).submatrix id τ).submatrix σ id := by
      ext i j
      simp [σ, τ]
    rw [heq, Matrix.det_permute σ, Matrix.det_permute' τ, hdet, mul_zero, mul_zero]

end PropositionFlatness

/-! ### Part 4: Affine restriction invariance and non-vacuity witnesses -/

section LemmaAffine

private lemma affineMap_eq_const_add_clm {m n : ℕ}
    (L : EuclideanSpace ℝ (Fin m) →ᵃ[ℝ] EuclideanSpace ℝ (Fin n)) :
    (L : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)) =
      fun y ↦ L 0 + L.linear.toContinuousLinearMap y := by
  funext y
  have h := L.map_vadd 0 y
  rw [vadd_eq_add, add_zero, vadd_eq_add, add_comm] at h
  exact h

private lemma contDiff_affineMap {m n : ℕ} {k : WithTop ℕ∞}
    (L : EuclideanSpace ℝ (Fin m) →ᵃ[ℝ] EuclideanSpace ℝ (Fin n)) :
    ContDiff ℝ k L := by
  rw [affineMap_eq_const_add_clm L]
  exact contDiff_const.add L.linear.toContinuousLinearMap.contDiff

private lemma fderiv_affineMap {m n : ℕ}
    (L : EuclideanSpace ℝ (Fin m) →ᵃ[ℝ] EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) :
    fderiv ℝ L y = L.linear.toContinuousLinearMap := by
  rw [affineMap_eq_const_add_clm L, fderiv_const_add]
  exact L.linear.toContinuousLinearMap.fderiv

/-- **Hessian transformation under an affine map**: if `Z : ℝⁿ → ℝ` is `C²` at `L y` for an
affine map `L : ℝᵐ →ᵃ[ℝ] ℝⁿ`, then `D²(Z ∘ L)(y) = Aᵀ * D²Z(L y) * A`, where
`A = Matrix.of fun i j ↦ (L.linear (EuclideanSpace.single j 1)) i`. -/
theorem hessianMatrix_comp_affine {m n : ℕ}
    {Z : EuclideanSpace ℝ (Fin n) → ℝ}
    (L : EuclideanSpace ℝ (Fin m) →ᵃ[ℝ] EuclideanSpace ℝ (Fin n))
    {y : EuclideanSpace ℝ (Fin m)} (hZ : ContDiffAt ℝ 2 Z (L y)) :
    let A : Matrix (Fin n) (Fin m) ℝ :=
      Matrix.of fun i j ↦ (L.linear (EuclideanSpace.single j 1)) i
    hessianMatrix (Z ∘ L) y = Aᵀ * hessianMatrix Z (L y) * A := by
  intro A
  ext i j
  have hL2 : ContDiffAt ℝ 2 L y := (contDiff_affineMap L).contDiffAt
  have hL_snd : fderiv ℝ (fderiv ℝ L) y = 0 := by
    rw [show fderiv ℝ L = fun _ ↦ L.linear.toContinuousLinearMap from funext (fderiv_affineMap L)]
    exact fderiv_const_apply _
  rw [hessianMatrix_apply, TauCeti.fderiv_fderiv_comp_apply hZ hL2, hL_snd,
    zero_apply, zero_apply, map_zero, add_zero, fderiv_affineMap L y]
  change fderiv ℝ (fderiv ℝ Z) (L y) (L.linear (EuclideanSpace.single i 1))
      (L.linear (EuclideanSpace.single j 1)) =
    (Aᵀ * hessianMatrix Z (L y) * A) i j
  rw [fderiv_fderiv_expand]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  simp only [A, Matrix.of_apply]
  ring

/-- **Affine invariance of rank-one Hessian**: if `U ⊆ ℝⁿ` is open, `Z ∈ C²(U)` has Hessian
rank at most one on `U`, and `L : ℝᵐ →ᵃ[ℝ] ℝⁿ` maps `V ⊆ ℝᵐ` into `U`, then `Z ∘ L` has
Hessian rank at most one on `V`. -/
theorem rank_hessianMatrix_comp_affine_le_one {m n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {V : Set (EuclideanSpace ℝ (Fin m))}
    {Z : EuclideanSpace ℝ (Fin n) → ℝ} (hU : IsOpen U) (hZ : ContDiffOn ℝ 2 Z U)
    (L : EuclideanSpace ℝ (Fin m) →ᵃ[ℝ] EuclideanSpace ℝ (Fin n))
    (hL : Set.MapsTo L V U) (hrank : ∀ x ∈ U, (hessianMatrix Z x).rank ≤ 1) :
    ∀ y ∈ V, (hessianMatrix (Z ∘ L) y).rank ≤ 1 := by
  intro y hy
  have hZ_at : ContDiffAt ℝ 2 Z (L y) := hZ.contDiffAt (hU.mem_nhds (hL hy))
  rw [hessianMatrix_comp_affine L hZ_at]
  let A : Matrix (Fin n) (Fin m) ℝ :=
    Matrix.of fun i j ↦ (L.linear (EuclideanSpace.single j 1)) i
  exact (Matrix.rank_mul_le_left (Aᵀ * hessianMatrix Z (L y)) A).trans
    ((Matrix.rank_mul_le_right Aᵀ (hessianMatrix Z (L y))).trans (hrank (L y) (hL hy)))

/-- **Affine invariance of graph flatness**: if `U ⊆ ℝⁿ` and `V ⊆ ℝᵐ` are open, `Z ∈ C²(U)` has
a flat graph on `U`, and `L : ℝᵐ →ᵃ[ℝ] ℝⁿ` maps `V` into `U`, then `Z ∘ L` has a flat graph
on `V`. -/
theorem isFlatGraphOn_comp_affine {m n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {V : Set (EuclideanSpace ℝ (Fin m))}
    {Z : EuclideanSpace ℝ (Fin n) → ℝ} (hU : IsOpen U) (hZ : ContDiffOn ℝ 2 Z U)
    (hV : IsOpen V) (L : EuclideanSpace ℝ (Fin m) →ᵃ[ℝ] EuclideanSpace ℝ (Fin n))
    (hL : Set.MapsTo L V U) (hflat : IsFlatGraphOn U Z) :
    IsFlatGraphOn V (Z ∘ L) := by
  have hZ_comp : ContDiffOn ℝ 2 (Z ∘ L) V :=
    hZ.comp (contDiff_affineMap L).contDiffOn hL
  rw [isFlatGraphOn_iff_rank_hessianMatrix_le_one hV hZ_comp]
  exact rank_hessianMatrix_comp_affine_le_one hU hZ L hL
    ((isFlatGraphOn_iff_rank_hessianMatrix_le_one hU hZ).mp hflat)

/-- Non-vacuity positive witness: on `ℝ³`, the non-affine quadratic function
`Z(x) = (x₀ + x₁)²` has Hessian rank `1` everywhere and a flat graph hypersurface on `ℝ³`. -/
theorem isFlatGraphOn_rankOneQuad_univ :
    let Z : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ (x 0 + x 1) ^ 2
    IsFlatGraphOn Set.univ Z ∧ (hessianMatrix Z 0).rank = 1 := by
  let Z : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ (x 0 + x 1) ^ 2
  let ℓ : EuclideanSpace ℝ (Fin 3) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 1) :=
    { toFun := fun x ↦ (x 0 + x 1) • EuclideanSpace.single 0 (1 : ℝ)
      linear :=
        { toFun := fun x ↦ (x 0 + x 1) • EuclideanSpace.single 0 (1 : ℝ)
          map_add' := fun x y ↦ by simp [add_smul]; module
          map_smul' := fun c x ↦ by simp [smul_smul]; ring_nf }
      map_vadd' := fun x y ↦ by simp [vadd_eq_add, add_smul]; module }
  let g : EuclideanSpace ℝ (Fin 1) → ℝ := fun t ↦ t 0 ^ 2
  have hg_cd : ContDiff ℝ 2 g :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).contDiff.pow 2
  have hZ_eq : Z = g ∘ ℓ := by
    funext x
    simp [Z, g, ℓ]
  have hg_flat : IsFlatGraphOn Set.univ g := by
    rw [isFlatGraphOn_iff_rank_hessianMatrix_le_one isOpen_univ hg_cd.contDiffOn]
    intro x _
    exact (Matrix.rank_le_card_height (hessianMatrix g x)).trans (by simp)
  have hZ_flat : IsFlatGraphOn Set.univ Z := by
    rw [hZ_eq]
    exact isFlatGraphOn_comp_affine isOpen_univ hg_cd.contDiffOn
      isOpen_univ ℓ (Set.mapsTo_univ _ _) hg_flat
  have hZ_cd : ContDiff ℝ 2 Z :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0).contDiff.add
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1).contDiff).pow 2
  have hrank_le : (hessianMatrix Z 0).rank ≤ 1 :=
    (isFlatGraphOn_iff_rank_hessianMatrix_le_one isOpen_univ hZ_cd.contDiffOn).mp
      hZ_flat 0 (Set.mem_univ 0)
  let L0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
    EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0 + EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1
  have hZ_L0 : Z = fun x ↦ (L0 x) ^ 2 := funext fun x ↦ rfl
  have hfd : fderiv ℝ Z = fun x ↦ (2 * L0 x) • L0 := by
    funext x
    have hsq := (L0.hasFDerivAt (x := x)).pow 2
    rw [hZ_L0, hsq.fderiv]
    ext v
    simp only [smul_apply, smul_eq_mul]
    ring
  have hfd2 : fderiv ℝ (fderiv ℝ Z) 0 = ((2 : ℝ) • L0).smulRight L0 := by
    rw [hfd]
    have h0 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) ↦ 2 * L0 x) ((2 : ℝ) • L0) 0 :=
      L0.hasFDerivAt.const_mul 2
    exact (h0.smul_const L0).fderiv
  have hL0_eval : L0 (EuclideanSpace.single 0 (1 : ℝ)) = 1 := by
    change (EuclideanSpace.single (0 : Fin 3) (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) 0 +
      (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 1 = 1
    simp
  have h00 : hessianMatrix Z 0 0 0 = 2 := by
    rw [hessianMatrix_apply, hfd2]
    simp only [ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul, hL0_eval]
    norm_num
  have hrank_ge : 1 ≤ (hessianMatrix Z 0).rank := by
    rw [Matrix.le_rank_iff_exists_det_submatrix_ne_zero]
    let r0 : Fin 1 ↪ Fin 3 := ⟨fun _ ↦ 0, fun a b _ ↦ Subsingleton.elim a b⟩
    refine ⟨r0, r0, ?_⟩
    have hr0 : r0 default = 0 := rfl
    rw [Matrix.det_unique, Matrix.submatrix_apply, hr0, h00]
    norm_num
  exact ⟨hZ_flat, le_antisymm hrank_le hrank_ge⟩

/-- Non-vacuity negative witness: on `ℝ²`, the paraboloid `Z(x) = x₀² + x₁²` is not flat on
`ℝ²`. -/
theorem not_isFlatGraphOn_sumSq_univ :
    let Z : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 0 ^ 2 + x 1 ^ 2
    ¬ IsFlatGraphOn Set.univ Z := by
  intro Z hflat
  have hZ : ContDiffOn ℝ 2 Z Set.univ :=
    (((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff.pow 2).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).contDiff.pow 2)).contDiffOn
  have hdet := (isFlatGraphOn_fin_two_iff_det_hessianMatrix_eq_zero isOpen_univ hZ).mp
    hflat 0 (Set.mem_univ 0)
  let P0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0
  let P1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1
  have hZ_P : Z = fun x ↦ P0 x ^ 2 + P1 x ^ 2 := funext fun x ↦ rfl
  have hfd : fderiv ℝ Z = fun x ↦ (2 * P0 x) • P0 + (2 * P1 x) • P1 := by
    funext x
    have h0 := (P0.hasFDerivAt (x := x)).pow 2
    have h1 := (P1.hasFDerivAt (x := x)).pow 2
    rw [hZ_P, (h0.fun_add h1).fderiv]
    ext v
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  have hfd2 : fderiv ℝ (fderiv ℝ Z) 0 =
      ((2 : ℝ) • P0).smulRight P0 + ((2 : ℝ) • P1).smulRight P1 := by
    rw [hfd]
    have h0 : HasFDerivAt (fun x ↦ 2 * P0 x) ((2 : ℝ) • P0) 0 := P0.hasFDerivAt.const_mul 2
    have h1 : HasFDerivAt (fun x ↦ 2 * P1 x) ((2 : ℝ) • P1) 0 := P1.hasFDerivAt.const_mul 2
    exact ((h0.smul_const P0).fun_add (h1.smul_const P1)).fderiv
  have hP00 : P0 (EuclideanSpace.single 0 (1 : ℝ)) = 1 := by
    change (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) 0 = 1
    simp
  have hP01 : P0 (EuclideanSpace.single 1 (1 : ℝ)) = 0 := by
    change (EuclideanSpace.single (1 : Fin 2) (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) 0 = 0
    simp
  have hP10 : P1 (EuclideanSpace.single 0 (1 : ℝ)) = 0 := by
    change (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) 1 = 0
    simp
  have hP11 : P1 (EuclideanSpace.single 1 (1 : ℝ)) = 1 := by
    change (EuclideanSpace.single (1 : Fin 2) (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) 1 = 1
    simp
  have h00 : hessianMatrix Z 0 0 0 = 2 := by
    rw [hessianMatrix_apply, hfd2]
    simp only [add_apply, ContinuousLinearMap.smulRight_apply,
      smul_apply, smul_eq_mul, hP00, hP10]
    norm_num
  have h01 : hessianMatrix Z 0 0 1 = 0 := by
    rw [hessianMatrix_apply, hfd2]
    simp only [add_apply, ContinuousLinearMap.smulRight_apply,
      smul_apply, smul_eq_mul, hP00, hP01, hP10, hP11]
    norm_num
  have h10 : hessianMatrix Z 0 1 0 = 0 := by
    rw [hessianMatrix_apply, hfd2]
    simp only [add_apply, ContinuousLinearMap.smulRight_apply,
      smul_apply, smul_eq_mul, hP00, hP01, hP10, hP11]
    norm_num
  have h11 : hessianMatrix Z 0 1 1 = 2 := by
    rw [hessianMatrix_apply, hfd2]
    simp only [add_apply, ContinuousLinearMap.smulRight_apply,
      smul_apply, smul_eq_mul, hP01, hP11]
    norm_num
  rw [Matrix.det_fin_two, h00, h01, h10, h11] at hdet
  norm_num at hdet

end LemmaAffine

end Papers.arxiv_2609_27646
