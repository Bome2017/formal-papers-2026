module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aagashram Neelakandan, Karsten Albe,
   Bernhard Eidel, "Atomistic-Continuum Coupling by Homogenization", arXiv:2605.25286 (v1),
   https://arxiv.org/abs/2605.25286v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Elasticity.Orthotropic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Papers.arxiv_2605_25286.Homogenization
public import Papers.arxiv_2605_25286.VariationalForm

/-!
# Microscale Finite Element Discretization, Linearization, and Global Assembly

Formalization of the nonlinear Total-Lagrangian finite element discretization, consistent tangent
linearization, initial-stress geometric stiffness matrix, and global finite element assembly of
A. Neelakandan, K. Albe, and B. Eidel, *Atomistic-Continuum Coupling by Homogenization*
(`arXiv:2605.25286v1`), Section 3, Subsections 3.1--3.2, and the
trilinear hexahedral reference element of Subsection 6.1, under standard Lean axioms.

## Main declarations

- **Conforming FE space and `Q₁` hexahedral element**: `macroFESpace`, `mem_macroFESpace_iff`,
  `macroFESpace_le_admissibleVirtualSpace`, `macroFESpace_mono_degree`,
  `sobolevH1VecOfContDiff_mem_macroFESpace`, `affine_sobolevH1VecOfContDiff_mem_macroFESpace`,
  `hexVertex`, `hexQ1Shape`, `sum_hexQ1Shape`, `sum_hexQ1Shape_mul_hexVertex`,
  `hexQ1Shape_hexVertex`, `hexQ1Shape_nonneg`.
- **Nodal interpolation, strain-displacement operator, forces, and Erratum 2**: `feInterpolate`,
  `feInterpolate_hexQ1Shape_affine`, `jacobianMat_feInterpolate_hexQ1Shape`,
  `jacobianMat_feInterpolate`, `engVoigtVec`, `tensorColon_eq_dotProduct_engVoigtVec`,
  `tensorColon_applyMatrix_eq_dotProduct_voigtMatrixOfTensor`, `lagrangianStrainDispMat`,
  `engVoigtVec_greenLagrangeVar_vecMulVec`, `engVoigtVec_greenLagrangeVar_vecMulVec_sum`,
  `tensorColon_greenLagrangeVar_vecMulVec_sum`, `feInternalNodalForce`, `feExternalNodalForce`,
  `feResidualNodalForce`, `feElementVirtualWork_eq_sum_nodalResidual`,
  `erratum2_paper_fe_half_factor_false`.
- **Consistent linearization, initial-stress matrix, and global assembly**:
  `greenLagrangeSecondVar`, `hasFDerivAt_internalStressPower`, `initStressScalar`,
  `initStressScalar_eq_sum`, `initStressScalar_symm`, `initStressMatrix`,
  `initStressMatrix_transpose`, `tensorColon_greenLagrangeSecondVar_vecMulVec_sum`,
  `feTangentIntegrandBlock`, `consistentLinearization_vecMulVec_sum`, `feElementTangentBlock`,
  `feElementLinearizedForm_eq_sum_tangentBlock`, `feTangentIntegrandBlock_transpose`,
  `feElementTangentBlock_transpose`, `extractLocalNodal`, `assembleGlobalStiffness`,
  `assembleGlobalStiffness_transpose`, `assembleGlobalVector`, `assembleGlobalResidual`,
  `assembledLinearizedForm`, `assembledLinearizedForm_eq_dotProduct`,
  `assembledLinearizedForm_eq_zero_iff_mulVec`, `newton_increment_solve_of_isUnit`,
  `newton_increment_solve_of_posDef`.

## Source correspondence

- `antrag_text.tex` (`arXiv:2605.25286v1`):
  - Section 3, Subsection 3.1,
    `\label{eq:f_I^int-f_I^ext}` (lines 172--216).
  - Section 3, Subsection 3.2, `\label{eq:set-linear-eq-microscale}` (lines 219--262).
  - Section 6, Subsection 6.1 (lines 475, 489): trilinear hexahedral element on `[0, 1]³`.

## Formalization Notes

- Section 3, Subsection 3.1, `\label{eq:VariationalFormulationHMM}` (line 192,
  `arXiv:2605.25286v1`): the discrete weak form writes
  `∫_{ℬ₀} (1/2) S : δE dV - ∫_{∂ℬ_0N} t · δu^h dA - ∫_{ℬ₀} b · δu^h dV` with an extraneous
  factor of `1/2` (double-counting the factor `1/2` already inside `δE = (1/2) δC`), contradicting
  both `\label{eq:Variational-form-Lagrange-continuum}` and `\label{eq:f_I^int-f_I^ext}`. On
  `ℬ₀ = (0, 1)³` with `φ(X) = (2 X₀, X₁, X₂)`, `S = Matrix.single 0 0 1`, `P = Matrix.single 0 0 2`,
  `t = (2, 0, 0)` on `X₀ = 1` (Dirichlet `X₀ = 0`), `b = 0`, and `δu^h(X) = (X₀, 0, 0)`, the
  repaired Galerkin weak form equals `0` whereas `(1/2) S : δE` yields `-1 ≠ 0`
  (`erratum2_paper_fe_half_factor_false`).
-/

public section
noncomputable section

namespace Papers.arxiv_2605_25286

open Bornology Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Matrix Matrix.Norms.Elementwise Topology

private lemma finset_sum_comm_real {α β : Type*} (s : Finset α) (t : Finset β) (f : α → β → ℝ) :
    (∑ a ∈ s, ∑ b ∈ t, f a b) = ∑ b ∈ t, ∑ a ∈ s, f a b := Finset.sum_comm

private lemma integrableOn_finset_sum_real {ι α : Type*} [MeasurableSpace α] {μ : Measure α}
    (K : Set α) (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, IntegrableOn (f i) K μ) :
    IntegrableOn (fun x ↦ ∑ i ∈ s, f i x) K μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma setIntegral_finset_sum_real {ι α : Type*} [MeasurableSpace α] {μ : Measure α}
    (K : Set α) (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, IntegrableOn (f i) K μ) :
    (∫ x in K, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x in K, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrableOn_finset_sum_real K s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma pi_setIntegral_apply {ι : Type*} [Fintype ι] {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : X → ι → ℝ} {s : Set X} (hf : IntegrableOn f s μ) (i : ι) :
    (∫ x in s, f x ∂μ) i = ∫ x in s, f x i ∂μ :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).integral_comp_comm hf).symm

/-! ### Part 1: Conforming Polynomial FE Space & Trilinear Hexahedral Element -/

section ConformingFESpace
variable {d : ℕ} [NeZero d] {ι : Type*} [Finite ι]

private theorem totalDegree_sum_le {σ : Type*} (s : Finset σ)
    (f : σ → MvPolynomial σ ℝ) {p : ℕ} (hf : ∀ i ∈ s, (f i).totalDegree ≤ p) :
    (∑ i ∈ s, f i).totalDegree ≤ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (MvPolynomial.totalDegree_add _ _).trans (max_le
      (hf a (Finset.mem_insert_self a s)) (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

/-- Conforming polynomial finite element subspace
`𝒮^p_{∂ℬ_0D}(ℬ₀, 𝒯_h) = { u^h ∈ 𝒱 | ∀ K ∈ 𝒯_h, ∀ a, u^h_a|_K ∈ 𝒫^p(K) }` of
`admissibleVirtualSpace hbdd dirichletFacets` on a mesh `Th` of subsets of `ℬ₀`. -/
def macroFESpace {ν : ι → EuclideanSpace ℝ (Fin d)} {c : ι → ℝ}
    (hbdd : IsBounded (TauCeti.openPolyhedron ν c)) (dirichletFacets : Set ι)
    {Th : Set (Set (EuclideanSpace ℝ (Fin d)))}
    (hTh : ∀ K ∈ Th, K ⊆ TauCeti.openPolyhedron ν c) (p : ℕ) :
    Submodule ℝ (TauCeti.PDE.SobolevH1Vec (TauCeti.openPolyhedronOpens ν c)) where
  carrier := {u | u ∈ admissibleVirtualSpace hbdd dirichletFacets ∧
    ∀ K ∈ Th, ∀ a : Fin d, ∃ q : MvPolynomial (Fin d) ℝ, q.totalDegree ≤ p ∧
      (TauCeti.W1p.value (u a) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict K]
        fun X ↦ MvPolynomial.eval (fun j ↦ X j) q}
  zero_mem' := by
    refine ⟨(admissibleVirtualSpace hbdd dirichletFacets).zero_mem, fun K hK a ↦ ⟨0, by simp, ?_⟩⟩
    have hz0 : TauCeti.W1p.value (0 : TauCeti.W1p volume
        (TauCeti.openPolyhedronOpens ν c) 2) = 0 := by rw [← TauCeti.W1p.valueL_apply, map_zero]
    have hz : (TauCeti.W1p.value ((0 : TauCeti.PDE.SobolevH1Vec
        (TauCeti.openPolyhedronOpens ν c)) a) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
        volume.restrict (TauCeti.openPolyhedron ν c)] 0 := by
      change (TauCeti.W1p.value (0 : TauCeti.W1p volume
        (TauCeti.openPolyhedronOpens ν c) 2) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
        volume.restrict (TauCeti.openPolyhedron ν c)] 0
      rw [hz0]; exact Lp.coeFn_zero ℝ 2 (volume.restrict (TauCeti.openPolyhedron ν c))
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (hTh K hK) hz] with X hX
    change (TauCeti.W1p.value (0 : TauCeti.W1p volume
      (TauCeti.openPolyhedronOpens ν c) 2) : EuclideanSpace ℝ (Fin d) → ℝ) X = _; exact hX
  add_mem' {u v} hu hv := by
    refine ⟨(admissibleVirtualSpace hbdd dirichletFacets).add_mem hu.1 hv.1, fun K hK a ↦ ?_⟩
    obtain ⟨qu, hqu_deg, hqu_ae⟩ := hu.2 K hK a; obtain ⟨qv, hqv_deg, hqv_ae⟩ := hv.2 K hK a
    refine ⟨qu + qv, (MvPolynomial.totalDegree_add qu qv).trans (max_le hqu_deg hqv_deg), ?_⟩
    have hadd : (TauCeti.W1p.value ((u + v) a) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
        volume.restrict (TauCeti.openPolyhedron ν c)]
        (TauCeti.W1p.value (u a) : EuclideanSpace ℝ (Fin d) → ℝ) +
          (TauCeti.W1p.value (v a) : EuclideanSpace ℝ (Fin d) → ℝ) :=
      TauCeti.W1p.value_add_ae (u a) (v a)
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (hTh K hK) hadd, hqu_ae, hqv_ae]
      with X hX hXu hXv
    change (TauCeti.W1p.value ((u + v) a) : EuclideanSpace ℝ (Fin d) → ℝ) X = _
    rw [hX, Pi.add_apply, hXu, hXv, map_add]
  smul_mem' r {u} hu := by
    refine ⟨(admissibleVirtualSpace hbdd dirichletFacets).smul_mem r hu.1, fun K hK a ↦ ?_⟩
    obtain ⟨qu, hqu_deg, hqu_ae⟩ := hu.2 K hK a
    refine ⟨MvPolynomial.C r * qu, (MvPolynomial.totalDegree_mul _ _).trans (by simp [hqu_deg]), ?_⟩
    have hsmul0 : TauCeti.W1p.value (r • u a) = r • TauCeti.W1p.value (u a) := by
      rw [← TauCeti.W1p.valueL_apply, ← TauCeti.W1p.valueL_apply, map_smul]
    have hsmul : (TauCeti.W1p.value ((r • u) a) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
        volume.restrict (TauCeti.openPolyhedron ν c)]
        r • (TauCeti.W1p.value (u a) : EuclideanSpace ℝ (Fin d) → ℝ) := by
      change (TauCeti.W1p.value (r • u a) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
        volume.restrict (TauCeti.openPolyhedron ν c)] _
      rw [hsmul0]; exact Lp.coeFn_smul r (TauCeti.W1p.value (u a))
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (hTh K hK) hsmul, hqu_ae]
      with X hX hXu
    change (TauCeti.W1p.value ((r • u) a) : EuclideanSpace ℝ (Fin d) → ℝ) X = _
    rw [hX, Pi.smul_apply, smul_eq_mul, hXu, map_mul, MvPolynomial.eval_C]

@[simp, grind =] theorem mem_macroFESpace_iff {ν : ι → EuclideanSpace ℝ (Fin d)} {c : ι → ℝ}
    (hbdd : IsBounded (TauCeti.openPolyhedron ν c)) (dirichletFacets : Set ι)
    {Th : Set (Set (EuclideanSpace ℝ (Fin d)))}
    (hTh : ∀ K ∈ Th, K ⊆ TauCeti.openPolyhedron ν c) (p : ℕ)
    (u : TauCeti.PDE.SobolevH1Vec (TauCeti.openPolyhedronOpens ν c)) :
    u ∈ macroFESpace hbdd dirichletFacets hTh p ↔
      u ∈ admissibleVirtualSpace hbdd dirichletFacets ∧
        ∀ K ∈ Th, ∀ a : Fin d, ∃ q : MvPolynomial (Fin d) ℝ, q.totalDegree ≤ p ∧
          (TauCeti.W1p.value (u a) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict K]
            fun X ↦ MvPolynomial.eval (fun j ↦ X j) q := Iff.rfl

theorem macroFESpace_def {ν : ι → EuclideanSpace ℝ (Fin d)} {c : ι → ℝ}
    (hbdd : IsBounded (TauCeti.openPolyhedron ν c)) (dirichletFacets : Set ι)
    {Th : Set (Set (EuclideanSpace ℝ (Fin d)))}
    (hTh : ∀ K ∈ Th, K ⊆ TauCeti.openPolyhedron ν c) (p : ℕ) :
    (macroFESpace hbdd dirichletFacets hTh p :
      Set (TauCeti.PDE.SobolevH1Vec (TauCeti.openPolyhedronOpens ν c))) =
      {u | u ∈ admissibleVirtualSpace hbdd dirichletFacets ∧
        ∀ K ∈ Th, ∀ a : Fin d, ∃ q : MvPolynomial (Fin d) ℝ, q.totalDegree ≤ p ∧
          (TauCeti.W1p.value (u a) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict K]
            fun X ↦ MvPolynomial.eval (fun j ↦ X j) q} := by
  ext u; exact mem_macroFESpace_iff hbdd dirichletFacets hTh p u

/-- The finite element space `𝒮^p_{∂ℬ_0D}(ℬ₀, 𝒯_h)` is a subspace of `𝒱`. -/
theorem macroFESpace_le_admissibleVirtualSpace {ν : ι → EuclideanSpace ℝ (Fin d)} {c : ι → ℝ}
    (hbdd : IsBounded (TauCeti.openPolyhedron ν c)) (dirichletFacets : Set ι)
    {Th : Set (Set (EuclideanSpace ℝ (Fin d)))}
    (hTh : ∀ K ∈ Th, K ⊆ TauCeti.openPolyhedron ν c) (p : ℕ) :
    macroFESpace hbdd dirichletFacets hTh p ≤ admissibleVirtualSpace hbdd dirichletFacets :=
  fun _ hu ↦ hu.1

/-- Monotonicity of `macroFESpace` in the polynomial degree `p`. -/
theorem macroFESpace_mono_degree {ν : ι → EuclideanSpace ℝ (Fin d)} {c : ι → ℝ}
    (hbdd : IsBounded (TauCeti.openPolyhedron ν c)) (dirichletFacets : Set ι)
    {Th : Set (Set (EuclideanSpace ℝ (Fin d)))}
    (hTh : ∀ K ∈ Th, K ⊆ TauCeti.openPolyhedron ν c) {p₁ p₂ : ℕ} (hp : p₁ ≤ p₂) :
    macroFESpace hbdd dirichletFacets hTh p₁ ≤ macroFESpace hbdd dirichletFacets hTh p₂ := by
  intro u hu; rw [mem_macroFESpace_iff] at hu ⊢; refine ⟨hu.1, fun K hK a ↦ ?_⟩
  obtain ⟨q, hq_deg, hq_ae⟩ := hu.2 K hK a; exact ⟨q, hq_deg.trans hp, hq_ae⟩

/-- Any globally smooth vector field vanishing on `dirichletFacets` whose components agree on each
measurable element `K ∈ Th` (`K ⊆ ℬ₀`) with polynomials of total degree `≤ p` belongs to
`macroFESpace`. -/
theorem sobolevH1VecOfContDiff_mem_macroFESpace {ν : ι → EuclideanSpace ℝ (Fin d)} {c : ι → ℝ}
    (hbdd : IsBounded (TauCeti.openPolyhedron ν c)) (dirichletFacets : Set ι)
    {Th : Set (Set (EuclideanSpace ℝ (Fin d)))}
    (hTh : ∀ K ∈ Th, K ⊆ TauCeti.openPolyhedron ν c)
    (hTh_meas : ∀ K ∈ Th, MeasurableSet K) (p : ℕ)
    {δu : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hδu : ContDiff ℝ (⊤ : ℕ∞) δu)
    (hbc : ∀ i ∈ dirichletFacets, ∀ X ∈ TauCeti.polyhedronFacet ν c i, δu X = 0)
    (hpoly : ∀ K ∈ Th, ∀ a : Fin d, ∃ q : MvPolynomial (Fin d) ℝ, q.totalDegree ≤ p ∧
      ∀ X ∈ K, δu X a = MvPolynomial.eval (fun j ↦ X j) q) :
    sobolevH1VecOfContDiff hbdd δu hδu ∈ macroFESpace hbdd dirichletFacets hTh p := by
  rw [mem_macroFESpace_iff]
  refine ⟨mem_admissibleVirtualSpace_sobolevH1VecOfContDiff hbdd hδu hbc, fun K hK a ↦ ?_⟩
  obtain ⟨q, hq_deg, hq_eq⟩ := hpoly K hK a; refine ⟨q, hq_deg, ?_⟩
  have hae := ae_restrict_of_ae_restrict_of_subset (hTh K hK)
    (value_sobolevH1VecOfContDiff_ae hbdd δu hδu a)
  filter_upwards [hae, ae_restrict_mem (hTh_meas K hK)] with X hX hXK; exact hX.trans (hq_eq X hXK)

/-- Every affine displacement field `X ↦ A X + b₀` vanishing on `dirichletFacets` belongs to
`macroFESpace` for every polynomial degree `p ≥ 1`. -/
theorem affine_sobolevH1VecOfContDiff_mem_macroFESpace
    {ν : ι → EuclideanSpace ℝ (Fin d)} {c : ι → ℝ}
    (hbdd : IsBounded (TauCeti.openPolyhedron ν c)) (dirichletFacets : Set ι)
    {Th : Set (Set (EuclideanSpace ℝ (Fin d)))}
    (hTh : ∀ K ∈ Th, K ⊆ TauCeti.openPolyhedron ν c)
    (hTh_meas : ∀ K ∈ Th, MeasurableSet K)
    {p : ℕ} (hp : 1 ≤ p) (A : Matrix (Fin d) (Fin d) ℝ) (b₀ : EuclideanSpace ℝ (Fin d))
    (hbc : ∀ i ∈ dirichletFacets, ∀ X ∈ TauCeti.polyhedronFacet ν c i,
      A.toEuclideanLin X + b₀ = 0) :
    sobolevH1VecOfContDiff hbdd (fun X ↦ A.toEuclideanLin X + b₀)
        (A.toEuclideanLin.toContinuousLinearMap.contDiff.add contDiff_const) ∈
      macroFESpace hbdd dirichletFacets hTh p := by
  refine sobolevH1VecOfContDiff_mem_macroFESpace hbdd dirichletFacets hTh hTh_meas p _ hbc
    fun _ _ a ↦ ?_
  refine ⟨(∑ j : Fin d, MvPolynomial.C (A a j) * MvPolynomial.X j) + MvPolynomial.C (b₀ a), ?_, ?_⟩
  · refine ((MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (by simp))).trans hp
    exact totalDegree_sum_le Finset.univ _ fun j _ ↦
      (MvPolynomial.totalDegree_mul _ _).trans (by simp)
  · intro X _; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      map_add, map_sum, MvPolynomial.eval_C, MvPolynomial.eval_X]

section HexahedralQ1

/-- Coordinates in `[0, 1]³` of the 8 vertices of the reference unit cube (`Fin 3 → Bool`). -/
def hexVertex (w : Fin 3 → Bool) : Fin 3 → ℝ := fun j ↦ if w j then 1 else 0
theorem hexVertex_def (w : Fin 3 → Bool) : hexVertex w = fun j ↦ if w j then 1 else 0 := by rfl
@[simp, grind =] theorem hexVertex_apply (w : Fin 3 → Bool) (j : Fin 3) :
    hexVertex w j = if w j then 1 else 0 := by rfl

/-- Trilinear `Q₁` hexahedral Lagrange shape functions `N_v(ξ) = ∏_{j=0}^2 φ_{v_j}(ξ_j)` on
`[0, 1]³`. -/
def hexQ1Shape (v : Fin 3 → Bool) (ξ : Fin 3 → ℝ) : ℝ := ∏ j : Fin 3, if v j then ξ j else 1 - ξ j
theorem hexQ1Shape_def (v : Fin 3 → Bool) (ξ : Fin 3 → ℝ) :
    hexQ1Shape v ξ = ∏ j : Fin 3, if v j then ξ j else 1 - ξ j := by rfl
@[simp, grind =] theorem hexQ1Shape_apply (v : Fin 3 → Bool) (ξ : Fin 3 → ℝ) :
    hexQ1Shape v ξ = ∏ j : Fin 3, if v j then ξ j else 1 - ξ j := by rfl

/-- Partition of unity for the 8 trilinear hexahedral shape functions. -/
theorem sum_hexQ1Shape (ξ : Fin 3 → ℝ) : ∑ v : Fin 3 → Bool, hexQ1Shape v ξ = 1 := by
  simp_rw [hexQ1Shape_apply]
  rw [← Fintype.prod_sum (fun (j : Fin 3) (b : Bool) ↦ if b then ξ j else 1 - ξ j)]; simp

/-- First-moment coordinate reproduction `∑_v N_v(ξ) v_k = ξ_k` of trilinear `Q₁` shape
functions. -/
theorem sum_hexQ1Shape_mul_hexVertex (ξ : Fin 3 → ℝ) (k : Fin 3) :
    ∑ v : Fin 3 → Bool, hexQ1Shape v ξ * hexVertex v k = ξ k := by
  have hprod : ∀ v : Fin 3 → Bool, hexQ1Shape v ξ * hexVertex v k =
      ∏ j : Fin 3, (if v j then ξ j else 1 - ξ j) *
        (if j = k then (if v j then (1 : ℝ) else 0) else 1) := fun v ↦ by
    have h1 : hexVertex v k =
        ∏ j : Fin 3, if j = k then (if v j then (1 : ℝ) else 0) else 1 := by
      rw [Finset.prod_eq_single k]; · simp
      · intro j _ hjk; simp [hjk]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    rw [hexQ1Shape_apply, h1, ← Finset.prod_mul_distrib]
  simp_rw [hprod]
  rw [← Fintype.prod_sum (fun (j : Fin 3) (b : Bool) ↦
    (if b then ξ j else 1 - ξ j) * (if j = k then (if b then (1 : ℝ) else 0) else 1)),
    Finset.prod_eq_single k]; · simp
  · intro j _ hjk; simp [hjk]
  · intro hk; exact absurd (Finset.mem_univ k) hk

/-- Kronecker-delta interpolation property `N_v(w) = δ_{vw}` at the 8 cube vertices. -/
theorem hexQ1Shape_hexVertex (v w : Fin 3 → Bool) :
    hexQ1Shape v (hexVertex w) = if v = w then 1 else 0 := by
  split_ifs with hvw
  · subst hvw; rw [hexQ1Shape_apply]
    exact Finset.prod_eq_one fun j _ ↦ by cases hvj : v j <;> simp [hvj]
  · rw [hexQ1Shape_apply]; obtain ⟨j, hj⟩ := Function.ne_iff.mp hvw
    exact Finset.prod_eq_zero (Finset.mem_univ j)
      (by cases hvj : v j <;> cases hwj : w j <;> simp_all)

/-- Nonnegativity of `hexQ1Shape v ξ` on the reference unit cube `[0, 1]³`. -/
theorem hexQ1Shape_nonneg {ξ : Fin 3 → ℝ} (hξ : ∀ j, 0 ≤ ξ j ∧ ξ j ≤ 1) (v : Fin 3 → Bool) :
    0 ≤ hexQ1Shape v ξ := by
  rw [hexQ1Shape_apply]
  exact Finset.prod_nonneg fun j _ ↦ by cases v j <;> simp [(hξ j).1, sub_nonneg.mpr (hξ j).2]

end HexahedralQ1
end ConformingFESpace

/-! ### Part 2: Nodal Interpolation, Strain-Displacement Matrix, Forces & Erratum 2 -/

section NodalInterpolationAndForces

/-- Finite element nodal interpolation `u^h(X) = ∑_I N_I(X) d_I`. -/
def feInterpolate {I : Type*} [Fintype I] {d : ℕ}
    (N : I → (Fin d → ℝ) → ℝ) (nodalDisp : I → Fin d → ℝ) (X : Fin d → ℝ) : Fin d → ℝ :=
  ∑ idx : I, N idx X • nodalDisp idx
theorem feInterpolate_def {I : Type*} [Fintype I] {d : ℕ}
    (N : I → (Fin d → ℝ) → ℝ) (nodalDisp : I → Fin d → ℝ) (X : Fin d → ℝ) :
    feInterpolate N nodalDisp X = ∑ idx : I, N idx X • nodalDisp idx := by rfl
@[simp, grind =] theorem feInterpolate_apply {I : Type*} [Fintype I] {d : ℕ}
    (N : I → (Fin d → ℝ) → ℝ) (nodalDisp : I → Fin d → ℝ) (X : Fin d → ℝ) (a : Fin d) :
    feInterpolate N nodalDisp X a = ∑ idx : I, N idx X * nodalDisp idx a := by
  simp [feInterpolate_def, Finset.sum_apply]

/-- Exact reproduction of affine displacement fields `u₀ ξ + c₀` by the 8-node trilinear
hexahedral element. -/
theorem feInterpolate_hexQ1Shape_affine (u₀ : Matrix (Fin 3) (Fin 3) ℝ) (c₀ : Fin 3 → ℝ)
    (ξ : Fin 3 → ℝ) :
    feInterpolate hexQ1Shape (fun v ↦ u₀.mulVec (hexVertex v) + c₀) ξ = u₀.mulVec ξ + c₀ := by
  ext a; simp only [feInterpolate_apply, Pi.add_apply, Matrix.mulVec, dotProduct, mul_add,
    Finset.sum_add_distrib]
  congr 1
  · simp_rw [Finset.mul_sum]; rw [finset_sum_comm_real Finset.univ Finset.univ]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hterm : ∀ v : Fin 3 → Bool, hexQ1Shape v ξ * (u₀ a k * hexVertex v k) =
        u₀ a k * (hexQ1Shape v ξ * hexVertex v k) := fun v ↦ by ring
    simp_rw [hterm, ← Finset.mul_sum, sum_hexQ1Shape_mul_hexVertex]
  · rw [← Finset.sum_mul, sum_hexQ1Shape, one_mul]

/-- Homogeneous nodal displacements on the 8-node trilinear hexahedral element produce a uniform
displacement gradient `u₀` at every point `ξ` (across all 8 Gauss points). -/
theorem jacobianMat_feInterpolate_hexQ1Shape (u₀ : Matrix (Fin 3) (Fin 3) ℝ) (c₀ : Fin 3 → ℝ)
    (ξ : Fin 3 → ℝ) :
    jacobianMat (feInterpolate hexQ1Shape (fun v ↦ u₀.mulVec (hexVertex v) + c₀)) ξ = u₀ := by
  rw [funext (feInterpolate_hexQ1Shape_affine u₀ c₀)]
  let L : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) := (Matrix.mulVecLin u₀).toContinuousLinearMap
  have hfd : HasFDerivAt (fun y : Fin 3 → ℝ ↦ u₀.mulVec y + c₀) L ξ := L.hasFDerivAt.add_const c₀
  ext a j; simp [jacobianMat_apply, hfd.fderiv, L]

/-- Gradient of finite element interpolation equals `∑_I d_I ⊗ ∇N_I(X)`. -/
theorem jacobianMat_feInterpolate {I : Type*} [Fintype I] {d : ℕ}
    {N : I → (Fin d → ℝ) → ℝ} {X : Fin d → ℝ}
    (hN : ∀ idx, DifferentiableAt ℝ (N idx) X) (nodalDisp : I → Fin d → ℝ) :
    jacobianMat (feInterpolate N nodalDisp) X =
      ∑ idx : I, Matrix.vecMulVec (nodalDisp idx) (fun j ↦ fderiv ℝ (N idx) X (Pi.single j 1)) := by
  ext a j
  have hfd_vec : HasFDerivAt (feInterpolate N nodalDisp)
      (ContinuousLinearMap.pi fun a' : Fin d ↦
        ∑ idx : I, nodalDisp idx a' • fderiv ℝ (N idx) X) X :=
    hasFDerivAt_pi.mpr fun a' ↦ by
      have hfun : (fun Y : Fin d → ℝ ↦ feInterpolate N nodalDisp Y a') =
          fun Y ↦ ∑ idx : I, N idx Y * nodalDisp idx a' :=
        funext fun Y ↦ feInterpolate_apply N _ Y a'
      rw [hfun]; exact HasFDerivAt.fun_sum fun idx _ ↦
        ((hN idx).hasFDerivAt.mul_const (nodalDisp idx a')).congr_fderiv
          (ContinuousLinearMap.ext fun v ↦ by simp)
  rw [jacobianMat_apply, hfd_vec.fderiv]; simp [Matrix.sum_apply, Matrix.vecMulVec_apply]

/-- Engineering Voigt strain vector `(E₀₀, E₁₁, E₂₂, 2 E₁₂, 2 E₀₂, 2 E₀₁)`. -/
def engVoigtVec (E : Matrix (Fin 3) (Fin 3) ℝ) : Fin 6 → ℝ :=
  fun m ↦ Elasticity.voigtMult m * Elasticity.voigtVec E m
theorem engVoigtVec_def (E : Matrix (Fin 3) (Fin 3) ℝ) :
    engVoigtVec E = fun m ↦ Elasticity.voigtMult m * Elasticity.voigtVec E m := by rfl
@[simp, grind =] theorem engVoigtVec_apply (E : Matrix (Fin 3) (Fin 3) ℝ) (m : Fin 6) :
    engVoigtVec E m = Elasticity.voigtMult m * Elasticity.voigtVec E m := by rfl
theorem engVoigtVec_add (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    engVoigtVec (A + B) = engVoigtVec A + engVoigtVec B := by
  ext m; simp [engVoigtVec_apply, mul_add]

/-- Stress-strain double contraction in Voigt coordinates: `S : δE = voigtVec(S) · engVoigtVec(δE)`.
-/
theorem tensorColon_eq_dotProduct_engVoigtVec {S δE : Matrix (Fin 3) (Fin 3) ℝ}
    (hS : S.IsSymm) (hδE : δE.IsSymm) :
    tensorColon S δE = dotProduct (Elasticity.voigtVec S) (engVoigtVec δE) := by
  rw [tensorColon_eq_frobenius_inner, Elasticity.frobenius_inner_eq_voigt_sum hS hδE]
  simp only [dotProduct, engVoigtVec_apply]; exact Finset.sum_congr rfl fun m _ ↦ by ring

/-- Fourth-order Hooke contraction in engineering Voigt coordinates:
`δE : (ℂ_T : ΔE) = engVoigtVec(δE)ᵀ ℂ_V engVoigtVec(ΔE)`. -/
theorem tensorColon_applyMatrix_eq_dotProduct_voigtMatrixOfTensor
    {CT : Elasticity.FourthOrderTensor (Fin 3)} (hCT : Elasticity.HasMinorSymm CT)
    {δE ΔE : Matrix (Fin 3) (Fin 3) ℝ} (hδE : δE.IsSymm) (hΔE : ΔE.IsSymm) :
    tensorColon δE (Elasticity.applyMatrix CT ΔE) =
      dotProduct (engVoigtVec δE)
        ((Elasticity.voigtMatrixOfTensor CT).mulVec (engVoigtVec ΔE)) := by
  rw [tensorColon_eq_dotProduct_engVoigtVec hδE (Elasticity.applyMatrix_isSymm hCT ΔE)]
  simp only [dotProduct, Matrix.mulVec, engVoigtVec_apply,
    Elasticity.voigtVec_applyMatrix hCT hΔE, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

/-- Total-Lagrangian `6 × 3` nonlinear strain-displacement matrix `B_I(F, ∇N_I)`. -/
def lagrangianStrainDispMat (F : Matrix (Fin 3) (Fin 3) ℝ) (gradN : Fin 3 → ℝ) :
    Matrix (Fin 6) (Fin 3) ℝ :=
  Matrix.of fun m c ↦ Elasticity.voigtMult m *
    ((F c (Elasticity.voigtIdx m).1 * gradN (Elasticity.voigtIdx m).2 +
      F c (Elasticity.voigtIdx m).2 * gradN (Elasticity.voigtIdx m).1) / 2)
theorem lagrangianStrainDispMat_def (F : Matrix (Fin 3) (Fin 3) ℝ) (gradN : Fin 3 → ℝ) :
    lagrangianStrainDispMat F gradN = Matrix.of fun m c ↦ Elasticity.voigtMult m *
      ((F c (Elasticity.voigtIdx m).1 * gradN (Elasticity.voigtIdx m).2 +
        F c (Elasticity.voigtIdx m).2 * gradN (Elasticity.voigtIdx m).1) / 2) := by rfl
@[simp, grind =] theorem lagrangianStrainDispMat_apply (F : Matrix (Fin 3) (Fin 3) ℝ)
    (gradN : Fin 3 → ℝ) (m : Fin 6) (c : Fin 3) :
    lagrangianStrainDispMat F gradN m c = Elasticity.voigtMult m *
      ((F c (Elasticity.voigtIdx m).1 * gradN (Elasticity.voigtIdx m).2 +
        F c (Elasticity.voigtIdx m).2 * gradN (Elasticity.voigtIdx m).1) / 2) := by rfl

/-- Rank-one strain-displacement action: `engVoigtVec (δE(F)[v ⊗ gradN]) = B(F, gradN) *ᵥ v`. -/
theorem engVoigtVec_greenLagrangeVar_vecMulVec (F : Matrix (Fin 3) (Fin 3) ℝ)
    (v gradN : Fin 3 → ℝ) :
    engVoigtVec (greenLagrangeVar F (Matrix.vecMulVec v gradN)) =
      (lagrangianStrainDispMat F gradN).mulVec v := by
  ext m; simp only [engVoigtVec_apply, Elasticity.voigtVec_apply, greenLagrangeVar_apply,
    Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, lagrangianStrainDispMat_apply,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun c _ ↦ by ring

/-- Multi-node engineering Voigt strain variation:
`engVoigtVec (δE(F)[∑_I δd_I ⊗ gradN_I]) = ∑_I B_I *ᵥ δd_I`. -/
theorem engVoigtVec_greenLagrangeVar_vecMulVec_sum {I : Type*} [Fintype I]
    (F : Matrix (Fin 3) (Fin 3) ℝ) (gradN : I → Fin 3 → ℝ) (δd : I → Fin 3 → ℝ) :
    engVoigtVec (greenLagrangeVar F (∑ idx : I, Matrix.vecMulVec (δd idx) (gradN idx))) =
      ∑ idx : I, (lagrangianStrainDispMat F (gradN idx)).mulVec (δd idx) := by
  classical
  have hlin : greenLagrangeVar F (∑ idx : I, Matrix.vecMulVec (δd idx) (gradN idx)) =
      ∑ idx : I, greenLagrangeVar F (Matrix.vecMulVec (δd idx) (gradN idx)) := by
    induction (Finset.univ : Finset I) using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, greenLagrangeVar_add_right, ih]
  rw [hlin]
  have heng : ∀ s : Finset I,
      engVoigtVec (∑ idx ∈ s, greenLagrangeVar F (Matrix.vecMulVec (δd idx) (gradN idx))) =
        ∑ idx ∈ s, engVoigtVec (greenLagrangeVar F (Matrix.vecMulVec (δd idx) (gradN idx))) := by
    intro s; induction s using Finset.induction_on with
    | empty => ext m; simp
    | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, engVoigtVec_add, ih]
  rw [heng]; exact Finset.sum_congr rfl fun idx _ ↦ engVoigtVec_greenLagrangeVar_vecMulVec F _ _

/-- Pointwise internal virtual work identity `S : δE = ∑_I δd_I · (B_Iᵀ S_voigt)`. -/
theorem tensorColon_greenLagrangeVar_vecMulVec_sum {I : Type*} [Fintype I]
    {S : Matrix (Fin 3) (Fin 3) ℝ} (hS : S.IsSymm) (F : Matrix (Fin 3) (Fin 3) ℝ)
    (gradN : I → Fin 3 → ℝ) (δd : I → Fin 3 → ℝ) :
    tensorColon S (greenLagrangeVar F (∑ idx : I, Matrix.vecMulVec (δd idx) (gradN idx))) =
      ∑ idx : I, dotProduct (δd idx)
        ((lagrangianStrainDispMat F (gradN idx))ᵀ.mulVec (Elasticity.voigtVec S)) := by
  rw [tensorColon_eq_dotProduct_engVoigtVec hS (isSymm_greenLagrangeVar F _),
    engVoigtVec_greenLagrangeVar_vecMulVec_sum]
  simp only [dotProduct, Finset.sum_apply, Finset.mul_sum]
  rw [finset_sum_comm_real (Finset.univ : Finset (Fin 6)) (Finset.univ : Finset I)]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum]
  rw [finset_sum_comm_real (Finset.univ : Finset (Fin 3)) (Finset.univ : Finset (Fin 6))]
  exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring

/-- Internal nodal force vector `f_I^{int,h} = ∫_K B_Iᵀ S dV` at node `I` of element `K`. -/
def feInternalNodalForce (K : Set (Fin 3 → ℝ))
    (F S : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (gradNI : (Fin 3 → ℝ) → Fin 3 → ℝ) :
    Fin 3 → ℝ :=
  ∫ X in K, (lagrangianStrainDispMat (F X) (gradNI X))ᵀ.mulVec (Elasticity.voigtVec (S X))

/-- External nodal force vector `f_I^{ext,h} = ∫_{∂K} N_I t dA + ∫_K N_I b dV` at node `I`. -/
def feExternalNodalForce (K dK : Set (Fin 3 → ℝ)) (μSurf : Measure (Fin 3 → ℝ))
    (NI : (Fin 3 → ℝ) → ℝ) (t b : (Fin 3 → ℝ) → Fin 3 → ℝ) : Fin 3 → ℝ :=
  (∫ X in dK, NI X • t X ∂μSurf) + ∫ X in K, NI X • b X

/-- Element nodal residual force vector `f_I^{res,h} = f_I^{int,h} - f_I^{ext,h}`. -/
def feResidualNodalForce (K dK : Set (Fin 3 → ℝ)) (μSurf : Measure (Fin 3 → ℝ))
    (F S : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ)
    (NI : (Fin 3 → ℝ) → ℝ) (gradNI : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (t b : (Fin 3 → ℝ) → Fin 3 → ℝ) : Fin 3 → ℝ :=
  feInternalNodalForce K F S gradNI - feExternalNodalForce K dK μSurf NI t b

/-- Element-level discrete virtual work identity `G^h_K(u^h, δu^h) = ∑_I (δd_I)^T f_I^{res,h}`. -/
theorem feElementVirtualWork_eq_sum_nodalResidual {I : Type*} [Fintype I]
    (K dK : Set (Fin 3 → ℝ)) (hK : MeasurableSet K) (μSurf : Measure (Fin 3 → ℝ))
    {F S : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ} (hS : ∀ X ∈ K, (S X).IsSymm)
    (N : I → (Fin 3 → ℝ) → ℝ) (gradN : I → (Fin 3 → ℝ) → Fin 3 → ℝ)
    (t b : (Fin 3 → ℝ) → Fin 3 → ℝ) (δd : I → Fin 3 → ℝ)
    (hint_int : ∀ idx, IntegrableOn (fun X ↦
      (lagrangianStrainDispMat (F X) (gradN idx X))ᵀ.mulVec (Elasticity.voigtVec (S X))) K)
    (hint_t : ∀ idx, IntegrableOn (fun X ↦ N idx X • t X) dK μSurf)
    (hint_b : ∀ idx, IntegrableOn (fun X ↦ N idx X • b X) K) :
    (∫ X in K, tensorColon (S X)
        (greenLagrangeVar (F X) (∑ idx : I, Matrix.vecMulVec (δd idx) (gradN idx X)))) -
      (∫ X in dK, dotProduct (t X) (feInterpolate N δd X) ∂μSurf) -
      (∫ X in K, dotProduct (b X) (feInterpolate N δd X)) =
      ∑ idx : I, dotProduct (δd idx)
        (feResidualNodalForce K dK μSurf F S (N idx) (gradN idx) t b) := by
  have hbulk :
      (∫ X in K, tensorColon (S X)
          (greenLagrangeVar (F X) (∑ idx : I, Matrix.vecMulVec (δd idx) (gradN idx X)))) =
        ∑ idx : I, dotProduct (δd idx) (feInternalNodalForce K F S (gradN idx)) := by
    rw [setIntegral_congr_fun hK fun X hX ↦
        tensorColon_greenLagrangeVar_vecMulVec_sum (hS X hX) (F X) (fun idx ↦ gradN idx X) δd,
      setIntegral_finset_sum_real K Finset.univ _ fun idx _ ↦ by
        simp only [dotProduct]
        exact integrableOn_finset_sum_real K Finset.univ _ fun c _ ↦
          ((integrable_pi_iff.mp (hint_int idx)) c).const_mul _]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_; simp only [dotProduct]
    rw [setIntegral_finset_sum_real K Finset.univ _ fun c _ ↦
      ((integrable_pi_iff.mp (hint_int idx)) c).const_mul _]
    exact Finset.sum_congr rfl fun c _ ↦ by
      rw [integral_const_mul, ← pi_setIntegral_apply (hint_int idx) c]; rfl
  have hvec : ∀ {s : Set (Fin 3 → ℝ)} {μ : Measure (Fin 3 → ℝ)} {g : (Fin 3 → ℝ) → Fin 3 → ℝ},
      (∀ idx, IntegrableOn (fun X ↦ N idx X • g X) s μ) →
      (∫ X in s, dotProduct (g X) (feInterpolate N δd X) ∂μ) =
        ∑ idx : I, dotProduct (δd idx) (∫ X in s, N idx X • g X ∂μ) := fun {s μ g} hg ↦ by
    have hpt : ∀ X, dotProduct (g X) (feInterpolate N δd X) =
        ∑ idx : I, dotProduct (δd idx) (N idx X • g X) := fun X ↦ by
      simp only [dotProduct, feInterpolate_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [finset_sum_comm_real (Finset.univ : Finset (Fin 3)) (Finset.univ : Finset I)]
      exact Finset.sum_congr rfl fun idx _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring
    simp_rw [hpt]
    rw [setIntegral_finset_sum_real s Finset.univ _ fun idx _ ↦ by
      simp only [dotProduct]
      exact integrableOn_finset_sum_real s Finset.univ _ fun c _ ↦
        ((integrable_pi_iff.mp (hg idx)) c).const_mul _]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_; simp only [dotProduct]
    rw [setIntegral_finset_sum_real s Finset.univ _ fun c _ ↦
      ((integrable_pi_iff.mp (hg idx)) c).const_mul _]
    exact Finset.sum_congr rfl fun c _ ↦ by
      rw [integral_const_mul, ← pi_setIntegral_apply (hg idx) c]
  rw [hbulk, hvec hint_t, hvec hint_b, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  simp only [feResidualNodalForce, feExternalNodalForce, dotProduct, Pi.sub_apply, Pi.add_apply,
    mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]; ring

/-- Counterexample refuting the extraneous `1/2` factor in the discrete weak form
`∫_{ℬ₀} (1/2) S : δE dV - ∫_{∂ℬ_0N} t · δu^h dA - ∫_{ℬ₀} b · δu^h dV`: on `ℬ₀ = (0, 1)³` with
uniaxial deformation `φ(X) = (2 X₀, X₁, X₂)`, uniform symmetric PK2 stress
`S = Matrix.single 0 0 1`, traction `t = (2, 0, 0)` on `X₀ = 1` (Dirichlet `X₀ = 0`), zero body
force, and `δu^h(X) = (X₀, 0, 0)`, the repaired Galerkin weak form equals `0` whereas
`(1/2) S : δE` yields `-1 ≠ 0`. -/
theorem erratum2_paper_fe_half_factor_false :
    let ν := TauCeti.unitCubeNormal 3
    let c := TauCeti.unitCubeThreshold 3
    let ℬ₀ := TauCeti.openPolyhedron ν c
    let μF : Measure (EuclideanSpace ℝ (Fin 3)) :=
      MeasureTheory.Measure.euclideanHausdorffMeasure 2
    let dirichletFacets : Finset (Fin 3 ⊕ Fin 3) := {Sum.inr 0}
    let F₀ : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of fun i j ↦ if i = j then (if i = 0 then 2 else 1) else 0
    let φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun X ↦ F₀.toEuclideanLin X
    let S : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ := fun _ ↦ Matrix.single 0 0 1
    let P : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ := fun _ ↦ Matrix.single 0 0 2
    let t : (Fin 3 ⊕ Fin 3) → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun i _ ↦
      if i = Sum.inl 0 then EuclideanSpace.single 0 2 else 0
    let δu : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
      fun X ↦ EuclideanSpace.single 0 (X 0)
    ℬ₀.Nonempty ∧ ContDiff ℝ (⊤ : ℕ∞) φ ∧ ContDiff ℝ (⊤ : ℕ∞) δu ∧
      (∀ X ∈ ℬ₀,
        (Matrix.deformationMatrix φ X).det = 2 ∧ 0 < (Matrix.deformationMatrix φ X).det) ∧
      (∀ X ∈ ℬ₀, P X = Matrix.deformationMatrix φ X * S X ∧ (S X).IsSymm) ∧
      IsInStaticEquilibrium P (fun _ ↦ 1) 0 ℬ₀ ∧
      (∀ i ∈ dirichletFacets, ∀ X ∈ TauCeti.polyhedronFacet ν c i, δu X = 0) ∧
      (∫ X in ℬ₀, tensorColon (S X)
          (greenLagrangeVar (Matrix.deformationMatrix φ X) (Matrix.deformationMatrix δu X))) -
        (∑ i ∈ dirichletFacetsᶜ, ∫ X in TauCeti.polyhedronFacet ν c i, ⟪t i X, δu X⟫_ℝ ∂μF) -
        (∫ X in ℬ₀, (1 : ℝ) * ⟪(0 : EuclideanSpace ℝ (Fin 3)), δu X⟫_ℝ) = 0 ∧
      (∫ X in ℬ₀, (1 / 2 : ℝ) * tensorColon (S X)
          (greenLagrangeVar (Matrix.deformationMatrix φ X) (Matrix.deformationMatrix δu X))) -
        (∑ i ∈ dirichletFacetsᶜ, ∫ X in TauCeti.polyhedronFacet ν c i, ⟪t i X, δu X⟫_ℝ ∂μF) -
        (∫ X in ℬ₀, (1 : ℝ) * ⟪(0 : EuclideanSpace ℝ (Fin 3)), δu X⟫_ℝ) = -1 := by
  dsimp only
  set ν := TauCeti.unitCubeNormal 3; set c := TauCeti.unitCubeThreshold 3
  set ℬ₀ := TauCeti.openPolyhedron ν c
  set μF : Measure (EuclideanSpace ℝ (Fin 3)) :=
    MeasureTheory.Measure.euclideanHausdorffMeasure 2
  set dirichletFacets : Finset (Fin 3 ⊕ Fin 3) := {Sum.inr 0}
  let F₀ : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j ↦ if i = j then (if i = 0 then 2 else 1) else 0
  let φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun X ↦ F₀.toEuclideanLin X
  let S : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ := fun _ ↦ Matrix.single 0 0 1
  let P : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ := fun _ ↦ Matrix.single 0 0 2
  let t : (Fin 3 ⊕ Fin 3) → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun i _ ↦
    if i = Sum.inl 0 then EuclideanSpace.single 0 2 else 0
  let δu : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun X ↦ EuclideanSpace.single 0 (X 0)
  have hφ_eq : φ = fun X ↦ F₀.toEuclideanLin X + 0 := by ext X; simp [φ]
  have hφ_smooth : ContDiff ℝ (⊤ : ℕ∞) φ := by
    rw [hφ_eq]; exact F₀.toEuclideanLin.toContinuousLinearMap.contDiff.add contDiff_const
  have hδu_clm : δu = (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).smulRight
      (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) := by ext X i; simp [δu, PiLp.single_apply]
  have hδu_smooth : ContDiff ℝ (⊤ : ℕ∞) δu := by
    rw [hδu_clm]; exact ContinuousLinearMap.contDiff _
  have hgrad_φ : ∀ X : EuclideanSpace ℝ (Fin 3), Matrix.deformationMatrix φ X = F₀ := fun X ↦ by
    rw [hφ_eq]; exact Matrix.deformationMatrix_affine F₀ 0 X
  have hdet_F₀ : F₀.det = 2 := by rw [Matrix.det_fin_three]; simp [F₀]
  have hδu_aff : δu = fun X ↦
      (Matrix.single (0 : Fin 3) (0 : Fin 3) (1 : ℝ)).toEuclideanLin X + 0 := by
    ext X i; fin_cases i <;> simp [δu, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
      dotProduct, Matrix.single_apply]
  have hgrad_δu : ∀ X : EuclideanSpace ℝ (Fin 3),
      Matrix.deformationMatrix δu X = Matrix.single 0 0 1 := fun X ↦ by
    rw [hδu_aff]; exact Matrix.deformationMatrix_affine _ 0 X
  have hpt_SE : ∀ X : EuclideanSpace ℝ (Fin 3),
      tensorColon (S X)
        (greenLagrangeVar (Matrix.deformationMatrix φ X) (Matrix.deformationMatrix δu X)) = 2 := by
    intro X; rw [hgrad_φ X, hgrad_δu X, tensorColon_single_left, one_mul, greenLagrangeVar_apply]
    simp [F₀]; norm_num
  have hvol_ℬ₀ : volume.real ℬ₀ = 1 := by
    have hbox : ℬ₀ =
        (FiniteElement.openBox (0 : Fin 3 → ℝ) 1 : Set (EuclideanSpace ℝ (Fin 3))) := by
      ext X; simp [ℬ₀, ν, c, TauCeti.openPolyhedron_unitCube]
    rw [hbox, Measure.real_def, FiniteElement.volume_openBox]; simp
  have hint_bulk : (∫ X in ℬ₀, tensorColon (S X)
      (greenLagrangeVar (Matrix.deformationMatrix φ X) (Matrix.deformationMatrix δu X))) = 2 := by
    simp_rw [hpt_SE]; rw [setIntegral_const, hvol_ℬ₀]; norm_num
  have hfacet_ae : ∀ i : Fin 3 ⊕ Fin 3,
      TauCeti.polyhedronFacet ν c i =ᵐ[μF] TauCeti.openPolyhedronFacet ν c i := fun i ↦ by
    have hnull : μF (TauCeti.polyhedronFacet ν c i \ TauCeti.openPolyhedronFacet ν c i) = 0 := by
      have h := TauCeti.euclideanHausdorffMeasure_polyhedronFacet_diff_open_eq_zero
        (TauCeti.norm_unitCubeNormal 3) (TauCeti.pairwise_ne_unitCubeNormal 3) c i
      have h3 : (3 - 1 : ℕ) = 2 := rfl; rw [finrank_euclideanSpace_fin, h3] at h; exact h
    have hemp : TauCeti.openPolyhedronFacet ν c i \ TauCeti.polyhedronFacet ν c i = ∅ :=
      Set.sdiff_eq_empty.mpr fun X hX ↦ ⟨hX.1, hX.2.1⟩
    exact ae_eq_set.mpr ⟨hnull, by rw [hemp, measure_empty]⟩
  have hsurf_inl0 :
      (∫ X in TauCeti.polyhedronFacet ν c (Sum.inl 0), ⟪t (Sum.inl 0) X, δu X⟫_ℝ ∂μF) = 2 := by
    rw [setIntegral_congr_set (hfacet_ae (Sum.inl 0))]
    have hpt : ∀ X ∈ TauCeti.openPolyhedronFacet ν c (Sum.inl 0),
        ⟪t (Sum.inl 0) X, δu X⟫_ℝ = 2 := fun X hX ↦ by
      have hinner0 : ⟪X, EuclideanSpace.single (0 : Fin 3) (1 : ℝ)⟫_ℝ = 1 := hX.2.1
      have hX0 : X 0 = 1 := by simpa [EuclideanSpace.inner_single_right] using hinner0
      simp [t, δu, hX0, EuclideanSpace.inner_single_left]
    have hmeas_open : MeasurableSet (TauCeti.openPolyhedronFacet ν c (Sum.inl 0)) := by
      have heq : TauCeti.openPolyhedronFacet ν c (Sum.inl 0) =
          frontier (TauCeti.openPolyhedron ν c) ∩
            {X : EuclideanSpace ℝ (Fin 3) | ⟪X, ν (Sum.inl 0)⟫_ℝ = c (Sum.inl 0)} ∩
            ⋂ j : {j : Fin 3 ⊕ Fin 3 // j ≠ Sum.inl 0},
              {X : EuclideanSpace ℝ (Fin 3) | ⟪X, ν j.1⟫_ℝ < c j.1} := by
        ext X; simp only [TauCeti.openPolyhedronFacet_def, mem_ofPred_eq, mem_inter_iff, mem_iInter,
          Subtype.forall]; tauto
      rw [heq]; exact (isClosed_frontier.measurableSet.inter
        (isClosed_eq (continuous_id.inner continuous_const) continuous_const).measurableSet).inter
        (MeasurableSet.iInter fun _ ↦
          (isOpen_lt (continuous_id.inner continuous_const) continuous_const).measurableSet)
    rw [setIntegral_congr_fun hmeas_open hpt, setIntegral_const, Measure.real_def,
      ← measure_congr (hfacet_ae (Sum.inl 0))]
    have harea := TauCeti.euclideanHausdorffMeasure_polyhedronFacet_unitCube (n := 2) (Sum.inl 0)
    change μF (TauCeti.polyhedronFacet ν c (Sum.inl 0)) = 1 at harea; rw [harea]; norm_num
  have hsurf_sum : (∑ i ∈ dirichletFacetsᶜ,
      ∫ X in TauCeti.polyhedronFacet ν c i, ⟪t i X, δu X⟫_ℝ ∂μF) = 2 := by
    rw [Finset.sum_eq_single (Sum.inl 0) _ (fun h ↦ by simp [dirichletFacets] at h)]
    · exact hsurf_inl0
    · intro i _ hi; simp [t, hi]
  refine ⟨(TauCeti.nonempty_and_isBounded_openPolyhedron_unitCube 3).1, hφ_smooth, hδu_smooth,
    fun X _ ↦ ⟨by rw [hgrad_φ X, hdet_F₀], by rw [hgrad_φ X, hdet_F₀]; norm_num⟩,
    fun X _ ↦ ⟨by rw [hgrad_φ X]; ext i j; fin_cases i <;> fin_cases j <;>
        simp [F₀, Matrix.mul_apply], by ext i j; fin_cases i <;> fin_cases j <;> simp⟩,
    isInStaticEquilibrium_const_zero _ _ ℬ₀,
    fun i hi X hX ↦ by
      rw [Finset.mem_singleton] at hi; subst hi
      have hinner0 : ⟪X, -EuclideanSpace.single (0 : Fin 3) (1 : ℝ)⟫_ℝ = 0 :=
        TauCeti.mem_polyhedronHyperplane_iff.mp hX.2
      have hX0 : X 0 = 0 := by
        simpa [inner_neg_right, EuclideanSpace.inner_single_right] using hinner0
      simp [hX0],
    by rw [hint_bulk, hsurf_sum]; simp,
    by rw [integral_const_mul, hint_bulk, hsurf_sum]; simp; norm_num⟩

end NodalInterpolationAndForces

/-! ### Part 3: Consistent Linearization, Initial-Stress Matrix & Global Assembly -/

section LinearizationAndGlobalAssembly

/-- Second variation `ΔδE = (1 / 2) • (ΔFᵀ * δF + δFᵀ * ΔF)` of the Green--St. Venant strain
tensor. -/
def greenLagrangeSecondVar {d : ℕ} (ΔF δF : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ := (1 / 2 : ℝ) • (ΔFᵀ * δF + δFᵀ * ΔF)
theorem greenLagrangeSecondVar_def {d : ℕ} (ΔF δF : Matrix (Fin d) (Fin d) ℝ) :
    greenLagrangeSecondVar ΔF δF = (1 / 2 : ℝ) • (ΔFᵀ * δF + δFᵀ * ΔF) := by rfl
@[simp, grind =] theorem greenLagrangeSecondVar_apply {d : ℕ} (ΔF δF : Matrix (Fin d) (Fin d) ℝ)
    (i j : Fin d) : greenLagrangeSecondVar ΔF δF i j =
      (1 / 2 : ℝ) * ((∑ k : Fin d, ΔF k i * δF k j) + ∑ k : Fin d, δF k i * ΔF k j) := by
  simp only [greenLagrangeSecondVar_def, Matrix.smul_apply, Matrix.add_apply, Matrix.mul_apply,
    Matrix.transpose_apply, smul_eq_mul]

/-- Symmetry of `greenLagrangeSecondVar` in its two variation arguments `ΔF` and `δF`. -/
theorem greenLagrangeSecondVar_comm {d : ℕ} (ΔF δF : Matrix (Fin d) (Fin d) ℝ) :
    greenLagrangeSecondVar ΔF δF = greenLagrangeSecondVar δF ΔF := by
  rw [greenLagrangeSecondVar_def, greenLagrangeSecondVar_def, add_comm]

/-- `greenLagrangeSecondVar ΔF δF` is a symmetric matrix. -/
theorem isSymm_greenLagrangeSecondVar {d : ℕ} (ΔF δF : Matrix (Fin d) (Fin d) ℝ) :
    (greenLagrangeSecondVar ΔF δF).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, greenLagrangeSecondVar_apply]
  simp_rw [mul_comm (ΔF _ _) (δF _ _)]; ring

/-- Directional derivative coincidence `greenLagrangeVar ΔF δF = greenLagrangeSecondVar ΔF δF`. -/
theorem greenLagrangeVar_eq_greenLagrangeSecondVar {d : ℕ} (ΔF δF : Matrix (Fin d) (Fin d) ℝ) :
    greenLagrangeVar ΔF δF = greenLagrangeSecondVar ΔF δF := by
  rw [greenLagrangeVar_def, greenLagrangeSecondVar_def]

/-- Fréchet and Gateaux linearization of internal stress power `G ↦ S(G) : δE(G)[δF]` at `F` along
`ΔF`: `D(S : δE)[ΔF] = δE(F)[δF] : (ℂ_T : ΔE(F)[ΔF]) + S(F) : ΔδE`. -/
theorem hasFDerivAt_internalStressPower {d : ℕ}
    {S_map : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ}
    {DS : Matrix (Fin d) (Fin d) ℝ →L[ℝ] Matrix (Fin d) (Fin d) ℝ}
    {F : Matrix (Fin d) (Fin d) ℝ} (hS : HasFDerivAt S_map DS F)
    {CT : Elasticity.FourthOrderTensor (Fin d)}
    (hDS : ∀ ΔF, DS ΔF = Elasticity.applyMatrix CT (greenLagrangeVar F ΔF))
    (δF : Matrix (Fin d) (Fin d) ℝ) :
    ∃ L : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ,
      HasFDerivAt (fun G ↦ tensorColon (S_map G) (greenLagrangeVar G δF)) L F ∧
        ∀ ΔF, L ΔF =
          tensorColon (greenLagrangeVar F δF) (Elasticity.applyMatrix CT (greenLagrangeVar F ΔF)) +
            tensorColon (S_map F) (greenLagrangeSecondVar ΔF δF) := by
  let proj : Fin d → Fin d → Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ := fun i j ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ Fin d → ℝ) i)
  have hproj : ∀ i j (M : Matrix (Fin d) (Fin d) ℝ), proj i j M = M i j := fun _ _ _ ↦ rfl
  let L : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ := ∑ i : Fin d, ∑ j : Fin d,
    (greenLagrangeVar F δF i j • ((proj i j).comp DS) +
      S_map F i j • ((proj i j).comp (greenLagrangeVarCLM δF)))
  refine ⟨L, ?_, ?_⟩
  · have hfun : (fun G ↦ tensorColon (S_map G) (greenLagrangeVar G δF)) =
        fun G ↦ ∑ i : Fin d, ∑ j : Fin d, S_map G i j * greenLagrangeVar G δF i j :=
      funext fun G ↦ tensorColon_apply _ _
    rw [hfun]; refine HasFDerivAt.fun_sum fun i _ ↦ HasFDerivAt.fun_sum fun j _ ↦ ?_
    have hEij : HasFDerivAt (fun G ↦ greenLagrangeVar G δF i j)
        ((proj i j).comp (greenLagrangeVarCLM δF)) F := by
      have hlin : (fun G ↦ greenLagrangeVar G δF i j) =
          fun G ↦ ((proj i j).comp (greenLagrangeVarCLM δF)) G := by
        ext G; rw [ContinuousLinearMap.comp_apply, hproj, greenLagrangeVarCLM_apply]
        simp [greenLagrangeVar_apply, add_comm]
      rw [hlin]; exact ContinuousLinearMap.hasFDerivAt _
    refine (((proj i j).hasFDerivAt.comp F hS).mul hEij).congr_fderiv
      (ContinuousLinearMap.ext fun ΔF ↦ ?_)
    change S_map F i j * (proj i j (greenLagrangeVarCLM δF ΔF)) +
        greenLagrangeVar F δF i j * (proj i j (DS ΔF)) =
      greenLagrangeVar F δF i j * (proj i j (DS ΔF)) +
        S_map F i j * (proj i j (greenLagrangeVarCLM δF ΔF)); ring
  · intro ΔF
    simp only [L, sum_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply, hproj,
      greenLagrangeVarCLM_apply, smul_eq_mul, Finset.sum_add_distrib, tensorColon_apply, hDS ΔF,
      greenLagrangeVar_eq_greenLagrangeSecondVar, greenLagrangeSecondVar_comm ΔF δF]

/-- Initial-stress scalar factor `Ŝ_{IK}` matching the expanded Voigt stress components. -/
def initStressScalar (S : Matrix (Fin 3) (Fin 3) ℝ) (gradNI gradNK : Fin 3 → ℝ) : ℝ :=
  S 0 0 * gradNI 0 * gradNK 0 + S 1 1 * gradNI 1 * gradNK 1 + S 2 2 * gradNI 2 * gradNK 2 +
    S 0 1 * (gradNI 0 * gradNK 1 + gradNI 1 * gradNK 0) +
    S 0 2 * (gradNI 0 * gradNK 2 + gradNI 2 * gradNK 0) +
    S 1 2 * (gradNI 1 * gradNK 2 + gradNI 2 * gradNK 1)
theorem initStressScalar_def (S : Matrix (Fin 3) (Fin 3) ℝ) (gradNI gradNK : Fin 3 → ℝ) :
    initStressScalar S gradNI gradNK =
      S 0 0 * gradNI 0 * gradNK 0 + S 1 1 * gradNI 1 * gradNK 1 + S 2 2 * gradNI 2 * gradNK 2 +
        S 0 1 * (gradNI 0 * gradNK 1 + gradNI 1 * gradNK 0) +
        S 0 2 * (gradNI 0 * gradNK 2 + gradNI 2 * gradNK 0) +
        S 1 2 * (gradNI 1 * gradNK 2 + gradNI 2 * gradNK 1) := by rfl
@[simp, grind =] theorem initStressScalar_apply (S : Matrix (Fin 3) (Fin 3) ℝ)
    (gradNI gradNK : Fin 3 → ℝ) :
    initStressScalar S gradNI gradNK =
      S 0 0 * gradNI 0 * gradNK 0 + S 1 1 * gradNI 1 * gradNK 1 + S 2 2 * gradNI 2 * gradNK 2 +
        S 0 1 * (gradNI 0 * gradNK 1 + gradNI 1 * gradNK 0) +
        S 0 2 * (gradNI 0 * gradNK 2 + gradNI 2 * gradNK 0) +
        S 1 2 * (gradNI 1 * gradNK 2 + gradNI 2 * gradNK 1) := by rfl

/-- For symmetric `3 × 3` stress `S`, `initStressScalar S gradNI gradNK` equals the double sum
`∑ a, ∑ b, S a b * gradNI a * gradNK b`. -/
theorem initStressScalar_eq_sum {S : Matrix (Fin 3) (Fin 3) ℝ} (hS : S.IsSymm)
    (gradNI gradNK : Fin 3 → ℝ) :
    initStressScalar S gradNI gradNK = ∑ a : Fin 3, ∑ b : Fin 3, S a b * gradNI a * gradNK b := by
  simp only [initStressScalar_apply, Fin.sum_univ_three]
  rw [hS.apply 0 1, hS.apply 0 2, hS.apply 1 2]; ring

/-- Symmetry `Ŝ_{KI} = Ŝ_{IK}` in the node indices `I` and `K`. -/
theorem initStressScalar_symm (S : Matrix (Fin 3) (Fin 3) ℝ) (gradNI gradNK : Fin 3 → ℝ) :
    initStressScalar S gradNK gradNI = initStressScalar S gradNI gradNK := by
  simp only [initStressScalar_apply]; ring

/-- Initial-stress `3 × 3` geometric stiffness matrix `Ĝ_{IK} = Ŝ_{IK} 1`. -/
def initStressMatrix (S : Matrix (Fin 3) (Fin 3) ℝ) (gradNI gradNK : Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ := initStressScalar S gradNI gradNK • (1 : Matrix (Fin 3) (Fin 3) ℝ)
theorem initStressMatrix_def (S : Matrix (Fin 3) (Fin 3) ℝ) (gradNI gradNK : Fin 3 → ℝ) :
    initStressMatrix S gradNI gradNK =
      initStressScalar S gradNI gradNK • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by rfl
@[simp, grind =] theorem initStressMatrix_apply (S : Matrix (Fin 3) (Fin 3) ℝ)
    (gradNI gradNK : Fin 3 → ℝ) (i j : Fin 3) :
    initStressMatrix S gradNI gradNK i j =
      initStressScalar S gradNI gradNK * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := by rfl

theorem initStressMatrix_transpose (S : Matrix (Fin 3) (Fin 3) ℝ) (gradNI gradNK : Fin 3 → ℝ) :
    (initStressMatrix S gradNK gradNI)ᵀ = initStressMatrix S gradNI gradNK := by
  ext i j; simp only [Matrix.transpose_apply, initStressMatrix_apply, initStressScalar_symm,
    Matrix.one_apply, eq_comm]

theorem dotProduct_initStressMatrix_mulVec (S : Matrix (Fin 3) (Fin 3) ℝ)
    (gradNI gradNK u v : Fin 3 → ℝ) :
    dotProduct u ((initStressMatrix S gradNI gradNK).mulVec v) =
      initStressScalar S gradNI gradNK * dotProduct u v := by
  simp [initStressMatrix_def, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

/-- Geometric stiffness identity: `S : ΔδE = ∑_I ∑_K δd_I · (Ĝ_{IK} Δd_K)` for symmetric `S` and
rank-one nodal variations `δF = ∑_I δd_I ⊗ ∇N_I`, `ΔF = ∑_K Δd_K ⊗ ∇N_K`. -/
theorem tensorColon_greenLagrangeSecondVar_vecMulVec_sum {I : Type*} [Fintype I]
    {S : Matrix (Fin 3) (Fin 3) ℝ} (hS : S.IsSymm) (gradN : I → Fin 3 → ℝ)
    (δd Δd : I → Fin 3 → ℝ) :
    tensorColon S
        (greenLagrangeSecondVar
          (∑ idxK : I, Matrix.vecMulVec (Δd idxK) (gradN idxK))
          (∑ idxI : I, Matrix.vecMulVec (δd idxI) (gradN idxI))) =
      ∑ idxI : I, ∑ idxK : I,
        dotProduct (δd idxI) ((initStressMatrix S (gradN idxI) (gradN idxK)).mulVec (Δd idxK)) := by
  have h1 :
      tensorColon S
          (greenLagrangeSecondVar
            (∑ idxK : I, Matrix.vecMulVec (Δd idxK) (gradN idxK))
            (∑ idxI : I, Matrix.vecMulVec (δd idxI) (gradN idxI))) =
        tensorColon S
          ((∑ idxK : I, Matrix.vecMulVec (Δd idxK) (gradN idxK))ᵀ *
            (∑ idxI : I, Matrix.vecMulVec (δd idxI) (gradN idxI))) := by
    rw [greenLagrangeSecondVar_def, tensorColon_smul_right, tensorColon_add_right]
    have htr : ((∑ idxK : I, Matrix.vecMulVec (Δd idxK) (gradN idxK))ᵀ *
          (∑ idxI : I, Matrix.vecMulVec (δd idxI) (gradN idxI)))ᵀ =
        (∑ idxI : I, Matrix.vecMulVec (δd idxI) (gradN idxI))ᵀ *
          (∑ idxK : I, Matrix.vecMulVec (Δd idxK) (gradN idxK)) := by
      rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    rw [← htr, tensorColon_symm_transpose_right hS]; ring
  rw [h1]; simp_rw [dotProduct_initStressMatrix_mulVec]
  simp only [tensorColon_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.sum_apply,
    Matrix.vecMulVec_apply, Finset.mul_sum, Finset.sum_mul, initStressScalar_eq_sum hS, dotProduct]
  simp_rw [finset_sum_comm_real (Finset.univ : Finset (Fin 3)) (Finset.univ : Finset I)]
  refine Finset.sum_congr rfl fun idxI _ ↦ Finset.sum_congr rfl fun idxK _ ↦ ?_
  have hcyc :
      (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
        S a b * (Δd idxK c * gradN idxK a * (δd idxI c * gradN idxI b))) =
      ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
        S c b * (Δd idxK a * gradN idxK c * (δd idxI a * gradN idxI b)) := by
    simp only [Fin.sum_univ_three]; ring
  rw [hcyc]; refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
    Finset.sum_congr rfl fun c _ ↦ ?_; rw [hS.apply c b]; ring

/-- Element-level tangent stiffness integrand block
`B_Iᵀ ℂ_V B_K + Ĝ_{IK} : Matrix (Fin 3) (Fin 3) ℝ`. -/
def feTangentIntegrandBlock (CT : Elasticity.FourthOrderTensor (Fin 3))
    (F S : Matrix (Fin 3) (Fin 3) ℝ) (gradNI gradNK : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (lagrangianStrainDispMat F gradNI)ᵀ * Elasticity.voigtMatrixOfTensor CT *
      lagrangianStrainDispMat F gradNK + initStressMatrix S gradNI gradNK
theorem feTangentIntegrandBlock_def (CT : Elasticity.FourthOrderTensor (Fin 3))
    (F S : Matrix (Fin 3) (Fin 3) ℝ) (gradNI gradNK : Fin 3 → ℝ) :
    feTangentIntegrandBlock CT F S gradNI gradNK =
      (lagrangianStrainDispMat F gradNI)ᵀ * Elasticity.voigtMatrixOfTensor CT *
          lagrangianStrainDispMat F gradNK + initStressMatrix S gradNI gradNK := by rfl

/-- Pointwise consistent tangent identity:
`δE : (ℂ_T : ΔE) + S : ΔδE = ∑_I ∑_K δd_I · ((B_Iᵀ ℂ_V B_K + Ĝ_{IK}) Δd_K)`. -/
theorem consistentLinearization_vecMulVec_sum {I : Type*} [Fintype I]
    {CT : Elasticity.FourthOrderTensor (Fin 3)} (hCT : Elasticity.HasMinorSymm CT)
    {S : Matrix (Fin 3) (Fin 3) ℝ} (hS : S.IsSymm) (F : Matrix (Fin 3) (Fin 3) ℝ)
    (gradN : I → Fin 3 → ℝ) (δd Δd : I → Fin 3 → ℝ) :
    tensorColon
        (greenLagrangeVar F (∑ idxI : I, Matrix.vecMulVec (δd idxI) (gradN idxI)))
        (Elasticity.applyMatrix CT
          (greenLagrangeVar F (∑ idxK : I, Matrix.vecMulVec (Δd idxK) (gradN idxK)))) +
      tensorColon S
        (greenLagrangeSecondVar
          (∑ idxK : I, Matrix.vecMulVec (Δd idxK) (gradN idxK))
          (∑ idxI : I, Matrix.vecMulVec (δd idxI) (gradN idxI))) =
      ∑ idxI : I, ∑ idxK : I,
        dotProduct (δd idxI)
          ((feTangentIntegrandBlock CT F S (gradN idxI) (gradN idxK)).mulVec (Δd idxK)) := by
  have hmat :
      tensorColon
          (greenLagrangeVar F (∑ idxI : I, Matrix.vecMulVec (δd idxI) (gradN idxI)))
          (Elasticity.applyMatrix CT
            (greenLagrangeVar F (∑ idxK : I, Matrix.vecMulVec (Δd idxK) (gradN idxK)))) =
        ∑ idxI : I, ∑ idxK : I,
          dotProduct (δd idxI)
            (((lagrangianStrainDispMat F (gradN idxI))ᵀ * Elasticity.voigtMatrixOfTensor CT *
              lagrangianStrainDispMat F (gradN idxK)).mulVec (Δd idxK)) := by
    rw [tensorColon_applyMatrix_eq_dotProduct_voigtMatrixOfTensor hCT
      (isSymm_greenLagrangeVar F _) (isSymm_greenLagrangeVar F _),
      engVoigtVec_greenLagrangeVar_vecMulVec_sum, engVoigtVec_greenLagrangeVar_vecMulVec_sum]
    simp only [dotProduct, Finset.sum_apply, Finset.mul_sum, Finset.sum_mul, Matrix.mulVec,
      Matrix.mul_apply, Matrix.transpose_apply]
    simp_rw [finset_sum_comm_real (Finset.univ : Finset (Fin 3)) (Finset.univ : Finset I),
      finset_sum_comm_real (Finset.univ : Finset (Fin 6)) (Finset.univ : Finset I),
      finset_sum_comm_real (Finset.univ : Finset (Fin 6)) (Finset.univ : Finset (Fin 3))]
    rw [finset_sum_comm_real (Finset.univ : Finset I) (Finset.univ : Finset I)]
    refine Finset.sum_congr rfl fun idxI _ ↦ Finset.sum_congr rfl fun idxK _ ↦ ?_
    rw [finset_sum_comm_real (Finset.univ : Finset (Fin 3)) (Finset.univ : Finset (Fin 3))]
    refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun e _ ↦ ?_
    rw [finset_sum_comm_real (Finset.univ : Finset (Fin 6)) (Finset.univ : Finset (Fin 6))]
    exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ by ring
  rw [hmat, tensorColon_greenLagrangeSecondVar_vecMulVec_sum hS, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun idxI _ ↦ ?_; rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun idxK _ ↦ by
    simp only [feTangentIntegrandBlock_def, Matrix.add_mulVec, dotProduct_add]

/-- Element tangent stiffness block `k^h_{T,IK} = ∫_K (B_Iᵀ ℂ_V B_K + Ĝ_{IK}) dV`. -/
def feElementTangentBlock (K : Set (Fin 3 → ℝ))
    (CT : (Fin 3 → ℝ) → Elasticity.FourthOrderTensor (Fin 3))
    (F S : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ)
    (gradNI gradNK : (Fin 3 → ℝ) → Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun c e ↦
    ∫ X in K, feTangentIntegrandBlock (CT X) (F X) (S X) (gradNI X) (gradNK X) c e

/-- Integrated element-level linearized virtual work `DG^h_K(u^h, δu^h) · Δu^h =
∑_I ∑_K (δd_I)^T k^h_{T,IK} Δd_K`. -/
theorem feElementLinearizedForm_eq_sum_tangentBlock {I : Type*} [Fintype I]
    (K : Set (Fin 3 → ℝ)) (hK : MeasurableSet K)
    {CT : (Fin 3 → ℝ) → Elasticity.FourthOrderTensor (Fin 3)}
    (hCT : ∀ X ∈ K, Elasticity.HasMinorSymm (CT X))
    {F S : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ} (hS : ∀ X ∈ K, (S X).IsSymm)
    (gradN : I → (Fin 3 → ℝ) → Fin 3 → ℝ) (δd Δd : I → Fin 3 → ℝ)
    (hint : ∀ idxI idxK c e, IntegrableOn
      (fun X ↦ feTangentIntegrandBlock (CT X) (F X) (S X) (gradN idxI X) (gradN idxK X) c e) K) :
    (∫ X in K,
        tensorColon
          (greenLagrangeVar (F X) (∑ idxI : I, Matrix.vecMulVec (δd idxI) (gradN idxI X)))
          (Elasticity.applyMatrix (CT X)
            (greenLagrangeVar (F X) (∑ idxK : I, Matrix.vecMulVec (Δd idxK) (gradN idxK X)))) +
        tensorColon (S X)
          (greenLagrangeSecondVar
            (∑ idxK : I, Matrix.vecMulVec (Δd idxK) (gradN idxK X))
            (∑ idxI : I, Matrix.vecMulVec (δd idxI) (gradN idxI X)))) =
      ∑ idxI : I, ∑ idxK : I,
        dotProduct (δd idxI)
          ((feElementTangentBlock K CT F S (gradN idxI) (gradN idxK)).mulVec (Δd idxK)) := by
  have hint_ce : ∀ idxI idxK c e, IntegrableOn (fun X ↦ δd idxI c *
      (feTangentIntegrandBlock (CT X) (F X) (S X) (gradN idxI X) (gradN idxK X) c e *
        Δd idxK e)) K := fun idxI idxK c e ↦ by
    have hmul : (fun X ↦ δd idxI c * (feTangentIntegrandBlock (CT X) (F X) (S X)
        (gradN idxI X) (gradN idxK X) c e * Δd idxK e)) =
        fun X ↦ (δd idxI c * Δd idxK e) * feTangentIntegrandBlock (CT X) (F X) (S X)
          (gradN idxI X) (gradN idxK X) c e := funext fun X ↦ by ring
    rw [hmul]; exact (hint idxI idxK c e).const_mul _
  have hint_term : ∀ idxI idxK, IntegrableOn (fun X ↦ dotProduct (δd idxI)
      ((feTangentIntegrandBlock (CT X) (F X) (S X) (gradN idxI X) (gradN idxK X)).mulVec
        (Δd idxK))) K := fun idxI idxK ↦ by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact integrableOn_finset_sum_real K Finset.univ _ fun c _ ↦
      integrableOn_finset_sum_real K Finset.univ _ fun e _ ↦ hint_ce idxI idxK c e
  rw [setIntegral_congr_fun hK fun X hX ↦
      consistentLinearization_vecMulVec_sum (hCT X hX) (hS X hX) (F X)
        (fun idx ↦ gradN idx X) δd Δd,
    setIntegral_finset_sum_real K Finset.univ _ fun idxI _ ↦
      integrableOn_finset_sum_real K Finset.univ _ fun idxK _ ↦ hint_term idxI idxK]
  refine Finset.sum_congr rfl fun idxI _ ↦ ?_
  rw [setIntegral_finset_sum_real K Finset.univ _ fun idxK _ ↦ hint_term idxI idxK]
  refine Finset.sum_congr rfl fun idxK _ ↦ ?_
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, feElementTangentBlock, Matrix.of_apply]
  rw [setIntegral_finset_sum_real K Finset.univ _ fun c _ ↦
    integrableOn_finset_sum_real K Finset.univ _ fun e _ ↦ hint_ce idxI idxK c e]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [setIntegral_finset_sum_real K Finset.univ _ fun e _ ↦ hint_ce idxI idxK c e]
  exact Finset.sum_congr rfl fun e _ ↦ by rw [integral_const_mul, integral_mul_const]

/-- Block transpose symmetry `(B_Kᵀ ℂ_V B_I + Ĝ_{KI})ᵀ = B_Iᵀ ℂ_V B_K + Ĝ_{IK}` when `ℂ_T` is a
Hooke tensor. -/
theorem feTangentIntegrandBlock_transpose {CT : Elasticity.FourthOrderTensor (Fin 3)}
    (hCT : Elasticity.IsHookeTensor CT) (S : Matrix (Fin 3) (Fin 3) ℝ)
    (F : Matrix (Fin 3) (Fin 3) ℝ) (gradNI gradNK : Fin 3 → ℝ) :
    (feTangentIntegrandBlock CT F S gradNK gradNI)ᵀ =
      feTangentIntegrandBlock CT F S gradNI gradNK := by
  rw [feTangentIntegrandBlock_def, feTangentIntegrandBlock_def, Matrix.transpose_add,
    initStressMatrix_transpose, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, (Elasticity.voigtMatrixOfTensor_isSymm
      (Elasticity.isHookeTensor_iff.mp hCT).2).eq, ← Matrix.mul_assoc]

/-- Element tangent block transpose symmetry `(k^h_{T,KI})ᵀ = k^h_{T,IK}` for Hooke tangent moduli.
-/
theorem feElementTangentBlock_transpose (K : Set (Fin 3 → ℝ)) (hK : MeasurableSet K)
    {CT : (Fin 3 → ℝ) → Elasticity.FourthOrderTensor (Fin 3)}
    (hCT : ∀ X ∈ K, Elasticity.IsHookeTensor (CT X))
    (F S : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ)
    (gradNI gradNK : (Fin 3 → ℝ) → Fin 3 → ℝ) :
    (feElementTangentBlock K CT F S gradNK gradNI)ᵀ =
      feElementTangentBlock K CT F S gradNI gradNK := by
  ext c e; simp only [Matrix.transpose_apply, feElementTangentBlock, Matrix.of_apply]
  refine setIntegral_congr_fun hK fun X hX ↦ ?_
  simpa using congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M c e)
    (feTangentIntegrandBlock_transpose (hCT X hX) (S X) (F X) (gradNI X) (gradNK X))

/-- Extracts the `3`-component local nodal displacement vector at local node `idx` of element `e`.
-/
def extractLocalNodal {Elem LocalNode GlobalNode : Type*}
    (conn : Elem → LocalNode → GlobalNode) (D : GlobalNode × Fin 3 → ℝ)
    (e : Elem) (idx : LocalNode) : Fin 3 → ℝ := fun c ↦ D (conn e idx, c)
theorem extractLocalNodal_def {Elem LocalNode GlobalNode : Type*}
    (conn : Elem → LocalNode → GlobalNode) (D : GlobalNode × Fin 3 → ℝ)
    (e : Elem) (idx : LocalNode) :
    extractLocalNodal conn D e idx = fun c ↦ D (conn e idx, c) := by rfl
@[simp, grind =] theorem extractLocalNodal_apply {Elem LocalNode GlobalNode : Type*}
    (conn : Elem → LocalNode → GlobalNode) (D : GlobalNode × Fin 3 → ℝ)
    (e : Elem) (idx : LocalNode) (c : Fin 3) :
    extractLocalNodal conn D e idx c = D (conn e idx, c) := by rfl

/-- Global tangent stiffness matrix `K^h_T` assembled from element stiffness blocks `k^h_{T,e,IK}`.
-/
def assembleGlobalStiffness {Elem LocalNode GlobalNode : Type*}
    [Fintype Elem] [Fintype LocalNode] [DecidableEq GlobalNode]
    (conn : Elem → LocalNode → GlobalNode)
    (kElem : Elem → LocalNode → LocalNode → Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (GlobalNode × Fin 3) (GlobalNode × Fin 3) ℝ :=
  Matrix.of fun p q ↦ ∑ e : Elem, ∑ idxI : LocalNode, ∑ idxK : LocalNode,
    if conn e idxI = p.1 ∧ conn e idxK = q.1 then kElem e idxI idxK p.2 q.2 else 0
theorem assembleGlobalStiffness_def {Elem LocalNode GlobalNode : Type*}
    [Fintype Elem] [Fintype LocalNode] [DecidableEq GlobalNode]
    (conn : Elem → LocalNode → GlobalNode)
    (kElem : Elem → LocalNode → LocalNode → Matrix (Fin 3) (Fin 3) ℝ) :
    assembleGlobalStiffness conn kElem = Matrix.of fun p q ↦
      ∑ e : Elem, ∑ idxI : LocalNode, ∑ idxK : LocalNode,
        if conn e idxI = p.1 ∧ conn e idxK = q.1 then kElem e idxI idxK p.2 q.2 else 0 := by rfl
@[simp, grind =] theorem assembleGlobalStiffness_apply {Elem LocalNode GlobalNode : Type*}
    [Fintype Elem] [Fintype LocalNode] [DecidableEq GlobalNode]
    (conn : Elem → LocalNode → GlobalNode)
    (kElem : Elem → LocalNode → LocalNode → Matrix (Fin 3) (Fin 3) ℝ)
    (p q : GlobalNode × Fin 3) :
    assembleGlobalStiffness conn kElem p q =
      ∑ e : Elem, ∑ idxI : LocalNode, ∑ idxK : LocalNode,
        if conn e idxI = p.1 ∧ conn e idxK = q.1 then kElem e idxI idxK p.2 q.2 else 0 := by rfl

/-- Symmetry of the assembled global tangent stiffness matrix when each element block satisfies
`(k^h_{T,e,KI})ᵀ = k^h_{T,e,IK}`. -/
theorem assembleGlobalStiffness_transpose {Elem LocalNode GlobalNode : Type*}
    [Fintype Elem] [Fintype LocalNode] [DecidableEq GlobalNode]
    (conn : Elem → LocalNode → GlobalNode)
    (kElem : Elem → LocalNode → LocalNode → Matrix (Fin 3) (Fin 3) ℝ)
    (hsymm : ∀ e idxI idxK, (kElem e idxK idxI)ᵀ = kElem e idxI idxK) :
    (assembleGlobalStiffness conn kElem)ᵀ = assembleGlobalStiffness conn kElem := by
  ext p q; simp only [Matrix.transpose_apply, assembleGlobalStiffness_apply]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [finset_sum_comm_real (Finset.univ : Finset LocalNode) (Finset.univ : Finset LocalNode)]
  refine Finset.sum_congr rfl fun idxI _ ↦ Finset.sum_congr rfl fun idxK _ ↦ ?_
  have htr : kElem e idxK idxI q.2 p.2 = kElem e idxI idxK p.2 q.2 :=
    congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M p.2 q.2) (hsymm e idxI idxK)
  by_cases h1 : conn e idxI = p.1 <;> by_cases h2 : conn e idxK = q.1 <;> simp [h1, h2, htr]

/-- Global nodal force vector assembled from element nodal force vectors `f^h_{e,I}`. -/
def assembleGlobalVector {Elem LocalNode GlobalNode : Type*}
    [Fintype Elem] [Fintype LocalNode] [DecidableEq GlobalNode]
    (conn : Elem → LocalNode → GlobalNode) (fElem : Elem → LocalNode → Fin 3 → ℝ) :
    GlobalNode × Fin 3 → ℝ :=
  fun p ↦ ∑ e : Elem, ∑ idxI : LocalNode, if conn e idxI = p.1 then fElem e idxI p.2 else 0
theorem assembleGlobalVector_def {Elem LocalNode GlobalNode : Type*}
    [Fintype Elem] [Fintype LocalNode] [DecidableEq GlobalNode]
    (conn : Elem → LocalNode → GlobalNode) (fElem : Elem → LocalNode → Fin 3 → ℝ) :
    assembleGlobalVector conn fElem =
      fun p ↦ ∑ e : Elem, ∑ idxI : LocalNode,
        if conn e idxI = p.1 then fElem e idxI p.2 else 0 := by rfl
@[simp, grind =] theorem assembleGlobalVector_apply {Elem LocalNode GlobalNode : Type*}
    [Fintype Elem] [Fintype LocalNode] [DecidableEq GlobalNode]
    (conn : Elem → LocalNode → GlobalNode)
    (fElem : Elem → LocalNode → Fin 3 → ℝ) (p : GlobalNode × Fin 3) :
    assembleGlobalVector conn fElem p =
      ∑ e : Elem, ∑ idxI : LocalNode, if conn e idxI = p.1 then fElem e idxI p.2 else 0 := by rfl

/-- Global force residual vector `R^h := F^{int,h} - F^{ext,h}`. -/
def assembleGlobalResidual {Elem LocalNode GlobalNode : Type*}
    [Fintype Elem] [Fintype LocalNode] [DecidableEq GlobalNode]
    (conn : Elem → LocalNode → GlobalNode)
    (fIntElem fExtElem : Elem → LocalNode → Fin 3 → ℝ) : GlobalNode × Fin 3 → ℝ :=
  assembleGlobalVector conn fIntElem - assembleGlobalVector conn fExtElem

theorem assembleGlobalResidual_eq_assembleGlobalVector_sub {Elem LocalNode GlobalNode : Type*}
    [Fintype Elem] [Fintype LocalNode] [DecidableEq GlobalNode]
    (conn : Elem → LocalNode → GlobalNode)
    (fIntElem fExtElem : Elem → LocalNode → Fin 3 → ℝ) :
    assembleGlobalResidual conn fIntElem fExtElem =
      assembleGlobalVector conn (fun e idx ↦ fIntElem e idx - fExtElem e idx) := by
  ext p; simp only [assembleGlobalResidual, Pi.sub_apply, assembleGlobalVector_apply,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun idxI _ ↦ by split_ifs <;> simp

/-- Element-assembled linearized virtual work form
`∑_e (∑_I ∑_K (δd_{e,I})^T k^h_{T,e,IK} Δd_{e,K} + ∑_I (δd_{e,I})^T f^{res,h}_{e,I})`. -/
def assembledLinearizedForm {Elem LocalNode GlobalNode : Type*}
    [Fintype Elem] [Fintype LocalNode] (conn : Elem → LocalNode → GlobalNode)
    (kElem : Elem → LocalNode → LocalNode → Matrix (Fin 3) (Fin 3) ℝ)
    (fResElem : Elem → LocalNode → Fin 3 → ℝ) (δD ΔD : GlobalNode × Fin 3 → ℝ) : ℝ :=
  ∑ e : Elem,
    ((∑ idxI : LocalNode, ∑ idxK : LocalNode,
        dotProduct (extractLocalNodal conn δD e idxI)
          ((kElem e idxI idxK).mulVec (extractLocalNodal conn ΔD e idxK))) +
      ∑ idxI : LocalNode, dotProduct (extractLocalNodal conn δD e idxI) (fResElem e idxI))

/-- Bilinear-linear identity equating the element-summed linearized system with the global
matrix-vector expression `δD · (K^h_T ΔD + R^h)`. -/
theorem assembledLinearizedForm_eq_dotProduct {Elem LocalNode GlobalNode : Type*}
    [Fintype Elem] [Fintype LocalNode] [Fintype GlobalNode] [DecidableEq GlobalNode]
    (conn : Elem → LocalNode → GlobalNode)
    (kElem : Elem → LocalNode → LocalNode → Matrix (Fin 3) (Fin 3) ℝ)
    (fIntElem fExtElem : Elem → LocalNode → Fin 3 → ℝ) (δD ΔD : GlobalNode × Fin 3 → ℝ) :
    assembledLinearizedForm conn kElem
        (fun e idx ↦ fIntElem e idx - fExtElem e idx) δD ΔD =
      dotProduct δD
        ((assembleGlobalStiffness conn kElem).mulVec ΔD +
          assembleGlobalResidual conn fIntElem fExtElem) := by
  rw [assembleGlobalResidual_eq_assembleGlobalVector_sub]
  have hstiff :
      dotProduct δD ((assembleGlobalStiffness conn kElem).mulVec ΔD) =
        ∑ e : Elem, ∑ idxI : LocalNode, ∑ idxK : LocalNode,
          dotProduct (extractLocalNodal conn δD e idxI)
            ((kElem e idxI idxK).mulVec (extractLocalNodal conn ΔD e idxK)) := by
    simp only [dotProduct, Matrix.mulVec, assembleGlobalStiffness_apply,
      extractLocalNodal_apply, Finset.mul_sum, Finset.sum_mul]
    simp_rw [finset_sum_comm_real (Finset.univ : Finset (GlobalNode × Fin 3))
        (Finset.univ : Finset Elem),
      finset_sum_comm_real (Finset.univ : Finset (GlobalNode × Fin 3))
        (Finset.univ : Finset LocalNode)]
    refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun idxI _ ↦
      Finset.sum_congr rfl fun idxK _ ↦ ?_
    simp_rw [Fintype.sum_prod_type,
      finset_sum_comm_real (Finset.univ : Finset GlobalNode) (Finset.univ : Finset (Fin 3))]
    refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.sum_eq_single (conn e idxI)]
    · rw [Finset.sum_eq_single (conn e idxK)]; · simp
      · intro nK _ hnK; simp [Ne.symm hnK]
      · intro hnK; exact absurd (Finset.mem_univ _) hnK
    · intro nI _ hnI; exact Finset.sum_eq_zero fun nK _ ↦ by simp [Ne.symm hnI]
    · intro hnI; exact absurd (Finset.mem_univ _) hnI
  have hres :
      dotProduct δD
          (assembleGlobalVector conn (fun e idx ↦ fIntElem e idx - fExtElem e idx)) =
        ∑ e : Elem, ∑ idxI : LocalNode,
          dotProduct (extractLocalNodal conn δD e idxI) (fIntElem e idxI - fExtElem e idxI) := by
    simp only [dotProduct, assembleGlobalVector_apply, extractLocalNodal_apply, Finset.mul_sum]
    simp_rw [finset_sum_comm_real (Finset.univ : Finset (GlobalNode × Fin 3))
        (Finset.univ : Finset Elem),
      finset_sum_comm_real (Finset.univ : Finset (GlobalNode × Fin 3))
        (Finset.univ : Finset LocalNode)]
    refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun idxI _ ↦ ?_
    simp_rw [Fintype.sum_prod_type,
      finset_sum_comm_real (Finset.univ : Finset GlobalNode) (Finset.univ : Finset (Fin 3))]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Finset.sum_eq_single (conn e idxI)]; · simp
    · intro nI _ hnI; simp [Ne.symm hnI]
    · intro hnI; exact absurd (Finset.mem_univ _) hnI
  simp only [assembledLinearizedForm, Finset.sum_add_distrib, dotProduct_add, hstiff, hres]

/-- Equivalence between vanishing of the assembled linearized virtual work for all virtual
displacements `δD` and the global linear Newton system `K^h_T ΔD = -R^h`. -/
theorem assembledLinearizedForm_eq_zero_iff_mulVec {Elem LocalNode GlobalNode : Type*}
    [Fintype Elem] [Fintype LocalNode] [Fintype GlobalNode] [DecidableEq GlobalNode]
    (conn : Elem → LocalNode → GlobalNode)
    (kElem : Elem → LocalNode → LocalNode → Matrix (Fin 3) (Fin 3) ℝ)
    (fIntElem fExtElem : Elem → LocalNode → Fin 3 → ℝ) (ΔD : GlobalNode × Fin 3 → ℝ) :
    (∀ δD, assembledLinearizedForm conn kElem
        (fun e idx ↦ fIntElem e idx - fExtElem e idx) δD ΔD = 0) ↔
      (assembleGlobalStiffness conn kElem).mulVec ΔD =
        -assembleGlobalResidual conn fIntElem fExtElem := by
  simp_rw [assembledLinearizedForm_eq_dotProduct]
  constructor
  · intro hall; ext p; have hp := hall (Pi.single p 1)
    simp only [dotProduct, Pi.single_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.add_apply] at hp
    simpa [Pi.neg_apply] using eq_neg_of_add_eq_zero_left hp
  · intro hsys δD; rw [hsys, neg_add_cancel, dotProduct_zero]

/-- Unique Newton-Raphson displacement increment `ΔD = -(K^h_T)⁻¹ R^h` when `K^h_T` is invertible
(`IsUnit`). -/
theorem newton_increment_solve_of_isUnit {n : Type*} [Fintype n] [DecidableEq n]
    {KT : Matrix n n ℝ} (hKT : IsUnit KT) (R ΔD : n → ℝ) :
    KT.mulVec ΔD = -R ↔ ΔD = -KT⁻¹.mulVec R := by
  have hdet : IsUnit KT.det := (Matrix.isUnit_iff_isUnit_det KT).mp hKT
  have hneg : ∀ (M : Matrix n n ℝ) (v : n → ℝ), M.mulVec (-v) = -(M.mulVec v) :=
    fun M v ↦ by ext i; simp [Matrix.mulVec, dotProduct]
  constructor
  · intro h
    calc ΔD = (1 : Matrix n n ℝ).mulVec ΔD := (Matrix.one_mulVec ΔD).symm
      _ = (KT⁻¹ * KT).mulVec ΔD := by rw [Matrix.nonsing_inv_mul KT hdet]
      _ = KT⁻¹.mulVec (KT.mulVec ΔD) := (Matrix.mulVec_mulVec ΔD KT⁻¹ KT).symm
      _ = KT⁻¹.mulVec (-R) := by rw [h]
      _ = -KT⁻¹.mulVec R := hneg KT⁻¹ R
  · intro h
    calc KT.mulVec ΔD = KT.mulVec (-KT⁻¹.mulVec R) := by rw [h]
      _ = -(KT * KT⁻¹).mulVec R := by rw [hneg KT, Matrix.mulVec_mulVec]
      _ = -(1 : Matrix n n ℝ).mulVec R := by rw [Matrix.mul_nonsing_inv KT hdet]
      _ = -R := by rw [Matrix.one_mulVec]

/-- Unique Newton-Raphson displacement increment `ΔD = -(K^h_T)⁻¹ R^h` when `K^h_T` is positive
definite. -/
theorem newton_increment_solve_of_posDef {n : Type*} [Fintype n] [DecidableEq n]
    {KT : Matrix n n ℝ} (hKT : KT.PosDef) (R ΔD : n → ℝ) :
    KT.mulVec ΔD = -R ↔ ΔD = -KT⁻¹.mulVec R :=
  newton_increment_solve_of_isUnit hKT.isUnit R ΔD

end LinearizationAndGlobalAssembly

end Papers.arxiv_2605_25286
end
