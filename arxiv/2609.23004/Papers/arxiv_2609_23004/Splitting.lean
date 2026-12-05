module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiawen Zhang, Jingming Zhu, "Quantitative
   decomposition and approximation for quasi-local operators", arXiv:2609.23004,
   https://arxiv.org/abs/2609.23004. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2609_23004/README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Papers.arxiv_2609_23004.Operators
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Quantitative Decomposition and Orthogonal Splitting

This module formalizes Section 2 (`Quantitative_decomposition.tex`, lines 219–366) of Jiawen Zhang
and Jingming Zhu, *Quantitative decomposition and approximation for quasi-local operators*
(`arXiv:2609.23004`), under standard Lean axioms.

## Main definitions and results

* `Papers.arxiv_2609_23004.basisIsometry`: the isometry $W : \mathbb{C}^M \to
  \ell^2(X; \mathcal{H}_0)$ mapping $e_i \mapsto u^{(i)}$.
* `Papers.arxiv_2609_23004.compressOp`, `Papers.arxiv_2609_23004.compressSqrt`: the compressed
  matrix $\mathfrak{m}(A) := W^* \chi_A W$ and its positive square root $\mathfrak{m}(A)^{1/2}$.
* `Papers.arxiv_2609_23004.norm_indicatorProj_basisIsometry_eq_norm_compressSqrt`: Equation
  (2.1), $\|u_A\| = \|\mathfrak{m}(A)^{1/2} \xi\|$ for $u = W\xi$.
* `Papers.arxiv_2609_23004.norm_indicatorProj_comp_subspaceProj_comp_indicatorProj`: Lemma 2.1,
  $\|\chi_A P_U \chi_B\| = \|\mathfrak{m}(A)^{1/2} \mathfrak{m}(B)^{1/2}\|$.
* `Papers.arxiv_2609_23004.subspace_orthogonal_splitting`: Proposition 2.2, orthogonal splitting
  $U = U_A \oplus U_B$ with $\|\chi_A P_{U_A}\| \le \sqrt{\varepsilon}$ and
  $\|\chi_B P_{U_B}\| \le \sqrt{\varepsilon}$.
* `Papers.arxiv_2609_23004.isQuasiLocalAt_rankOneProj_of_indicatorProj`: Lemma 2.3, recovering
  quasi-locality of $P_u$ from quasi-locality of $\chi_A P_u$ and $\|u_A\| \ge \varepsilon'$.
* `Papers.arxiv_2609_23004.exists_quantitative_decomposition_subspace` and
  `Papers.arxiv_2609_23004.exists_quantitative_decomposition_subspace_le`: Theorem 2.4 and its
  uniform bound for all subspaces of dimension at most $M$.
-/

public section

open scoped ENNReal InnerProductSpace lp

namespace Papers.arxiv_2609_23004

universe u v

/-! ## Orthogonal Subspace Projections and Basis Coordinates -/

section SubspaceProjHelpers

variable {X : Type u} {H₀ : Type v} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀]

private lemma repr_sum_smul {M : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (b : OrthonormalBasis (Fin M) ℂ E) (c : Fin M → ℂ) (i : Fin M) :
    b.repr (∑ j : Fin M, c j • b j) i = c i := by
  rw [b.repr_apply_apply, inner_sum]
  classical
  rw [Finset.sum_eq_single i]
  · rw [inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]
    simp
  · intro j _ hji
    rw [inner_smul_right, b.orthonormal.2 hji.symm, mul_zero]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

private theorem subspaceProj_congr {U₁ U₂ : Submodule ℂ (Ell2 X H₀)}
    [U₁.HasOrthogonalProjection] [U₂.HasOrthogonalProjection] (h : U₁ = U₂) :
    subspaceProj U₁ = subspaceProj U₂ := by
  subst h
  rfl

private theorem subspaceProj_sup_of_ortho {U₁ U₂ : Submodule ℂ (Ell2 X H₀)}
    [U₁.HasOrthogonalProjection] [U₂.HasOrthogonalProjection] [(U₁ ⊔ U₂).HasOrthogonalProjection]
    (horth : ∀ a ∈ U₁, ∀ b ∈ U₂, ⟪a, b⟫_ℂ = 0) :
    subspaceProj (U₁ ⊔ U₂) = subspaceProj U₁ + subspaceProj U₂ := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  rw [add_apply]
  have hmem : subspaceProj U₁ v + subspaceProj U₂ v ∈ U₁ ⊔ U₂ :=
    Submodule.add_mem_sup (Submodule.starProjection_apply_mem U₁ v)
      (Submodule.starProjection_apply_mem U₂ v)
  refine (U₁ ⊔ U₂).eq_starProjection_of_mem_of_inner_eq_zero hmem fun w hw ↦ ?_
  rcases Submodule.mem_sup.mp hw with ⟨a, ha, b, hb, rfl⟩
  have h1 : ⟪a, v - subspaceProj U₁ v⟫_ℂ = 0 :=
    (Submodule.mem_orthogonal U₁ _).mp
      (Submodule.sub_starProjection_mem_orthogonal (K := U₁) v) a ha
  have h2 : ⟪b, v - subspaceProj U₂ v⟫_ℂ = 0 :=
    (Submodule.mem_orthogonal U₂ _).mp
      (Submodule.sub_starProjection_mem_orthogonal (K := U₂) v) b hb
  have ha2 : ⟪a, subspaceProj U₂ v⟫_ℂ = 0 :=
    horth a ha _ (Submodule.starProjection_apply_mem U₂ v)
  have hb1 : ⟪b, subspaceProj U₁ v⟫_ℂ = 0 := by
    rw [← inner_conj_symm, horth _ (Submodule.starProjection_apply_mem U₁ v) b hb, map_zero]
  have hA : ⟪a, v - (subspaceProj U₁ v + subspaceProj U₂ v)⟫_ℂ = 0 := by
    rw [show v - (subspaceProj U₁ v + subspaceProj U₂ v) =
        (v - subspaceProj U₁ v) - subspaceProj U₂ v by abel,
      inner_sub_right, h1, ha2, sub_zero]
  have hB : ⟪b, v - (subspaceProj U₁ v + subspaceProj U₂ v)⟫_ℂ = 0 := by
    rw [show v - (subspaceProj U₁ v + subspaceProj U₂ v) =
        (v - subspaceProj U₂ v) - subspaceProj U₁ v by abel,
      inner_sub_right, h2, hb1, sub_zero]
  rw [← inner_conj_symm, inner_add_left, hA, hB, add_zero, map_zero]

private theorem norm_indicatorProj_comp_subspaceProj_le_of_forall
    {U : Submodule ℂ (Ell2 X H₀)} [U.HasOrthogonalProjection] {A : Set X} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x ∈ U, ‖indicatorProj A x‖ ≤ c * ‖x‖) :
    ‖(indicatorProj A).comp (subspaceProj U)‖ ≤ c := by
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun v ↦ ?_
  rw [ContinuousLinearMap.comp_apply]
  have h1 : ‖indicatorProj A (subspaceProj U v)‖ ≤ c * ‖subspaceProj U v‖ :=
    h _ (Submodule.starProjection_apply_mem U v)
  have h2 : ‖subspaceProj U v‖ ≤ ‖v‖ := by
    calc
      ‖subspaceProj U v‖ ≤ ‖subspaceProj U‖ * ‖v‖ := (subspaceProj U).le_opNorm v
      _ ≤ 1 * ‖v‖ :=
        mul_le_mul_of_nonneg_right (Submodule.starProjection_norm_le U) (norm_nonneg v)
      _ = ‖v‖ := one_mul _
  exact h1.trans (mul_le_mul_of_nonneg_left h2 hc)

end SubspaceProjHelpers

/-! ## Isometry $W$, Compression $\mathfrak{m}(A)$, and Lemma 2.1 -/

section Compression

variable {X : Type u} {H₀ : Type v} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀]

/-- The linear operator $W : \mathbb{C}^M \to \ell^2(X; \mathcal{H}_0)$ sending the $i$-th standard
basis vector $e_i$ to $u^{(i)}$ (`Quantitative_decomposition.tex`, line 223). -/
noncomputable def basisIsometry {M : ℕ} (u : Fin M → Ell2 X H₀) :
    EuclideanSpace ℂ (Fin M) →L[ℂ] Ell2 X H₀ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun ξ ↦ ∑ i : Fin M, ξ i • u i
      map_add' := fun ξ η ↦ by
        simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c ξ ↦ by
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul] }

@[simp]
theorem basisIsometry_apply {M : ℕ} (u : Fin M → Ell2 X H₀) (ξ : EuclideanSpace ℂ (Fin M)) :
    basisIsometry u ξ = ∑ i : Fin M, ξ i • u i := by rfl

theorem basisIsometry_basisFun {M : ℕ} (u : Fin M → Ell2 X H₀) (i : Fin M) :
    basisIsometry u (EuclideanSpace.basisFun (Fin M) ℂ i) = u i := by
  classical
  rw [basisIsometry_apply, Finset.sum_eq_single i]
  · rw [← EuclideanSpace.basisFun_repr (Fin M) ℂ (EuclideanSpace.basisFun (Fin M) ℂ i) i,
      OrthonormalBasis.repr_apply_apply, inner_self_eq_norm_sq_to_K,
      (EuclideanSpace.basisFun (Fin M) ℂ).orthonormal.1 i]
    simp
  · intro j _ hji
    rw [← EuclideanSpace.basisFun_repr (Fin M) ℂ (EuclideanSpace.basisFun (Fin M) ℂ i) j,
      OrthonormalBasis.repr_apply_apply,
      (EuclideanSpace.basisFun (Fin M) ℂ).orthonormal.2 hji, zero_smul]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

theorem basisIsometry_mem_span {M : ℕ} (u : Fin M → Ell2 X H₀) (ξ : EuclideanSpace ℂ (Fin M)) :
    basisIsometry u ξ ∈ Submodule.span ℂ (Set.range u) := by
  rw [basisIsometry_apply]
  exact Submodule.sum_mem _ fun i _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

theorem inner_basisIsometry {M : ℕ} {u : Fin M → Ell2 X H₀} (hu : Orthonormal ℂ u)
    (ξ η : EuclideanSpace ℂ (Fin M)) :
    ⟪basisIsometry u ξ, basisIsometry u η⟫_ℂ = ⟪ξ, η⟫_ℂ := by
  classical
  rw [basisIsometry_apply, basisIsometry_apply, sum_inner]
  simp_rw [inner_sum, inner_smul_left, inner_smul_right]
  have hterm : ∀ i : Fin M,
      ∑ j : Fin M, (starRingEnd ℂ) (ξ i) * (η j * ⟪u i, u j⟫_ℂ) =
        (starRingEnd ℂ) (ξ i) * η i := fun i ↦ by
    rw [Finset.sum_eq_single i]
    · rw [inner_self_eq_norm_sq_to_K, hu.1 i]
      simp
    · intro j _ hji
      rw [hu.2 hji.symm, mul_zero, mul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  simp_rw [hterm]
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [mul_comm]

theorem norm_basisIsometry {M : ℕ} {u : Fin M → Ell2 X H₀} (hu : Orthonormal ℂ u)
    (ξ : EuclideanSpace ℂ (Fin M)) :
    ‖basisIsometry u ξ‖ = ‖ξ‖ := by
  have hsq : ‖basisIsometry u ξ‖ ^ 2 = ‖ξ‖ ^ 2 := by
    have h := congr_arg Complex.re (inner_basisIsometry hu ξ ξ)
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
    change (((‖basisIsometry u ξ‖ : ℂ) ^ 2).re) = (((‖ξ‖ : ℂ) ^ 2).re) at h
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_re] at h
    exact h
  nlinarith [norm_nonneg (basisIsometry u ξ), norm_nonneg ξ]

variable [CompleteSpace H₀]

@[simp]
theorem basisIsometry_adjoint_apply {M : ℕ} (u : Fin M → Ell2 X H₀) (v : Ell2 X H₀) (i : Fin M) :
    (basisIsometry u).adjoint v i = ⟪u i, v⟫_ℂ := by
  rw [← EuclideanSpace.basisFun_inner (Fin M) ℂ ((basisIsometry u).adjoint v) i,
    ContinuousLinearMap.adjoint_inner_right, basisIsometry_basisFun]

/-- For orthonormal $u^{(1)}, \dots, u^{(M)}$, $W^* W = \mathrm{Id}_{\mathbb{C}^M}$
(`Quantitative_decomposition.tex`, line 225). -/
theorem basisIsometry_adjoint_comp_self {M : ℕ} {u : Fin M → Ell2 X H₀} (hu : Orthonormal ℂ u) :
    (basisIsometry u).adjoint.comp (basisIsometry u) =
      ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin M)) := by
  refine ContinuousLinearMap.ext fun ξ ↦ ext_inner_left ℂ fun η ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.adjoint_inner_right, inner_basisIsometry hu]

/-- For orthonormal $u^{(1)}, \dots, u^{(M)}$ spanning $U$, $W W^* = P_U$
(`Quantitative_decomposition.tex`, line 225). -/
theorem basisIsometry_comp_adjoint {M : ℕ} {u : Fin M → Ell2 X H₀} (hu : Orthonormal ℂ u)
    [(Submodule.span ℂ (Set.range u)).HasOrthogonalProjection] :
    (basisIsometry u).comp (basisIsometry u).adjoint =
      subspaceProj (Submodule.span ℂ (Set.range u)) := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  rw [ContinuousLinearMap.comp_apply]
  symm
  refine (Submodule.span ℂ (Set.range u)).eq_starProjection_of_mem_of_inner_eq_zero
    (basisIsometry_mem_span u _) fun w hw ↦ ?_
  induction hw using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨i, rfl⟩
    rw [inner_sub_left, basisIsometry_apply, sum_inner]
    have hsum : ∑ j : Fin M, ⟪(basisIsometry u).adjoint v j • u j, u i⟫_ℂ = ⟪v, u i⟫_ℂ := by
      classical
      rw [Finset.sum_eq_single i]
      · rw [inner_smul_left, basisIsometry_adjoint_apply, inner_self_eq_norm_sq_to_K, hu.1 i]
        simp [inner_conj_symm]
      · intro j _ hji
        rw [inner_smul_left, hu.2 hji, mul_zero]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hsum, sub_self]
  | zero => simp
  | add x y _ _ hx hy => rw [inner_add_right, hx, hy, add_zero]
  | smul c x _ hx => rw [inner_smul_right, hx, mul_zero]

/-- The compression $\mathfrak{m}(A) := W^* \chi_A W$ on $\mathbb{C}^M$
(`Quantitative_decomposition.tex`, line 229). -/
noncomputable def compressOp {M : ℕ} (u : Fin M → Ell2 X H₀) (A : Set X) :
    EuclideanSpace ℂ (Fin M) →L[ℂ] EuclideanSpace ℂ (Fin M) :=
  (basisIsometry u).adjoint.comp ((indicatorProj A).comp (basisIsometry u))

lemma compressOp_def {M : ℕ} (u : Fin M → Ell2 X H₀) (A : Set X) :
    compressOp u A =
      (basisIsometry u).adjoint.comp ((indicatorProj A).comp (basisIsometry u)) := by rfl

@[simp]
theorem compressOp_apply {M : ℕ} (u : Fin M → Ell2 X H₀) (A : Set X)
    (ξ : EuclideanSpace ℂ (Fin M)) :
    compressOp u A ξ = (basisIsometry u).adjoint (indicatorProj A (basisIsometry u ξ)) := by rfl

@[simp]
theorem adjoint_compressOp {M : ℕ} (u : Fin M → Ell2 X H₀) (A : Set X) :
    (compressOp u A).adjoint = compressOp u A := by
  rw [compressOp_def, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint, adjoint_indicatorProj, ContinuousLinearMap.comp_assoc]

theorem isSymmetric_compressOp {M : ℕ} (u : Fin M → Ell2 X H₀) (A : Set X) :
    (compressOp u A : EuclideanSpace ℂ (Fin M) →ₗ[ℂ] EuclideanSpace ℂ (Fin M)).IsSymmetric := by
  intro ξ η
  change ⟪compressOp u A ξ, η⟫_ℂ = ⟪ξ, compressOp u A η⟫_ℂ
  rw [← ContinuousLinearMap.adjoint_inner_right, adjoint_compressOp]

theorem inner_compressOp_self {M : ℕ} (u : Fin M → Ell2 X H₀) (A : Set X)
    (ξ : EuclideanSpace ℂ (Fin M)) :
    ⟪compressOp u A ξ, ξ⟫_ℂ = ((‖indicatorProj A (basisIsometry u ξ)‖ ^ 2 : ℝ) : ℂ) := by
  rw [compressOp_apply, ContinuousLinearMap.adjoint_inner_left,
    inner_indicatorProj_self_eq_norm_sq]

/-- First identity of Equation (2.1) (`EQ:u and m`, `Quantitative_decomposition.tex`, line 233):
$\|u_A\|^2 = \langle \mathfrak{m}(A) \xi, \xi \rangle$ for $u = W \xi$. -/
theorem norm_indicatorProj_basisIsometry_sq {M : ℕ} (u : Fin M → Ell2 X H₀) (A : Set X)
    (ξ : EuclideanSpace ℂ (Fin M)) :
    ‖indicatorProj A (basisIsometry u ξ)‖ ^ 2 = (⟪compressOp u A ξ, ξ⟫_ℂ).re := by
  rw [inner_compressOp_self, Complex.ofReal_re]

private theorem compressOp_eigenvalues_nonneg {M : ℕ} (u : Fin M → Ell2 X H₀) (A : Set X)
    (i : Fin M) :
    0 ≤ (isSymmetric_compressOp u A).eigenvalues finrank_euclideanSpace_fin i := by
  set hS := isSymmetric_compressOp u A
  set b := hS.eigenvectorBasis finrank_euclideanSpace_fin
  have hv : ⟪compressOp u A (b i), b i⟫_ℂ =
      ((hS.eigenvalues finrank_euclideanSpace_fin i : ℝ) : ℂ) := by
    have happ : compressOp u A (b i) =
        ((hS.eigenvalues finrank_euclideanSpace_fin i : ℝ) : ℂ) • b i :=
      hS.apply_eigenvectorBasis finrank_euclideanSpace_fin i
    rw [happ, inner_smul_left, Complex.conj_ofReal, inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]
    simp
  have hre : hS.eigenvalues finrank_euclideanSpace_fin i =
      ‖indicatorProj A (basisIsometry u (b i))‖ ^ 2 := by
    have h := congr_arg Complex.re (hv.symm.trans (inner_compressOp_self u A (b i)))
    simpa only [Complex.ofReal_re] using h
  rw [hre]
  exact sq_nonneg _

/-- The positive square root $\mathfrak{m}(A)^{1/2}$ on $\mathbb{C}^M$, defined via the spectral
decomposition of the positive self-adjoint operator $\mathfrak{m}(A)$
(`Quantitative_decomposition.tex`, line 233). -/
noncomputable def compressSqrt {M : ℕ} (u : Fin M → Ell2 X H₀) (A : Set X) :
    EuclideanSpace ℂ (Fin M) →L[ℂ] EuclideanSpace ℂ (Fin M) :=
  let hS := isSymmetric_compressOp u A
  let b := hS.eigenvectorBasis finrank_euclideanSpace_fin
  let lam := hS.eigenvalues finrank_euclideanSpace_fin
  LinearMap.toContinuousLinearMap
    { toFun := fun ξ ↦ ∑ i : Fin M, ((Real.sqrt (lam i) : ℂ) * b.repr ξ i) • b i
      map_add' := fun ξ η ↦ by
        simp only [map_add, PiLp.add_apply, mul_add, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c ξ ↦ by
        simp only [map_smul, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [smul_smul]
        congr 1
        ring }

private theorem compressSqrt_repr {M : ℕ} (u : Fin M → Ell2 X H₀) (A : Set X)
    (ξ : EuclideanSpace ℂ (Fin M)) (i : Fin M) :
    ((isSymmetric_compressOp u A).eigenvectorBasis finrank_euclideanSpace_fin).repr
        (compressSqrt u A ξ) i =
      (Real.sqrt ((isSymmetric_compressOp u A).eigenvalues finrank_euclideanSpace_fin i) : ℂ) *
        ((isSymmetric_compressOp u A).eigenvectorBasis finrank_euclideanSpace_fin).repr ξ i := by
  set hS := isSymmetric_compressOp u A
  set b := hS.eigenvectorBasis finrank_euclideanSpace_fin
  set lam := hS.eigenvalues finrank_euclideanSpace_fin
  exact repr_sum_smul b (fun j ↦ (Real.sqrt (lam j) : ℂ) * b.repr ξ j) i

@[simp]
theorem adjoint_compressSqrt {M : ℕ} (u : Fin M → Ell2 X H₀) (A : Set X) :
    (compressSqrt u A).adjoint = compressSqrt u A := by
  set hS := isSymmetric_compressOp u A
  set b := hS.eigenvectorBasis finrank_euclideanSpace_fin
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).mpr fun ξ η ↦ ?_).symm
  rw [← b.repr.inner_map_map (compressSqrt u A ξ) η,
    ← b.repr.inner_map_map ξ (compressSqrt u A η), PiLp.inner_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [compressSqrt_repr, compressSqrt_repr]
  simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  ring

@[simp]
theorem compressSqrt_comp_self {M : ℕ} (u : Fin M → Ell2 X H₀) (A : Set X) :
    (compressSqrt u A).comp (compressSqrt u A) = compressOp u A := by
  set hS := isSymmetric_compressOp u A
  set b := hS.eigenvectorBasis finrank_euclideanSpace_fin
  refine ContinuousLinearMap.ext fun ξ ↦ b.repr.injective ?_
  ext i
  rw [ContinuousLinearMap.comp_apply, compressSqrt_repr, compressSqrt_repr]
  change _ = b.repr ((compressOp u A :
    EuclideanSpace ℂ (Fin M) →ₗ[ℂ] EuclideanSpace ℂ (Fin M)) ξ) i
  rw [hS.eigenvectorBasis_apply_self_apply finrank_euclideanSpace_fin ξ i,
    ← mul_assoc, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (compressOp_eigenvalues_nonneg u A i)]
  rfl

theorem norm_compressSqrt_sq {M : ℕ} (u : Fin M → Ell2 X H₀) (A : Set X)
    (ξ : EuclideanSpace ℂ (Fin M)) :
    ‖compressSqrt u A ξ‖ ^ 2 = (⟪compressOp u A ξ, ξ⟫_ℂ).re := by
  have h : ⟪compressSqrt u A ξ, compressSqrt u A ξ⟫_ℂ = ⟪compressOp u A ξ, ξ⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_left, adjoint_compressSqrt,
      ← ContinuousLinearMap.comp_apply, compressSqrt_comp_self]
  have hre := congr_arg Complex.re h
  rw [inner_self_eq_norm_sq_to_K] at hre
  change (((‖compressSqrt u A ξ‖ : ℂ) ^ 2).re) = (⟪compressOp u A ξ, ξ⟫_ℂ).re at hre
  rw [← Complex.ofReal_pow, Complex.ofReal_re] at hre
  exact hre

/-- **Equation (2.1)** (`EQ:u and m`, `Quantitative_decomposition.tex`, line 233):
$\|u_A\| = \|\mathfrak{m}(A)^{1/2} \xi\|$ for $u = W \xi$. -/
theorem norm_indicatorProj_basisIsometry_eq_norm_compressSqrt {M : ℕ} (u : Fin M → Ell2 X H₀)
    (A : Set X) (ξ : EuclideanSpace ℂ (Fin M)) :
    ‖indicatorProj A (basisIsometry u ξ)‖ = ‖compressSqrt u A ξ‖ := by
  have hsq : ‖indicatorProj A (basisIsometry u ξ)‖ ^ 2 = ‖compressSqrt u A ξ‖ ^ 2 := by
    rw [norm_indicatorProj_basisIsometry_sq, norm_compressSqrt_sq]
  nlinarith [norm_nonneg (indicatorProj A (basisIsometry u ξ)), norm_nonneg (compressSqrt u A ξ)]

/-- **Lemma 2.1** (`lem:norm of APB`, `Quantitative_decomposition.tex`, lines 238–243):
for orthonormal vectors $u^{(1)}, \dots, u^{(M)}$ spanning $U$ and any $A, B \subseteq X$,
$\|\chi_A P_U \chi_B\| = \|\mathfrak{m}(A)^{1/2} \mathfrak{m}(B)^{1/2}\|$. -/
theorem norm_indicatorProj_comp_subspaceProj_comp_indicatorProj {M : ℕ}
    {u : Fin M → Ell2 X H₀} (hu : Orthonormal ℂ u)
    [(Submodule.span ℂ (Set.range u)).HasOrthogonalProjection] (A B : Set X) :
    ‖(indicatorProj A).comp
        ((subspaceProj (Submodule.span ℂ (Set.range u))).comp (indicatorProj B))‖ =
      ‖(compressSqrt u A).comp (compressSqrt u B)‖ := by
  let Xop : EuclideanSpace ℂ (Fin M) →L[ℂ] Ell2 X H₀ :=
    (indicatorProj A).comp (basisIsometry u)
  let Yop : EuclideanSpace ℂ (Fin M) →L[ℂ] Ell2 X H₀ :=
    (indicatorProj B).comp (basisIsometry u)
  let S_A := compressSqrt u A
  let S_B := compressSqrt u B
  have hXY : Xop.comp Yop.adjoint =
      (indicatorProj A).comp
        ((subspaceProj (Submodule.span ℂ (Set.range u))).comp (indicatorProj B)) := by
    have hYadj : Yop.adjoint = (basisIsometry u).adjoint.comp (indicatorProj B) := by
      rw [ContinuousLinearMap.adjoint_comp (indicatorProj B) (basisIsometry u),
        adjoint_indicatorProj]
    rw [hYadj, ← basisIsometry_comp_adjoint hu]
    ext v x
    rfl
  have hXX : Xop.adjoint.comp Xop = S_A.comp S_A := by
    rw [compressSqrt_comp_self, compressOp_def,
      ContinuousLinearMap.adjoint_comp (indicatorProj A) (basisIsometry u),
      adjoint_indicatorProj]
    calc
      ((basisIsometry u).adjoint.comp (indicatorProj A)).comp
          ((indicatorProj A).comp (basisIsometry u))
          = (basisIsometry u).adjoint.comp
              (((indicatorProj A).comp (indicatorProj A)).comp (basisIsometry u)) := by
        ext ξ x; rfl
      _ = (basisIsometry u).adjoint.comp ((indicatorProj A).comp (basisIsometry u)) := by
        rw [indicatorProj_comp_self]
  have hYY : Yop.adjoint.comp Yop = S_B.comp S_B := by
    rw [compressSqrt_comp_self, compressOp_def,
      ContinuousLinearMap.adjoint_comp (indicatorProj B) (basisIsometry u),
      adjoint_indicatorProj]
    calc
      ((basisIsometry u).adjoint.comp (indicatorProj B)).comp
          ((indicatorProj B).comp (basisIsometry u))
          = (basisIsometry u).adjoint.comp
              (((indicatorProj B).comp (indicatorProj B)).comp (basisIsometry u)) := by
        ext ξ x; rfl
      _ = (basisIsometry u).adjoint.comp ((indicatorProj B).comp (basisIsometry u)) := by
        rw [indicatorProj_comp_self]
  have h1 : ‖Xop.comp Yop.adjoint‖ * ‖Xop.comp Yop.adjoint‖ =
      ‖S_A.comp Yop.adjoint‖ * ‖S_A.comp Yop.adjoint‖ := by
    rw [← ContinuousLinearMap.norm_adjoint_comp_self (Xop.comp Yop.adjoint),
      ← ContinuousLinearMap.norm_adjoint_comp_self (S_A.comp Yop.adjoint)]
    congr 1
    have hL : (Xop.comp Yop.adjoint).adjoint = Yop.comp Xop.adjoint := by
      rw [ContinuousLinearMap.adjoint_comp Xop Yop.adjoint, ContinuousLinearMap.adjoint_adjoint]
    have hR : (S_A.comp Yop.adjoint).adjoint = Yop.comp S_A := by
      rw [ContinuousLinearMap.adjoint_comp S_A Yop.adjoint, ContinuousLinearMap.adjoint_adjoint,
        adjoint_compressSqrt]
    rw [hL, hR]
    calc
      (Yop.comp Xop.adjoint).comp (Xop.comp Yop.adjoint)
          = Yop.comp ((Xop.adjoint.comp Xop).comp Yop.adjoint) := by ext ξ x; rfl
      _ = Yop.comp ((S_A.comp S_A).comp Yop.adjoint) := by rw [hXX]
      _ = (Yop.comp S_A).comp (S_A.comp Yop.adjoint) := by ext ξ x; rfl
  have h2 : ‖S_A.comp Yop.adjoint‖ = ‖Yop.comp S_A‖ := by
    have hadj : (Yop.comp S_A).adjoint = S_A.comp Yop.adjoint := by
      rw [ContinuousLinearMap.adjoint_comp Yop S_A, adjoint_compressSqrt]
    rw [← hadj, ContinuousLinearMap.adjoint.norm_map]
  have h3 : ‖Yop.comp S_A‖ * ‖Yop.comp S_A‖ = ‖S_B.comp S_A‖ * ‖S_B.comp S_A‖ := by
    rw [← ContinuousLinearMap.norm_adjoint_comp_self (Yop.comp S_A),
      ← ContinuousLinearMap.norm_adjoint_comp_self (S_B.comp S_A)]
    congr 1
    have hL : (Yop.comp S_A).adjoint = S_A.comp Yop.adjoint := by
      rw [ContinuousLinearMap.adjoint_comp Yop S_A, adjoint_compressSqrt]
    have hR : (S_B.comp S_A).adjoint = S_A.comp S_B := by
      rw [ContinuousLinearMap.adjoint_comp S_B S_A, adjoint_compressSqrt, adjoint_compressSqrt]
    rw [hL, hR]
    calc
      (S_A.comp Yop.adjoint).comp (Yop.comp S_A)
          = S_A.comp ((Yop.adjoint.comp Yop).comp S_A) := by ext ξ x; rfl
      _ = S_A.comp ((S_B.comp S_B).comp S_A) := by rw [hYY]
      _ = (S_A.comp S_B).comp (S_B.comp S_A) := by ext ξ x; rfl
  have h4 : ‖S_B.comp S_A‖ = ‖S_A.comp S_B‖ := by
    have hadj : (S_A.comp S_B).adjoint = S_B.comp S_A := by
      rw [ContinuousLinearMap.adjoint_comp S_A S_B, adjoint_compressSqrt, adjoint_compressSqrt]
    rw [← hadj, ContinuousLinearMap.adjoint.norm_map]
  have hsq : ‖Xop.comp Yop.adjoint‖ * ‖Xop.comp Yop.adjoint‖ =
      ‖S_A.comp S_B‖ * ‖S_A.comp S_B‖ := by
    rw [h1, h2, h3, h4]
  rw [← hXY]
  nlinarith [norm_nonneg (Xop.comp Yop.adjoint), norm_nonneg (S_A.comp S_B), hsq]

end Compression

/-! ## Proposition 2.2: Orthogonal Subspace Splitting -/

section Splitting

variable {X : Type u} {H₀ : Type v} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀]
  [CompleteSpace H₀]

/-- **Proposition 2.2** (`prop:splitting`, `Quantitative_decomposition.tex`, lines 248–278):
given a finite-dimensional subspace $U \subseteq \ell^2(X; \mathcal{H}_0)$ and subsets
$A, B \subseteq X$ with $\varepsilon := \|\chi_A P_U \chi_B\|$, there exists an orthogonal
decomposition $U = U_A \oplus U_B$ such that $\|\chi_A P_{U_A}\| \le \sqrt{\varepsilon}$ and
$\|\chi_B P_{U_B}\| \le \sqrt{\varepsilon}$. -/
theorem subspace_orthogonal_splitting (U : Submodule ℂ (Ell2 X H₀)) [FiniteDimensional ℂ U]
    (A B : Set X) :
    let ε := ‖(indicatorProj A).comp ((subspaceProj U).comp (indicatorProj B))‖
    ∃ (U_A U_B : Submodule ℂ (Ell2 X H₀))
      (_ : U_A.HasOrthogonalProjection) (_ : U_B.HasOrthogonalProjection),
      FiniteDimensional ℂ U_A ∧ FiniteDimensional ℂ U_B ∧
        U_A ≤ U ∧ U_B ≤ U ∧ U_A ⊔ U_B = U ∧
        (∀ a ∈ U_A, ∀ b ∈ U_B, ⟪a, b⟫_ℂ = 0) ∧
        ‖(indicatorProj A).comp (subspaceProj U_A)‖ ≤ Real.sqrt ε ∧
        ‖(indicatorProj B).comp (subspaceProj U_B)‖ ≤ Real.sqrt ε := by
  intro ε
  set M := Module.finrank ℂ U
  set bU : OrthonormalBasis (Fin M) ℂ U := stdOrthonormalBasis ℂ U
  set u : Fin M → Ell2 X H₀ := fun i ↦ (bU i : Ell2 X H₀)
  have hu : Orthonormal ℂ u := ⟨fun i ↦ bU.orthonormal.1 i, fun i j hij ↦ bU.orthonormal.2 hij⟩
  have hspan : Submodule.span ℂ (Set.range u) = U := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact (bU i).2
    · intro x hx
      have hrep := bU.sum_repr ⟨x, hx⟩
      have hval : x = ∑ i : Fin M, bU.repr ⟨x, hx⟩ i • u i := by
        simpa [u] using congr_arg Subtype.val hrep.symm
      rw [hval]
      exact Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hprojSpan : (Submodule.span ℂ (Set.range u)).HasOrthogonalProjection :=
    hspan.symm ▸ inferInstance
  set hS := isSymmetric_compressOp u A
  set b := hS.eigenvectorBasis finrank_euclideanSpace_fin
  set lam := hS.eigenvalues finrank_euclideanSpace_fin
  set V₁ : Submodule ℂ (EuclideanSpace ℂ (Fin M)) :=
    Submodule.span ℂ {v | ∃ i : Fin M, lam i ≤ ε ∧ v = b i}
  set V₂ : Submodule ℂ (EuclideanSpace ℂ (Fin M)) :=
    Submodule.span ℂ {v | ∃ i : Fin M, ε < lam i ∧ v = b i}
  set U_A : Submodule ℂ (Ell2 X H₀) := V₁.map (basisIsometry u).toLinearMap
  set U_B : Submodule ℂ (Ell2 X H₀) := V₂.map (basisIsometry u).toLinearMap
  have hU_A_le : U_A ≤ U := by
    rintro _ ⟨ξ, _, rfl⟩
    rw [← hspan]
    exact basisIsometry_mem_span u ξ
  have hU_B_le : U_B ≤ U := by
    rintro _ ⟨ξ, _, rfl⟩
    rw [← hspan]
    exact basisIsometry_mem_span u ξ
  have hfdA : FiniteDimensional ℂ U_A := Submodule.finiteDimensional_of_le hU_A_le
  have hfdB : FiniteDimensional ℂ U_B := Submodule.finiteDimensional_of_le hU_B_le
  have hcompA : CompleteSpace U_A := FiniteDimensional.completeSpace ℂ U_A
  have hcompB : CompleteSpace U_B := FiniteDimensional.completeSpace ℂ U_B
  have hprojA : U_A.HasOrthogonalProjection := inferInstance
  have hprojB : U_B.HasOrthogonalProjection := inferInstance
  have hV₁_repr : ∀ ξ ∈ V₁, ∀ i : Fin M, ε < lam i → b.repr ξ i = 0 := by
    intro ξ hξ
    induction hξ using Submodule.span_induction with
    | mem v hv =>
      rcases hv with ⟨j, hj, rfl⟩
      intro i hi
      have hne : j ≠ i := fun h ↦ by subst h; linarith
      rw [b.repr_apply_apply, b.orthonormal.2 hne.symm]
    | zero => intro i _; simp
    | add x y _ _ hx hy => intro i hi; simp [hx i hi, hy i hi]
    | smul c x _ hx => intro i hi; simp [hx i hi]
  have hV₂_repr : ∀ ξ ∈ V₂, ∀ i : Fin M, lam i ≤ ε → b.repr ξ i = 0 := by
    intro ξ hξ
    induction hξ using Submodule.span_induction with
    | mem v hv =>
      rcases hv with ⟨j, hj, rfl⟩
      intro i hi
      have hne : j ≠ i := fun h ↦ by subst h; linarith
      rw [b.repr_apply_apply, b.orthonormal.2 hne.symm]
    | zero => intro i _; simp
    | add x y _ _ hx hy => intro i hi; simp [hx i hi, hy i hi]
    | smul c x _ hx => intro i hi; simp [hx i hi]
  have horth : ∀ x ∈ U_A, ∀ y ∈ U_B, ⟪x, y⟫_ℂ = 0 := by
    rintro _ ⟨ξ, hξ, rfl⟩ _ ⟨η, hη, rfl⟩
    change ⟪basisIsometry u ξ, basisIsometry u η⟫_ℂ = 0
    rw [inner_basisIsometry hu, ← b.repr.inner_map_map, PiLp.inner_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hle : lam i ≤ ε
    · rw [hV₂_repr η hη i hle]; simp
    · rw [hV₁_repr ξ hξ i (lt_of_not_ge hle)]; simp
  have hsup : U_A ⊔ U_B = U := by
    apply le_antisymm (sup_le hU_A_le hU_B_le)
    intro x hx
    have hx' : basisIsometry u ((basisIsometry u).adjoint x) = x := by
      rw [← ContinuousLinearMap.comp_apply, basisIsometry_comp_adjoint hu,
        subspaceProj_congr hspan]
      exact Submodule.starProjection_eq_self_iff.mpr hx
    set ξ := (basisIsometry u).adjoint x
    set ξ₁ := ∑ i ∈ Finset.univ.filter (fun i : Fin M ↦ lam i ≤ ε), b.repr ξ i • b i
    set ξ₂ := ∑ i ∈ Finset.univ.filter (fun i : Fin M ↦ ε < lam i), b.repr ξ i • b i
    have hξ₁ : ξ₁ ∈ V₁ := Submodule.sum_mem _ fun i hi ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, (Finset.mem_filter.mp hi).2, rfl⟩)
    have hξ₂ : ξ₂ ∈ V₂ := Submodule.sum_mem _ fun i hi ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, (Finset.mem_filter.mp hi).2, rfl⟩)
    have hξ_sum : ξ₁ + ξ₂ = ξ := by
      have hpart : ξ₁ + ξ₂ = ∑ i : Fin M, b.repr ξ i • b i := by
        classical
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin M ↦ lam i ≤ ε)]
        congr 1
        refine Finset.sum_congr (by ext i; simp [not_le]) fun _ _ ↦ rfl
      rw [hpart, b.sum_repr]
    rw [← hx', ← hξ_sum, map_add]
    exact Submodule.add_mem_sup ⟨ξ₁, hξ₁, rfl⟩ ⟨ξ₂, hξ₂, rfl⟩
  have hboundA : ‖(indicatorProj A).comp (subspaceProj U_A)‖ ≤ Real.sqrt ε := by
    refine norm_indicatorProj_comp_subspaceProj_le_of_forall (Real.sqrt_nonneg ε) ?_
    rintro _ ⟨ξ, hξ, rfl⟩
    change ‖indicatorProj A (basisIsometry u ξ)‖ ≤ Real.sqrt ε * ‖basisIsometry u ξ‖
    have hnorm_sq : ‖indicatorProj A (basisIsometry u ξ)‖ ^ 2 ≤ ε * ‖ξ‖ ^ 2 := by
      rw [norm_indicatorProj_basisIsometry_sq, ← b.repr.inner_map_map, PiLp.inner_apply,
        Complex.re_sum]
      have hterm : ∀ i : Fin M,
          (⟪b.repr (compressOp u A ξ) i, b.repr ξ i⟫_ℂ).re ≤ ε * ‖b.repr ξ i‖ ^ 2 := by
        intro i
        change (⟪b.repr ((compressOp u A :
          EuclideanSpace ℂ (Fin M) →ₗ[ℂ] EuclideanSpace ℂ (Fin M)) ξ) i,
          b.repr ξ i⟫_ℂ).re ≤ _
        rw [hS.eigenvectorBasis_apply_self_apply finrank_euclideanSpace_fin ξ i]
        change (⟪(lam i : ℂ) * b.repr ξ i, b.repr ξ i⟫_ℂ).re ≤ ε * ‖b.repr ξ i‖ ^ 2
        have hre : (⟪(lam i : ℂ) * b.repr ξ i, b.repr ξ i⟫_ℂ).re =
            lam i * ‖b.repr ξ i‖ ^ 2 := by
          simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal]
          have hmul : b.repr ξ i * ((lam i : ℂ) * starRingEnd ℂ (b.repr ξ i)) =
              (lam i : ℂ) * ((‖b.repr ξ i‖ ^ 2 : ℝ) : ℂ) := by
            rw [mul_left_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
          rw [hmul, ← Complex.ofReal_mul, Complex.ofReal_re]
        rw [hre]
        by_cases hle : lam i ≤ ε
        · exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
        · rw [hV₁_repr ξ hξ i (lt_of_not_ge hle), norm_zero, zero_pow two_ne_zero,
            mul_zero, mul_zero]
      calc
        ∑ i : Fin M, (⟪b.repr (compressOp u A ξ) i, b.repr ξ i⟫_ℂ).re
            ≤ ∑ i : Fin M, ε * ‖b.repr ξ i‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ hterm i
        _ = ε * ∑ i : Fin M, ‖b.repr ξ i‖ ^ 2 := (Finset.mul_sum ..).symm
        _ = ε * ‖ξ‖ ^ 2 := by
          congr 1
          rw [← b.repr.norm_map ξ, EuclideanSpace.norm_sq_eq]
    rw [norm_basisIsometry hu]
    have hε : 0 ≤ ε := norm_nonneg _
    have hsq : ‖indicatorProj A (basisIsometry u ξ)‖ ^ 2 ≤ (Real.sqrt ε * ‖ξ‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hε]
      exact hnorm_sq
    nlinarith [norm_nonneg (indicatorProj A (basisIsometry u ξ)),
      mul_nonneg (Real.sqrt_nonneg ε) (norm_nonneg ξ)]
  have hboundB : ‖(indicatorProj B).comp (subspaceProj U_B)‖ ≤ Real.sqrt ε := by
    refine norm_indicatorProj_comp_subspaceProj_le_of_forall (Real.sqrt_nonneg ε) ?_
    rintro _ ⟨ξ, hξ, rfl⟩
    change ‖indicatorProj B (basisIsometry u ξ)‖ ≤ Real.sqrt ε * ‖basisIsometry u ξ‖
    have hε : 0 ≤ ε := norm_nonneg _
    classical
    let cη : Fin M → ℂ := fun i ↦
      if ε < lam i then (((Real.sqrt (lam i))⁻¹ : ℝ) : ℂ) * b.repr ξ i else 0
    set η : EuclideanSpace ℂ (Fin M) := ∑ i : Fin M, cη i • b i
    have hη_repr : ∀ i : Fin M, b.repr η i = cη i := fun i ↦ repr_sum_smul b cη i
    have hSη : compressSqrt u A η = ξ := by
      apply b.repr.injective
      ext i
      rw [compressSqrt_repr, hη_repr i]
      dsimp [cη]
      split_ifs with hlt
      · have hpos : 0 < Real.sqrt (lam i) := Real.sqrt_pos.mpr (lt_of_le_of_lt hε hlt)
        rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hpos.ne', Complex.ofReal_one,
          one_mul]
      · rw [mul_zero, hV₂_repr ξ hξ i (le_of_not_gt hlt)]
    have hnormBA : ‖(compressSqrt u B).comp (compressSqrt u A)‖ = ε := by
      have hadj : ((compressSqrt u A).comp (compressSqrt u B)).adjoint =
          (compressSqrt u B).comp (compressSqrt u A) := by
        rw [ContinuousLinearMap.adjoint_comp, adjoint_compressSqrt, adjoint_compressSqrt]
      rw [← hadj, ContinuousLinearMap.adjoint.norm_map,
        ← norm_indicatorProj_comp_subspaceProj_comp_indicatorProj hu A B,
        subspaceProj_congr hspan]
    have hstep : ‖indicatorProj B (basisIsometry u ξ)‖ ≤ ε * ‖η‖ := by
      rw [norm_indicatorProj_basisIsometry_eq_norm_compressSqrt, ← hSη,
        ← ContinuousLinearMap.comp_apply]
      exact ((compressSqrt u B).comp (compressSqrt u A)).le_opNorm η |>.trans_eq
        (by rw [hnormBA])
    rw [norm_basisIsometry hu]
    rcases eq_or_lt_of_le hε with hε0 | hεpos
    · rw [← hε0] at hstep ⊢
      simp only [zero_mul, Real.sqrt_zero] at hstep ⊢
      exact hstep
    · have hη_sq : ‖η‖ ^ 2 ≤ ε⁻¹ * ‖ξ‖ ^ 2 := by
        rw [← b.repr.norm_map η, EuclideanSpace.norm_sq_eq]
        have hterm : ∀ i : Fin M, ‖b.repr η i‖ ^ 2 ≤ ε⁻¹ * ‖b.repr ξ i‖ ^ 2 := by
          intro i
          rw [hη_repr i]
          dsimp [cη]
          split_ifs with hlt
          · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), mul_pow, inv_pow,
              Real.sq_sqrt (le_of_lt (hεpos.trans hlt))]
            exact mul_le_mul_of_nonneg_right
              ((inv_le_inv₀ (hεpos.trans hlt) hεpos).mpr hlt.le) (sq_nonneg _)
          · rw [norm_zero, zero_pow two_ne_zero]
            exact mul_nonneg (inv_nonneg.mpr hε) (sq_nonneg _)
        calc
          ∑ i : Fin M, ‖b.repr η i‖ ^ 2
              ≤ ∑ i : Fin M, ε⁻¹ * ‖b.repr ξ i‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ hterm i
          _ = ε⁻¹ * ∑ i : Fin M, ‖b.repr ξ i‖ ^ 2 := (Finset.mul_sum ..).symm
          _ = ε⁻¹ * ‖ξ‖ ^ 2 := by
            congr 1
            rw [← b.repr.norm_map ξ, EuclideanSpace.norm_sq_eq]
      have hη_le : ‖η‖ ≤ (Real.sqrt ε)⁻¹ * ‖ξ‖ := by
        have hsq : ‖η‖ ^ 2 ≤ ((Real.sqrt ε)⁻¹ * ‖ξ‖) ^ 2 := by
          rw [mul_pow, inv_pow, Real.sq_sqrt hε]
          exact hη_sq
        nlinarith [norm_nonneg η,
          mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg ε)) (norm_nonneg ξ)]
      calc
        ‖indicatorProj B (basisIsometry u ξ)‖ ≤ ε * ‖η‖ := hstep
        _ ≤ ε * ((Real.sqrt ε)⁻¹ * ‖ξ‖) := mul_le_mul_of_nonneg_left hη_le hε
        _ = Real.sqrt ε * ‖ξ‖ := by
          rw [← mul_assoc]
          congr 1
          have hs : Real.sqrt ε ≠ 0 := (Real.sqrt_pos.mpr hεpos).ne'
          field_simp [hs]
          exact (Real.sq_sqrt hε).symm
  exact ⟨U_A, U_B, hprojA, hprojB, hfdA, hfdB, hU_A_le, hU_B_le, hsup, horth, hboundA, hboundB⟩

end Splitting

/-! ## Lemma 2.3: Quasi-Locality of Rank-One Projections -/

section LargePortion

variable {X : Type u} [PseudoMetricSpace X] {H₀ : Type v} [NormedAddCommGroup H₀]
  [InnerProductSpace ℂ H₀]

/-- Generalized **Lemma 2.3** (`lem:large portion of norm`, `Quantitative_decomposition.tex`,
lines 281–297) requiring only $0 \le \varepsilon$ and $0 < \varepsilon'$. -/
theorem isQuasiLocalAt_rankOneProj_of_indicatorProj_of_pos {u : Ell2 X H₀} (hu : ‖u‖ = 1)
    {A : Set X} {ε ε' R : ℝ} (hε : 0 ≤ ε) (hε' : 0 < ε')
    (hql : IsQuasiLocalAt ε R ((indicatorProj A).comp (rankOneProj u)))
    (hnorm : ε' ≤ ‖indicatorProj A u‖) :
    IsQuasiLocalAt (Real.sqrt 2 * ε / ε') (2 * R) (rankOneProj u) := by
  rw [isQuasiLocalAt_iff]
  intro C D hCD
  by_contra hge
  push Not at hge
  rw [norm_indicatorProj_comp_rankOneProj_comp_indicatorProj hu C D] at hge
  have huC_le : ‖indicatorProj C u‖ ≤ 1 := (norm_indicatorProj_apply_le C u).trans_eq hu
  have huD_le : ‖indicatorProj D u‖ ≤ 1 := (norm_indicatorProj_apply_le D u).trans_eq hu
  have huC_ge : Real.sqrt 2 * ε / ε' ≤ ‖indicatorProj C u‖ := by
    nlinarith [norm_nonneg (indicatorProj C u), norm_nonneg (indicatorProj D u)]
  have huD_ge : Real.sqrt 2 * ε / ε' ≤ ‖indicatorProj D u‖ := by
    nlinarith [norm_nonneg (indicatorProj C u), norm_nonneg (indicatorProj D u)]
  set A₁ := A ∩ rNeighbourhood R C
  set A₂ := A \ A₁
  have hdisj : Disjoint A₁ A₂ := disjoint_sdiff_self_right
  have hunion : A₁ ∪ A₂ = A := Set.union_sdiff_cancel Set.inter_subset_left
  have hsq : ‖indicatorProj A₁ u‖ ^ 2 + ‖indicatorProj A₂ u‖ ^ 2 = ‖indicatorProj A u‖ ^ 2 := by
    rw [← norm_indicatorProj_sq_add_of_disjoint hdisj u, hunion]
  have hge_sq : ε' ^ 2 ≤ ‖indicatorProj A₁ u‖ ^ 2 + ‖indicatorProj A₂ u‖ ^ 2 := by
    rw [hsq]
    exact sq_le_sq' (by linarith [norm_nonneg (indicatorProj A u)]) hnorm
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hhalf :
      ε' / Real.sqrt 2 ≤ ‖indicatorProj A₁ u‖ ∨ ε' / Real.sqrt 2 ≤ ‖indicatorProj A₂ u‖ := by
    have hcase :
        ε' ^ 2 / 2 ≤ ‖indicatorProj A₁ u‖ ^ 2 ∨ ε' ^ 2 / 2 ≤ ‖indicatorProj A₂ u‖ ^ 2 := by
      by_contra hboth
      push Not at hboth
      linarith
    have hsq_eq : (ε' / Real.sqrt 2) ^ 2 = ε' ^ 2 / 2 := by
      rw [div_pow, Real.sq_sqrt zero_le_two]
    rcases hcase with h1 | h2
    · left
      nlinarith [norm_nonneg (indicatorProj A₁ u), div_nonneg hε'.le hs2_pos.le, hsq_eq]
    · right
      nlinarith [norm_nonneg (indicatorProj A₂ u), div_nonneg hε'.le hs2_pos.le, hsq_eq]
  have hprod_eq : (ε' / Real.sqrt 2) * (Real.sqrt 2 * ε / ε') = ε := by
    field_simp [hs2_pos.ne', hε'.ne']
  rcases hhalf with hA₁ | hA₂
  · have hsep : SetSeparatedGt R A₁ D :=
      (setSeparatedGt_rNeighbourhood_left
        (by rwa [← two_mul] : SetSeparatedGt (R + R) C D)).mono_left Set.inter_subset_right
    have hlt : ‖(indicatorProj A₁).comp (((indicatorProj A).comp (rankOneProj u)).comp
        (indicatorProj D))‖ < ε := (isQuasiLocalAt_iff _ _ _).mp hql A₁ D hsep
    have hcomp : (indicatorProj A₁).comp (((indicatorProj A).comp (rankOneProj u)).comp
        (indicatorProj D)) = (indicatorProj A₁).comp ((rankOneProj u).comp (indicatorProj D)) := by
      ext f x
      classical
      by_cases hx : x ∈ A₁
      · simp [hx, Set.inter_subset_left hx]
      · simp [hx]
    rw [hcomp, norm_indicatorProj_comp_rankOneProj_comp_indicatorProj hu A₁ D] at hlt
    have hge' : ε ≤ ‖indicatorProj A₁ u‖ * ‖indicatorProj D u‖ := by
      rw [← hprod_eq]
      exact mul_le_mul hA₁ huD_ge (div_nonneg (mul_nonneg hs2_pos.le hε) hε'.le) (norm_nonneg _)
    linarith
  · have hA₂_sub : A₂ ⊆ (rNeighbourhood R C)ᶜ := by
      rintro x ⟨hxA, hxnot⟩ hxN
      exact hxnot ⟨hxA, hxN⟩
    have hsep : SetSeparatedGt R A₂ C :=
      ((setSeparatedGt_compl_rNeighbourhood R C).mono_right hA₂_sub).symm
    have hlt : ‖(indicatorProj A₂).comp (((indicatorProj A).comp (rankOneProj u)).comp
        (indicatorProj C))‖ < ε := (isQuasiLocalAt_iff _ _ _).mp hql A₂ C hsep
    have hcomp : (indicatorProj A₂).comp (((indicatorProj A).comp (rankOneProj u)).comp
        (indicatorProj C)) = (indicatorProj A₂).comp ((rankOneProj u).comp (indicatorProj C)) := by
      ext f x
      classical
      by_cases hx : x ∈ A₂
      · simp [hx, Set.sdiff_subset hx]
      · simp [hx]
    rw [hcomp, norm_indicatorProj_comp_rankOneProj_comp_indicatorProj hu A₂ C] at hlt
    have hge' : ε ≤ ‖indicatorProj A₂ u‖ * ‖indicatorProj C u‖ := by
      rw [← hprod_eq]
      exact mul_le_mul hA₂ huC_ge (div_nonneg (mul_nonneg hs2_pos.le hε) hε'.le) (norm_nonneg _)
    linarith

/-- **Lemma 2.3** (`lem:large portion of norm`, `Quantitative_decomposition.tex`, lines 281–297):
for a unit vector $u \in \ell^2(X; \mathcal{H}_0)$, $A \subseteq X$, $\varepsilon, \varepsilon'
\in (0, 1)$, and $R > 0$, if $\chi_A P_u$ is $(\varepsilon, R)$-quasi-local and
$\|u_A\| \ge \varepsilon'$, then $P_u$ is $(\sqrt{2}\varepsilon/\varepsilon', 2R)$-quasi-local. -/
theorem isQuasiLocalAt_rankOneProj_of_indicatorProj {u : Ell2 X H₀} (hu : ‖u‖ = 1)
    {A : Set X} {ε ε' R : ℝ} (hε : ε ∈ Set.Ioo 0 1) (hε' : ε' ∈ Set.Ioo 0 1) (_hR : 0 < R)
    (hql : IsQuasiLocalAt ε R ((indicatorProj A).comp (rankOneProj u)))
    (hnorm : ε' ≤ ‖indicatorProj A u‖) :
    IsQuasiLocalAt (Real.sqrt 2 * ε / ε') (2 * R) (rankOneProj u) :=
  isQuasiLocalAt_rankOneProj_of_indicatorProj_of_pos hu hε.1.le hε'.1 hql hnorm

end LargePortion

/-! ## Theorem 2.4: Quantitative Decomposition of Finite-Dimensional Projections -/

section QuantitativeDecomposition

private noncomputable def decompStep (M : ℕ) (p : ℝ × ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ × ℝ :=
  let (t, β, C, D) := p
  let K := 2 * Real.sqrt (2 * (M : ℝ)) * C
  (min (t ^ 2 / 4) ((t / (K + 1)) ^ (4 / β)), β ^ 2 / 4, C * (K + 1), 2 * D ^ 2)

private noncomputable def decompParams : ℕ → ℝ × ℝ × ℝ × ℝ
  | 0 => (1 / 2, 1 / 2, 1, 1)
  | 1 => (1 / 2, 1 / 2, 1, 1)
  | n + 2 => decompStep (n + 2) (decompParams (n + 1))

private theorem decompParams_bounds (M : ℕ) :
    (decompParams M).1 ∈ Set.Ioo 0 1 ∧ (decompParams M).2.1 ∈ Set.Ioo 0 1 ∧
      1 ≤ (decompParams M).2.2.1 ∧ 1 ≤ (decompParams M).2.2.2 := by
  induction M with
  | zero =>
    dsimp [decompParams]
    exact ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, le_rfl, le_rfl⟩
  | succ k ih =>
    cases k with
    | zero =>
      dsimp [decompParams]
      exact ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, le_rfl, le_rfl⟩
    | succ n =>
      rcases ih with ⟨⟨ht0, ht1⟩, ⟨hβ0, hβ1⟩, hC, hD⟩
      set p := decompParams (n + 1)
      set K := 2 * Real.sqrt (2 * ((n + 2 : ℕ) : ℝ)) * p.2.2.1
      have hK_nn : 0 ≤ K := by positivity
      have hK1_pos : 0 < K + 1 := by linarith
      dsimp [decompParams, decompStep]
      refine ⟨⟨lt_min (by positivity) (Real.rpow_pos_of_pos (div_pos ht0 hK1_pos) _), ?_⟩,
        ⟨by positivity, by nlinarith⟩, by nlinarith, by nlinarith⟩
      exact (min_le_left _ _).trans_lt (by nlinarith)

private theorem decompStep_mono {M : ℕ} {p : ℝ × ℝ × ℝ × ℝ}
    (ht : p.1 ∈ Set.Ioo 0 1) (hβ : p.2.1 ∈ Set.Ioo 0 1) (hC : 1 ≤ p.2.2.1) (hD : 1 ≤ p.2.2.2) :
    (decompStep M p).1 ≤ p.1 ∧ (decompStep M p).2.1 ≤ p.2.1 ∧
      p.2.2.1 ≤ (decompStep M p).2.2.1 ∧ p.2.2.2 ≤ (decompStep M p).2.2.2 := by
  rcases ht with ⟨ht0, ht1⟩
  rcases hβ with ⟨hβ0, hβ1⟩
  dsimp [decompStep]
  have hK_nn : 0 ≤ 2 * Real.sqrt (2 * (M : ℝ)) * p.2.2.1 := by positivity
  exact ⟨(min_le_left _ _).trans (by nlinarith), by nlinarith, by nlinarith, by nlinarith⟩

private theorem exists_quasilocal_unit_vector {n : ℕ} {t β C D : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1) (hβ0 : 0 < β) (hβ1 : β < 1) (hC : 1 ≤ C) (hD : 1 ≤ D)
    {X : Type u} [PseudoMetricSpace X] {H₀ : Type v}
    [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
    (ih : ∀ (A : Set X) (V : Submodule ℂ (Ell2 X H₀)) [FiniteDimensional ℂ V],
      Module.finrank ℂ V ≤ n + 1 →
      ∀ {ε' R' : ℝ}, ε' ∈ Set.Ioo 0 t → 0 < R' →
        IsQuasiLocalAt ε' R' ((indicatorProj A).comp (subspaceProj V)) →
        ∃ v : OrthonormalBasis (Fin (Module.finrank ℂ V)) ℂ V,
          ∀ i : Fin (Module.finrank ℂ V),
            IsQuasiLocalAt (C * ε' ^ β) (D * R')
              ((indicatorProj A).comp (rankOneProj (v i : Ell2 X H₀))))
    (Y : Set X) (U : Submodule ℂ (Ell2 X H₀)) [FiniteDimensional ℂ U]
    (heq : Module.finrank ℂ U = n + 2)
    {ε R : ℝ} (hε0 : 0 < ε) (hε_lt_t2 : ε < t ^ 2 / 4) (hR : 0 < R)
    (hql : IsQuasiLocalAt ε R ((indicatorProj Y).comp (subspaceProj U))) :
    let K := 2 * Real.sqrt (2 * ((n + 2 : ℕ) : ℝ)) * C
    ∃ u₁ ∈ U, ‖u₁‖ = 1 ∧
      IsQuasiLocalAt (K * ε ^ (β / 4)) (2 * D * R) ((indicatorProj Y).comp (rankOneProj u₁)) := by
  intro K
  set M := n + 2
  have hM_ge2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show 2 ≤ M by omega)
  have hs2M_ge2 : (2 : ℝ) ≤ Real.sqrt (2 * (M : ℝ)) := by
    calc
      (2 : ℝ) = Real.sqrt (2 ^ 2) := (Real.sqrt_sq zero_le_two).symm
      _ ≤ Real.sqrt (2 * (M : ℝ)) := Real.sqrt_le_sqrt (by linarith)
  have hK_ge2 : 2 ≤ K := by nlinarith
  have hε_lt1 : ε < 1 := hε_lt_t2.trans (by nlinarith)
  have hsqrt_le : Real.sqrt ε ≤ ε ^ (β / 4) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_ge hε0 hε_lt1.le (by linarith)
  set Δ := 2 * ε ^ (β / 4)
  have hΔ_sub : ε ^ (β / 4) ≤ Δ - Real.sqrt ε := by linarith only [hsqrt_le]
  set bU0 : OrthonormalBasis (Fin (Module.finrank ℂ U)) ℂ U := stdOrthonormalBasis ℂ U
  have hM_pos : 0 < Module.finrank ℂ U := by omega
  set u : Ell2 X H₀ := (bU0 ⟨0, hM_pos⟩ : Ell2 X H₀)
  have hu_mem : u ∈ U := (bU0 ⟨0, hM_pos⟩).2
  have hu_norm : ‖u‖ = 1 := bU0.orthonormal.1 ⟨0, hM_pos⟩
  by_cases hCase : IsQuasiLocalAt Δ R ((indicatorProj Y).comp (rankOneProj u))
  · exact ⟨u, hu_mem, hu_norm, hCase.mono
      (mul_le_mul_of_nonneg_right hK_ge2 (Real.rpow_pos_of_pos hε0 _).le) (by nlinarith)⟩
  · rw [isQuasiLocalAt_iff] at hCase
    push Not at hCase
    rcases hCase with ⟨A₀, B, hA₀B, hge_Δ⟩
    set A := A₀ ∩ Y
    have hA_sub : A ⊆ Y := Set.inter_subset_right
    have hAB : SetSeparatedGt R A B := hA₀B.mono_left Set.inter_subset_left
    have hcompA : (indicatorProj A₀).comp
        (((indicatorProj Y).comp (rankOneProj u)).comp (indicatorProj B)) =
        (indicatorProj A).comp ((rankOneProj u).comp (indicatorProj B)) := by
      ext f x
      classical
      by_cases hxA : x ∈ A₀ <;> by_cases hxY : x ∈ Y <;> simp [A, Set.mem_inter_iff, hxA, hxY]
    rw [hcompA, norm_indicatorProj_comp_rankOneProj_comp_indicatorProj hu_norm A B] at hge_Δ
    have huA_le : ‖indicatorProj A u‖ ≤ 1 := (norm_indicatorProj_apply_le A u).trans_eq hu_norm
    have huB_le : ‖indicatorProj B u‖ ≤ 1 := (norm_indicatorProj_apply_le B u).trans_eq hu_norm
    have huA_ge : Δ ≤ ‖indicatorProj A u‖ := by
      nlinarith [norm_nonneg (indicatorProj A u), norm_nonneg (indicatorProj B u)]
    have huB_ge : Δ ≤ ‖indicatorProj B u‖ := by
      nlinarith [norm_nonneg (indicatorProj A u), norm_nonneg (indicatorProj B u)]
    have hε₀_lt : ‖(indicatorProj A).comp ((subspaceProj U).comp (indicatorProj B))‖ < ε := by
      have hcompU : (indicatorProj A).comp ((subspaceProj U).comp (indicatorProj B)) =
          (indicatorProj A).comp
            (((indicatorProj Y).comp (subspaceProj U)).comp (indicatorProj B)) := by
        ext f x
        classical
        by_cases hxA : x ∈ A
        · simp [hxA, hA_sub hxA]
        · simp [hxA]
      rw [hcompU]
      exact (isQuasiLocalAt_iff _ _ _).mp hql A B hAB
    obtain ⟨U_A, U_B, hprojA, hprojB, hfdA, hfdB, hU_A_le, hU_B_le, hsup, horth, hbdA, hbdB⟩ :=
      subspace_orthogonal_splitting U A B
    have hlt_sqrt :
        Real.sqrt ‖(indicatorProj A).comp ((subspaceProj U).comp (indicatorProj B))‖ <
          Real.sqrt ε :=
      Real.sqrt_lt_sqrt (norm_nonneg _) hε₀_lt
    have hnormA : ‖(indicatorProj A).comp (subspaceProj U_A)‖ < Real.sqrt ε :=
      hbdA.trans_lt hlt_sqrt
    have hnormB : ‖(indicatorProj B).comp (subspaceProj U_B)‖ < Real.sqrt ε :=
      hbdB.trans_lt hlt_sqrt
    have hproj_sup : (U_A ⊔ U_B).HasOrthogonalProjection := hsup.symm ▸ inferInstance
    have hproj_sum : subspaceProj U = subspaceProj U_A + subspaceProj U_B :=
      (subspaceProj_congr hsup.symm).trans (subspaceProj_sup_of_ortho horth)
    set a := subspaceProj U_A u
    set b := subspaceProj U_B u
    have hab : a + b = u := by
      have := congr_arg (fun T : Ell2 X H₀ →L[ℂ] Ell2 X H₀ ↦ T u) hproj_sum.symm
      simpa [a, b, Submodule.starProjection_eq_self_iff.mpr hu_mem] using this
    have haA_le : ‖indicatorProj A a‖ ≤ Real.sqrt ε := by
      calc
        ‖indicatorProj A a‖ = ‖((indicatorProj A).comp (subspaceProj U_A)) u‖ := rfl
        _ ≤ ‖(indicatorProj A).comp (subspaceProj U_A)‖ * ‖u‖ :=
          ((indicatorProj A).comp (subspaceProj U_A)).le_opNorm u
        _ ≤ Real.sqrt ε * 1 := by
          rw [hu_norm]
          exact mul_le_mul_of_nonneg_right hnormA.le zero_le_one
        _ = Real.sqrt ε := mul_one _
    have hbB_le : ‖indicatorProj B b‖ ≤ Real.sqrt ε := by
      calc
        ‖indicatorProj B b‖ = ‖((indicatorProj B).comp (subspaceProj U_B)) u‖ := rfl
        _ ≤ ‖(indicatorProj B).comp (subspaceProj U_B)‖ * ‖u‖ :=
          ((indicatorProj B).comp (subspaceProj U_B)).le_opNorm u
        _ ≤ Real.sqrt ε * 1 := by
          rw [hu_norm]
          exact mul_le_mul_of_nonneg_right hnormB.le zero_le_one
        _ = Real.sqrt ε := mul_one _
    have hbA_ge : ε ^ (β / 4) ≤ ‖indicatorProj A b‖ := by
      have htri : ‖indicatorProj A u‖ ≤ ‖indicatorProj A a‖ + ‖indicatorProj A b‖ := by
        rw [← hab, map_add]
        exact norm_add_le _ _
      linarith only [huA_ge, haA_le, hΔ_sub, htri]
    have haB_ge : ε ^ (β / 4) ≤ ‖indicatorProj B a‖ := by
      have htri : ‖indicatorProj B u‖ ≤ ‖indicatorProj B a‖ + ‖indicatorProj B b‖ := by
        rw [← hab, map_add]
        exact norm_add_le _ _
      linarith only [huB_ge, hbB_le, hΔ_sub, htri]
    have ha_ne : a ≠ 0 := by
      intro h0
      have hpos : (0 : ℝ) < ε ^ (β / 4) := Real.rpow_pos_of_pos hε0 _
      simp [h0] at haB_ge
      linarith only [hpos, haB_ge]
    have hb_ne : b ≠ 0 := by
      intro h0
      have hpos : (0 : ℝ) < ε ^ (β / 4) := Real.rpow_pos_of_pos hε0 _
      simp [h0] at hbA_ge
      linarith only [hpos, hbA_ge]
    have hinf : U_A ⊓ U_B = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      rw [Submodule.mem_bot]
      exact inner_self_eq_zero.mp (horth x hx.1 x hx.2)
    have hfin_sum : Module.finrank ℂ U_A + Module.finrank ℂ U_B = M := by
      have h := Submodule.finrank_sup_add_finrank_inf_eq U_A U_B
      rw [hsup, hinf, finrank_bot, add_zero, heq] at h
      exact h.symm
    have hfinA_pos : 0 < Module.finrank ℂ U_A := by
      rw [Module.finrank_pos_iff_exists_ne_zero]
      exact ⟨⟨a, Submodule.starProjection_apply_mem U_A u⟩,
        fun h0 ↦ ha_ne (congr_arg Subtype.val h0)⟩
    have hfinB_pos : 0 < Module.finrank ℂ U_B := by
      rw [Module.finrank_pos_iff_exists_ne_zero]
      exact ⟨⟨b, Submodule.starProjection_apply_mem U_B u⟩,
        fun h0 ↦ hb_ne (congr_arg Subtype.val h0)⟩
    have hfinB_le : Module.finrank ℂ U_B ≤ n + 1 := by omega
    have hql_B : IsQuasiLocalAt (ε + Real.sqrt ε) R
        ((indicatorProj A).comp (subspaceProj U_B)) := by
      have hsub_op : (indicatorProj A).comp (subspaceProj U_B) =
          (indicatorProj A).comp ((indicatorProj Y).comp (subspaceProj U)) -
            (indicatorProj A).comp (subspaceProj U_A) := by
        ext f x
        classical
        have hsum_f : subspaceProj U f = subspaceProj U_A f + subspaceProj U_B f :=
          congr_arg (fun T : Ell2 X H₀ →L[ℂ] Ell2 X H₀ ↦ T f) hproj_sum
        by_cases hxA : x ∈ A
        · simp [hsum_f, hxA, hA_sub hxA]
        · simp [hxA]
      rw [hsub_op]
      exact (hql.indicatorProj_comp A).sub (isQuasiLocalAt_of_norm_lt R hnormA)
    have hε_le_sqrt : ε ≤ Real.sqrt ε := by
      rw [Real.le_sqrt hε0.le hε0.le]
      nlinarith only [hε0, hε_lt1]
    have hεs_mem : ε + Real.sqrt ε ∈ Set.Ioo 0 t := by
      refine ⟨add_pos hε0 (Real.sqrt_pos.mpr hε0), ?_⟩
      have hsqrt_lt : Real.sqrt ε < t / 2 := by
        rw [Real.sqrt_lt' (by linarith only [ht0])]
        calc
          ε < t ^ 2 / 4 := hε_lt_t2
          _ = (t / 2) ^ 2 := by ring
      linarith only [hε_le_sqrt, hsqrt_lt]
    obtain ⟨v, hv⟩ := ih A U_B hfinB_le hεs_mem hR hql_B
    have hbd_v : C * (ε + Real.sqrt ε) ^ β ≤ 2 * C * ε ^ (β / 2) := by
      have h1 : (ε + Real.sqrt ε) ^ β ≤ (2 * Real.sqrt ε) ^ β :=
        Real.rpow_le_rpow (by positivity) (by linarith only [hε_le_sqrt]) hβ0.le
      have h2 : (2 * Real.sqrt ε) ^ β = 2 ^ β * ε ^ (β / 2) := by
        rw [Real.mul_rpow zero_le_two (Real.sqrt_nonneg ε), Real.sqrt_eq_rpow,
          ← Real.rpow_mul hε0.le]
        congr 2
        ring
      have h2β : (2 : ℝ) ^ β ≤ 2 := by
        calc
          (2 : ℝ) ^ β ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hβ1.le
          _ = 2 := Real.rpow_one 2
      have hC_nn : 0 ≤ C := by linarith only [hC]
      calc
        C * (ε + Real.sqrt ε) ^ β ≤ C * (2 * Real.sqrt ε) ^ β :=
          mul_le_mul_of_nonneg_left h1 hC_nn
        _ = C * (2 ^ β * ε ^ (β / 2)) := by rw [h2]
        _ ≤ C * (2 * ε ^ (β / 2)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right h2β (Real.rpow_pos_of_pos hε0 _).le) hC_nn
        _ = 2 * C * ε ^ (β / 2) := by ring
    have hb_pos : 0 < ‖b‖ := norm_pos_iff.mpr hb_ne
    have hb_le1 : ‖b‖ ≤ 1 := by
      calc
        ‖b‖ ≤ ‖subspaceProj U_B‖ * ‖u‖ := (subspaceProj U_B).le_opNorm u
        _ ≤ 1 * 1 := by
          rw [hu_norm]
          exact mul_le_mul_of_nonneg_right (Submodule.starProjection_norm_le U_B) zero_le_one
        _ = 1 := one_mul 1
    set w : U_B := ((‖b‖ : ℂ)⁻¹) • ⟨b, Submodule.starProjection_apply_mem U_B u⟩
    have hw_norm : ‖w‖ = 1 := by
      change ‖((‖b‖ : ℂ)⁻¹) • b‖ = 1
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hb_pos.le,
        inv_mul_cancel₀ hb_pos.ne']
    have hwA_ge : ε ^ (β / 4) ≤ ‖indicatorProj A (w : Ell2 X H₀)‖ := by
      change ε ^ (β / 4) ≤ ‖indicatorProj A (((‖b‖ : ℂ)⁻¹) • b)‖
      rw [map_smul, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hb_pos.le]
      have hinv_ge : 1 ≤ ‖b‖⁻¹ := (one_le_inv₀ hb_pos).mpr hb_le1
      calc
        ε ^ (β / 4) ≤ ‖indicatorProj A b‖ := hbA_ge
        _ = 1 * ‖indicatorProj A b‖ := (one_mul _).symm
        _ ≤ ‖b‖⁻¹ * ‖indicatorProj A b‖ := mul_le_mul_of_nonneg_right hinv_ge (norm_nonneg _)
    let r := Module.finrank ℂ U_B
    have hsum_ge : (ε ^ (β / 4)) ^ 2 ≤ ∑ i : Fin r, ‖indicatorProj A (v i : Ell2 X H₀)‖ ^ 2 := by
      have hw_eq : (w : Ell2 X H₀) = ∑ i : Fin r, v.repr w i • (v i : Ell2 X H₀) := by
        simpa using congr_arg Subtype.val (v.sum_repr w).symm
      have htri : ‖indicatorProj A (w : Ell2 X H₀)‖ ≤
          ∑ i : Fin r, ‖v.repr w i‖ * ‖indicatorProj A (v i : Ell2 X H₀)‖ := by
        rw [hw_eq, map_sum]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
        rw [map_smul, norm_smul]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin r))
        (fun i ↦ ‖v.repr w i‖) (fun i ↦ ‖indicatorProj A (v i : Ell2 X H₀)‖)
      have hcoeff : ∑ i : Fin r, ‖v.repr w i‖ ^ 2 = 1 := by
        have h := EuclideanSpace.norm_sq_eq (v.repr w)
        rw [v.repr.norm_map w, hw_norm, one_pow] at h
        exact h.symm
      rw [hcoeff, one_mul] at hcs
      have hsq1 : (ε ^ (β / 4)) ^ 2 ≤ ‖indicatorProj A (w : Ell2 X H₀)‖ ^ 2 :=
        sq_le_sq' (by
          linarith only [Real.rpow_pos_of_pos hε0 (β / 4),
            norm_nonneg (indicatorProj A (w : Ell2 X H₀))]) hwA_ge
      have hsum_nn :
          0 ≤ ∑ i : Fin r, ‖v.repr w i‖ * ‖indicatorProj A (v i : Ell2 X H₀)‖ :=
        Finset.sum_nonneg fun i _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
      have hsq2 : ‖indicatorProj A (w : Ell2 X H₀)‖ ^ 2 ≤
          (∑ i : Fin r, ‖v.repr w i‖ * ‖indicatorProj A (v i : Ell2 X H₀)‖) ^ 2 :=
        sq_le_sq' (by linarith only [norm_nonneg (indicatorProj A (w : Ell2 X H₀)), hsum_nn]) htri
      exact hsq1.trans (hsq2.trans hcs)
    have hex_i0 : ∃ i₀ : Fin r,
        ε ^ (β / 4) / Real.sqrt (M : ℝ) ≤ ‖indicatorProj A (v i₀ : Ell2 X H₀)‖ := by
      have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hfinB_pos
      have hr_le_M : (r : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show r ≤ M by omega)
      have hex_sq : ∃ i₀ : Fin r,
          (ε ^ (β / 4)) ^ 2 / (r : ℝ) ≤ ‖indicatorProj A (v i₀ : Ell2 X H₀)‖ ^ 2 := by
        by_contra hall
        push Not at hall
        have hlt_sum : ∑ i : Fin r, ‖indicatorProj A (v i : Ell2 X H₀)‖ ^ 2 <
            ∑ _i : Fin r, (ε ^ (β / 4)) ^ 2 / (r : ℝ) :=
          Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, hfinB_pos⟩⟩)
            fun i _ ↦ hall i
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_div_cancel₀ _ hr_pos.ne'] at hlt_sum
        linarith only [hsum_ge, hlt_sum]
      rcases hex_sq with ⟨i₀, hi₀⟩
      refine ⟨i₀, ?_⟩
      have hle_M : (ε ^ (β / 4) / Real.sqrt (M : ℝ)) ^ 2 ≤
          ‖indicatorProj A (v i₀ : Ell2 X H₀)‖ ^ 2 := by
        rw [div_pow, Real.sq_sqrt (by positivity)]
        exact (div_le_div_of_nonneg_left (sq_nonneg _) hr_pos hr_le_M).trans hi₀
      nlinarith only [hle_M, norm_nonneg (indicatorProj A (v i₀ : Ell2 X H₀)),
        div_nonneg (Real.rpow_pos_of_pos hε0 (β / 4)).le (Real.sqrt_nonneg (M : ℝ))]
    rcases hex_i0 with ⟨i₀, hi₀⟩
    have hql_v : IsQuasiLocalAt (2 * C * ε ^ (β / 2)) (D * R)
        ((indicatorProj A).comp (rankOneProj (v i₀ : Ell2 X H₀))) :=
      (hv i₀).mono hbd_v le_rfl
    have hv_norm : ‖(v i₀ : Ell2 X H₀)‖ = 1 := v.orthonormal.1 i₀
    have hql_Pu : IsQuasiLocalAt
        (Real.sqrt 2 * (2 * C * ε ^ (β / 2)) / (ε ^ (β / 4) / Real.sqrt (M : ℝ)))
        (2 * (D * R)) (rankOneProj (v i₀ : Ell2 X H₀)) :=
      isQuasiLocalAt_rankOneProj_of_indicatorProj_of_pos hv_norm (by positivity)
        (div_pos (Real.rpow_pos_of_pos hε0 _) (Real.sqrt_pos.mpr (by positivity))) hql_v hi₀
    have hconst_eq :
        Real.sqrt 2 * (2 * C * ε ^ (β / 2)) / (ε ^ (β / 4) / Real.sqrt (M : ℝ)) =
          K * ε ^ (β / 4) := by
      have hpow_split : ε ^ (β / 2) = ε ^ (β / 4) * ε ^ (β / 4) := by
        rw [← Real.rpow_add hε0]
        congr 1
        ring
      have hsqM : Real.sqrt 2 * Real.sqrt (M : ℝ) = Real.sqrt (2 * (M : ℝ)) :=
        (Real.sqrt_mul zero_le_two (M : ℝ)).symm
      have hε4_ne : ε ^ (β / 4) ≠ 0 := (Real.rpow_pos_of_pos hε0 _).ne'
      have hsqM_ne : Real.sqrt (M : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      rw [hpow_split]
      dsimp [K]
      rw [← hsqM]
      field_simp [hε4_ne, hsqM_ne]
    rw [hconst_eq, ← mul_assoc] at hql_Pu
    exact ⟨(v i₀ : Ell2 X H₀), hU_B_le (v i₀).2, hv_norm, hql_Pu.indicatorProj_comp Y⟩

private theorem quantitative_decomposition_aux (M : ℕ) :
    ∀ {X : Type u} [PseudoMetricSpace X] {H₀ : Type v}
      [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
      (Y : Set X) (U : Submodule ℂ (Ell2 X H₀)) [FiniteDimensional ℂ U],
      Module.finrank ℂ U ≤ M →
      ∀ {ε R : ℝ}, ε ∈ Set.Ioo 0 (decompParams M).1 → 0 < R →
        IsQuasiLocalAt ε R ((indicatorProj Y).comp (subspaceProj U)) →
        ∃ u : OrthonormalBasis (Fin (Module.finrank ℂ U)) ℂ U,
          ∀ i : Fin (Module.finrank ℂ U),
            IsQuasiLocalAt ((decompParams M).2.2.1 * ε ^ (decompParams M).2.1)
              ((decompParams M).2.2.2 * R)
              ((indicatorProj Y).comp (rankOneProj (u i : Ell2 X H₀))) := by
  induction M with
  | zero =>
    intro X _ H₀ _ _ _ Y U _ hdim ε R _ _ _
    refine ⟨stdOrthonormalBasis ℂ U, fun i ↦ absurd i.isLt (by omega)⟩
  | succ k ih =>
    cases k with
    | zero =>
      intro X _ H₀ _ _ _ Y U _ hdim ε R hε hR hql
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hdim with h0 | h1
      · refine ⟨stdOrthonormalBasis ℂ U, fun i ↦ absurd i.isLt (by omega)⟩
      · set bU : OrthonormalBasis (Fin (Module.finrank ℂ U)) ℂ U := stdOrthonormalBasis ℂ U
        refine ⟨bU, fun i ↦ ?_⟩
        have hspan : ℂ ∙ (bU i : Ell2 X H₀) = U := by
          apply Submodule.eq_of_le_of_finrank_eq
          · rw [Submodule.span_singleton_le_iff_mem]
            exact (bU i).2
          · have hne : (bU i : Ell2 X H₀) ≠ 0 := by
              intro h0'
              have hnorm : ‖(bU i : Ell2 X H₀)‖ = 1 := bU.orthonormal.1 i
              simp [h0'] at hnorm
            rw [finrank_span_singleton hne, h1]
        have hproj : rankOneProj (bU i : Ell2 X H₀) = subspaceProj U := by
          rw [rankOneProj_def]
          exact subspaceProj_congr hspan
        rw [hproj]
        dsimp [decompParams] at hε ⊢
        have hε1 : ε ≤ 1 := by linarith only [hε.2]
        have hpow : ε ≤ 1 * ε ^ (1 / 2 : ℝ) := by
          rw [one_mul]
          calc
            ε = ε ^ (1 : ℝ) := (Real.rpow_one ε).symm
            _ ≤ ε ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hε.1 hε1 (by norm_num)
        exact hql.mono hpow (by linarith only [hR])
    | succ n =>
      set M := n + 2
      set p := decompParams (n + 1)
      set t := p.1
      set β := p.2.1
      set C := p.2.2.1
      set D := p.2.2.2
      rcases decompParams_bounds (n + 1) with ⟨⟨ht0, ht1⟩, ⟨hβ0, hβ1⟩, hC, hD⟩
      set K := 2 * Real.sqrt (2 * (M : ℝ)) * C
      set q := decompParams M
      have hmono := decompStep_mono (M := M) ⟨ht0, ht1⟩ ⟨hβ0, hβ1⟩ hC hD
      intro X _ H₀ _ _ _ Y U _ hdim ε R hε hR hql
      rcases lt_or_eq_of_le hdim with hlt | heq
      · have hdim' : Module.finrank ℂ U ≤ n + 1 := Nat.lt_succ_iff.mp hlt
        have hε' : ε ∈ Set.Ioo 0 t := ⟨hε.1, hε.2.trans_le hmono.1⟩
        obtain ⟨u, hu⟩ := ih Y U hdim' hε' hR hql
        refine ⟨u, fun i ↦ ?_⟩
        have hε_lt1 : ε < 1 := hε'.2.trans ht1
        have hpow : C * ε ^ β ≤ q.2.2.1 * ε ^ q.2.1 := by
          calc
            C * ε ^ β ≤ C * ε ^ q.2.1 :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_exponent_ge hε.1 hε_lt1.le hmono.2.1) (by linarith only [hC])
            _ ≤ q.2.2.1 * ε ^ q.2.1 :=
              mul_le_mul_of_nonneg_right hmono.2.2.1 (Real.rpow_pos_of_pos hε.1 _).le
        exact (hu i).mono hpow (mul_le_mul_of_nonneg_right hmono.2.2.2 hR.le)
      · have hε_lt_t2 : ε < t ^ 2 / 4 := lt_of_lt_of_le hε.2 (min_le_left _ _)
        have hε_lt_pow : ε < (t / (K + 1)) ^ (4 / β) := lt_of_lt_of_le hε.2 (min_le_right _ _)
        have hε_lt1 : ε < 1 := hε_lt_t2.trans (by nlinarith only [ht0, ht1])
        have hK_pos : 0 < K := by positivity
        have hK1_pos : 0 < K + 1 := by linarith only [hK_pos]
        obtain ⟨u₁, hu₁_mem, hu₁_norm, hql_u₁⟩ :=
          exists_quasilocal_unit_vector ht0 ht1 hβ0 hβ1 hC hD
            (fun A V _ hV {_ _} hε' hR' hql' ↦ ih A V hV hε' hR' hql')
            Y U heq hε.1 hε_lt_t2 hR hql
        set L : Submodule ℂ (Ell2 X H₀) := ℂ ∙ u₁
        set U' : Submodule ℂ (Ell2 X H₀) := Lᗮ ⊓ U
        have hL_le : L ≤ U := by
          rw [Submodule.span_singleton_le_iff_mem]
          exact hu₁_mem
        have hU'_le : U' ≤ U := inf_le_right
        have hfdL : FiniteDimensional ℂ L := Submodule.finiteDimensional_of_le hL_le
        have hfdU' : FiniteDimensional ℂ U' := Submodule.finiteDimensional_of_le hU'_le
        have hcompL : CompleteSpace L := FiniteDimensional.completeSpace ℂ L
        have hcompU' : CompleteSpace U' := FiniteDimensional.completeSpace ℂ U'
        have hsup' : L ⊔ U' = U := Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection hL_le
        have hproj_sup' : (L ⊔ U').HasOrthogonalProjection := hsup'.symm ▸ inferInstance
        have horth' : ∀ x ∈ L, ∀ y ∈ U', ⟪x, y⟫_ℂ = 0 := fun x hx y hy ↦
          (Submodule.mem_orthogonal L _).mp hy.1 x hx
        have hinf' : L ⊓ U' = ⊥ := by
          rw [eq_bot_iff]
          intro x hx
          rw [Submodule.mem_bot]
          exact inner_self_eq_zero.mp (horth' x hx.1 x hx.2)
        have hfinL : Module.finrank ℂ L = 1 := by
          have hne : u₁ ≠ 0 := by intro h0; simp [h0] at hu₁_norm
          exact finrank_span_singleton hne
        have hfinU' : Module.finrank ℂ U' = n + 1 := by
          have h := Submodule.finrank_sup_add_finrank_inf_eq L U'
          rw [hsup', hinf', finrank_bot, add_zero, hfinL, heq] at h
          omega
        have hproj_sum' : subspaceProj U = rankOneProj u₁ + subspaceProj U' := by
          rw [rankOneProj_def]
          exact (subspaceProj_congr hsup'.symm).trans (subspaceProj_sup_of_ortho horth')
        have hql_U' : IsQuasiLocalAt (ε + K * ε ^ (β / 4)) (2 * D * R)
            ((indicatorProj Y).comp (subspaceProj U')) := by
          have hsub_op : (indicatorProj Y).comp (subspaceProj U') =
              (indicatorProj Y).comp (subspaceProj U) -
                (indicatorProj Y).comp (rankOneProj u₁) := by
            rw [hproj_sum', ContinuousLinearMap.comp_add]
            abel
          rw [hsub_op]
          exact (hql.mono le_rfl (by nlinarith only [hD, hR])).sub hql_u₁
        have hε_le_p4 : ε ≤ ε ^ (β / 4) := by
          calc
            ε = ε ^ (1 : ℝ) := (Real.rpow_one ε).symm
            _ ≤ ε ^ (β / 4) :=
              Real.rpow_le_rpow_of_exponent_ge hε.1 hε_lt1.le (by linarith only [hβ1])
        have hε'_pos : 0 < ε + K * ε ^ (β / 4) :=
          add_pos hε.1 (mul_pos hK_pos (Real.rpow_pos_of_pos hε.1 _))
        have hε'_mem : ε + K * ε ^ (β / 4) ∈ Set.Ioo 0 t := by
          refine ⟨hε'_pos, ?_⟩
          have hp4_lt : ε ^ (β / 4) < t / (K + 1) := by
            have h1 : ε ^ (β / 4) < ((t / (K + 1)) ^ (4 / β)) ^ (β / 4) :=
              Real.rpow_lt_rpow hε.1.le hε_lt_pow (by positivity)
            rw [← Real.rpow_mul (div_nonneg ht0.le hK1_pos.le)] at h1
            have hβ_ne : β ≠ 0 := hβ0.ne'
            have hmul : (4 / β) * (β / 4) = 1 := by field_simp [hβ_ne]
            rw [hmul, Real.rpow_one] at h1
            exact h1
          have hlt_t : (K + 1) * ε ^ (β / 4) < t := by
            have := mul_lt_mul_of_pos_left hp4_lt hK1_pos
            rwa [mul_div_cancel₀ _ hK1_pos.ne'] at this
          linarith only [hε_le_p4, hlt_t]
        obtain ⟨u', hu'⟩ := ih Y U' (by omega) hε'_mem (by positivity) hql_U'
        set eU' : Fin (Module.finrank ℂ U') ≃ Fin (n + 1) := finCongr hfinU'
        set vec : Fin (n + 2) → U :=
          Fin.cons ⟨u₁, hu₁_mem⟩
            (fun j : Fin (n + 1) ↦ ⟨(u' (eU'.symm j) : Ell2 X H₀), hU'_le (u' (eU'.symm j)).2⟩)
        have hvec_orth : Orthonormal ℂ vec := by
          refine ⟨fun i ↦ ?_, fun i j ↦ ?_⟩
          · refine Fin.cases ?_ (fun k ↦ ?_) i
            · exact hu₁_norm
            · exact u'.orthonormal.1 (eU'.symm k)
          · refine Fin.cases ?_ (fun k ↦ ?_) i <;> refine Fin.cases ?_ (fun l ↦ ?_) j <;>
              intro hij
            · exact absurd rfl hij
            · exact horth' u₁ (Submodule.mem_span_singleton_self u₁) _ (u' (eU'.symm l)).2
            · change ⟪(u' (eU'.symm k) : Ell2 X H₀), u₁⟫_ℂ = 0
              rw [← inner_conj_symm,
                horth' u₁ (Submodule.mem_span_singleton_self u₁) _ (u' (eU'.symm k)).2, map_zero]
            · have hkl : k ≠ l := fun h ↦ hij (by rw [h])
              exact u'.orthonormal.2 (eU'.symm.injective.ne hkl)
        set eFin : Fin (Module.finrank ℂ U) ≃ Fin (n + 2) := finCongr heq
        have hvec'_orth : Orthonormal ℂ (vec ∘ eFin) := hvec_orth.comp eFin eFin.injective
        have : Nonempty (Fin (Module.finrank ℂ U)) := ⟨⟨0, by omega⟩⟩
        set bFinal : OrthonormalBasis (Fin (Module.finrank ℂ U)) ℂ U :=
          (basisOfOrthonormalOfCardEqFinrank hvec'_orth (by simp)).toOrthonormalBasis
            (by simpa using hvec'_orth)
        refine ⟨bFinal, fun i ↦ ?_⟩
        have hbval : (bFinal i : Ell2 X H₀) = (vec (eFin i) : Ell2 X H₀) := by
          simp [bFinal]
        rw [hbval]
        refine Fin.cases ?_ (fun j ↦ ?_) (eFin i)
        · have hC_le : K * ε ^ (β / 4) ≤ q.2.2.1 * ε ^ q.2.1 := by
            have hK_le_CM : K ≤ q.2.2.1 := by
              dsimp [q, M, decompParams, decompStep]
              nlinarith only [hC, hK_pos]
            have hβ_le : q.2.1 ≤ β / 4 := by
              dsimp [q, M, decompParams, decompStep]
              nlinarith only [hβ0, hβ1]
            calc
              K * ε ^ (β / 4) ≤ K * ε ^ q.2.1 :=
                mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow_of_exponent_ge hε.1 hε_lt1.le hβ_le) hK_pos.le
              _ ≤ q.2.2.1 * ε ^ q.2.1 :=
                mul_le_mul_of_nonneg_right hK_le_CM (Real.rpow_pos_of_pos hε.1 _).le
          have hD_le : 2 * D * R ≤ q.2.2.2 * R := by
            dsimp [q, M, D, p, decompParams, decompStep]
            exact mul_le_mul_of_nonneg_right (by nlinarith only [hD]) hR.le
          exact hql_u₁.mono hC_le hD_le
        · have hj := hu' (eU'.symm j)
          have hC_le : C * (ε + K * ε ^ (β / 4)) ^ β ≤ q.2.2.1 * ε ^ q.2.1 := by
            dsimp [q, M, decompParams, decompStep]
            have h1 : (ε + K * ε ^ (β / 4)) ^ β ≤ ((K + 1) * ε ^ (β / 4)) ^ β :=
              Real.rpow_le_rpow hε'_pos.le (by linarith only [hε_le_p4]) hβ0.le
            have h2 : ((K + 1) * ε ^ (β / 4)) ^ β = (K + 1) ^ β * ε ^ (β ^ 2 / 4) := by
              rw [Real.mul_rpow hK1_pos.le (Real.rpow_pos_of_pos hε.1 _).le,
                ← Real.rpow_mul hε.1.le]
              congr 2
              ring
            have hK1_pow : (K + 1) ^ β ≤ K + 1 := by
              calc
                (K + 1) ^ β ≤ (K + 1) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by linarith only [hK_pos]) hβ1.le
                _ = K + 1 := Real.rpow_one (K + 1)
            have hC_nn : 0 ≤ C := by linarith only [hC]
            calc
              C * (ε + K * ε ^ (β / 4)) ^ β ≤ C * ((K + 1) * ε ^ (β / 4)) ^ β :=
                mul_le_mul_of_nonneg_left h1 hC_nn
              _ = C * ((K + 1) ^ β * ε ^ (β ^ 2 / 4)) := by rw [h2]
              _ ≤ C * ((K + 1) * ε ^ (β ^ 2 / 4)) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right hK1_pow (Real.rpow_pos_of_pos hε.1 _).le) hC_nn
              _ = C * (K + 1) * ε ^ (β ^ 2 / 4) := by ring
          have hD_eq : D * (2 * D * R) = q.2.2.2 * R := by
            dsimp [q, M, decompParams, decompStep]
            ring
          exact hj.mono hC_le hD_eq.le

/-- Uniform version of **Theorem 2.4** (`thm:quantitative decomposition`,
`Quantitative_decomposition.tex`, lines 301–366 and line 390): for each $M \in \mathbb{N}$, there
exist constants $t_M, \beta_M \in (0, 1)$ and $C_M, D_M \ge 1$ depending only on $M$ that work
uniformly in every subspace dimension at most $M$. -/
theorem exists_quantitative_decomposition_subspace_le (M : ℕ) :
    ∃ t β C D : ℝ,
      t ∈ Set.Ioo 0 1 ∧ β ∈ Set.Ioo 0 1 ∧ 1 ≤ C ∧ 1 ≤ D ∧
      ∀ {X : Type u} [PseudoMetricSpace X] {H₀ : Type v}
        [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
        (Y : Set X) (U : Submodule ℂ (Ell2 X H₀)) [FiniteDimensional ℂ U],
        Module.finrank ℂ U ≤ M →
        ∀ {ε R : ℝ}, ε ∈ Set.Ioo 0 t → 0 < R →
          IsQuasiLocalAt ε R ((indicatorProj Y).comp (subspaceProj U)) →
          ∃ u : OrthonormalBasis (Fin (Module.finrank ℂ U)) ℂ U,
            ∀ i : Fin (Module.finrank ℂ U),
              IsQuasiLocalAt (C * ε ^ β) (D * R)
                ((indicatorProj Y).comp (rankOneProj (u i : Ell2 X H₀))) := by
  have hbds := decompParams_bounds M
  exact ⟨(decompParams M).1, (decompParams M).2.1, (decompParams M).2.2.1, (decompParams M).2.2.2,
    hbds.1, hbds.2.1, hbds.2.2.1, hbds.2.2.2, quantitative_decomposition_aux M⟩

/-- **Theorem 2.4** (`thm:quantitative decomposition`, `Quantitative_decomposition.tex`, lines
301–366): for each $M \in \mathbb{N}$, there exist constants $t_M, \beta_M \in (0, 1)$ and
$C_M, D_M \ge 1$ depending only on $M$ such that whenever $U \subseteq \ell^2(X; \mathcal{H}_0)$
has dimension $M$ and $\chi_Y P_U$ is $(\varepsilon, R)$-quasi-local for $\varepsilon \in (0, t_M)$
and $R > 0$, $U$ admits an orthonormal basis $\{u^{(1)}, \dots, u^{(M)}\}$ for which each
$\chi_Y P_{u^{(i)}}$ is $(C_M \varepsilon^{\beta_M}, D_M R)$-quasi-local. -/
theorem exists_quantitative_decomposition_subspace (M : ℕ) :
    ∃ t β C D : ℝ,
      t ∈ Set.Ioo 0 1 ∧ β ∈ Set.Ioo 0 1 ∧ 1 ≤ C ∧ 1 ≤ D ∧
      ∀ {X : Type u} [PseudoMetricSpace X] {H₀ : Type v}
        [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
        (Y : Set X) (U : Submodule ℂ (Ell2 X H₀)) [FiniteDimensional ℂ U],
        Module.finrank ℂ U = M →
        ∀ {ε R : ℝ}, ε ∈ Set.Ioo 0 t → 0 < R →
          IsQuasiLocalAt ε R ((indicatorProj Y).comp (subspaceProj U)) →
          ∃ u : OrthonormalBasis (Fin M) ℂ U,
            ∀ i : Fin M,
              IsQuasiLocalAt (C * ε ^ β) (D * R)
                ((indicatorProj Y).comp (rankOneProj (u i : Ell2 X H₀))) := by
  obtain ⟨t, β, C, D, ht, hβ, hC, hD, hmain⟩ :=
    exists_quantitative_decomposition_subspace_le.{u, v} M
  refine ⟨t, β, C, D, ht, hβ, hC, hD, ?_⟩
  intro X _ H₀ _ _ _ Y U _ hdim ε R hε hR hql
  obtain ⟨u, hu⟩ := hmain Y U hdim.le hε hR hql
  refine ⟨u.reindex (finCongr hdim), fun i ↦ ?_⟩
  simpa using hu ((finCongr hdim).symm i)

end QuantitativeDecomposition

end Papers.arxiv_2609_23004
