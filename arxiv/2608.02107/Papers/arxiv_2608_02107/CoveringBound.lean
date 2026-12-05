module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Arunkumar, U. S. Jerisha, "The P-vertex
   problem for graphs with perfect matchings", arXiv:2608.02107,
   https://arxiv.org/abs/2608.02107v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Papers.arxiv_2608_02107.Basic

import PaperLib.LinearAlgebra.Matrix.VanishingPrincipalMinor
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.Analysis.Calculus.ImplicitFunctionTheorem

/-!
# Universal P-Vertex Covering Bound and Perfect Matchings

This module proves the main universal $P$-vertex covering theorem, the coverability equivalence,
the dichotomy theorem, the $2$-generalized star counterexample to Proposition 7.8 of Andelić,
da Fonseca, and Mamede, and the perfect-matching property $(P)$ theorem of G. Arunkumar and
U. S. Jerisha, *"The P-vertex problem for graphs with perfect matchings"* (`arXiv:2608.02107v1`),
under standard Lean axioms.

Given a finite simple graph $G$ without isolated vertices and a maximal matching $M$ saturating
$W \subseteq V(G)$ with complement $U = V(G) \setminus W$:
1. **Step 1 (`matchingMatrix`, `exists_nonsingular_symmMatrix_of_isMatching`)**: perturbing the
   matching permutation matrix $A_W^0$ along the edges of $E(G) \setminus M$ and adjusting the
   diagonal entries on $W$ via the smooth Implicit Function Theorem produces a non-singular matrix
   $\mathcal{A}_W \in S(G)$ making every vertex of $W$ a $P$-vertex.
2. **Step 2 (`exists_nonsingular_symmMatrix_covering_unsaturated`)**: partitioning $U$ into leaf
   sets of stars centered in $W$ and perturbing the direct sum $A_U^0$ of Schur-complement star
   blocks via a second application of the Implicit Function Theorem produces a non-singular matrix
   $\mathcal{A}_U \in S(G)$ making every vertex of $U$ a $P$-vertex.

## Main declarations

* `Papers.arxiv_2608_02107.matchingMatrix`,
  `Papers.arxiv_2608_02107.exists_contDiffOn_matchingMatrix`,
  `Papers.arxiv_2608_02107.exists_nonsingular_symmMatrix_of_isMatching`: matching-perturbation
  matrix $A_W(\mathbf{d}, \varepsilon)$, smooth implicit curve $\varphi_W$, and non-singular
  realization covering all matched vertices.
* `Papers.arxiv_2608_02107.exists_nonsingular_symmMatrix_covering_unsaturated`: star-partition
  Implicit Function Theorem construction covering all vertices outside a dominating subgraph.
* `Papers.arxiv_2608_02107.pVertexCoverNumber_le_two_of_dominating_matching`,
  `Papers.arxiv_2608_02107.pVertexCoverNumber_le_two`: universal bound $p(G) \le 2$.
* `Papers.arxiv_2608_02107.admitsPVertexCover_iff_forall_not_isIsolated`,
  `Papers.arxiv_2608_02107.pVertexCoverNumber_lt_top_iff_forall_not_isIsolated`: complete
  characterization of graphs admitting a $P$-vertex covering.
* `Papers.arxiv_2608_02107.hasPropertyP_or_pVertexCoverNumber_eq_two`,
  `Papers.arxiv_2608_02107.not_hasPropertyP_and_pVertexCoverNumber_eq_two`: sharp dichotomy
  between property $(P)$ and $p(G) = 2$.
* `Papers.arxiv_2608_02107.hasPropertyP_of_isPerfectMatching`,
  `Papers.arxiv_2608_02107.pVertexCoverNumber_eq_one_of_isPerfectMatching`: every finite graph
  with a perfect matching has property $(P)$ (and $p(G) = 1$ when nonempty).
* `Papers.arxiv_2608_02107.twoGeneralizedStar`,
  `Papers.arxiv_2608_02107.exists_nonsingular_isPVertex_center_twoGeneralizedStar`,
  `Papers.arxiv_2608_02107.not_hasPropertyP_twoGeneralizedStar`,
  `Papers.arxiv_2608_02107.pVertexCoverNumber_twoGeneralizedStar`: $2$-generalized stars fail
  property $(P)$ ($p(T) = 2$ for $k \ge 1$) yet admit a non-singular matrix making the center a
  $P$-vertex.
* `Papers.arxiv_2608_02107.completeGraph_fin_four_not_isBipartite`,
  `Papers.arxiv_2608_02107.hasPropertyP_completeGraph_fin_four`,
  `Papers.arxiv_2608_02107.pVertexCoverNumber_completeGraph_fin_four`: non-bipartite benchmark
  on $K_4$.

## Source correspondence

* Section 1, Main Dichotomy Theorem (`final.tex`, lines 247–250):
  `hasPropertyP_or_pVertexCoverNumber_eq_two`, `not_hasPropertyP_and_pVertexCoverNumber_eq_two`.
* Section 1, Observation on Proposition 7.8 of Andelić–da Fonseca–Mamede (`final.tex`,
  lines 256–261): `twoGeneralizedStar`, `twoGeneralizedStar_forall_not_isIsolated`,
  `twoGeneralizedStar_not_exists_isPerfectMatching`,
  `exists_nonsingular_isPVertex_center_twoGeneralizedStar`,
  `not_hasPropertyP_twoGeneralizedStar`, `pVertexCoverNumber_twoGeneralizedStar`.
* Section 2, Coverability equivalence and Theorem 1 (`\label{thm:main}`, `final.tex`,
  lines 512–1124): `admitsPVertexCover_iff_forall_not_isIsolated`,
  `pVertexCoverNumber_lt_top_iff_forall_not_isIsolated`, `matchingMatrix`,
  `exists_contDiffOn_matchingMatrix`, `exists_nonsingular_symmMatrix_of_isMatching`,
  `exists_nonsingular_symmMatrix_covering_unsaturated`, `pVertexCoverNumber_le_two`.
* Section 2, Remark 2 (`final.tex`, lines 1127–1129):
  `pVertexCoverNumber_le_two_of_dominating_matching`.
* Section 1 and Section 2, Corollary 1 (`final.tex`, lines 288–296 and 1134–1157):
  `hasPropertyP_of_isPerfectMatching`, `pVertexCoverNumber_eq_one_of_isPerfectMatching`,
  `completeGraph_fin_four_not_isBipartite`, `completeGraph_fin_four_exists_isPerfectMatching`,
  `hasPropertyP_completeGraph_fin_four`, `pVertexCoverNumber_completeGraph_fin_four`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_02107

open scoped Matrix ContDiff Topology

/-! ### 1. Diagonal-perturbation Jacobian and smooth implicit function engine -/

private theorem principalMinor_compl_singleton_deleteVertex {α : Type*} [Fintype α] [DecidableEq α]
    (B : Matrix α α ℝ) (a : α) (x : {w : α // w ≠ a}) :
    (deleteVertex B a).principalMinor ({x}ᶜ) = (deleteTwoVertices B a x.1).det := by
  rw [Matrix.principalMinor_def]
  let e : ↑(({x} : Finset {w : α // w ≠ a})ᶜ) ≃ {w : α // w ≠ a ∧ w ≠ x.1} :=
    { toFun := fun z ↦ ⟨z.1.1, z.1.2, fun h ↦
        (Finset.mem_compl.mp z.2) (Finset.mem_singleton.mpr (Subtype.ext h))⟩
      invFun := fun u ↦ ⟨⟨u.1, u.2.1⟩, Finset.mem_compl.mpr
        (Finset.notMem_singleton.mpr fun h ↦ u.2.2 (congrArg Subtype.val h))⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hsub :
      (deleteVertex B a).submatrix (Subtype.val : ↑(({x} : Finset _)ᶜ) → _) Subtype.val =
        (deleteTwoVertices B a x.1).submatrix e e := by ext z₁ z₂; simp [e]
  rw [hsub, Matrix.det_submatrix_equiv_self]

private theorem contDiff_finset_sum_real {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) {f : ι → E → ℝ} (hf : ∀ i ∈ s, ContDiff ℝ ⊤ (f i)) :
    ContDiff ℝ ⊤ (fun p ↦ ∑ i ∈ s, f i p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (contDiff_const (c := (0 : ℝ)))
  | insert a s has ih =>
    simp_rw [Finset.sum_insert has]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem contDiff_finset_prod_real {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) {f : ι → E → ℝ} (hf : ∀ i ∈ s, ContDiff ℝ ⊤ (f i)) :
    ContDiff ℝ ⊤ (fun p ↦ ∏ i ∈ s, f i p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (contDiff_const (c := (1 : ℝ)))
  | insert a s has ih =>
    simp_rw [Finset.prod_insert has]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem contDiff_det_of_entries {E α : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype α] [DecidableEq α] {M : E → Matrix α α ℝ}
    (hM : ∀ i j : α, ContDiff ℝ ⊤ (fun p ↦ M p i j)) :
    ContDiff ℝ ⊤ (fun p ↦ (M p).det) := by
  have hfn : (fun p ↦ (M p).det) =
      fun p ↦ ∑ σ : Equiv.Perm α, ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : α, M p (σ i) i := by
    ext p; rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  rw [hfn]
  refine contDiff_finset_sum_real Finset.univ fun σ _ ↦ contDiff_const.mul ?_
  exact contDiff_finset_prod_real Finset.univ fun i _ ↦ hM (σ i) i

private theorem hasFDerivAt_finset_sum_real {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) {f : ι → E → ℝ} {f' : ι → (E →L[ℝ] ℝ)} {x : E}
    (hf : ∀ i ∈ s, HasFDerivAt (f i) (f' i) x) :
    HasFDerivAt (fun y ↦ ∑ i ∈ s, f i y) (∑ i ∈ s, f' i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasFDerivAt_const (0 : ℝ) x
  | insert a s has ih =>
    simp_rw [Finset.sum_insert has]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem hasFDerivAt_det_deleteVertex_diagPerturb {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] (B₀ : Matrix α α ℝ) (ψ : β → α) (y₀ : β → ℝ) (a : α) :
    HasFDerivAt
      (fun y : β → ℝ ↦
        (deleteVertex
          (Matrix.diagonal (fun z : α ↦ ∑ b : β, if ψ b = z then y b - y₀ b else 0) + B₀) a).det)
      (∑ b : β, (if ψ b = a then (0 : ℝ) else (deleteTwoVertices B₀ a (ψ b)).det) •
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : β ↦ ℝ) b)) y₀ := by
  let proj : β → ((β → ℝ) →L[ℝ] ℝ) := fun b ↦
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : β ↦ ℝ) b
  let r : (β → ℝ) → {w : α // w ≠ a} → ℝ :=
    fun y x ↦ ∑ b : β, if ψ b = x.1 then y b - y₀ b else 0
  let g' : {w : α // w ≠ a} → ((β → ℝ) →L[ℝ] ℝ) :=
    fun x ↦ ∑ b : β, if ψ b = x.1 then proj b else 0
  have hr₀ : ∀ x : {w : α // w ≠ a}, r y₀ x = 0 := fun x ↦ by simp [r]
  have hrg : ∀ x : {w : α // w ≠ a}, HasFDerivAt (fun y ↦ r y x) (g' x) y₀ := by
    intro x
    refine hasFDerivAt_finset_sum_real Finset.univ fun b _ ↦ ?_
    by_cases hbx : ψ b = x.1
    · simp only [hbx, ↓reduceIte]; exact (proj b).hasFDerivAt.sub_const (y₀ b)
    · simp only [hbx, ↓reduceIte]; exact hasFDerivAt_const (0 : ℝ) y₀
  have hfn :
      (fun y : β → ℝ ↦
        (deleteVertex
          (Matrix.diagonal (fun z : α ↦ ∑ b : β, if ψ b = z then y b - y₀ b else 0) + B₀) a).det) =
      fun y : β → ℝ ↦
        ∑ S : Finset {w : α // w ≠ a},
          (∏ x ∈ S, r y x) * (deleteVertex B₀ a).principalMinor Sᶜ := by
    ext y
    have hdel :
        deleteVertex
          (Matrix.diagonal (fun z : α ↦ ∑ b : β, if ψ b = z then y b - y₀ b else 0) + B₀) a =
          Matrix.diagonal (r y) + deleteVertex B₀ a := by
      ext x₁ x₂
      by_cases hx : x₁ = x₂
      · subst hx; simp [r]
      · have hval : x₁.1 ≠ x₂.1 := fun h ↦ hx (Subtype.ext h)
        simp [hx, hval]
    rw [hdel, Matrix.det_diagonal_add]
  rw [hfn]
  have hsum := hasFDerivAt_finset_sum_real
    (Finset.univ : Finset (Finset {w : α // w ≠ a}))
    (f := fun S y ↦ (∏ x ∈ S, r y x) * (deleteVertex B₀ a).principalMinor Sᶜ)
    (f' := fun S ↦ ((deleteVertex B₀ a).principalMinor Sᶜ) •
      ∑ x ∈ S, (∏ j ∈ S.erase x, r y₀ j) • g' x)
    fun S _ ↦ (HasFDerivAt.finsetProd (fun x _ ↦ hrg x)).mul_const _
  refine hsum.congr_fderiv ?_
  ext h
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul]
  have hcollapse :
      (∑ S : Finset {w : α // w ≠ a},
        (deleteVertex B₀ a).principalMinor Sᶜ *
          ∑ x ∈ S, (∏ j ∈ S.erase x, r y₀ j) * (g' x h)) =
      ∑ x : {w : α // w ≠ a}, (deleteTwoVertices B₀ a x.1).det * (g' x h) := by
    have hS_eq : ∀ S : Finset {w : α // w ≠ a},
        (deleteVertex B₀ a).principalMinor Sᶜ *
          (∑ x ∈ S, (∏ j ∈ S.erase x, r y₀ j) * (g' x h)) =
        ∑ x : {w : α // w ≠ a},
          if S = {x} then (deleteTwoVertices B₀ a x.1).det * (g' x h) else 0 := by
      intro S
      by_cases hcard : ∃ x₀ : {w : α // w ≠ a}, S = {x₀}
      · obtain ⟨x₀, rfl⟩ := hcard
        rw [Finset.sum_singleton, Finset.erase_singleton, Finset.prod_empty, one_mul,
          principalMinor_compl_singleton_deleteVertex, Fintype.sum_eq_single x₀]
        · simp
        · intro x hx
          have hne : ({x₀} : Finset {w : α // w ≠ a}) ≠ {x} := by simp [hx.symm]
          simp [hne]
      · push Not at hcard
        have hzero_inner : ∑ x ∈ S, (∏ j ∈ S.erase x, r y₀ j) * (g' x h) = 0 := by
          refine Finset.sum_eq_zero fun x hx ↦ ?_
          have hne_emp : (S.erase x).Nonempty := by
            rw [Finset.nonempty_iff_ne_empty]; intro hemp
            have hsub : S ⊆ {x} := fun z hz ↦ by
              by_cases hzx : z = x
              · simp [hzx]
              · exact False.elim ((Finset.eq_empty_iff_forall_notMem.mp hemp z)
                  (Finset.mem_erase.mpr ⟨hzx, hz⟩))
            exact hcard x (Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr hx))
          obtain ⟨j, hj⟩ := hne_emp
          rw [Finset.prod_eq_zero hj (hr₀ j), zero_mul]
        rw [hzero_inner, mul_zero]
        exact (Finset.sum_eq_zero fun x _ ↦ by simp [hcard x]).symm
    simp_rw [hS_eq]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Fintype.sum_eq_single ({x} : Finset {w : α // w ≠ a})]
    · simp
    · intro S hS; simp [hS]
  rw [hcollapse]
  simp only [g', proj, FunLike.coe_sum, Finset.sum_apply]
  have hswap :
      (∑ x : {w : α // w ≠ a},
        (deleteTwoVertices B₀ a x.1).det *
          ∑ b : β, (if ψ b = x.1 then
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : β ↦ ℝ) b else 0) h) =
      ∑ b : β, ∑ x : {w : α // w ≠ a},
        (deleteTwoVertices B₀ a x.1).det * (if ψ b = x.1 then h b else 0) := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hbx : ψ b = x.1 <;> simp [hbx]
  rw [hswap]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  by_cases hba : ψ b = a
  · simp only [hba, ↓reduceIte, zero_mul]
    exact Finset.sum_eq_zero fun x _ ↦ by simp [x.2.symm]
  · simp only [hba, ↓reduceIte]
    rw [Fintype.sum_eq_single ⟨ψ b, hba⟩]
    · simp
    · intro x hx; have hne : ψ b ≠ x.1 := fun hval ↦ hx (Subtype.ext hval.symm); simp [hne]

/-- General smooth Implicit Function Theorem engine for symmetric matrix families with additive
diagonal parameter dependence at `ε = 0` and right-invertible two-vertex minor Jacobian. -/
private theorem exists_implicitCurve_diagPerturb {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (B : ℝ → (β → ℝ) → Matrix α α ℝ)
    (ι ψ : β → α) (y₀ : β → ℝ)
    (hB_smooth : ∀ i j : α, ContDiff ℝ ⊤ (fun p : ℝ × (β → ℝ) ↦ B p.1 p.2 i j))
    (hB_diag : ∀ y : β → ℝ,
      B 0 y = Matrix.diagonal (fun z : α ↦ ∑ b : β, if ψ b = z then y b - y₀ b else 0) + B 0 y₀)
    (hdet₀ : (B 0 y₀).det ≠ 0)
    (hminor₀ : ∀ b : β, (deleteVertex (B 0 y₀) (ι b)).det = 0)
    (hJ_inv : ∃ K : Matrix β β ℝ,
      (Matrix.of fun b₁ b₂ : β ↦
        if ψ b₂ = ι b₁ then (0 : ℝ) else (deleteTwoVertices (B 0 y₀) (ι b₁) (ψ b₂)).det) * K = 1) :
    ∃ (δ : ℝ) (φ : ℝ → (β → ℝ)), 0 < δ ∧ ContDiffOn ℝ ⊤ φ (Set.Ioo (-δ) δ) ∧ φ 0 = y₀ ∧
      ∀ ε ∈ Set.Ioo (-δ) δ,
        (B ε (φ ε)).det ≠ 0 ∧ ∀ b : β, (deleteVertex (B ε (φ ε)) (ι b)).det = 0 := by
  let B₀ := B 0 y₀
  let F : ℝ × (β → ℝ) → (β → ℝ) := fun p b ↦ (deleteVertex (B p.1 p.2) (ι b)).det
  have hF_smooth : ContDiff ℝ ⊤ F := by
    refine contDiff_pi.mpr fun b ↦ ?_
    refine contDiff_det_of_entries
      (M := fun p : ℝ × (β → ℝ) ↦ deleteVertex (B p.1 p.2) (ι b)) fun i j ↦ ?_
    simpa only [deleteVertex_apply] using hB_smooth i.1 j.1
  have hdet_smooth : ContDiff ℝ ⊤ (fun p : ℝ × (β → ℝ) ↦ (B p.1 p.2).det) :=
    contDiff_det_of_entries hB_smooth
  let J : Matrix β β ℝ := Matrix.of fun b₁ b₂ : β ↦
    if ψ b₂ = ι b₁ then (0 : ℝ) else (deleteTwoVertices B₀ (ι b₁) (ψ b₂)).det
  obtain ⟨K, hJK⟩ := hJ_inv
  have hJK' : J * K = 1 := hJK
  have huJ : IsUnit J.det :=
    (left_ne_zero_of_mul_eq_one (by rw [← Matrix.det_mul, hJK', Matrix.det_one])).isUnit
  have hKJ : K * J = 1 := by
    have hK_eq : K = J⁻¹ := by
      calc
        K = J⁻¹ * (J * K) := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul J huJ, Matrix.one_mul]
        _ = J⁻¹ := by rw [hJK', Matrix.mul_one]
    rw [hK_eq, Matrix.nonsing_inv_mul J huJ]
  have hF0 : F (0, y₀) = 0 := funext hminor₀
  have hpart : HasFDerivAt (fun y : β → ℝ ↦ F (0, y))
      ((fderiv ℝ F (0, y₀)).comp (ContinuousLinearMap.inr ℝ ℝ (β → ℝ))) y₀ := by
    have hF_diff : HasFDerivAt F (fderiv ℝ F (0, y₀)) (0, y₀) :=
      (hF_smooth.differentiable (by simp)).differentiableAt.hasFDerivAt
    exact hF_diff.comp y₀ (ContinuousLinearMap.inr ℝ ℝ (β → ℝ)).hasFDerivAt
  let eLin : (β → ℝ) ≃ₗ[ℝ] (β → ℝ) :=
    { toLinearMap := Matrix.toLin' J
      invFun := Matrix.toLin' K
      left_inv := fun v ↦ by simp [Matrix.toLin'_apply, Matrix.mulVec_mulVec, hKJ]
      right_inv := fun v ↦ by simp [Matrix.toLin'_apply, Matrix.mulVec_mulVec, hJK'] }
  let eCLM : (β → ℝ) ≃L[ℝ] (β → ℝ) := eLin.toContinuousLinearEquiv
  have hpart_J : HasFDerivAt (fun y : β → ℝ ↦ F (0, y)) (eCLM : (β → ℝ) →L[ℝ] (β → ℝ)) y₀ := by
    let coordCLM : β → ((β → ℝ) →L[ℝ] ℝ) := fun b₁ ↦
      ∑ b : β, (if ψ b = ι b₁ then (0 : ℝ) else (deleteTwoVertices B₀ (ι b₁) (ψ b)).det) •
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : β ↦ ℝ) b)
    have hpi : HasFDerivAt (fun y : β → ℝ ↦ F (0, y)) (ContinuousLinearMap.pi coordCLM) y₀ := by
      refine hasFDerivAt_pi.mpr fun b₁ ↦ ?_
      have hcoord := hasFDerivAt_det_deleteVertex_diagPerturb B₀ ψ y₀ (ι b₁)
      have hfn_eq : (fun y : β → ℝ ↦ F (0, y) b₁) =
          fun y : β → ℝ ↦
            (deleteVertex
              (Matrix.diagonal (fun z : α ↦ ∑ b : β, if ψ b = z then y b - y₀ b else 0) + B₀)
              (ι b₁)).det := by ext y; dsimp only [F, B₀]; rw [hB_diag y]
      rwa [hfn_eq]
    refine hpi.congr_fderiv ?_
    ext h b₁
    simp only [ContinuousLinearMap.pi_apply, coordCLM, FunLike.coe_sum, Finset.sum_apply,
      FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    change ∑ x : β, _ = (J *ᵥ h) b₁
    simp [J, Matrix.mulVec, dotProduct]
  have hfderiv_eq :
      (fderiv ℝ F (0, y₀)).comp (ContinuousLinearMap.inr ℝ ℝ (β → ℝ)) =
        (eCLM : (β → ℝ) →L[ℝ] (β → ℝ)) := hpart.unique hpart_J
  have hi : ((fderiv ℝ F (0, y₀)).comp (ContinuousLinearMap.inr ℝ ℝ (β → ℝ))).IsInvertible :=
    ⟨eCLM, hfderiv_eq.symm⟩
  have hfOn : ContDiffOn ℝ ⊤ F Set.univ := hF_smooth.contDiffOn
  have hu_mem : ((0 : ℝ), y₀) ∈ (Set.univ : Set (ℝ × (β → ℝ))) := Set.mem_univ _
  have htop_ne : (⊤ : ℕ∞ω) ≠ 0 := by simp
  obtain ⟨U, hU_open, h0U, hφ_U⟩ :=
    hfOn.exists_isOpen_contDiffOn_implicitFunction isOpen_univ hu_mem htop_ne hi
  let cdf : ContDiffAt ℝ ⊤ F (0, y₀) := hfOn.contDiffAt (isOpen_univ.mem_nhds hu_mem)
  let φ : ℝ → (β → ℝ) := cdf.implicitFunction htop_ne hi
  have hφ0 : φ 0 = y₀ := cdf.implicitFunction_apply_self htop_ne hi
  have hev_F : ∀ᶠ ε in 𝓝 (0 : ℝ), F (ε, φ ε) = 0 := by
    filter_upwards [cdf.eventually_apply_implicitFunction htop_ne hi] with ε hε
    exact hε.trans hF0
  have hφ_contAt : ContinuousAt φ 0 :=
    (cdf.contDiffAt_implicitFunction htop_ne hi).continuousAt
  have hdet_contAt : ContinuousAt (fun ε : ℝ ↦ (B ε (φ ε)).det) 0 :=
    hdet_smooth.continuous.continuousAt.comp (continuousAt_id.prodMk hφ_contAt)
  have hev_det : ∀ᶠ ε in 𝓝 (0 : ℝ), (B ε (φ ε)).det ≠ 0 := by
    have h0_ne : (B 0 (φ 0)).det ≠ 0 := by rwa [hφ0]
    exact hdet_contAt.eventually (isOpen_ne.mem_nhds h0_ne)
  have hev_all : ∀ᶠ ε in 𝓝 (0 : ℝ), ε ∈ U ∧ (B ε (φ ε)).det ≠ 0 ∧ F (ε, φ ε) = 0 :=
    Filter.inter_mem (hU_open.mem_nhds h0U) (Filter.inter_mem hev_det hev_F)
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.eventually_nhds_iff.mp hev_all
  have hIoo_sub : ∀ ε ∈ Set.Ioo (-δ) δ, dist ε (0 : ℝ) < δ := fun ε hε ↦ by
    rw [Real.dist_eq, sub_zero, abs_lt]; exact hε
  refine ⟨δ, φ, hδ_pos, hφ_U.mono fun ε hε ↦ (hball (hIoo_sub ε hε)).1, hφ0, fun ε hε ↦ ?_⟩
  obtain ⟨-, hdet_ε, hF_ε⟩ := hball (hIoo_sub ε hε)
  exact ⟨hdet_ε, fun b ↦ congrFun hF_ε b⟩

/-! ### 2. Step 1: Covering the saturated vertices of a matching -/

/-- The parameterized symmetric matrix $A_W(\mathbf{d}, \varepsilon)$ associated to a subgraph `M`
of `G`: diagonal entries are `d ⟨v, hv⟩` on `v ∈ M.verts` and `1` on `v ∉ M.verts`, while
off-diagonal entries are `1` on edges of `M`, `ε` on edges of `G` outside `M`, and `0` on
non-edges of `G`. -/
noncomputable def matchingMatrix {V : Type*} (G : SimpleGraph V) (M : G.Subgraph)
    (d : M.verts → ℝ) (ε : ℝ) : Matrix V V ℝ :=
  Matrix.of fun v z ↦
    let _ : Decidable (v = z) := Classical.propDecidable (v = z)
    if v = z then
      let _ : Decidable (v ∈ M.verts) := Classical.propDecidable (v ∈ M.verts)
      if hv : v ∈ M.verts then d ⟨v, hv⟩ else 1
    else
      let _ : Decidable (M.Adj v z) := Classical.propDecidable (M.Adj v z)
      let _ : Decidable (G.Adj v z) := Classical.propDecidable (G.Adj v z)
      if M.Adj v z then 1 else if G.Adj v z then ε else 0

/-- Unfolding identity for `matchingMatrix`. -/
theorem matchingMatrix_def {V : Type*} (G : SimpleGraph V) (M : G.Subgraph)
    (d : M.verts → ℝ) (ε : ℝ) :
    matchingMatrix G M d ε =
      Matrix.of fun v z ↦
        let _ : Decidable (v = z) := Classical.propDecidable (v = z)
        if v = z then
          let _ : Decidable (v ∈ M.verts) := Classical.propDecidable (v ∈ M.verts)
          if hv : v ∈ M.verts then d ⟨v, hv⟩ else 1
        else
          let _ : Decidable (M.Adj v z) := Classical.propDecidable (M.Adj v z)
          let _ : Decidable (G.Adj v z) := Classical.propDecidable (G.Adj v z)
          if M.Adj v z then 1 else if G.Adj v z then ε else 0 := by rfl

/-- Diagonal entry of `matchingMatrix` at a vertex `v ∈ M.verts`. -/
@[simp, grind =]
theorem matchingMatrix_apply_diag_mem {V : Type*} (G : SimpleGraph V) (M : G.Subgraph)
    (d : M.verts → ℝ) (ε : ℝ) {v : V} (hv : v ∈ M.verts) :
    matchingMatrix G M d ε v v = d ⟨v, hv⟩ := by simp [matchingMatrix_def, hv]

/-- Diagonal entry of `matchingMatrix` at a vertex `v ∉ M.verts`. -/
@[simp, grind =]
theorem matchingMatrix_apply_diag_notMem {V : Type*} (G : SimpleGraph V) (M : G.Subgraph)
    (d : M.verts → ℝ) (ε : ℝ) {v : V} (hv : v ∉ M.verts) :
    matchingMatrix G M d ε v v = 1 := by simp [matchingMatrix_def, hv]

/-- Off-diagonal entry of `matchingMatrix` on an edge of `M`. -/
@[simp, grind =]
theorem matchingMatrix_apply_of_adj_subgraph {V : Type*} (G : SimpleGraph V) (M : G.Subgraph)
    (d : M.verts → ℝ) (ε : ℝ) {v z : V} (h : M.Adj v z) :
    matchingMatrix G M d ε v z = 1 := by simp [matchingMatrix_def, h.ne, h]

/-- Off-diagonal entry of `matchingMatrix` on an edge of `G` not belonging to `M`. -/
theorem matchingMatrix_apply_of_adj_not_adj {V : Type*} (G : SimpleGraph V) (M : G.Subgraph)
    (d : M.verts → ℝ) (ε : ℝ) {v z : V} (hg : G.Adj v z) (hm : ¬ M.Adj v z) :
    matchingMatrix G M d ε v z = ε := by simp [matchingMatrix_def, hg.ne, hg, hm]

/-- Off-diagonal entry of `matchingMatrix` at distinct non-adjacent vertices of `G`. -/
theorem matchingMatrix_apply_of_ne_not_adj {V : Type*} (G : SimpleGraph V) (M : G.Subgraph)
    (d : M.verts → ℝ) (ε : ℝ) {v z : V} (hne : v ≠ z) (hg : ¬ G.Adj v z) :
    matchingMatrix G M d ε v z = 0 := by
  have hm : ¬ M.Adj v z := fun h ↦ hg (M.adj_sub h)
  simp [matchingMatrix_def, hne, hg, hm]

/-- `matchingMatrix G M d ε` is symmetric for every parameter choice `(d, ε)`. -/
theorem isSymm_matchingMatrix {V : Type*} (G : SimpleGraph V) (M : G.Subgraph)
    (d : M.verts → ℝ) (ε : ℝ) :
    (matchingMatrix G M d ε).IsSymm := by
  ext v z; rw [Matrix.transpose_apply]
  by_cases hvz : v = z
  · subst hvz; rfl
  · by_cases hm : M.Adj v z
    · rw [matchingMatrix_apply_of_adj_subgraph G M d ε hm,
        matchingMatrix_apply_of_adj_subgraph G M d ε hm.symm]
    · by_cases hg : G.Adj v z
      · rw [matchingMatrix_apply_of_adj_not_adj G M d ε hg hm,
          matchingMatrix_apply_of_adj_not_adj G M d ε hg.symm (fun h ↦ hm h.symm)]
      · rw [matchingMatrix_apply_of_ne_not_adj G M d ε hvz hg,
          matchingMatrix_apply_of_ne_not_adj G M d ε (Ne.symm hvz) (fun h ↦ hg h.symm)]

/-- Whenever `ε ≠ 0`, `matchingMatrix G M d ε` belongs to `symmMatrixSet G`. -/
theorem matchingMatrix_mem_symmMatrixSet {V : Type*} (G : SimpleGraph V) (M : G.Subgraph)
    (d : M.verts → ℝ) {ε : ℝ} (hε : ε ≠ 0) :
    matchingMatrix G M d ε ∈ symmMatrixSet G := by
  rw [mem_symmMatrixSet_iff_forall_offDiag]
  refine ⟨isSymm_matchingMatrix G M d ε, fun v z hvz ↦ ?_⟩
  by_cases hg : G.Adj v z
  · simp only [hg, iff_true]
    by_cases hm : M.Adj v z
    · rw [matchingMatrix_apply_of_adj_subgraph G M d ε hm]; exact one_ne_zero
    · rw [matchingMatrix_apply_of_adj_not_adj G M d ε hg hm]; exact hε
  · simp only [hg, iff_false, not_not]; exact matchingMatrix_apply_of_ne_not_adj G M d ε hvz hg

private noncomputable def matchingInvolutionFun {V : Type*} {G : SimpleGraph V} {M : G.Subgraph}
    (hM : M.IsMatching) (v : V) : V :=
  let _ : Decidable (v ∈ M.verts) := Classical.propDecidable (v ∈ M.verts)
  if hv : v ∈ M.verts then (hM hv).choose else v

private theorem matchingInvolutionFun_mem {V : Type*} {G : SimpleGraph V} {M : G.Subgraph}
    (hM : M.IsMatching) {v : V} (hv : v ∈ M.verts) :
    matchingInvolutionFun hM v = (hM hv).choose := by simp [matchingInvolutionFun, hv]

private theorem matchingInvolutionFun_notMem {V : Type*} {G : SimpleGraph V} {M : G.Subgraph}
    (hM : M.IsMatching) {v : V} (hv : v ∉ M.verts) :
    matchingInvolutionFun hM v = v := by simp [matchingInvolutionFun, hv]

private theorem matchingInvolutionFun_involutive {V : Type*} {G : SimpleGraph V} {M : G.Subgraph}
    (hM : M.IsMatching) : Function.Involutive (matchingInvolutionFun hM) := by
  intro v; by_cases hv : v ∈ M.verts
  · rw [matchingInvolutionFun_mem hM hv]
    have hadj : M.Adj v (hM hv).choose := (hM hv).choose_spec.1
    have hw : (hM hv).choose ∈ M.verts := M.edge_vert hadj.symm
    rw [matchingInvolutionFun_mem hM hw]; exact ((hM hw).choose_spec.2 v hadj.symm).symm
  · rw [matchingInvolutionFun_notMem hM hv, matchingInvolutionFun_notMem hM hv]

private noncomputable def matchingInvolution {V : Type*} {G : SimpleGraph V} {M : G.Subgraph}
    (hM : M.IsMatching) : Equiv.Perm V :=
  { toFun := matchingInvolutionFun hM, invFun := matchingInvolutionFun hM,
    left_inv := matchingInvolutionFun_involutive hM,
    right_inv := matchingInvolutionFun_involutive hM }

private theorem matchingInvolution_adj {V : Type*} {G : SimpleGraph V} {M : G.Subgraph}
    (hM : M.IsMatching) {v : V} (hv : v ∈ M.verts) :
    M.Adj v (matchingInvolution hM v) := by
  change M.Adj v (matchingInvolutionFun hM v)
  rw [matchingInvolutionFun_mem hM hv]; exact (hM hv).choose_spec.1

private theorem matchingInvolution_mem {V : Type*} {G : SimpleGraph V} {M : G.Subgraph}
    (hM : M.IsMatching) {v : V} (hv : v ∈ M.verts) :
    matchingInvolution hM v ∈ M.verts := M.edge_vert (matchingInvolution_adj hM hv).symm

private theorem matchingInvolution_ne {V : Type*} {G : SimpleGraph V} {M : G.Subgraph}
    (hM : M.IsMatching) {v : V} (hv : v ∈ M.verts) :
    matchingInvolution hM v ≠ v := (matchingInvolution_adj hM hv).ne.symm

private theorem matchingInvolution_self {V : Type*} {G : SimpleGraph V} {M : G.Subgraph}
    (hM : M.IsMatching) (v : V) :
    matchingInvolution hM (matchingInvolution hM v) = v := matchingInvolutionFun_involutive hM v

private theorem matchingMatrix_zero_zero_apply {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {M : G.Subgraph} (hM : M.IsMatching) (v z : V) :
    matchingMatrix G M 0 0 v z = if z = matchingInvolution hM v then 1 else 0 := by
  by_cases hv : v ∈ M.verts
  · by_cases hvz : v = z
    · subst hvz; rw [matchingMatrix_apply_diag_mem G M 0 0 hv]
      simp [(matchingInvolution_ne hM hv).symm]
    · by_cases hm : M.Adj v z
      · rw [matchingMatrix_apply_of_adj_subgraph G M 0 0 hm]
        simp [(hM hv).unique hm (matchingInvolution_adj hM hv)]
      · have hz : z ≠ matchingInvolution hM v := fun h ↦ hm (h ▸ matchingInvolution_adj hM hv)
        simp only [hz, ↓reduceIte]; by_cases hg : G.Adj v z
        · exact matchingMatrix_apply_of_adj_not_adj G M 0 0 hg hm
        · exact matchingMatrix_apply_of_ne_not_adj G M 0 0 hvz hg
  · have hfix : matchingInvolution hM v = v := matchingInvolutionFun_notMem hM hv
    by_cases hvz : v = z
    · subst hvz; rw [matchingMatrix_apply_diag_notMem G M 0 0 hv, hfix]; simp
    · have hm : ¬ M.Adj v z := fun h ↦ hv (M.edge_vert h)
      rw [hfix]; simp only [Ne.symm hvz, ↓reduceIte]; by_cases hg : G.Adj v z
      · exact matchingMatrix_apply_of_adj_not_adj G M 0 0 hg hm
      · exact matchingMatrix_apply_of_ne_not_adj G M 0 0 hvz hg

private theorem det_matchingMatrix_zero_zero_ne_zero {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {M : G.Subgraph} (hM : M.IsMatching) :
    (matchingMatrix G M 0 0).det ≠ 0 := by
  have hdet := Matrix.det_of_forall_ne_eq_zero (matchingMatrix G M 0 0) (matchingInvolution hM)
    fun i j hij ↦ by rw [matchingMatrix_zero_zero_apply hM]; simp [hij]
  have hdiag : ∀ i : V, matchingMatrix G M 0 0 i (matchingInvolution hM i) = 1 := fun i ↦ by
    rw [matchingMatrix_zero_zero_apply hM]; simp
  rw [hdet]; simp only [hdiag, Finset.prod_const_one, mul_one]
  exact Int.cast_ne_zero.mpr (Units.ne_zero _)

private theorem det_deleteVertex_matchingMatrix_zero_zero {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {M : G.Subgraph} (hM : M.IsMatching) {v : V} (hv : v ∈ M.verts) :
    (deleteVertex (matchingMatrix G M 0 0) v).det = 0 := by
  refine Matrix.det_eq_zero_of_row_eq_zero ⟨matchingInvolution hM v, matchingInvolution_ne hM hv⟩
    fun z ↦ ?_
  rw [deleteVertex_apply, matchingMatrix_zero_zero_apply hM, matchingInvolution_self hM v]
  simp [z.2]

private theorem det_deleteTwoVertices_matchingMatrix_zero_zero_of_ne {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} {M : G.Subgraph} (hM : M.IsMatching)
    {v z : V} (hv : v ∈ M.verts) (hz : z ≠ matchingInvolution hM v) :
    (deleteTwoVertices (matchingMatrix G M 0 0) v z).det = 0 := by
  refine Matrix.det_eq_zero_of_row_eq_zero
    ⟨matchingInvolution hM v, matchingInvolution_ne hM hv, hz.symm⟩ fun u ↦ ?_
  rw [deleteTwoVertices_apply, matchingMatrix_zero_zero_apply hM, matchingInvolution_self hM v]
  simp [u.2.1]

private theorem det_deleteTwoVertices_matchingMatrix_zero_zero_sq {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} {M : G.Subgraph} (hM : M.IsMatching) (v : V) :
    ((deleteTwoVertices (matchingMatrix G M 0 0) v (matchingInvolution hM v)).det) ^ 2 = 1 := by
  let S := {k : V // k ≠ v ∧ k ≠ matchingInvolution hM v}
  have hmem_S : ∀ u : S, matchingInvolution hM u.1 ≠ v ∧
      matchingInvolution hM u.1 ≠ matchingInvolution hM v := fun u ↦
    ⟨fun h ↦ u.2.2 ((matchingInvolution_self hM u.1).symm.trans
        (congrArg (matchingInvolution hM) h)),
     fun h ↦ u.2.1 ((matchingInvolution hM).injective h)⟩
  let σ' : Equiv.Perm S :=
    { toFun := fun u ↦ ⟨matchingInvolution hM u.1, hmem_S u⟩
      invFun := fun u ↦ ⟨matchingInvolution hM u.1, hmem_S u⟩
      left_inv := fun u ↦ Subtype.ext (matchingInvolution_self hM u.1)
      right_inv := fun u ↦ Subtype.ext (matchingInvolution_self hM u.1) }
  have hdet := Matrix.det_of_forall_ne_eq_zero
    (deleteTwoVertices (matchingMatrix G M 0 0) v (matchingInvolution hM v)) σ' fun i j hij ↦ by
      rw [deleteTwoVertices_apply, matchingMatrix_zero_zero_apply hM]
      have hne : j.1 ≠ matchingInvolution hM i.1 := fun h ↦ hij (Subtype.ext h)
      simp [hne]
  have hdiag : ∀ i : S,
      deleteTwoVertices (matchingMatrix G M 0 0) v (matchingInvolution hM v) i (σ' i) = 1 :=
    fun i ↦ by rw [deleteTwoVertices_apply, matchingMatrix_zero_zero_apply hM]; simp [σ']
  rw [hdet]; simp only [hdiag, Finset.prod_const_one, mul_one]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ') with hsign | hsign <;> simp [hsign]

/-- **Smooth implicit curve for matching perturbations**: for any matching `M` of a finite graph
`G`, there exist `δ > 0` and a smooth curve `φ : ℝ → (M.verts → ℝ)` on `(-δ, δ)` with `φ 0 = 0`
such that `matchingMatrix G M (φ ε) ε` is non-singular and has vanishing vertex-deleted minor at
every `v ∈ M.verts` throughout `(-δ, δ)`. -/
theorem exists_contDiffOn_matchingMatrix {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {M : G.Subgraph} [Fintype M.verts] (hM : M.IsMatching) :
    ∃ (δ : ℝ) (φ : ℝ → (M.verts → ℝ)), 0 < δ ∧ ContDiffOn ℝ ⊤ φ (Set.Ioo (-δ) δ) ∧ φ 0 = 0 ∧
      ∀ ε ∈ Set.Ioo (-δ) δ,
        (matchingMatrix G M (φ ε) ε).det ≠ 0 ∧
          ∀ v : M.verts, (deleteVertex (matchingMatrix G M (φ ε) ε) v.1).det = 0 := by
  classical
  let B : ℝ → (M.verts → ℝ) → Matrix V V ℝ := fun ε d ↦ matchingMatrix G M d ε
  have hB_smooth : ∀ i j : V, ContDiff ℝ ⊤ (fun p : ℝ × (M.verts → ℝ) ↦ B p.1 p.2 i j) := by
    intro i j; by_cases hij : i = j
    · subst hij; by_cases hi : i ∈ M.verts
      · have hfn : (fun p : ℝ × (M.verts → ℝ) ↦ B p.1 p.2 i i) = fun p ↦ p.2 ⟨i, hi⟩ := by
          ext p; simp [B, hi]
        rw [hfn]
        exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : M.verts ↦ ℝ) ⟨i, hi⟩).comp
          (ContinuousLinearMap.snd ℝ ℝ (M.verts → ℝ))).contDiff
      · have hfn : (fun p : ℝ × (M.verts → ℝ) ↦ B p.1 p.2 i i) = fun _ ↦ 1 := by ext p; simp [B, hi]
        rw [hfn]; exact contDiff_const
    · by_cases hm : M.Adj i j
      · have hfn : (fun p : ℝ × (M.verts → ℝ) ↦ B p.1 p.2 i j) = fun _ ↦ 1 := by
          ext p; exact matchingMatrix_apply_of_adj_subgraph G M p.2 p.1 hm
        rw [hfn]; exact contDiff_const
      · by_cases hg : G.Adj i j
        · have hfn : (fun p : ℝ × (M.verts → ℝ) ↦ B p.1 p.2 i j) = fun p ↦ p.1 := by
            ext p; exact matchingMatrix_apply_of_adj_not_adj G M p.2 p.1 hg hm
          rw [hfn]; exact contDiff_fst
        · have hfn : (fun p : ℝ × (M.verts → ℝ) ↦ B p.1 p.2 i j) = fun _ ↦ 0 := by
            ext p; exact matchingMatrix_apply_of_ne_not_adj G M p.2 p.1 hij hg
          rw [hfn]; exact contDiff_const
  have hB_diag : ∀ d : M.verts → ℝ,
      B 0 d = Matrix.diagonal (fun z : V ↦
        ∑ b : M.verts, if b.1 = z then d b - (0 : M.verts → ℝ) b else 0) + B 0 0 := by
    intro d; ext i j; by_cases hij : i = j
    · subst hij; by_cases hi : i ∈ M.verts
      · rw [Matrix.add_apply, Matrix.diagonal_apply_eq,
          Fintype.sum_eq_single (⟨i, hi⟩ : M.verts)]
        · simp [B, hi]
        · intro b hb; have hne : b.1 ≠ i := fun h ↦ hb (Subtype.ext h); simp [hne]
      · rw [Matrix.add_apply, Matrix.diagonal_apply_eq]
        have hsum : (∑ b : M.verts, if b.1 = i then d b - (0 : M.verts → ℝ) b else 0) = 0 :=
          Finset.sum_eq_zero fun b _ ↦ by have hne : b.1 ≠ i := fun h ↦ hi (h ▸ b.2); simp [hne]
        rw [hsum, zero_add]; simp [B, hi]
    · simp only [Matrix.add_apply, Matrix.diagonal_apply_ne _ hij, zero_add, B]
      by_cases hm : M.Adj i j
      · simp [hm]
      · by_cases hg : G.Adj i j
        · rw [matchingMatrix_apply_of_adj_not_adj G M d 0 hg hm,
            matchingMatrix_apply_of_adj_not_adj G M 0 0 hg hm]
        · rw [matchingMatrix_apply_of_ne_not_adj G M d 0 hij hg,
            matchingMatrix_apply_of_ne_not_adj G M 0 0 hij hg]
  let J : Matrix M.verts M.verts ℝ := Matrix.of fun b₁ b₂ ↦
    if b₂.1 = b₁.1 then 0 else (deleteTwoVertices (B 0 0) b₁.1 b₂.1).det
  have hJJ : J * J = 1 := by
    ext b₁ b₂; rw [Matrix.mul_apply]
    let w₁ : M.verts := ⟨matchingInvolution hM b₁.1, matchingInvolution_mem hM b₁.2⟩
    rw [Fintype.sum_eq_single w₁]
    · have hw₁_ne : w₁.1 ≠ b₁.1 := matchingInvolution_ne hM b₁.2
      by_cases hb : b₁ = b₂
      · subst hb
        simp only [J, Matrix.of_apply, hw₁_ne, hw₁_ne.symm, ↓reduceIte, Matrix.one_apply_eq]
        rw [deleteTwoVertices_comm_det (B 0 0) w₁.1 b₁.1, ← sq]
        exact det_deleteTwoVertices_matchingMatrix_zero_zero_sq hM b₁.1
      · have hbw : b₂.1 ≠ matchingInvolution hM w₁.1 := by
          rw [matchingInvolution_self hM]; exact fun h ↦ hb (Subtype.ext h.symm)
        simp only [J, Matrix.of_apply, hw₁_ne, ↓reduceIte, Matrix.one_apply_ne hb]
        by_cases hbw' : b₂.1 = w₁.1
        · simp [hbw']
        · simp only [hbw', ↓reduceIte]
          rw [det_deleteTwoVertices_matchingMatrix_zero_zero_of_ne hM w₁.2 hbw, mul_zero]
    · intro b hb
      have hb_val : b.1 ≠ matchingInvolution hM b₁.1 := fun h ↦ hb (Subtype.ext h)
      simp only [J, Matrix.of_apply]
      by_cases hbb₁ : b.1 = b₁.1
      · simp [hbb₁]
      · simp only [hbb₁, ↓reduceIte]
        rw [det_deleteTwoVertices_matchingMatrix_zero_zero_of_ne hM b₁.2 hb_val, zero_mul]
  exact exists_implicitCurve_diagPerturb B Subtype.val Subtype.val 0 hB_smooth hB_diag
    (det_matchingMatrix_zero_zero_ne_zero hM)
    (fun v ↦ det_deleteVertex_matchingMatrix_zero_zero hM v.2) ⟨J, hJJ⟩

/-- For any matching `M` of a finite graph `G`, there exists a non-singular symmetric matrix
`A ∈ symmMatrixSet G` such that every vertex saturated by `M` is a $P$-vertex of `A`. -/
theorem exists_nonsingular_symmMatrix_of_isMatching {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {M : G.Subgraph} (hM : M.IsMatching) :
    ∃ A ∈ symmMatrixSet G, A.det ≠ 0 ∧ ∀ v ∈ M.verts, IsPVertex A v := by
  let _ : Fintype M.verts := Fintype.ofFinite M.verts
  obtain ⟨δ, φ, hδ_pos, -, -, hcurve⟩ := exists_contDiffOn_matchingMatrix hM
  let ε : ℝ := δ / 2
  have hε_mem : ε ∈ Set.Ioo (-δ) δ := ⟨by dsimp [ε]; linarith, by dsimp [ε]; linarith⟩
  have hε_ne : ε ≠ 0 := by dsimp [ε]; linarith
  obtain ⟨hdet, hminors⟩ := hcurve ε hε_mem
  have hmem : matchingMatrix G M (φ ε) ε ∈ symmMatrixSet G :=
    matchingMatrix_mem_symmMatrixSet G M (φ ε) hε_ne
  refine ⟨matchingMatrix G M (φ ε) ε, hmem, hdet, fun v hv ↦ ?_⟩
  rw [isPVertex_iff_det_deleteVertex_eq_zero (mem_symmMatrixSet_iff.mp hmem).1 hdet]
  exact hminors ⟨v, hv⟩

/-! ### 3. Step 2: Covering unsaturated vertices via star decompositions -/

section StarStep

private def starDeg {V : Type*} {S : Set V} [Fintype {u : V // u ∉ S}]
    [DecidableEq {v : V // v ∈ S}] (f : {u : V // u ∉ S} → {v : V // v ∈ S})
    (w : {v : V // v ∈ S}) : ℕ :=
  Fintype.card {u : {u : V // u ∉ S} // f u = w}

private theorem card_star_filter_erase_one {V : Type*} {S : Set V}
    [Fintype {u : V // u ∉ S}] [DecidableEq {v : V // v ∈ S}]
    (f : {u : V // u ∉ S} → {v : V // v ∈ S}) (Q : V → Prop) [DecidablePred Q]
    (u₀ : {u : V // u ∉ S}) {w : {v : V // v ∈ S}} (hfw : f u₀ = w)
    (hQ : ∀ u : {u : V // u ∉ S}, f u = w → (Q u.1 ↔ u ≠ u₀)) :
    Fintype.card {u : {u : V // u ∉ S} // Q u.1 ∧ f u = w} + 1 = starDeg f w := by
  classical
  dsimp only [starDeg]; rw [Fintype.card_subtype, Fintype.card_subtype]
  let T : Finset {u : V // u ∉ S} := Finset.univ.filter fun u ↦ f u = w
  have hu₀ : u₀ ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfw⟩
  have hfilt : (Finset.univ.filter fun u : {u : V // u ∉ S} ↦ Q u.1 ∧ f u = w) = T.erase u₀ := by
    ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, T]
    exact ⟨fun ⟨hqu, hfu⟩ ↦ ⟨(hQ u hfu).mp hqu, hfu⟩,
      fun ⟨hne, hfu⟩ ↦ ⟨(hQ u hfu).mpr hne, hfu⟩⟩
  rw [hfilt, Finset.card_erase_add_one hu₀]

private theorem card_star_filter_erase_two {V : Type*} {S : Set V}
    [Fintype {u : V // u ∉ S}] [DecidableEq {v : V // v ∈ S}]
    (f : {u : V // u ∉ S} → {v : V // v ∈ S}) (Q : V → Prop) [DecidablePred Q]
    (u₀ v₀ : {u : V // u ∉ S}) (huv : u₀ ≠ v₀) {w : {v : V // v ∈ S}}
    (hfu : f u₀ = w) (hfv : f v₀ = w)
    (hQ : ∀ u : {u : V // u ∉ S}, f u = w → (Q u.1 ↔ u ≠ u₀ ∧ u ≠ v₀)) :
    Fintype.card {u : {u : V // u ∉ S} // Q u.1 ∧ f u = w} + 2 = starDeg f w := by
  classical
  dsimp only [starDeg]; rw [Fintype.card_subtype, Fintype.card_subtype]
  let T : Finset {u : V // u ∉ S} := Finset.univ.filter fun u ↦ f u = w
  have hv₀ : v₀ ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfv⟩
  have hu₀ : u₀ ∈ T.erase v₀ :=
    Finset.mem_erase.mpr ⟨huv, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfu⟩⟩
  have hfilt : (Finset.univ.filter fun u : {u : V // u ∉ S} ↦ Q u.1 ∧ f u = w) =
      (T.erase v₀).erase u₀ := by
    ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, T]
    exact ⟨fun ⟨hqu, hf⟩ ↦ ⟨(hQ u hf).mp hqu |>.1, (hQ u hf).mp hqu |>.2, hf⟩,
      fun ⟨hu, hv, hf⟩ ↦ ⟨(hQ u hf).mpr ⟨hu, hv⟩, hf⟩⟩
  have h1 := Finset.card_erase_add_one hu₀
  have h2 := Finset.card_erase_add_one hv₀
  rw [hfilt]; lia

private def starEdge {V : Type*} {S : Set V}
    (f : {u : V // u ∉ S} → {v : V // v ∈ S}) (v z : V) : Prop :=
  (∃ hv : v ∉ S, (f ⟨v, hv⟩).1 = z) ∨ (∃ hz : z ∉ S, (f ⟨z, hz⟩).1 = v)

private theorem starEdge_symm {V : Type*} {S : Set V}
    {f : {u : V // u ∉ S} → {v : V // v ∈ S}} {v z : V} :
    starEdge f v z ↔ starEdge f z v := or_comm

private theorem starEdge_adj {V : Type*} {G : SimpleGraph V} {S : Set V}
    {f : {u : V // u ∉ S} → {v : V // v ∈ S}}
    (hf : ∀ u : {u : V // u ∉ S}, G.Adj u.1 (f u).1) {v z : V} (h : starEdge f v z) :
    G.Adj v z := by
  rcases h with ⟨hv, rfl⟩ | ⟨hz, rfl⟩
  · exact hf ⟨v, hv⟩
  · exact (hf ⟨z, hz⟩).symm

private def starDiagMap {V : Type*} {S : Set V} [Fintype {u : V // u ∉ S}]
    [DecidableEq {v : V // v ∈ S}] (f : {u : V // u ∉ S} → {v : V // v ∈ S})
    (u : {u : V // u ∉ S}) : V :=
  if starDeg f (f u) = 1 then (f u).1 else u.1

private theorem starDiagMap_mem_iff {V : Type*} {S : Set V} [Fintype {u : V // u ∉ S}]
    [DecidableEq {v : V // v ∈ S}] (f : {u : V // u ∉ S} → {v : V // v ∈ S})
    (u : {u : V // u ∉ S}) :
    starDiagMap f u ∈ S ↔ starDeg f (f u) = 1 := by
  dsimp only [starDiagMap]; split_ifs with h <;> simp [(f u).2, u.2, h]

private noncomputable def starBaseMatrix {V : Type*} {S : Set V} [Fintype {u : V // u ∉ S}]
    [DecidableEq {v : V // v ∈ S}] (f : {u : V // u ∉ S} → {v : V // v ∈ S}) : Matrix V V ℝ :=
  Matrix.of fun v z ↦
    let _ : Decidable (v = z) := Classical.propDecidable (v = z)
    if v = z then
      let _ : Decidable (v ∈ S) := Classical.propDecidable (v ∈ S)
      if hv : v ∈ S then
        if starDeg f ⟨v, hv⟩ = 0 then 1 else (starDeg f ⟨v, hv⟩ : ℝ) - 1
      else 1
    else
      let _ : Decidable (starEdge f v z) := Classical.propDecidable (starEdge f v z)
      if starEdge f v z then 1 else 0

private theorem det_submatrix_starBaseMatrix {V : Type*} [Fintype V] [DecidableEq V]
    {S : Set V} [DecidablePred (· ∈ S)] (f : {u : V // u ∉ S} → {v : V // v ∈ S})
    (Q : V → Prop) [DecidablePred Q] :
    ((starBaseMatrix f).submatrix (Subtype.val : {v : V // Q v} → V) Subtype.val).det =
      ∏ w : {w : {v : V // v ∈ S} // Q w.1},
        ((if starDeg f w.1 = 0 then (1 : ℝ) else (starDeg f w.1 : ℝ) - 1) -
          (Fintype.card {u : {u : V // u ∉ S} // Q u.1 ∧ f u = w.1} : ℝ)) := by
  let WQ := {w : {v : V // v ∈ S} // Q w.1}
  let UQ := {u : {u : V // u ∉ S} // Q u.1}
  let e : WQ ⊕ UQ ≃ {v : V // Q v} :=
    { toFun := Sum.elim (fun w ↦ ⟨w.1.1, w.2⟩) (fun u ↦ ⟨u.1.1, u.2⟩)
      invFun := fun v ↦ if hv : v.1 ∈ S then Sum.inl ⟨⟨v.1, hv⟩, v.2⟩
        else Sum.inr ⟨⟨v.1, hv⟩, v.2⟩
      left_inv := fun x ↦ by
        rcases x with ⟨w, hw⟩ | ⟨u, hu⟩
        · simp [w.2]
        · simp [u.2]
      right_inv := fun v ↦ by by_cases hv : v.1 ∈ S <;> simp [hv] }
  let dW : WQ → ℝ := fun w ↦ if starDeg f w.1 = 0 then 1 else (starDeg f w.1 : ℝ) - 1
  let B : Matrix WQ UQ ℝ := Matrix.of fun w u ↦ if f u.1 = w.1 then 1 else 0
  have hreind :
      (((starBaseMatrix f).submatrix (Subtype.val : {v : V // Q v} → V) Subtype.val).submatrix
        e e) = Matrix.fromBlocks (Matrix.diagonal dW) B Bᵀ (1 : Matrix UQ UQ ℝ) := by
    ext (w₁ | u₁) (w₂ | u₂)
    · by_cases hw : w₁ = w₂
      · subst hw; simp [e, starBaseMatrix, w₁.1.2, dW]
      · have hval : w₁.1.1 ≠ w₂.1.1 := fun h ↦ hw (Subtype.ext (Subtype.ext h))
        have hno : ¬ starEdge f w₁.1.1 w₂.1.1 := fun h ↦ h.elim (·.1 w₁.1.2) (·.1 w₂.1.2)
        simp [e, starBaseMatrix, hw, hval, hno]
    · have hval : w₁.1.1 ≠ u₂.1.1 := fun h ↦ u₂.1.2 (h ▸ w₁.1.2)
      have hedge : starEdge f w₁.1.1 u₂.1.1 ↔ f u₂.1 = w₁.1 :=
        ⟨fun h ↦ h.elim (fun hw ↦ (hw.1 w₁.1.2).elim) (fun hu ↦ Subtype.ext hu.2),
         fun h ↦ Or.inr ⟨u₂.1.2, congrArg Subtype.val h⟩⟩
      simp [e, starBaseMatrix, hval, hedge, B]
    · have hval : u₁.1.1 ≠ w₂.1.1 := fun h ↦ u₁.1.2 (h.symm ▸ w₂.1.2)
      have hedge : starEdge f u₁.1.1 w₂.1.1 ↔ f u₁.1 = w₂.1 :=
        ⟨fun h ↦ h.elim (fun hu ↦ Subtype.ext hu.2) (fun hw ↦ (hw.1 w₂.1.2).elim),
         fun h ↦ Or.inl ⟨u₁.1.2, congrArg Subtype.val h⟩⟩
      simp [e, starBaseMatrix, hval, hedge, B]
    · by_cases hu : u₁ = u₂
      · subst hu; simp [e, starBaseMatrix, u₁.1.2]
      · have hval : u₁.1.1 ≠ u₂.1.1 := fun h ↦ hu (Subtype.ext (Subtype.ext h))
        have hno : ¬ starEdge f u₁.1.1 u₂.1.1 := fun h ↦ h.elim
          (fun ⟨hu₁', he⟩ ↦ u₂.1.2 (he ▸ (f ⟨u₁.1.1, hu₁'⟩).2))
          (fun ⟨hu₂', he⟩ ↦ u₁.1.2 (he ▸ (f ⟨u₂.1.1, hu₂'⟩).2))
        simp [e, starBaseMatrix, hu, hval, hno]
  rw [← Matrix.det_submatrix_equiv_self e, hreind, Matrix.det_fromBlocks_one₂₂]
  have hschur : Matrix.diagonal dW - B * Bᵀ = Matrix.diagonal fun w : WQ ↦
      dW w - (Fintype.card {u : {u : V // u ∉ S} // Q u.1 ∧ f u = w.1} : ℝ) := by
    ext w₁ w₂; by_cases hw : w₁ = w₂
    · subst hw
      simp only [Matrix.sub_apply, Matrix.diagonal_apply_eq, Matrix.mul_apply,
        Matrix.transpose_apply, B, Matrix.of_apply]
      congr 1
      have hmul : (∑ u : UQ, (if f u.1 = w₁.1 then (1 : ℝ) else 0) *
          (if f u.1 = w₁.1 then 1 else 0)) = ∑ u : UQ, if f u.1 = w₁.1 then (1 : ℝ) else 0 :=
        Finset.sum_congr rfl fun u _ ↦ by by_cases h : f u.1 = w₁.1 <;> simp [h]
      have hcard_eq : (∑ u : UQ, if f u.1 = w₁.1 then (1 : ℝ) else 0) =
          (Fintype.card {u : UQ // f u.1 = w₁.1} : ℝ) := by rw [Fintype.card_subtype]; simp
      rw [hmul, hcard_eq]; congr 1
      exact Fintype.card_congr ⟨fun x ↦ ⟨x.1.1, x.1.2, x.2⟩,
        fun y ↦ ⟨⟨y.1, y.2.1⟩, y.2.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    · have hw_val : w₁.1 ≠ w₂.1 := fun h ↦ hw (Subtype.ext h)
      simp only [Matrix.sub_apply, Matrix.diagonal_apply_ne _ hw, Matrix.mul_apply,
        Matrix.transpose_apply, B, Matrix.of_apply, zero_sub, neg_eq_zero]
      refine Finset.sum_eq_zero fun u _ ↦ ?_
      split_ifs with h₁ h₂
      · exact False.elim (hw_val (h₁.symm.trans h₂))
      · ring
      · ring
      · ring
  rw [hschur, Matrix.det_diagonal]

private theorem det_starBaseMatrix_eq_prod {V : Type*} [Fintype V] [DecidableEq V]
    {S : Set V} [DecidablePred (· ∈ S)] (f : {u : V // u ∉ S} → {v : V // v ∈ S}) :
    (starBaseMatrix f).det = ∏ w : {v : V // v ∈ S}, if starDeg f w = 0 then (1 : ℝ) else -1 := by
  let eTop : {v : V // True} ≃ V := Equiv.subtypeUnivEquiv fun _ ↦ trivial
  rw [← Matrix.det_submatrix_equiv_self eTop (starBaseMatrix f)]
  change ((starBaseMatrix f).submatrix (Subtype.val : {v : V // True} → V) Subtype.val).det = _
  rw [det_submatrix_starBaseMatrix f (fun _ ↦ True)]
  refine Fintype.prod_equiv (Equiv.subtypeUnivEquiv fun _ ↦ trivial) _ _ fun w ↦ ?_
  have hcard : Fintype.card {u : {u : V // u ∉ S} // True ∧ f u = w.1} = starDeg f w.1 :=
    Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ ⟨And.right, fun h ↦ ⟨trivial, h⟩⟩)
  rw [hcard]; by_cases h0 : starDeg f w.1 = 0 <;> simp [h0]

private theorem det_starBaseMatrix_sq {V : Type*} [Fintype V] [DecidableEq V]
    {S : Set V} [DecidablePred (· ∈ S)] (f : {u : V // u ∉ S} → {v : V // v ∈ S}) :
    (starBaseMatrix f).det ^ 2 = 1 := by
  rw [det_starBaseMatrix_eq_prod, ← Finset.prod_pow]
  exact Finset.prod_eq_one fun w _ ↦ by by_cases h0 : starDeg f w = 0 <;> simp [h0]

private theorem det_deleteVertex_starBaseMatrix {V : Type*} [Fintype V] [DecidableEq V]
    {S : Set V} [DecidablePred (· ∈ S)] (f : {u : V // u ∉ S} → {v : V // v ∈ S})
    (u₀ : {u : V // u ∉ S}) :
    (deleteVertex (starBaseMatrix f) u₀.1).det = 0 := by
  rw [deleteVertex_def, det_submatrix_starBaseMatrix f (· ≠ u₀.1)]
  let w₀ : {w : {v : V // v ∈ S} // w.1 ≠ u₀.1} := ⟨f u₀, fun h ↦ u₀.2 (h ▸ (f u₀).2)⟩
  refine Finset.prod_eq_zero (Finset.mem_univ w₀) ?_
  have hcard := card_star_filter_erase_one f (· ≠ u₀.1) u₀ (w := w₀.1) rfl fun u _ ↦
    ⟨fun h heq ↦ h (congrArg Subtype.val heq), fun h heq ↦ h (Subtype.ext heq)⟩
  have hne0 : starDeg f w₀.1 ≠ 0 := by lia
  have hcast : (Fintype.card {u : {u : V // u ∉ S} // u.1 ≠ u₀.1 ∧ f u = w₀.1} : ℝ) =
      (starDeg f w₀.1 : ℝ) - 1 := by
    have hnat : (Fintype.card {u : {u : V // u ∉ S} // u.1 ≠ u₀.1 ∧ f u = w₀.1} : ℝ) + 1 =
        (starDeg f w₀.1 : ℝ) := by exact_mod_cast hcard
    linarith
  simp [hne0, hcast]

private theorem det_deleteTwoVertices_starBaseMatrix {V : Type*} [Fintype V] [DecidableEq V]
    {S : Set V} [DecidablePred (· ∈ S)] (f : {u : V // u ∉ S} → {v : V // v ∈ S})
    (u₀ v₀ : {u : V // u ∉ S}) (hne : starDiagMap f v₀ ≠ u₀.1) :
    (deleteTwoVertices (starBaseMatrix f) u₀.1 (starDiagMap f v₀)).det =
      if f u₀ = f v₀ then -(starBaseMatrix f).det else 0 := by
  let Q : V → Prop := fun x ↦ x ≠ u₀.1 ∧ x ≠ starDiagMap f v₀
  rw [deleteTwoVertices_def, det_submatrix_starBaseMatrix f Q]
  by_cases hf_eq : f u₀ = f v₀
  · simp only [hf_eq, ↓reduceIte]
    by_cases hdeg1 : starDeg f (f u₀) = 1
    · have hψ : starDiagMap f v₀ = (f u₀).1 := by simp [starDiagMap, ← hf_eq, hdeg1]
      have hfactor : ∀ w : {w : {v : V // v ∈ S} // Q w.1},
          ((if starDeg f w.1 = 0 then (1 : ℝ) else (starDeg f w.1 : ℝ) - 1) -
            (Fintype.card {u : {u : V // u ∉ S} // Q u.1 ∧ f u = w.1} : ℝ)) =
            if starDeg f w.1 = 0 then 1 else -1 := fun w ↦ by
        have hw_ne : w.1 ≠ f u₀ := fun h ↦ w.2.2 ((congrArg Subtype.val h).trans hψ.symm)
        have hcard : Fintype.card {u : {u : V // u ∉ S} // Q u.1 ∧ f u = w.1} = starDeg f w.1 :=
          Fintype.card_congr ⟨fun x ↦ ⟨x.1, x.2.2⟩,
            fun y ↦ ⟨y.1, ⟨fun hu ↦ hw_ne (by rw [← y.2, Subtype.ext hu]),
              fun hψu ↦ y.1.2 (by rw [hψu, hψ]; exact (f u₀).2)⟩, y.2⟩,
            fun _ ↦ rfl, fun _ ↦ rfl⟩
        rw [hcard]; by_cases h0 : starDeg f w.1 = 0 <;> simp [h0]
      simp_rw [hfactor]; rw [det_starBaseMatrix_eq_prod]
      have hmem_iff : ∀ w : {v : V // v ∈ S}, w ∈ Finset.univ.erase (f u₀) ↔ Q w.1 := fun w ↦ by
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, Q]
        exact ⟨fun hw ↦ ⟨fun h ↦ u₀.2 (h ▸ w.2), fun h ↦ hw (Subtype.ext (h.trans hψ))⟩,
          fun ⟨_, h⟩ hw ↦ h ((congrArg Subtype.val hw).trans hψ.symm)⟩
      rw [← Finset.prod_subtype (Finset.univ.erase (f u₀)) hmem_iff
          (fun w ↦ if starDeg f w = 0 then (1 : ℝ) else -1),
        ← Finset.mul_prod_erase Finset.univ
          (fun w : {v : V // v ∈ S} ↦ if starDeg f w = 0 then (1 : ℝ) else -1)
          (Finset.mem_univ (f u₀))]
      have hne0 : starDeg f (f u₀) ≠ 0 := by lia
      simp [hne0]
    · have hψ : starDiagMap f v₀ = v₀.1 := by simp [starDiagMap, ← hf_eq, hdeg1]
      have huv_ne : u₀ ≠ v₀ := fun h ↦ hne (by rw [hψ, h])
      let eAll : {w : {v : V // v ∈ S} // Q w.1} ≃ {v : V // v ∈ S} :=
        ⟨Subtype.val, fun w ↦ ⟨w, fun h ↦ u₀.2 (h ▸ w.2),
            fun h ↦ v₀.2 (by rw [← hψ, ← h]; exact w.2)⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
      rw [Fintype.prod_equiv eAll _
        (fun w : {v : V // v ∈ S} ↦
          if w = f u₀ then (1 : ℝ) else if starDeg f w = 0 then 1 else -1) ?_]
      · rw [det_starBaseMatrix_eq_prod,
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (f u₀)),
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (f u₀))]
        have hne0 : starDeg f (f u₀) ≠ 0 :=
          Nat.pos_iff_ne_zero.mp (Fintype.card_pos_iff.mpr ⟨⟨u₀, rfl⟩⟩)
        have hrest : (∏ x ∈ Finset.univ.erase (f u₀),
            if x = f u₀ then (1 : ℝ) else if starDeg f x = 0 then 1 else -1) =
          ∏ x ∈ Finset.univ.erase (f u₀), if starDeg f x = 0 then (1 : ℝ) else -1 :=
          Finset.prod_congr rfl fun x hx ↦ by simp [Finset.ne_of_mem_erase hx]
        rw [hrest]; simp [hne0]
      · intro w; dsimp [eAll]; by_cases hw : w.1 = f u₀
        · simp only [hw, ↓reduceIte]
          have hcard2 := card_star_filter_erase_two f Q u₀ v₀ huv_ne hw.symm
            (hf_eq.symm.trans hw.symm) fun u _ ↦ by
              simp only [Q, hψ]
              exact ⟨fun ⟨h₁, h₂⟩ ↦ ⟨fun h ↦ h₁ (congrArg Subtype.val h),
                fun h ↦ h₂ (congrArg Subtype.val h)⟩,
                fun ⟨h₁, h₂⟩ ↦ ⟨fun h ↦ h₁ (Subtype.ext h), fun h ↦ h₂ (Subtype.ext h)⟩⟩
          have hne0 : starDeg f (f u₀) ≠ 0 :=
            Nat.pos_iff_ne_zero.mp (Fintype.card_pos_iff.mpr ⟨⟨u₀, rfl⟩⟩)
          have hcast : (Fintype.card {u : {u : V // u ∉ S} // Q u.1 ∧ f u = f u₀} : ℝ) =
              (starDeg f (f u₀) : ℝ) - 2 := by
            have hnat : (Fintype.card {u : {u : V // u ∉ S} // Q u.1 ∧ f u = w.1} : ℝ) + 2 =
                (starDeg f w.1 : ℝ) := by exact_mod_cast hcard2
            rw [hw] at hnat; linarith
          simp only [hne0, ↓reduceIte, hcast]; ring
        · simp only [hw, ↓reduceIte]
          have hcard : Fintype.card {u : {u : V // u ∉ S} // Q u.1 ∧ f u = w.1} = starDeg f w.1 :=
            Fintype.card_congr ⟨fun x ↦ ⟨x.1, x.2.2⟩,
              fun y ↦ ⟨y.1, ⟨fun hu ↦ hw (by rw [← y.2, Subtype.ext hu]),
                fun hv ↦ hw (by rw [← y.2, hf_eq, Subtype.ext (hv.trans hψ)])⟩, y.2⟩,
              fun _ ↦ rfl, fun _ ↦ rfl⟩
          rw [hcard]; by_cases h0 : starDeg f w.1 = 0 <;> simp [h0]
  · simp only [hf_eq, ↓reduceIte]
    have hw₀_ψ : (f u₀).1 ≠ starDiagMap f v₀ := by
      dsimp [starDiagMap]; split_ifs with hdeg
      · exact fun h ↦ hf_eq (Subtype.ext h)
      · exact fun h ↦ v₀.2 (h ▸ (f u₀).2)
    let w₀ : {w : {v : V // v ∈ S} // Q w.1} := ⟨f u₀, fun h ↦ u₀.2 (h ▸ (f u₀).2), hw₀_ψ⟩
    refine Finset.prod_eq_zero (Finset.mem_univ w₀) ?_
    have hcard := card_star_filter_erase_one f Q u₀ (w := w₀.1) rfl fun u hfu ↦ by
      dsimp only [Q]
      refine ⟨fun ⟨h₁, _⟩ heq ↦ h₁ (congrArg Subtype.val heq),
        fun h₁ ↦ ⟨fun h ↦ h₁ (Subtype.ext h), fun hψ ↦ ?_⟩⟩
      dsimp [starDiagMap] at hψ; split_ifs at hψ with hd
      · exact u.2 (hψ ▸ (f v₀).2)
      · exact hf_eq (hfu.symm.trans (congrArg f (Subtype.ext hψ)))
    have hne0 : starDeg f w₀.1 ≠ 0 := by lia
    have hcast : (Fintype.card {u : {u : V // u ∉ S} // Q u.1 ∧ f u = w₀.1} : ℝ) =
        (starDeg f w₀.1 : ℝ) - 1 := by
      have hnat : (Fintype.card {u : {u : V // u ∉ S} // Q u.1 ∧ f u = w₀.1} : ℝ) + 1 =
          (starDeg f w₀.1 : ℝ) := by exact_mod_cast hcard
      linarith
    simp [hne0, hcast]

/-- For any subgraph `M` of a finite graph `G` whose vertices dominate `V \ M.verts`, there exists
a non-singular symmetric matrix `A ∈ symmMatrixSet G` such that every unsaturated vertex
`u ∉ M.verts` is a $P$-vertex of `A`. -/
theorem exists_nonsingular_symmMatrix_covering_unsaturated {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} {M : G.Subgraph}
    (hdom : ∀ u ∉ M.verts, ∃ w ∈ M.verts, G.Adj u w) :
    ∃ A ∈ symmMatrixSet G, A.det ≠ 0 ∧ ∀ u ∉ M.verts, IsPVertex A u := by
  classical
  let S : Set V := M.verts
  let W := {v : V // v ∈ S}
  let U := {u : V // u ∉ S}
  let f : U → W := fun u ↦ ⟨(hdom u.1 u.2).choose, (hdom u.1 u.2).choose_spec.1⟩
  have hf_adj : ∀ u : U, G.Adj u.1 (f u).1 := fun u ↦ (hdom u.1 u.2).choose_spec.2
  let ψ : U → V := starDiagMap f
  let h₀ : U → ℝ := fun u ↦ if starDeg f (f u) = 1 then 0 else 1
  let B₀ : Matrix V V ℝ := starBaseMatrix f
  let B : ℝ → (U → ℝ) → Matrix V V ℝ := fun ε h ↦
    Matrix.of fun v z ↦
      if v = z then B₀ v v + ∑ u : U, if ψ u = v then h u - h₀ u else 0
      else if starEdge f v z then 1 else if G.Adj v z then ε else 0
  have hB0 : B 0 h₀ = B₀ := by
    ext v z; by_cases hvz : v = z
    · subst hvz; simp [B, B₀, starBaseMatrix]
    · simp [B, B₀, starBaseMatrix, hvz]
  have hB_diag : ∀ h : U → ℝ, B 0 h =
      Matrix.diagonal (fun z : V ↦ ∑ u : U, if ψ u = z then h u - h₀ u else 0) + B 0 h₀ := by
    intro h; rw [hB0]; ext v z; by_cases hvz : v = z
    · subst hvz; simp [B, add_comm]
    · simp [B, B₀, starBaseMatrix, hvz]
  have hB_smooth : ∀ i j : V, ContDiff ℝ ⊤ (fun p : ℝ × (U → ℝ) ↦ B p.1 p.2 i j) := by
    intro i j; by_cases hij : i = j
    · subst hij
      have hfn : (fun p : ℝ × (U → ℝ) ↦ B p.1 p.2 i i) =
          fun p ↦ B₀ i i + ∑ u : U, if ψ u = i then p.2 u - h₀ u else 0 := by ext p; simp [B]
      rw [hfn]
      refine contDiff_const.add (contDiff_finset_sum_real Finset.univ fun u _ ↦ ?_)
      by_cases hu : ψ u = i
      · simp only [hu, ↓reduceIte]
        exact (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : U ↦ ℝ) u).comp
          (ContinuousLinearMap.snd ℝ ℝ (U → ℝ))).contDiff).sub contDiff_const
      · simp only [hu, ↓reduceIte]; exact contDiff_const
    · by_cases he : starEdge f i j
      · have hfn : (fun p : ℝ × (U → ℝ) ↦ B p.1 p.2 i j) = fun _ ↦ 1 := by ext p; simp [B, hij, he]
        rw [hfn]; exact contDiff_const
      · by_cases hg : G.Adj i j
        · have hfn : (fun p : ℝ × (U → ℝ) ↦ B p.1 p.2 i j) = fun p ↦ p.1 := by
            ext p; simp [B, hij, he, hg]
          rw [hfn]; exact contDiff_fst
        · have hfn : (fun p : ℝ × (U → ℝ) ↦ B p.1 p.2 i j) = fun _ ↦ 0 := by
            ext p; simp [B, hij, he, hg]
          rw [hfn]; exact contDiff_const
  let cU : ℝ := -B₀.det
  have hcU_sq : cU * cU = 1 := by have hsq := det_starBaseMatrix_sq f; dsimp [cU, B₀]; nlinarith
  have hdet0 : (B 0 h₀).det ≠ 0 := by
    rw [hB0]; intro h0
    have hsq := det_starBaseMatrix_sq f; dsimp [B₀] at h0; rw [h0] at hsq; norm_num at hsq
  have hminor0 : ∀ u : U, (deleteVertex (B 0 h₀) u.1).det = 0 := fun u ↦ by
    rw [hB0]; exact det_deleteVertex_starBaseMatrix f u
  let J : Matrix U U ℝ := Matrix.of fun u v ↦
    if ψ v = u.1 then 0 else (deleteTwoVertices (B 0 h₀) u.1 (ψ v)).det
  have hJ_entry : ∀ u v : U, J u v = if f u ≠ f v then 0
      else if starDeg f (f u) = 1 then cU else if u = v then 0 else cU := by
    intro u v; dsimp only [J]; rw [Matrix.of_apply, hB0]
    by_cases hpsi : ψ v = u.1
    · simp only [hpsi, ↓reduceIte]
      have hv_notMem : ψ v ∉ S := hpsi ▸ u.2
      have hdeg_ne : starDeg f (f v) ≠ 1 := fun h1 ↦ hv_notMem ((starDiagMap_mem_iff f v).mpr h1)
      have hv_eq : v = u := Subtype.ext (by simpa [ψ, starDiagMap, hdeg_ne] using hpsi)
      subst hv_eq; simp [hdeg_ne]
    · simp only [hpsi, ↓reduceIte]
      have hdet2 : (deleteTwoVertices B₀ u.1 (ψ v)).det = if f u = f v then -B₀.det else 0 :=
        det_deleteTwoVertices_starBaseMatrix f u v hpsi
      rw [hdet2]; by_cases hfu : f u = f v
      · simp only [hfu, ne_eq, not_true_eq_false, ↓reduceIte]
        by_cases hdeg1 : starDeg f (f v) = 1
        · simp [hdeg1, cU]
        · have huv_ne : u ≠ v := fun huv ↦ hpsi (by subst huv; simp [ψ, starDiagMap, hdeg1])
          simp [hdeg1, huv_ne, cU]
      · simp [hfu]
  let K : Matrix U U ℝ := Matrix.of fun u v ↦
    if f u ≠ f v then 0 else if starDeg f (f u) = 1 then cU
    else cU * (1 / ((starDeg f (f u) : ℝ) - 1) - if u = v then 1 else 0)
  have hJK : J * K = 1 := by
    ext u₁ u₂; rw [Matrix.mul_apply]; by_cases hf12 : f u₁ = f u₂
    · by_cases hdeg1 : starDeg f (f u₁) = 1
      · have hsub : Subsingleton {v : U // f v = f u₁} :=
          Fintype.card_le_one_iff_subsingleton.mp hdeg1.le
        have hu12 : u₁ = u₂ := congrArg Subtype.val (hsub.elim ⟨u₁, rfl⟩ ⟨u₂, hf12.symm⟩)
        subst hu12; rw [Fintype.sum_eq_single u₁]
        · rw [hJ_entry u₁ u₁]; simp [K, hdeg1, hcU_sq]
        · intro v hv
          have hfv : f u₁ ≠ f v := fun hfv_eq ↦
            hv (congrArg Subtype.val (hsub.elim ⟨u₁, rfl⟩ ⟨v, hfv_eq.symm⟩)).symm
          rw [hJ_entry u₁ v]; simp [hfv]
      · let n : ℕ := starDeg f (f u₁)
        have hn_pos : 1 ≤ n := Fintype.card_pos_iff.mpr ⟨⟨u₁, rfl⟩⟩
        have hn_ge2 : 2 ≤ n := by dsimp [n] at hdeg1 ⊢; lia
        have hn_ne : (n : ℝ) - 1 ≠ 0 := by
          have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge2
          linarith
        have hterm : ∀ v : U, J u₁ v * K v u₂ =
            if f v = f u₁ ∧ v ≠ u₁ then 1 / ((n : ℝ) - 1) - (if v = u₂ then 1 else 0) else 0 := by
          intro v; rw [hJ_entry u₁ v]; dsimp only [K]; rw [Matrix.of_apply]
          by_cases hfv : f v = f u₁
          · by_cases hvu₁ : v = u₁
            · subst hvu₁; simp [hdeg1]
            · have hu₁v : u₁ ≠ v := Ne.symm hvu₁
              simp only [hfv, hf12, ne_eq, not_true_eq_false, ↓reduceIte]
              have hd2 : starDeg f (f u₂) ≠ 1 := by rwa [← hf12]
              simp only [hd2, ↓reduceIte, hu₁v, hvu₁, not_false_eq_true, and_self]
              have hn_eq : starDeg f (f u₂) = n := by dsimp [n]; rw [hf12]
              rw [hn_eq]
              calc cU * (cU * (1 / ((n : ℝ) - 1) - if v = u₂ then 1 else 0))
                  = (cU * cU) * (1 / ((n : ℝ) - 1) - if v = u₂ then 1 else 0) := by ring
                _ = 1 / ((n : ℝ) - 1) - if v = u₂ then 1 else 0 := by rw [hcU_sq, one_mul]
          · have hfv' : f u₁ ≠ f v := Ne.symm hfv; simp [hfv, hfv']
        simp_rw [hterm]
        let S_star : Finset U := Finset.univ.filter fun v : U ↦ f v = f u₁ ∧ v ≠ u₁
        have hcard_S : S_star.card + 1 = n := by
          let T_all : Finset U := Finset.univ.filter fun v : U ↦ f v = f u₁
          have hT_card : T_all.card = n := by dsimp [n, starDeg]; rw [Fintype.card_subtype]
          have hu₁_mem : u₁ ∈ T_all := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
          have hS_erase : S_star = T_all.erase u₁ := by ext v; simp [S_star, T_all, and_comm]
          rw [hS_erase, Finset.card_erase_add_one hu₁_mem, hT_card]
        have hcard_cast : (S_star.card : ℝ) = (n : ℝ) - 1 := by
          have hnat : (S_star.card : ℝ) + 1 = (n : ℝ) := by exact_mod_cast hcard_S
          linarith
        rw [← Finset.sum_filter (p := fun v : U ↦ f v = f u₁ ∧ v ≠ u₁)]
        change (∑ v ∈ S_star, (1 / ((n : ℝ) - 1) - if v = u₂ then 1 else 0)) = _
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard_cast,
          mul_one_div_cancel hn_ne]
        by_cases hu12 : u₁ = u₂
        · subst hu12
          have hzero : (∑ v ∈ S_star, if v = u₁ then (1 : ℝ) else 0) = 0 :=
            Finset.sum_eq_zero fun v hv ↦ by simp [(Finset.mem_filter.mp hv).2.2]
          rw [hzero, sub_zero, Matrix.one_apply_eq]
        · have hu₂_mem : u₂ ∈ S_star :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf12.symm, Ne.symm hu12⟩
          have hone : (∑ v ∈ S_star, if v = u₂ then (1 : ℝ) else 0) = 1 :=
            Finset.sum_eq_single u₂ (fun v _ hv ↦ by simp [hv])
              (fun hnot ↦ (hnot hu₂_mem).elim) |>.trans (by simp)
          rw [hone, sub_self, Matrix.one_apply_ne hu12]
    · rw [Matrix.one_apply_ne fun h ↦ hf12 (congrArg f h)]
      refine Finset.sum_eq_zero fun v _ ↦ ?_
      rw [hJ_entry u₁ v]; dsimp only [K]; rw [Matrix.of_apply]
      by_cases hfv : f u₁ = f v
      · have hfv2 : f v ≠ f u₂ := fun hc ↦ hf12 (hfv.trans hc); simp [hfv2]
      · simp [hfv]
  obtain ⟨δ, φ, hδ_pos, -, -, hcurve⟩ :=
    exists_implicitCurve_diagPerturb B Subtype.val ψ h₀ hB_smooth hB_diag hdet0 hminor0 ⟨K, hJK⟩
  let ε : ℝ := δ / 2
  have hε_mem : ε ∈ Set.Ioo (-δ) δ := ⟨by dsimp [ε]; linarith, by dsimp [ε]; linarith⟩
  have hε_ne : ε ≠ 0 := by dsimp [ε]; linarith
  obtain ⟨hdet, hminors⟩ := hcurve ε hε_mem
  let A : Matrix V V ℝ := B ε (φ ε)
  have hA_symm : A.IsSymm := by
    ext v z; rw [Matrix.transpose_apply]; by_cases hvz : v = z
    · subst hvz; rfl
    · simp only [A, B, Matrix.of_apply, hvz, Ne.symm hvz, ↓reduceIte,
        starEdge_symm (v := z) (z := v), G.adj_comm z v]
  have hA_mem : A ∈ symmMatrixSet G := by
    rw [mem_symmMatrixSet_iff_forall_offDiag]; refine ⟨hA_symm, fun v z hvz ↦ ?_⟩
    simp only [A, B, Matrix.of_apply, hvz, ↓reduceIte]
    by_cases hg : G.Adj v z
    · simp only [hg, ↓reduceIte, iff_true]; by_cases he : starEdge f v z <;> simp [he, hε_ne]
    · have hne_star : ¬ starEdge f v z := fun he ↦ hg (starEdge_adj hf_adj he)
      simp [hg, hne_star]
  refine ⟨A, hA_mem, hdet, fun u hu ↦ ?_⟩
  rw [isPVertex_iff_det_deleteVertex_eq_zero hA_symm hdet]; exact hminors ⟨u, hu⟩

end StarStep

/-! ### 4. Universal covering bound, coverability equivalence, dichotomy, and perfect matchings -/

/-- If `G` has a matching `M` saturating a dominating set (every unsaturated vertex is adjacent to
at least one vertex in `M.verts`), then the $P$-vertex covering number satisfies $p(G) \le 2$. -/
theorem pVertexCoverNumber_le_two_of_dominating_matching {V : Type*} [Fintype V]
    {G : SimpleGraph V} {M : G.Subgraph} (hM : M.IsMatching)
    (hdom : ∀ u ∉ M.verts, ∃ w ∈ M.verts, G.Adj u w) :
    pVertexCoverNumber G ≤ 2 := by
  classical
  obtain ⟨A_W, hAW_mem, hAW_det, hAW_P⟩ := exists_nonsingular_symmMatrix_of_isMatching hM
  obtain ⟨A_U, hAU_mem, hAU_det, hAU_P⟩ := exists_nonsingular_symmMatrix_covering_unsaturated hdom
  let 𝒜 : Finset (Matrix V V ℝ) := {A_W, A_U}
  have hcov : IsPVertexCover G 𝒜 := by
    rw [isPVertexCover_iff]; refine ⟨?_, fun i ↦ ?_⟩
    · intro A hA; rcases Finset.mem_insert.mp hA with rfl | hA'
      · exact ⟨hAW_mem, hAW_det⟩
      · rw [Finset.mem_singleton.mp hA']; exact ⟨hAU_mem, hAU_det⟩
    · by_cases hi : i ∈ M.verts
      · exact ⟨A_W, Finset.mem_insert_self A_W {A_U}, hAW_P i hi⟩
      · exact ⟨A_U, Finset.mem_insert_of_mem (Finset.mem_singleton_self A_U), hAU_P i hi⟩
  simpa using (pVertexCoverNumber_le_nat_iff (k := 2)).mpr ⟨𝒜, hcov, Finset.card_le_two⟩

private theorem exists_isMatching_compl_indep {V : Type*} [Finite V] (G : SimpleGraph V) :
    ∃ M : G.Subgraph, M.IsMatching ∧ ∀ ⦃u v : V⦄, u ∉ M.verts → v ∉ M.verts → ¬ G.Adj u v := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let S : Finset ℕ := (Finset.range (Fintype.card V + 1)).filter fun k ↦
    ∃ M : G.Subgraph, M.IsMatching ∧ M.verts.toFinset.card = k
  have h0_mem : 0 ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.zero_lt_succ _), ⊥, fun v hv ↦ by simp at hv, by simp⟩
  let kMax : ℕ := S.max' ⟨0, h0_mem⟩
  obtain ⟨_, M, hM, hcardM⟩ := Finset.mem_filter.mp (S.max'_mem ⟨0, h0_mem⟩)
  refine ⟨M, hM, fun u v hu hv huv ↦ ?_⟩
  let M' : G.Subgraph := M ⊔ G.subgraphOfAdj huv
  have hdisj : Disjoint M.support (G.subgraphOfAdj huv).support := by
    refine Set.disjoint_left.mpr fun x hxM hxSub ↦ ?_
    have hx_verts : x ∈ M.verts := M.support_subset_verts hxM
    have hx_pair : x ∈ ({u, v} : Set V) := by
      simpa [SimpleGraph.subgraphOfAdj_verts] using
        (G.subgraphOfAdj huv).support_subset_verts hxSub
    rcases hx_pair with rfl | rfl
    · exact hu hx_verts
    · exact hv hx_verts
  have hM' : M'.IsMatching := hM.sup (SimpleGraph.Subgraph.IsMatching.subgraphOfAdj huv) hdisj
  have hverts' : M'.verts.toFinset = insert u (insert v M.verts.toFinset) := by
    ext x
    simp only [M', SimpleGraph.Subgraph.verts_sup, SimpleGraph.subgraphOfAdj_verts,
      Set.toFinset_union, Set.toFinset_insert, Set.toFinset_singleton, Finset.mem_union,
      Finset.mem_insert, Finset.mem_singleton]
    tauto
  have hu_not : u ∉ insert v M.verts.toFinset := by simp [huv.ne, hu]
  have hv_not : v ∉ M.verts.toFinset := by simp [hv]
  have hcard' : M'.verts.toFinset.card = kMax + 2 := by
    rw [hverts', Finset.card_insert_of_notMem hu_not, Finset.card_insert_of_notMem hv_not, hcardM]
  have hle_univ : M'.verts.toFinset.card ≤ Fintype.card V := Finset.card_le_univ _
  have hk'_mem : kMax + 2 ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by lia), M', hM', hcard'⟩
  have hle_max : kMax + 2 ≤ kMax := S.le_max' (kMax + 2) hk'_mem
  lia

/-- Every finite simple graph `G` without isolated vertices has $P$-vertex covering number at most
$2$: $p(G) \le 2$. -/
theorem pVertexCoverNumber_le_two {V : Type*} [Fintype V] {G : SimpleGraph V}
    (h : ∀ i : V, ¬ IsIsolated G i) :
    pVertexCoverNumber G ≤ 2 := by
  obtain ⟨M, hM, hindep⟩ := exists_isMatching_compl_indep G
  refine pVertexCoverNumber_le_two_of_dominating_matching hM fun u hu ↦ ?_
  have hnotIso := h u; rw [isIsolated_iff] at hnotIso; push Not at hnotIso
  obtain ⟨w, huw⟩ := hnotIso
  exact ⟨w, by by_contra hw; exact hindep hu hw huw, huw⟩

/-- A finite simple graph `G` admits a $P$-vertex covering if and only if `G` has no isolated
vertices. -/
theorem admitsPVertexCover_iff_forall_not_isIsolated {V : Type*} [Fintype V]
    (G : SimpleGraph V) :
    AdmitsPVertexCover G ↔ ∀ i : V, ¬ IsIsolated G i := by
  refine ⟨fun hcov i hi ↦ not_admitsPVertexCover_of_exists_isIsolated ⟨i, hi⟩ hcov, fun h ↦ ?_⟩
  rw [← pVertexCoverNumber_lt_top_iff_admitsPVertexCover]
  exact (pVertexCoverNumber_le_two h).trans_lt (ENat.natCast_lt_top 2)

/-- The $P$-vertex covering number $p(G)$ of a finite simple graph `G` is finite (`< ⊤`) if and
only if `G` has no isolated vertices. -/
theorem pVertexCoverNumber_lt_top_iff_forall_not_isIsolated {V : Type*} [Fintype V]
    (G : SimpleGraph V) :
    pVertexCoverNumber G < ⊤ ↔ ∀ i : V, ¬ IsIsolated G i := by
  rw [pVertexCoverNumber_lt_top_iff_admitsPVertexCover,
    admitsPVertexCover_iff_forall_not_isIsolated]

/-- Every finite simple graph `G` without isolated vertices either has property $(P)$ or has
$P$-vertex covering number equal to $2$. -/
theorem hasPropertyP_or_pVertexCoverNumber_eq_two {V : Type*} [Fintype V]
    {G : SimpleGraph V} (h : ∀ i : V, ¬ IsIsolated G i) :
    HasPropertyP G ∨ pVertexCoverNumber G = 2 := by
  by_cases hempty : IsEmpty V
  · left; rw [hasPropertyP_def]; refine ⟨0, ?_, fun i ↦ hempty.elim i⟩
    rw [mem_symmMatrixSet_iff_forall_offDiag]
    exact ⟨Matrix.isSymm_zero, fun i ↦ hempty.elim i⟩
  · have _ : Nonempty V := not_isEmpty_iff.mp hempty
    by_cases hP : HasPropertyP G
    · exact Or.inl hP
    · right
      have hne1 : pVertexCoverNumber G ≠ 1 :=
        mt (pVertexCoverNumber_eq_one_iff_hasPropertyP G).mp hP
      have hge1 : 1 ≤ pVertexCoverNumber G := one_le_pVertexCoverNumber G
      have hle2 : pVertexCoverNumber G ≤ 2 := pVertexCoverNumber_le_two h
      have hne_top : pVertexCoverNumber G ≠ ⊤ := (hle2.trans_lt (ENat.natCast_lt_top 2)).ne
      obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hne_top
      rw [← hk] at hge1 hle2 hne1 ⊢
      have hk1 : 1 ≤ k := by exact_mod_cast hge1
      have hk2 : k ≤ 2 := by exact_mod_cast hle2
      have hkne1 : k ≠ 1 := fun hc ↦ hne1 (by simp [hc])
      have hk_eq : k = 2 := by lia
      simp [hk_eq]

/-- Property $(P)$ and $p(G) = 2$ are mutually exclusive on every finite simple graph `G`. -/
theorem not_hasPropertyP_and_pVertexCoverNumber_eq_two {V : Type*} [Fintype V]
    (G : SimpleGraph V) :
    ¬ (HasPropertyP G ∧ pVertexCoverNumber G = 2) := by
  rintro ⟨hP, hp2⟩
  have hle1 := pVertexCoverNumber_le_one_of_hasPropertyP hP; rw [hp2] at hle1; norm_num at hle1

/-- Every finite simple graph `G` admitting a perfect matching `M` has property $(P)$, without any
bipartiteness assumption on `G`. -/
theorem hasPropertyP_of_isPerfectMatching {V : Type*} [Fintype V] {G : SimpleGraph V}
    {M : G.Subgraph} (hM : M.IsPerfectMatching) :
    HasPropertyP G := by
  classical
  obtain ⟨A, hAG, -, hP⟩ := exists_nonsingular_symmMatrix_of_isMatching hM.1
  exact (hasPropertyP_def G).mpr ⟨A, hAG, fun i ↦ hP i (hM.2 i)⟩

/-- Every nonempty finite simple graph `G` admitting a perfect matching has $P$-vertex covering
number $p(G) = 1$. -/
theorem pVertexCoverNumber_eq_one_of_isPerfectMatching {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} {M : G.Subgraph} (hM : M.IsPerfectMatching) :
    pVertexCoverNumber G = 1 :=
  (pVertexCoverNumber_eq_one_iff_hasPropertyP G).mpr (hasPropertyP_of_isPerfectMatching hM)

/-! ### 5. $2$-generalized stars and the non-bipartite benchmark $K_4$ -/

/-- The $2$-generalized star graph with `k` arms of length $2$, on vertex set
`Option (Fin k × Bool)`: `none` is the central vertex adjacent to each inner arm vertex
`some (a, false)`, and each `some (a, false)` is adjacent to its leaf `some (a, true)`. -/
def twoGeneralizedStar (k : ℕ) : SimpleGraph (Option (Fin k × Bool)) where
  Adj u v :=
    (u = none ∧ ∃ a : Fin k, v = some (a, false)) ∨
    (v = none ∧ ∃ a : Fin k, u = some (a, false)) ∨
    (∃ a : Fin k, (u = some (a, false) ∧ v = some (a, true)) ∨
      (u = some (a, true) ∧ v = some (a, false)))
  symm := ⟨fun _ _ h ↦ by
    rcases h with h | h | ⟨a, h | h⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr ⟨a, Or.inr ⟨h.2, h.1⟩⟩)
    · exact Or.inr (Or.inr ⟨a, Or.inl ⟨h.2, h.1⟩⟩)⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with ⟨rfl, a, hc⟩ | ⟨rfl, a, hc⟩ | ⟨a, ⟨rfl, hc⟩ | ⟨rfl, hc⟩⟩ <;> simp at hc⟩

/-- Unfolding identity for `twoGeneralizedStar`. -/
theorem twoGeneralizedStar_def (k : ℕ) :
    twoGeneralizedStar k =
      { Adj := fun u v ↦
          (u = none ∧ ∃ a : Fin k, v = some (a, false)) ∨
          (v = none ∧ ∃ a : Fin k, u = some (a, false)) ∨
          (∃ a : Fin k, (u = some (a, false) ∧ v = some (a, true)) ∨
            (u = some (a, true) ∧ v = some (a, false)))
        symm := ⟨fun _ _ h ↦ by
          rcases h with h | h | ⟨a, h | h⟩
          · exact Or.inr (Or.inl h)
          · exact Or.inl h
          · exact Or.inr (Or.inr ⟨a, Or.inr ⟨h.2, h.1⟩⟩)
          · exact Or.inr (Or.inr ⟨a, Or.inl ⟨h.2, h.1⟩⟩)⟩
        loopless := ⟨fun _ h ↦ by
          rcases h with ⟨rfl, a, hc⟩ | ⟨rfl, a, hc⟩ | ⟨a, ⟨rfl, hc⟩ | ⟨rfl, hc⟩⟩ <;>
            simp at hc⟩ } := by rfl

/-- Adjacency characterization in `twoGeneralizedStar k`. -/
@[simp, grind =]
theorem twoGeneralizedStar_adj {k : ℕ} (u v : Option (Fin k × Bool)) :
    (twoGeneralizedStar k).Adj u v ↔
      (u = none ∧ ∃ a : Fin k, v = some (a, false)) ∨
      (v = none ∧ ∃ a : Fin k, u = some (a, false)) ∨
      (∃ a : Fin k, (u = some (a, false) ∧ v = some (a, true)) ∨
        (u = some (a, true) ∧ v = some (a, false))) := Iff.rfl

/-- For `1 ≤ k`, the $2$-generalized star `twoGeneralizedStar k` has no isolated vertices. -/
theorem twoGeneralizedStar_forall_not_isIsolated {k : ℕ} (hk : 1 ≤ k) :
    ∀ v : Option (Fin k × Bool), ¬ IsIsolated (twoGeneralizedStar k) v := by
  intro v hv; rw [isIsolated_iff] at hv
  rcases v with _ | ⟨a, (_ | _)⟩
  · exact hv (some (⟨0, hk⟩, false)) (Or.inl ⟨rfl, ⟨0, hk⟩, rfl⟩)
  · exact hv none (Or.inr (Or.inl ⟨rfl, a, rfl⟩))
  · exact hv (some (a, false)) (Or.inr (Or.inr ⟨a, Or.inr ⟨rfl, rfl⟩⟩))

/-- The $2$-generalized star `twoGeneralizedStar k` has odd order $2k + 1$ and therefore admits no
perfect matching. -/
theorem twoGeneralizedStar_not_exists_isPerfectMatching (k : ℕ) :
    ¬ ∃ M : (twoGeneralizedStar k).Subgraph, M.IsPerfectMatching := by
  rintro ⟨M, hM⟩; have heven := hM.even_card
  have hcard : Fintype.card (Option (Fin k × Bool)) = 2 * k + 1 := by
    simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; ring
  rw [hcard] at heven; rcases heven with ⟨m, hm⟩; lia

/-- For `1 ≤ k`, there exists a non-singular symmetric matrix
`A ∈ symmMatrixSet (twoGeneralizedStar k)` for which the central vertex `none` is a $P$-vertex,
refuting an earlier claim in the literature by Andelić, da Fonseca, and Mamede that the center of
a $2$-generalized star can never be a $P$-vertex of a non-singular realization. -/
theorem exists_nonsingular_isPVertex_center_twoGeneralizedStar {k : ℕ} (hk : 1 ≤ k) :
    ∃ A ∈ symmMatrixSet (twoGeneralizedStar k), A.det ≠ 0 ∧ IsPVertex A none := by
  have hcov : AdmitsPVertexCover (twoGeneralizedStar k) :=
    (admitsPVertexCover_iff_forall_not_isIsolated (twoGeneralizedStar k)).mpr
      (twoGeneralizedStar_forall_not_isIsolated hk)
  exact (admitsPVertexCover_iff (twoGeneralizedStar k)).mp hcov none

/-- No $2$-generalized star `twoGeneralizedStar k` possesses property $(P)$: no matrix in
$S(\mathrm{twoGeneralizedStar}(k))$ makes every vertex simultaneously a $P$-vertex. -/
theorem not_hasPropertyP_twoGeneralizedStar (k : ℕ) :
    ¬ HasPropertyP (twoGeneralizedStar k) := by
  intro hP
  obtain ⟨A, hAG, hdet, hdiag⟩ :=
    (hasPropertyP_iff_exists_hollow_inv (twoGeneralizedStar k)).mp hP
  obtain ⟨hSymm, hOff⟩ := mem_symmMatrixSet_iff_forall_offDiag.mp hAG
  have hzero_diag : ∀ x : Option (Fin k × Bool), A⁻¹ x x = 0 := fun x ↦ congrFun hdiag x
  have hmul : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hdet.isUnit
  have hinv_symm : A⁻¹.IsSymm := by rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hSymm.eq]
  have hleaf_row : ∀ (a : Fin k) (y : Option (Fin k × Bool)),
      (A * A⁻¹) (some (a, true)) y =
        A (some (a, true)) (some (a, true)) * A⁻¹ (some (a, true)) y +
          A (some (a, true)) (some (a, false)) * A⁻¹ (some (a, false)) y := by
    intro a y; rw [Matrix.mul_apply]
    let sPair : Finset (Option (Fin k × Bool)) := {some (a, true), some (a, false)}
    have hne_pair : (some (a, true) : Option (Fin k × Bool)) ≠ some (a, false) := by simp
    rw [← Finset.sum_subset (Finset.subset_univ sPair), Finset.sum_pair hne_pair]
    intro x _ hx
    have hx1 : x ≠ some (a, true) := fun h ↦ hx (by simp [sPair, h])
    have hx2 : x ≠ some (a, false) := fun h ↦ hx (by simp [sPair, h])
    have hnotAdj : ¬ (twoGeneralizedStar k).Adj (some (a, true)) x := by simp [hx2]
    have hAx0 : A (some (a, true)) x = 0 := by
      by_contra hne0; exact hnotAdj ((hOff (some (a, true)) x hx1.symm).mp hne0)
    rw [hAx0, zero_mul]
  have hinner_inv_none : ∀ a : Fin k, A⁻¹ (some (a, false)) none = 0 := by
    intro a
    let ℓ : Option (Fin k × Bool) := some (a, true)
    let u : Option (Fin k × Bool) := some (a, false)
    have h1 := congrFun (congrFun hmul ℓ) ℓ
    rw [hleaf_row a ℓ, hzero_diag ℓ, mul_zero, zero_add, Matrix.one_apply_eq] at h1
    have huℓ_ne : A⁻¹ u ℓ ≠ 0 := right_ne_zero_of_mul_eq_one h1
    have hℓu_ne : A⁻¹ ℓ u ≠ 0 := by rwa [hinv_symm.apply u ℓ]
    have h2 := congrFun (congrFun hmul ℓ) u
    have hℓ_ne_u : ℓ ≠ u := by simp [ℓ, u]
    rw [hleaf_row a u, hzero_diag u, mul_zero, add_zero, Matrix.one_apply_ne hℓ_ne_u] at h2
    have hAℓℓ : A ℓ ℓ = 0 := (mul_eq_zero.mp h2).resolve_right hℓu_ne
    have h3 := congrFun (congrFun hmul ℓ) none
    have hℓ_ne_none : ℓ ≠ none := by simp [ℓ]
    rw [hleaf_row a none, hAℓℓ, zero_mul, zero_add, Matrix.one_apply_ne hℓ_ne_none] at h3
    have hAdj_ℓu : (twoGeneralizedStar k).Adj ℓ u := Or.inr (Or.inr ⟨a, Or.inr ⟨rfl, rfl⟩⟩)
    exact (mul_eq_zero.mp h3).resolve_left ((hOff ℓ u hℓ_ne_u).mpr hAdj_ℓu)
  have hcenter := congrFun (congrFun hmul none) none
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at hcenter
  have hsum0 : ∑ x : Option (Fin k × Bool), A none x * A⁻¹ x none = 0 := by
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    rcases x with _ | ⟨a, (_ | _)⟩
    · rw [hzero_diag none, mul_zero]
    · rw [hinner_inv_none a, mul_zero]
    · have hnotAdj : ¬ (twoGeneralizedStar k).Adj none (some (a, true)) := by simp
      have hAnone : A none (some (a, true)) = 0 := by
        by_contra hne0; exact hnotAdj ((hOff none (some (a, true)) (by simp)).mp hne0)
      rw [hAnone, zero_mul]
  rw [hsum0] at hcenter; exact zero_ne_one hcenter

/-- For every `1 ≤ k`, the $2$-generalized star `twoGeneralizedStar k` has $P$-vertex covering
number exactly $2$: $p(\mathrm{twoGeneralizedStar}(k)) = 2$. -/
theorem pVertexCoverNumber_twoGeneralizedStar {k : ℕ} (hk : 1 ≤ k) :
    pVertexCoverNumber (twoGeneralizedStar k) = 2 :=
  (hasPropertyP_or_pVertexCoverNumber_eq_two (twoGeneralizedStar_forall_not_isIsolated hk))
    |>.resolve_left (not_hasPropertyP_twoGeneralizedStar k)

/-- The complete graph $K_4 = \mathrm{completeGraph}(\mathrm{Fin}\ 4)$ is not bipartite. -/
theorem completeGraph_fin_four_not_isBipartite :
    ¬ (SimpleGraph.completeGraph (Fin 4)).IsBipartite := by
  rintro ⟨c, hc⟩
  have h01 : (c 0).val ≠ (c 1).val := fun h ↦ hc (by decide) (Fin.ext h)
  have h02 : (c 0).val ≠ (c 2).val := fun h ↦ hc (by decide) (Fin.ext h)
  have h12 : (c 1).val ≠ (c 2).val := fun h ↦ hc (by decide) (Fin.ext h)
  have h0_lt := (c 0).isLt; have h1_lt := (c 1).isLt; have h2_lt := (c 2).isLt
  lia

/-- The non-bipartite complete graph $K_4$ admits a perfect matching $\{\{0, 1\}, \{2, 3\}\}$. -/
theorem completeGraph_fin_four_exists_isPerfectMatching :
    ∃ M : (SimpleGraph.completeGraph (Fin 4)).Subgraph, M.IsPerfectMatching := by
  let M : (SimpleGraph.completeGraph (Fin 4)).Subgraph :=
    { verts := Set.univ
      Adj := fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2)
      adj_sub := by rintro u v (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide
      edge_vert := fun _ ↦ Set.mem_univ _
      symm := ⟨fun _ _ h ↦ by
        rcases h with h | h | h | h
        · exact Or.inr (Or.inl ⟨h.2, h.1⟩)
        · exact Or.inl ⟨h.2, h.1⟩
        · exact Or.inr (Or.inr (Or.inr ⟨h.2, h.1⟩))
        · exact Or.inr (Or.inr (Or.inl ⟨h.2, h.1⟩))⟩ }
  refine ⟨M, SimpleGraph.Subgraph.isPerfectMatching_iff.mpr fun v ↦ ?_⟩
  fin_cases v
  · refine ⟨1, by simp [M], fun w hw ↦ ?_⟩; fin_cases w <;> simp [M] at hw ⊢
  · refine ⟨0, by simp [M], fun w hw ↦ ?_⟩; fin_cases w <;> simp [M] at hw ⊢
  · refine ⟨3, by simp [M], fun w hw ↦ ?_⟩; fin_cases w <;> simp [M] at hw ⊢
  · refine ⟨2, by simp [M], fun w hw ↦ ?_⟩; fin_cases w <;> simp [M] at hw ⊢

/-- The non-bipartite complete graph $K_4$ has property $(P)$, demonstrating the perfect-matching
property $(P)$ theorem outside the class of bipartite graphs. -/
theorem hasPropertyP_completeGraph_fin_four :
    HasPropertyP (SimpleGraph.completeGraph (Fin 4)) :=
  completeGraph_fin_four_exists_isPerfectMatching.elim fun _ hM ↦
    hasPropertyP_of_isPerfectMatching hM

/-- The non-bipartite complete graph $K_4$ has $P$-vertex covering number $p(K_4) = 1$. -/
theorem pVertexCoverNumber_completeGraph_fin_four :
    pVertexCoverNumber (SimpleGraph.completeGraph (Fin 4)) = 1 :=
  completeGraph_fin_four_exists_isPerfectMatching.elim fun _ hM ↦
    pVertexCoverNumber_eq_one_of_isPerfectMatching hM

end Papers.arxiv_2608_02107
