module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanjiao Zhu, Xianchao Xiu, Yongyang Xiong,
   Wanquan Liu, "An Alternating Minimization Algorithm for Federated Sparse Orthogonal
   Nonnegative Matrix Factorization", arXiv:2610.21455 (v1), https://arxiv.org/abs/2610.21455.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.MetricProjection
public import PaperLib.Analysis.Matrix.SpectralStepsize
public import PaperLib.LinearAlgebra.TensorProduct.ModeProduct
public import PaperLib.Optimization.VariationalAnalysis.NormalConeCalculus
public import Papers.arxiv_2610_21455.ProximalRegularizer

/-!
# Federated Sparse ONMF Formulation, Smooth Gradients, and Algorithm 2 Setup

Formalizes Sections 3.1–3.4 and Assumptions 1–3 of
*An Alternating Minimization Algorithm for Federated Sparse Orthogonal Nonnegative Matrix
Factorization* (`arXiv:2610.21455v1`):

1. Constrained basis sets `\mathcal{O}_p`, oblique manifold `Matrix.unitColNormSet`,
   `\mathcal{B}_p = \mathcal{M}_p ∩ ℝ_+`, tangent space `\mathcal{T}_{\mathcal{M}_p}(U)`,
   Riemannian gradient `\mathrm{grad}\, P_\sigma(U)`, exact penalty equivalence
   `‖U a‖_2^2 - 1 = 0 ↔ U ∈ \mathcal{O}_p`, and compactness existence of global minimizers
   for subproblem `\eqref{Um1}` (`r ≤ d_p`), plus the constrained Fermat normal-cone rule.
2. Client reconstruction losses `f_p(U_p, V) = ‖X_p - U_p V‖_F^2`, global objective
   `F({U_p}, V)` and optimal value `F^\star`, Frobenius gradients `∇_V f_p` and `∇_U f_p`,
   and Lipschitz constants `L_2 = 2` and `L_{3,p} = 2 ‖X_p‖_F`.
3. Algorithm 2 (`al1`) trajectory predicate `IsAlg2Trajectory` on `FedSONMFSeq`, Assumptions 1–3
   (`HasCrossULip`, `HasBasisGlobalMin`, `HasBoundedProxSubgrad`), affine segment propagation of
   the cross-Lipschitz bound along nonconvex segments in `U`, and the exact drift-correction and
   global-update reformulation identities (`\eqref{accumulated_preprox}`–`\eqref{cordiff}`).

## Main declarations

- `Papers.«arxiv-2610.21455».orthogonalNonnegSet`, `Papers.«arxiv-2610.21455».obliqueNonnegSet`,
  `Papers.«arxiv-2610.21455».obliqueTangentSpace`, `Papers.«arxiv-2610.21455».riemannianGrad`,
  `Papers.«arxiv-2610.21455».penaltyTerm`.
- `Papers.«arxiv-2610.21455».basisSubproblemObj`,
  `Papers.«arxiv-2610.21455».exists_isMinOn_basisSubproblem`,
  `Papers.«arxiv-2610.21455».neg_grad_mem_innerLimitingNormalCone_of_isMinOn`.
- `Papers.«arxiv-2610.21455».localLoss`, `Papers.«arxiv-2610.21455».gradVLocalLoss`,
  `Papers.«arxiv-2610.21455».gradULocalLoss`, `Papers.«arxiv-2610.21455».avgLocalLoss`,
  `Papers.«arxiv-2610.21455».globalObj`, `Papers.«arxiv-2610.21455».optimalValue`.
- `Papers.«arxiv-2610.21455».L2`, `Papers.«arxiv-2610.21455».localUGradLip`.
- `Papers.«arxiv-2610.21455».FedSONMFSeq`, `Papers.«arxiv-2610.21455».IsAlg2Trajectory`,
  `Papers.«arxiv-2610.21455».HasCrossULip`, `Papers.«arxiv-2610.21455».HasBasisGlobalMin`,
  `Papers.«arxiv-2610.21455».HasBoundedProxSubgrad`.

## Source correspondence

Read against `JOTA.tex` (`arXiv:2610.21455v1`, Section 3). See `README.md#formalization-notes`
for notes on Assumption 3 (`HasBoundedProxSubgrad` vs. virtual proximal evaluations in
Appendix A.1).
-/

public section

noncomputable section

open Filter Set Topology
open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2610_21455

section BasisGeometry

/-- Nonnegative orthonormal-column feasible set
`\mathcal{O}_p = \{U ∈ ℝ^{d × r} : U ≥ 0, Uᵀ U = I\}`. -/
def orthogonalNonnegSet (d r : ℕ) : Set (Matrix (Fin d) (Fin r) ℝ) :=
  {U | U ∈ nonnegMatrices (Fin d) (Fin r) ∧ U.IsOrthonormalCols}

/-- Definitional formula for `orthogonalNonnegSet`. -/
theorem orthogonalNonnegSet_def (d r : ℕ) :
    orthogonalNonnegSet d r =
      {U : Matrix (Fin d) (Fin r) ℝ | U ∈ nonnegMatrices (Fin d) (Fin r) ∧ U.IsOrthonormalCols} :=
  (rfl)

/-- Membership characterization for `orthogonalNonnegSet`. -/
@[simp]
theorem mem_orthogonalNonnegSet_iff {d r : ℕ} {U : Matrix (Fin d) (Fin r) ℝ} :
    U ∈ orthogonalNonnegSet d r ↔ U ∈ nonnegMatrices (Fin d) (Fin r) ∧ U.IsOrthonormalCols :=
  Iff.rfl

/-- `orthogonalNonnegSet d r` is closed in `Matrix (Fin d) (Fin r) ℝ`. -/
theorem isClosed_orthogonalNonnegSet (d r : ℕ) : IsClosed (orthogonalNonnegSet d r) := by
  have heq : orthogonalNonnegSet d r =
      nonnegMatrices (Fin d) (Fin r) ∩
        ⋂ j : Fin r, ⋂ k : Fin r,
          {U : Matrix (Fin d) (Fin r) ℝ | (Uᵀ * U) j k = (1 : Matrix (Fin r) (Fin r) ℝ) j k} := by
    ext U
    simp only [mem_orthogonalNonnegSet_iff, Matrix.isOrthonormalCols_iff, Set.mem_inter_iff,
      Set.mem_iInter, Set.mem_ofPred_eq, Matrix.ext_iff]
  rw [heq]
  refine isClosed_nonnegMatrices.inter (isClosed_iInter fun j ↦ isClosed_iInter fun k ↦ ?_)
  have hsum : ∀ s : Finset (Fin d),
      Continuous (fun U : Matrix (Fin d) (Fin r) ℝ ↦ ∑ i ∈ s, U i j * U i k) := by
    intro s
    refine Finset.induction_on s continuous_const fun i s hi ih ↦ ?_
    simp_rw [Finset.sum_insert hi]
    have hterm : Continuous (fun U : Matrix (Fin d) (Fin r) ℝ ↦ U i j * U i k) :=
      continuous_mul.comp
        (((continuous_apply j).comp ((continuous_apply i).comp continuous_id)).prodMk
          ((continuous_apply k).comp ((continuous_apply i).comp continuous_id)))
    exact continuous_add.comp (hterm.prodMk ih)
  have hcont : Continuous (fun U : Matrix (Fin d) (Fin r) ℝ ↦ (Uᵀ * U) j k) := by
    simpa only [Matrix.mul_apply, Matrix.transpose_apply] using hsum Finset.univ
  exact isClosed_eq hcont continuous_const

/-- Every entry of `U ∈ orthogonalNonnegSet d r` lies in `[0, 1]`. -/
theorem apply_mem_Icc_of_mem_orthogonalNonnegSet {d r : ℕ} {U : Matrix (Fin d) (Fin r) ℝ}
    (hU : U ∈ orthogonalNonnegSet d r) (i : Fin d) (j : Fin r) :
    U i j ∈ Set.Icc (0 : ℝ) 1 := by
  have hnonneg : 0 ≤ U i j := (mem_nonnegMatrices_iff.1 hU.1) i j
  refine ⟨hnonneg, ?_⟩
  have hsq : U i j ^ 2 ≤ 1 := by
    have hdiag : (Uᵀ * U) j j = 1 := by
      rw [Matrix.isOrthonormalCols_iff.1 hU.2, Matrix.one_apply_eq]
    have hsum : ∑ i' : Fin d, U i' j ^ 2 = 1 := by
      simpa only [Matrix.mul_apply, Matrix.transpose_apply, sq] using hdiag
    rw [← hsum]
    exact Finset.single_le_sum (fun i' _ ↦ sq_nonneg (U i' j)) (Finset.mem_univ i)
  nlinarith

/-- `orthogonalNonnegSet d r` is compact. -/
theorem isCompact_orthogonalNonnegSet (d r : ℕ) : IsCompact (orthogonalNonnegSet d r) := by
  let box : Set (Matrix (Fin d) (Fin r) ℝ) :=
    Set.univ.pi fun _ ↦ Set.univ.pi fun _ ↦ Set.Icc (0 : ℝ) 1
  have hbox : IsCompact box :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hsub : orthogonalNonnegSet d r ⊆ box := fun U hU i _ j _ ↦
    apply_mem_Icc_of_mem_orthogonalNonnegSet hU i j
  exact hbox.of_isClosed_subset (isClosed_orthogonalNonnegSet d r) hsub

/-- When `r ≤ d`, `orthogonalNonnegSet d r` is nonempty (witnessed by leading standard columns). -/
theorem nonempty_orthogonalNonnegSet {d r : ℕ} (hrd : r ≤ d) :
    (orthogonalNonnegSet d r).Nonempty := by
  let E : Matrix (Fin d) (Fin r) ℝ := Matrix.of fun i j ↦ if i.1 = j.1 then 1 else 0
  refine ⟨E, mem_nonnegMatrices_iff.2 fun i j ↦ by
    simp only [E, Matrix.of_apply]; split_ifs <;> norm_num, ?_⟩
  rw [Matrix.isOrthonormalCols_iff]
  ext j k
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, E, Matrix.one_apply]
  let i₀ : Fin d := ⟨j.1, lt_of_lt_of_le j.2 hrd⟩
  rw [Finset.sum_eq_single i₀]
  · by_cases hjk : j = k
    · subst hjk; simp [i₀]
    · have hne : i₀.1 ≠ k.1 := fun heq ↦ hjk (Fin.ext heq)
      simp [i₀, hjk, hne]
  · intro i _ hi
    have hne : i.1 ≠ j.1 := fun heq ↦ hi (Fin.ext heq)
    simp [hne]
  · intro hi; exact absurd (Finset.mem_univ i₀) hi

/-- Nonnegative oblique manifold `\mathcal{B}_p = \mathcal{M}_p ∩ ℝ_+^{d × r}`, defined over
`Matrix.unitColNormSet (Fin d) (Fin r)`. -/
def obliqueNonnegSet (d r : ℕ) : Set (Matrix (Fin d) (Fin r) ℝ) :=
  Matrix.unitColNormSet (Fin d) (Fin r) ∩ nonnegMatrices (Fin d) (Fin r)

/-- Every matrix in `orthogonalNonnegSet d r` lies in `obliqueNonnegSet d r`. -/
theorem orthogonalNonnegSet_subset_obliqueNonnegSet (d r : ℕ) :
    orthogonalNonnegSet d r ⊆ obliqueNonnegSet d r := fun _ hU ↦
  ⟨Matrix.stiefelMatrixSet_subset_unitColNormSet (Fin d) (Fin r) hU.2, hU.1⟩

/-- Tangent space `\mathcal{T}_{\mathcal{M}_p}(U)` at `U` to the oblique manifold. -/
def obliqueTangentSpace {d r : ℕ} (U : Matrix (Fin d) (Fin r) ℝ) :
    Set (Matrix (Fin d) (Fin r) ℝ) :=
  {D | ∀ j : Fin r, ∑ i : Fin d, U i j * D i j = 0}

/-- Riemannian gradient on `\mathcal{M}_p`:
`\mathrm{grad}\, \psi(U) = G - U \mathrm{diag}(Uᵀ G)` for Euclidean gradient `G`. -/
def riemannianGrad {d r : ℕ} (U G : Matrix (Fin d) (Fin r) ℝ) :
    Matrix (Fin d) (Fin r) ℝ :=
  G - U * Matrix.diagonal (fun j ↦ ∑ i : Fin d, U i j * G i j)

/-- For `U ∈ Matrix.unitColNormSet (Fin d) (Fin r)`, `riemannianGrad U G` lies in
`obliqueTangentSpace U`. -/
theorem riemannianGrad_mem_obliqueTangentSpace {d r : ℕ} {U G : Matrix (Fin d) (Fin r) ℝ}
    (hU : U ∈ Matrix.unitColNormSet (Fin d) (Fin r)) :
    riemannianGrad U G ∈ obliqueTangentSpace U := by
  intro j
  have hnorm : ∑ i : Fin d, U i j * U i j = 1 := by
    simpa only [sq] using hU j
  simp only [riemannianGrad, Matrix.sub_apply, Matrix.mul_diagonal, mul_sub,
    Finset.sum_sub_distrib]
  have hsum : ∑ i : Fin d, U i j * (U i j * ∑ i' : Fin d, U i' j * G i' j) =
      (∑ i : Fin d, U i j * U i j) * ∑ i' : Fin d, U i' j * G i' j := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hsum, hnorm, one_mul, sub_self]

/-- The orthogonal projection residual `G - riemannianGrad U G` is Frobenius-orthogonal to
`obliqueTangentSpace U`. -/
theorem inner_sub_riemannianGrad_eq_zero {d r : ℕ} {U G D : Matrix (Fin d) (Fin r) ℝ}
    (hD : D ∈ obliqueTangentSpace U) :
    ⟪G - riemannianGrad U G, D⟫_ℝ = 0 := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul]
  have hsub : G - riemannianGrad U G =
      U * Matrix.diagonal (fun j ↦ ∑ i : Fin d, U i j * G i j) := by
    simp [riemannianGrad]
  rw [hsub]
  simp only [Matrix.mul_diagonal]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hj : ∑ i : Fin d, (U i j * ∑ i' : Fin d, U i' j * G i' j) * D i j =
      (∑ i' : Fin d, U i' j * G i' j) * ∑ i : Fin d, U i j * D i j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hj, hD j, mul_zero]

/-- Scaled all-ones vector `a = e / √r ∈ ℝ^r`. -/
def unitAllOnes (r : ℕ) : Fin r → ℝ :=
  fun _ ↦ ((r : ℝ).sqrt)⁻¹

/-- Orthogonality penalty term `‖U a‖_2^2 - 1`. -/
def penaltyTerm {d r : ℕ} (U : Matrix (Fin d) (Fin r) ℝ) : ℝ :=
  ‖(WithLp.toLp 2 (U.mulVec (unitAllOnes r)) : EuclideanSpace ℝ (Fin d))‖ ^ 2 - 1

/-- Penalized basis subproblem objective `P_σ(U) = l(U) + σ (‖U a‖_2^2 - 1)`. -/
def penalizedBasisObj {d r : ℕ} (l : Matrix (Fin d) (Fin r) ℝ → ℝ) (σ : ℝ)
    (U : Matrix (Fin d) (Fin r) ℝ) : ℝ :=
  l U + σ * penaltyTerm U

/-- Definitional formula for `penalizedBasisObj`. -/
theorem penalizedBasisObj_def {d r : ℕ} (l : Matrix (Fin d) (Fin r) ℝ → ℝ) (σ : ℝ)
    (U : Matrix (Fin d) (Fin r) ℝ) :
    penalizedBasisObj l σ U = l U + σ * penaltyTerm U := (rfl)

/-- For `0 < r` and `U ∈ obliqueNonnegSet d r`, the penalty term satisfies `0 ≤ penaltyTerm U`
and `penaltyTerm U = 0 ↔ U ∈ orthogonalNonnegSet d r`. -/
theorem penaltyTerm_nonneg_and_eq_zero_iff {d r : ℕ} (hr : 0 < r)
    {U : Matrix (Fin d) (Fin r) ℝ} (hU : U ∈ obliqueNonnegSet d r) :
    0 ≤ penaltyTerm U ∧ (penaltyTerm U = 0 ↔ U ∈ orthogonalNonnegSet d r) := by
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.2 hr
  have hU_nonneg : ∀ i j, 0 ≤ U i j := mem_nonnegMatrices_iff.1 hU.2
  have hdiag_one : ∀ j : Fin r, (Uᵀ * U) j j = 1 := by
    intro j
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, ← sq] using hU.1 j
  have hoff_nonneg : ∀ j k : Fin r, 0 ≤ (Uᵀ * U) j k := fun j k ↦ by
    rw [Matrix.mul_apply]
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hU_nonneg i j) (hU_nonneg i k)
  have hnorm_sq : penaltyTerm U = (r : ℝ)⁻¹ * ∑ j : Fin r, ∑ k : Fin r,
      (if j = k then (0 : ℝ) else (Uᵀ * U) j k) := by
    rw [penaltyTerm, EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs, Matrix.mulVec, dotProduct, unitAllOnes]
    have hsum_i : ∑ i : Fin d, (∑ j : Fin r, U i j * ((r : ℝ).sqrt)⁻¹) ^ 2 =
        (r : ℝ)⁻¹ * ∑ j : Fin r, ∑ k : Fin r, (Uᵀ * U) j k := by
      have hfactor : ∀ i : Fin d,
          (∑ j : Fin r, U i j * ((r : ℝ).sqrt)⁻¹) ^ 2 =
            (r : ℝ)⁻¹ * ∑ j : Fin r, ∑ k : Fin r, U i j * U i k := by
        intro i
        rw [← Finset.sum_mul, mul_pow, inv_pow, Real.sq_sqrt hr_pos.le, sq,
          Finset.sum_mul_sum, mul_comm]
      have hrew : ∑ i : Fin d, (∑ j : Fin r, U i j * ((r : ℝ).sqrt)⁻¹) ^ 2 =
          (r : ℝ)⁻¹ * ∑ i : Fin d, ∑ j : Fin r, ∑ k : Fin r, U i j * U i k := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ hfactor i
      rw [hrew]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [Matrix.mul_apply, Matrix.transpose_apply]
    rw [hsum_i]
    have hsplit : ∑ j : Fin r, ∑ k : Fin r, (Uᵀ * U) j k =
        (∑ j : Fin r, (Uᵀ * U) j j) +
          ∑ j : Fin r, ∑ k : Fin r, (if j = k then (0 : ℝ) else (Uᵀ * U) j k) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hsum_ite : ∑ k : Fin r, (Uᵀ * U) j k =
          ∑ k : Fin r, ((if j = k then (Uᵀ * U) j k else 0) +
            (if j = k then 0 else (Uᵀ * U) j k)) :=
        Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> ring
      rw [hsum_ite, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj; simp [Ne.symm hkj]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [hsplit]
    have hsum_diag : ∑ j : Fin r, (Uᵀ * U) j j = (r : ℝ) := by
      simp only [hdiag_one, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
    rw [hsum_diag, mul_add, inv_mul_cancel₀ hr_pos.ne', add_sub_cancel_left]
  have hnonneg : 0 ≤ penaltyTerm U := by
    rw [hnorm_sq]
    refine mul_nonneg (inv_nonneg.2 hr_pos.le) (Finset.sum_nonneg fun j _ ↦
      Finset.sum_nonneg fun k _ ↦ ?_)
    split_ifs
    · exact le_rfl
    · exact hoff_nonneg j k
  refine ⟨hnonneg, ?_⟩
  rw [hnorm_sq, mul_eq_zero, or_iff_right (inv_ne_zero hr_pos.ne')]
  have hsum_nonneg : ∀ j ∈ (Finset.univ : Finset (Fin r)),
      0 ≤ ∑ k : Fin r, (if j = k then (0 : ℝ) else (Uᵀ * U) j k) := fun j _ ↦
    Finset.sum_nonneg fun k _ ↦ by split_ifs <;> [exact le_rfl; exact hoff_nonneg j k]
  rw [Finset.sum_eq_zero_iff_of_nonneg hsum_nonneg]
  constructor
  · intro hz
    refine ⟨hU.2, ?_⟩
    rw [Matrix.isOrthonormalCols_iff]
    ext j k
    by_cases hjk : j = k
    · subst hjk; rw [hdiag_one j, Matrix.one_apply_eq]
    · have hj := hz j (Finset.mem_univ j)
      rw [Finset.sum_eq_zero_iff_of_nonneg (fun k' _ ↦ by
        split_ifs <;> [exact le_rfl; exact hoff_nonneg j k'])] at hj
      have hk := hj k (Finset.mem_univ k)
      simp only [hjk, ↓reduceIte] at hk
      rw [hk, Matrix.one_apply_ne hjk]
  · intro hU_orth j _
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    split_ifs with hjk
    · rfl
    · rw [Matrix.isOrthonormalCols_iff.1 hU_orth.2, Matrix.one_apply_ne hjk]

/-- Smooth constrained Fermat optimality rule on `Matrix d r ℝ`: if `U ∈ S` minimizes `φ` on `S`
and `HasGradientAt φ g U`, then `-g ∈ VariationalAnalysis.innerLimitingNormalCone S U`. -/
theorem neg_grad_mem_innerLimitingNormalCone_of_isMinOn {d r : ℕ}
    {S : Set (Matrix (Fin d) (Fin r) ℝ)} {φ : Matrix (Fin d) (Fin r) ℝ → ℝ}
    {g U : Matrix (Fin d) (Fin r) ℝ}
    (hU : U ∈ S) (hmin : IsMinOn φ S U) (hgrad : HasGradientAt φ g U) :
    -g ∈ VariationalAnalysis.innerLimitingNormalCone S U := by
  refine VariationalAnalysis.innerFrechetNormalCone_subset_innerLimitingNormalCone S U ?_
  rw [VariationalAnalysis.mem_innerFrechetNormalCone_iff_exists_pos]
  refine ⟨hU, fun ε hε ↦ ?_⟩
  have ho := (hasGradientAt_iff_isLittleO.1 hgrad).bound hε
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 ho
  refine ⟨δ, hδ, fun V hV hnorm ↦ ?_⟩
  have hdist : dist V U < δ := by rwa [dist_eq_norm]
  have hb := hball hdist
  have hminV : φ U ≤ φ V := hmin hV
  have h1 : φ V - φ U - ⟪g, V - U⟫_ℝ ≤ ‖φ V - φ U - ⟪g, V - U⟫_ℝ‖ := Real.le_norm_self _
  rw [inner_neg_left]
  linarith

end BasisGeometry

section ObjectivesAndGradients

private lemma hasGradientAt_add_real {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F] {φ ψ : F → ℝ} {gφ gψ x : F}
    (hφ : HasGradientAt φ gφ x) (hψ : HasGradientAt ψ gψ x) :
    HasGradientAt (fun z ↦ φ z + ψ z) (gφ + gψ) x := by
  rw [hasGradientAt_iff_isLittleO] at hφ hψ ⊢
  have heq : (fun z : F ↦ (φ z + ψ z) - (φ x + ψ x) - ⟪gφ + gψ, z - x⟫_ℝ) =
      (fun z : F ↦ (φ z - φ x - ⟪gφ, z - x⟫_ℝ) + (ψ z - ψ x - ⟪gψ, z - x⟫_ℝ)) := by
    ext z; rw [inner_add_left]; ring
  rw [heq]
  exact hφ.add hψ

private lemma hasGradientAt_const_mul_mat {ι κ : Type*} [Fintype ι] [Fintype κ]
    {φ : Matrix ι κ ℝ → ℝ} {g x : Matrix ι κ ℝ} (c : ℝ)
    (hφ : HasGradientAt φ g x) :
    HasGradientAt (fun z ↦ c * φ z) (c • g) x := by
  rw [hasGradientAt_iff_isLittleO] at hφ ⊢
  have heq : (fun z : Matrix ι κ ℝ ↦ c * φ z - c * φ x - ⟪c • g, z - x⟫_ℝ) =
      fun z : Matrix ι κ ℝ ↦ c * (φ z - φ x - ⟪g, z - x⟫_ℝ) := by
    ext z
    have hsmul : ⟪c • g, z - x⟫_ℝ = c * ⟪g, z - x⟫_ℝ := by
      simpa only [conj_trivial] using Matrix.frobenius_inner_smul_left c g (z - x)
    rw [hsmul]
    ring
  rw [heq]
  exact hφ.const_mul_left c

/-- Client data-reconstruction loss `f_p(U_p, V) = ‖X_p - U_p * V‖_F^2`. -/
def localLoss {d r n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (U : Matrix (Fin d) (Fin r) ℝ) (V : Matrix (Fin r) (Fin n) ℝ) : ℝ :=
  ‖X - U * V‖ ^ 2

/-- Definitional formula for `localLoss`. -/
theorem localLoss_def {d r n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (U : Matrix (Fin d) (Fin r) ℝ) (V : Matrix (Fin r) (Fin n) ℝ) :
    localLoss X U V = ‖X - U * V‖ ^ 2 := (rfl)

/-- `0 ≤ localLoss X U V`. -/
theorem localLoss_nonneg {d r n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (U : Matrix (Fin d) (Fin r) ℝ) (V : Matrix (Fin r) (Fin n) ℝ) :
    0 ≤ localLoss X U V :=
  sq_nonneg _

/-- Smooth partial gradient `∇_V f_p(U, V) = 2 Uᵀ (U V - X)`. -/
def gradVLocalLoss {d r n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (U : Matrix (Fin d) (Fin r) ℝ) (V : Matrix (Fin r) (Fin n) ℝ) : Matrix (Fin r) (Fin n) ℝ :=
  (2 : ℝ) • (Uᵀ * (U * V - X))

/-- Definitional formula for `gradVLocalLoss`. -/
theorem gradVLocalLoss_def {d r n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (U : Matrix (Fin d) (Fin r) ℝ) (V : Matrix (Fin r) (Fin n) ℝ) :
    gradVLocalLoss X U V = (2 : ℝ) • (Uᵀ * (U * V - X)) := (rfl)

/-- Smooth partial gradient `∇_U f_p(U, V) = 2 (U V - X) Vᵀ`. -/
def gradULocalLoss {d r n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (U : Matrix (Fin d) (Fin r) ℝ) (V : Matrix (Fin r) (Fin n) ℝ) : Matrix (Fin d) (Fin r) ℝ :=
  (2 : ℝ) • ((U * V - X) * Vᵀ)

/-- Definitional formula for `gradULocalLoss`. -/
theorem gradULocalLoss_def {d r n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (U : Matrix (Fin d) (Fin r) ℝ) (V : Matrix (Fin r) (Fin n) ℝ) :
    gradULocalLoss X U V = (2 : ℝ) • ((U * V - X) * Vᵀ) := (rfl)

/-- Frobenius gradient of `V ↦ localLoss X U V` is `gradVLocalLoss X U V`. -/
theorem hasGradientAt_localLoss_V {d r n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (U : Matrix (Fin d) (Fin r) ℝ) (V : Matrix (Fin r) (Fin n) ℝ) :
    HasGradientAt (fun V' ↦ localLoss X U V') (gradVLocalLoss X U V) V := by
  rw [hasGradientAt_iff_isLittleO]
  exact hasGradientAt_iff_isLittleO.1 (Matrix.hasGradientAt_frobenius_norm_sq_sub_mul_right X U V)

/-- Frobenius gradient of `U ↦ localLoss X U V` is `gradULocalLoss X U V`. -/
theorem hasGradientAt_localLoss_U {d r n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (U : Matrix (Fin d) (Fin r) ℝ) (V : Matrix (Fin r) (Fin n) ℝ) :
    HasGradientAt (fun U' ↦ localLoss X U' V) (gradULocalLoss X U V) U := by
  rw [hasGradientAt_iff_isLittleO]
  exact hasGradientAt_iff_isLittleO.1 (Matrix.hasGradientAt_frobenius_norm_sq_sub_mul_left X U V)

/-- Simplification of `gradVLocalLoss X U V` when `U.IsOrthonormalCols`:
`gradVLocalLoss X U V = 2 • V - 2 • (Uᵀ * X)`. -/
theorem gradVLocalLoss_of_isOrthonormalCols {d r n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    {U : Matrix (Fin d) (Fin r) ℝ} (hU : U.IsOrthonormalCols)
    (V : Matrix (Fin r) (Fin n) ℝ) :
    gradVLocalLoss X U V = (2 : ℝ) • V - (2 : ℝ) • (Uᵀ * X) := by
  rw [gradVLocalLoss, Matrix.mul_sub, ← Matrix.mul_assoc, Matrix.isOrthonormalCols_iff.1 hU,
    Matrix.one_mul, smul_sub]

/-- Lipschitz constant `L_2 = 2` for `V ↦ ∇_V f_p(U_p, V)` at feasible `U_p`. -/
def L2 : ℝ := 2

/-- Definitional value `L2 = 2`. -/
@[simp]
theorem L2_eq : L2 = 2 := (rfl)

/-- `0 < L2`. -/
theorem L2_pos : 0 < L2 := by norm_num [L2]

/-- Lipschitz constant `L_{3,p} = 2 ‖X_p‖_F` for `U_p ↦ ∇_V f_p(U_p, V)`. -/
def localUGradLip {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) : ℝ :=
  2 * ‖X‖

/-- Definitional formula for `localUGradLip`. -/
theorem localUGradLip_def {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) :
    localUGradLip X = 2 * ‖X‖ := (rfl)

/-- `0 ≤ localUGradLip X`. -/
theorem localUGradLip_nonneg {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) :
    0 ≤ localUGradLip X :=
  mul_nonneg zero_le_two (norm_nonneg X)

/-- `0 < localUGradLip X` whenever `X ≠ 0`. -/
theorem localUGradLip_pos {d n : ℕ} {X : Matrix (Fin d) (Fin n) ℝ} (hX : X ≠ 0) :
    0 < localUGradLip X :=
  mul_pos zero_lt_two (norm_pos_iff.2 hX)

/-- `V`-gradient Lipschitz bound: for `U.IsOrthonormalCols`,
`‖∇_V f_p(U, V₁) - ∇_V f_p(U, V₂)‖_F ≤ L2 * ‖V₁ - V₂‖_F`. -/
theorem norm_gradVLocalLoss_sub_V_le {d r n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    {U : Matrix (Fin d) (Fin r) ℝ} (hU : U.IsOrthonormalCols)
    (V₁ V₂ : Matrix (Fin r) (Fin n) ℝ) :
    ‖gradVLocalLoss X U V₁ - gradVLocalLoss X U V₂‖ ≤ L2 * ‖V₁ - V₂‖ := by
  rw [gradVLocalLoss_of_isOrthonormalCols X hU V₁, gradVLocalLoss_of_isOrthonormalCols X hU V₂,
    sub_sub_sub_cancel_right, ← smul_sub, norm_smul, Real.norm_of_nonneg zero_le_two, L2_eq]

/-- `U`-gradient Lipschitz bound: for feasible `U₁, U₂` (`IsOrthonormalCols`),
`‖∇_V f_p(U₁, V) - ∇_V f_p(U₂, V)‖_F ≤ localUGradLip X * ‖U₁ - U₂‖_F`. -/
theorem norm_gradVLocalLoss_sub_U_le {d r n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    {U₁ U₂ : Matrix (Fin d) (Fin r) ℝ} (hU₁ : U₁.IsOrthonormalCols) (hU₂ : U₂.IsOrthonormalCols)
    (V : Matrix (Fin r) (Fin n) ℝ) :
    ‖gradVLocalLoss X U₁ V - gradVLocalLoss X U₂ V‖ ≤ localUGradLip X * ‖U₁ - U₂‖ := by
  rw [gradVLocalLoss_of_isOrthonormalCols X hU₁ V, gradVLocalLoss_of_isOrthonormalCols X hU₂ V,
    sub_sub_sub_cancel_left, ← smul_sub, ← Matrix.sub_mul, ← Matrix.transpose_sub, norm_smul,
    Real.norm_of_nonneg zero_le_two, localUGradLip_def]
  calc 2 * ‖(U₂ - U₁)ᵀ * X‖
      ≤ 2 * (‖(U₂ - U₁)ᵀ‖ * ‖X‖) :=
        mul_le_mul_of_nonneg_left (Matrix.frobenius_norm_mul _ _) zero_le_two
    _ = 2 * ‖X‖ * ‖U₁ - U₂‖ := by rw [Matrix.frobenius_norm_transpose, norm_sub_rev]; ring

/-- Proximal basis subproblem objective `l(U) = f_p(U, V) + (ρ₁ / 2) ‖U - U₀‖_F^2`. -/
def basisSubproblemObj {d r n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (V : Matrix (Fin r) (Fin n) ℝ) (ρ₁ : ℝ) (U₀ U : Matrix (Fin d) (Fin r) ℝ) : ℝ :=
  localLoss X U V + (ρ₁ / 2) * ‖U - U₀‖ ^ 2

/-- Definitional formula for `basisSubproblemObj`. -/
theorem basisSubproblemObj_def {d r n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (V : Matrix (Fin r) (Fin n) ℝ) (ρ₁ : ℝ) (U₀ U : Matrix (Fin d) (Fin r) ℝ) :
    basisSubproblemObj X V ρ₁ U₀ U = localLoss X U V + (ρ₁ / 2) * ‖U - U₀‖ ^ 2 := (rfl)

/-- Gradient of `basisSubproblemObj X V ρ₁ U₀` at `U`:
`∇_U f_p(U, V) + ρ₁ (U - U₀)`. -/
def gradBasisSubproblemObj {d r n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (V : Matrix (Fin r) (Fin n) ℝ) (ρ₁ : ℝ) (U₀ U : Matrix (Fin d) (Fin r) ℝ) :
    Matrix (Fin d) (Fin r) ℝ :=
  gradULocalLoss X U V + ρ₁ • (U - U₀)

/-- Definitional formula for `gradBasisSubproblemObj`. -/
theorem gradBasisSubproblemObj_def {d r n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (V : Matrix (Fin r) (Fin n) ℝ) (ρ₁ : ℝ) (U₀ U : Matrix (Fin d) (Fin r) ℝ) :
    gradBasisSubproblemObj X V ρ₁ U₀ U = gradULocalLoss X U V + ρ₁ • (U - U₀) := (rfl)

/-- Frobenius gradient of `U ↦ (ρ₁ / 2) ‖U - U₀‖_F^2` at `U` is `ρ₁ • (U - U₀)`. -/
private lemma hasGradientAt_half_norm_sq_sub {d r : ℕ} (ρ₁ : ℝ)
    (U₀ U : Matrix (Fin d) (Fin r) ℝ) :
    HasGradientAt (fun U' : Matrix (Fin d) (Fin r) ℝ ↦ (ρ₁ / 2) * ‖U' - U₀‖ ^ 2)
      (ρ₁ • (U - U₀)) U := by
  have hraw := hasGradientAt_iff_isLittleO.1
    (Matrix.hasGradientAt_frobenius_norm_sq_sub_mul_left U₀ U (1 : Matrix (Fin r) (Fin r) ℝ))
  have hnorm : HasGradientAt (fun U' : Matrix (Fin d) (Fin r) ℝ ↦ ‖U' - U₀‖ ^ 2)
      ((2 : ℝ) • (U - U₀)) U := by
    rw [hasGradientAt_iff_isLittleO]
    simpa only [Matrix.mul_one, Matrix.transpose_one, ← norm_sub_rev U₀] using hraw
  have hscaled := hasGradientAt_const_mul_mat (ρ₁ / 2) hnorm
  have hsmul : (ρ₁ / 2) • ((2 : ℝ) • (U - U₀)) = ρ₁ • (U - U₀) := by
    ext i j; simp [smul_eq_mul]; ring
  rwa [hsmul] at hscaled

/-- Exact Frobenius gradient of `basisSubproblemObj X V ρ₁ U₀` at `U`. -/
theorem hasGradientAt_basisSubproblemObj {d r n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (V : Matrix (Fin r) (Fin n) ℝ) (ρ₁ : ℝ) (U₀ U : Matrix (Fin d) (Fin r) ℝ) :
    HasGradientAt (fun U' ↦ basisSubproblemObj X V ρ₁ U₀ U')
      (gradBasisSubproblemObj X V ρ₁ U₀ U) U :=
  hasGradientAt_add_real (hasGradientAt_localLoss_U X U V) (hasGradientAt_half_norm_sq_sub ρ₁ U₀ U)

/-- `basisSubproblemObj` is continuous on `Matrix (Fin d) (Fin r) ℝ`. -/
theorem continuous_basisSubproblemObj {d r n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (V : Matrix (Fin r) (Fin n) ℝ) (ρ₁ : ℝ) (U₀ : Matrix (Fin d) (Fin r) ℝ) :
    Continuous (fun U ↦ basisSubproblemObj X V ρ₁ U₀ U) :=
  continuous_iff_continuousAt.2 fun U ↦ (hasGradientAt_basisSubproblemObj X V ρ₁ U₀ U).continuousAt

/-- Compactness existence of a global minimizer to `basisSubproblemObj` over
`orthogonalNonnegSet d r` whenever `r ≤ d`. -/
theorem exists_isMinOn_basisSubproblem {d r n : ℕ} (hrd : r ≤ d)
    (X : Matrix (Fin d) (Fin n) ℝ) (V : Matrix (Fin r) (Fin n) ℝ) (ρ₁ : ℝ)
    (U₀ : Matrix (Fin d) (Fin r) ℝ) :
    ∃ Ustar ∈ orthogonalNonnegSet d r,
      IsMinOn (fun U ↦ basisSubproblemObj X V ρ₁ U₀ U) (orthogonalNonnegSet d r) Ustar :=
  (isCompact_orthogonalNonnegSet d r).exists_isMinOn (nonempty_orthogonalNonnegSet hrd)
    (continuous_basisSubproblemObj X V ρ₁ U₀).continuousOn

/-- Average smooth loss `f({U_p}, V) = m⁻¹ ∑_p f_p(U_p, V)`. -/
def avgLocalLoss {m : ℕ} {d : Fin m → ℕ} {r n : ℕ}
    (X : ∀ p : Fin m, Matrix (Fin (d p)) (Fin n) ℝ)
    (U : ∀ p : Fin m, Matrix (Fin (d p)) (Fin r) ℝ)
    (V : Matrix (Fin r) (Fin n) ℝ) : ℝ :=
  (m : ℝ)⁻¹ * ∑ p : Fin m, localLoss (X p) (U p) V

/-- Definitional formula for `avgLocalLoss`. -/
theorem avgLocalLoss_def {m : ℕ} {d : Fin m → ℕ} {r n : ℕ}
    (X : ∀ p : Fin m, Matrix (Fin (d p)) (Fin n) ℝ)
    (U : ∀ p : Fin m, Matrix (Fin (d p)) (Fin r) ℝ)
    (V : Matrix (Fin r) (Fin n) ℝ) :
    avgLocalLoss X U V = (m : ℝ)⁻¹ * ∑ p : Fin m, localLoss (X p) (U p) V := (rfl)

/-- Global `V`-gradient `∇_V f({U_p}, V) = m⁻¹ ∑_p ∇_V f_p(U_p, V)`. -/
def gradVAvgLocalLoss {m : ℕ} {d : Fin m → ℕ} {r n : ℕ}
    (X : ∀ p : Fin m, Matrix (Fin (d p)) (Fin n) ℝ)
    (U : ∀ p : Fin m, Matrix (Fin (d p)) (Fin r) ℝ)
    (V : Matrix (Fin r) (Fin n) ℝ) : Matrix (Fin r) (Fin n) ℝ :=
  (m : ℝ)⁻¹ • ∑ p : Fin m, gradVLocalLoss (X p) (U p) V

/-- Definitional formula for `gradVAvgLocalLoss`. -/
theorem gradVAvgLocalLoss_def {m : ℕ} {d : Fin m → ℕ} {r n : ℕ}
    (X : ∀ p : Fin m, Matrix (Fin (d p)) (Fin n) ℝ)
    (U : ∀ p : Fin m, Matrix (Fin (d p)) (Fin r) ℝ)
    (V : Matrix (Fin r) (Fin n) ℝ) :
    gradVAvgLocalLoss X U V = (m : ℝ)⁻¹ • ∑ p : Fin m, gradVLocalLoss (X p) (U p) V := (rfl)

private lemma hasGradientAt_sum_localLoss_V {m : ℕ} {d : Fin m → ℕ} {r n : ℕ}
    (X : ∀ p : Fin m, Matrix (Fin (d p)) (Fin n) ℝ)
    (U : ∀ p : Fin m, Matrix (Fin (d p)) (Fin r) ℝ)
    (V : Matrix (Fin r) (Fin n) ℝ) :
    ∀ s : Finset (Fin m),
      HasGradientAt (fun V' ↦ ∑ p ∈ s, localLoss (X p) (U p) V')
        (∑ p ∈ s, gradVLocalLoss (X p) (U p) V) V := by
  classical
  intro s
  have hz : HasGradientAt (fun _ : Matrix (Fin r) (Fin n) ℝ ↦ (0 : ℝ)) 0 V := by
    rw [hasGradientAt_iff_isLittleO]
    simp
  refine Finset.induction_on s hz fun p s hp ih ↦ ?_
  simp_rw [Finset.sum_insert hp]
  exact hasGradientAt_add_real (hasGradientAt_localLoss_V (X p) (U p) V) ih

/-- Exact Frobenius gradient of `V ↦ avgLocalLoss X U V` is `gradVAvgLocalLoss X U V`. -/
theorem hasGradientAt_avgLocalLoss_V {m : ℕ} {d : Fin m → ℕ} {r n : ℕ}
    (X : ∀ p : Fin m, Matrix (Fin (d p)) (Fin n) ℝ)
    (U : ∀ p : Fin m, Matrix (Fin (d p)) (Fin r) ℝ)
    (V : Matrix (Fin r) (Fin n) ℝ) :
    HasGradientAt (fun V' ↦ avgLocalLoss X U V') (gradVAvgLocalLoss X U V) V :=
  hasGradientAt_const_mul_mat (m : ℝ)⁻¹ (hasGradientAt_sum_localLoss_V X U V Finset.univ)

/-- Global `V`-gradient Lipschitz bound: when every `U p` has orthonormal columns and `0 < m`,
`‖∇_V f({U_p}, V₁) - ∇_V f({U_p}, V₂)‖_F ≤ L2 * ‖V₁ - V₂‖_F`. -/
theorem norm_gradVAvgLocalLoss_sub_le {m : ℕ} {d : Fin m → ℕ} {r n : ℕ}
    (hm : 0 < m) (X : ∀ p : Fin m, Matrix (Fin (d p)) (Fin n) ℝ)
    {U : ∀ p : Fin m, Matrix (Fin (d p)) (Fin r) ℝ}
    (hU : ∀ p, (U p).IsOrthonormalCols) (V₁ V₂ : Matrix (Fin r) (Fin n) ℝ) :
    ‖gradVAvgLocalLoss X U V₁ - gradVAvgLocalLoss X U V₂‖ ≤ L2 * ‖V₁ - V₂‖ := by
  rw [gradVAvgLocalLoss, gradVAvgLocalLoss, ← smul_sub, ← Finset.sum_sub_distrib,
    norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg m))]
  have hsum : ‖∑ p : Fin m, (gradVLocalLoss (X p) (U p) V₁ - gradVLocalLoss (X p) (U p) V₂)‖ ≤
      ∑ p : Fin m, L2 * ‖V₁ - V₂‖ :=
    (norm_sum_le Finset.univ _).trans
      (Finset.sum_le_sum fun p _ ↦ norm_gradVLocalLoss_sub_V_le (X p) (hU p) V₁ V₂)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm
  calc (m : ℝ)⁻¹ *
        ‖∑ p : Fin m, (gradVLocalLoss (X p) (U p) V₁ - gradVLocalLoss (X p) (U p) V₂)‖
      ≤ (m : ℝ)⁻¹ * ((m : ℝ) * (L2 * ‖V₁ - V₂‖)) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hm_pos.le)
    _ = L2 * ‖V₁ - V₂‖ := by field_simp [hm_pos.ne']

/-- Global composite objective `F({U_p}, V) = f({U_p}, V) + μ ‖V‖_{2,1}`. -/
def globalObj {m : ℕ} {d : Fin m → ℕ} {r n : ℕ}
    (X : ∀ p : Fin m, Matrix (Fin (d p)) (Fin n) ℝ) (μ : ℝ)
    (U : ∀ p : Fin m, Matrix (Fin (d p)) (Fin r) ℝ)
    (V : Matrix (Fin r) (Fin n) ℝ) : ℝ :=
  avgLocalLoss X U V + μ * rowL21Norm V

/-- Definitional formula for `globalObj`. -/
theorem globalObj_def {m : ℕ} {d : Fin m → ℕ} {r n : ℕ}
    (X : ∀ p : Fin m, Matrix (Fin (d p)) (Fin n) ℝ) (μ : ℝ)
    (U : ∀ p : Fin m, Matrix (Fin (d p)) (Fin r) ℝ)
    (V : Matrix (Fin r) (Fin n) ℝ) :
    globalObj X μ U V = avgLocalLoss X U V + μ * rowL21Norm V := (rfl)

/-- On `nonnegMatrices`, `globalObj` equals
`avgLocalLoss X U V + (sparseNonnegReg μ V).toReal`. -/
theorem globalObj_eq_avgLocalLoss_add_toReal {m : ℕ} {d : Fin m → ℕ} {r n : ℕ}
    (X : ∀ p : Fin m, Matrix (Fin (d p)) (Fin n) ℝ) (μ : ℝ)
    (U : ∀ p : Fin m, Matrix (Fin (d p)) (Fin r) ℝ)
    {V : Matrix (Fin r) (Fin n) ℝ} (hV : V ∈ nonnegMatrices (Fin r) (Fin n)) :
    globalObj X μ U V = avgLocalLoss X U V + (sparseNonnegReg μ V).toReal := by
  rw [globalObj, sparseNonnegReg_of_mem hV, EReal.toReal_coe]

/-- When `0 ≤ μ`, `0 ≤ globalObj X μ U V`. -/
theorem globalObj_nonneg {m : ℕ} {d : Fin m → ℕ} {r n : ℕ}
    (X : ∀ p : Fin m, Matrix (Fin (d p)) (Fin n) ℝ) {μ : ℝ} (hμ : 0 ≤ μ)
    (U : ∀ p : Fin m, Matrix (Fin (d p)) (Fin r) ℝ)
    (V : Matrix (Fin r) (Fin n) ℝ) :
    0 ≤ globalObj X μ U V := by
  rw [globalObj]
  refine add_nonneg (mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg m))
    (Finset.sum_nonneg fun p _ ↦ localLoss_nonneg _ _ _))
    (mul_nonneg hμ (rowL21Norm_nonneg V))

/-- Optimal value `F^\star` of `globalObj` over `U_p ∈ orthogonalNonnegSet (d p) r` and `V ≥ 0`. -/
def optimalValue {m : ℕ} {d : Fin m → ℕ} (r n : ℕ)
    (X : ∀ p : Fin m, Matrix (Fin (d p)) (Fin n) ℝ) (μ : ℝ) : ℝ :=
  sInf {y : ℝ | ∃ (U : ∀ p : Fin m, Matrix (Fin (d p)) (Fin r) ℝ)
    (V : Matrix (Fin r) (Fin n) ℝ),
    (∀ p, U p ∈ orthogonalNonnegSet (d p) r) ∧ V ∈ nonnegMatrices (Fin r) (Fin n) ∧
      y = globalObj X μ U V}

/-- `0 ≤ optimalValue r n X μ` when `0 ≤ μ`. -/
theorem optimalValue_nonneg {m : ℕ} {d : Fin m → ℕ} (r n : ℕ)
    (X : ∀ p : Fin m, Matrix (Fin (d p)) (Fin n) ℝ) {μ : ℝ} (hμ : 0 ≤ μ) :
    0 ≤ optimalValue r n X μ := by
  rw [optimalValue]
  by_cases hne : {y : ℝ | ∃ (U : ∀ p : Fin m, Matrix (Fin (d p)) (Fin r) ℝ)
      (V : Matrix (Fin r) (Fin n) ℝ),
      (∀ p, U p ∈ orthogonalNonnegSet (d p) r) ∧ V ∈ nonnegMatrices (Fin r) (Fin n) ∧
        y = globalObj X μ U V}.Nonempty
  · refine le_csInf hne ?_
    rintro _ ⟨U, V, _, _, rfl⟩
    exact globalObj_nonneg X hμ U V
  · rw [Set.not_nonempty_iff_eq_empty.1 hne, Real.sInf_empty]

/-- For every feasible `(U, V)`, `optimalValue r n X μ ≤ globalObj X μ U V` (`0 ≤ μ`). -/
theorem optimalValue_le_globalObj {m : ℕ} {d : Fin m → ℕ} {r n : ℕ}
    (X : ∀ p : Fin m, Matrix (Fin (d p)) (Fin n) ℝ) {μ : ℝ} (hμ : 0 ≤ μ)
    {U : ∀ p : Fin m, Matrix (Fin (d p)) (Fin r) ℝ}
    {V : Matrix (Fin r) (Fin n) ℝ}
    (hU : ∀ p, U p ∈ orthogonalNonnegSet (d p) r)
    (hV : V ∈ nonnegMatrices (Fin r) (Fin n)) :
    optimalValue r n X μ ≤ globalObj X μ U V := by
  refine csInf_le ⟨0, ?_⟩ ⟨U, V, hU, hV, rfl⟩
  rintro _ ⟨U', V', _, _, rfl⟩
  exact globalObj_nonneg X hμ U' V'

end ObjectivesAndGradients

/-- Iterate and parameter sequence for federated alternating minimization with communication rounds
`s ≥ 1` and local update steps `k = 0, ..., τ`. -/
@[ext]
structure FedSONMFSeq (m : ℕ) (d : Fin m → ℕ) (r n : ℕ) where
  /-- Client nonnegative data matrices `X_p ∈ ℝ^{d_p × n}`. -/
  X : ∀ p : Fin m, Matrix (Fin (d p)) (Fin n) ℝ
  /-- Local basis iterates `U_p^{s, k} ∈ ℝ^{d_p × r}`. -/
  U : ∀ p : Fin m, ℕ → ℕ → Matrix (Fin (d p)) (Fin r) ℝ
  /-- Local pre-proximal variables `\widehat{V}_p^{s, k} ∈ ℝ^{r × n}`. -/
  Vhat : Fin m → ℕ → ℕ → Matrix (Fin r) (Fin n) ℝ
  /-- Local post-proximal variables `V_p^{s, k} ∈ ℝ^{r × n}`. -/
  Vloc : Fin m → ℕ → ℕ → Matrix (Fin r) (Fin n) ℝ
  /-- Global pre-proximal iterates `\overline{V}^s ∈ ℝ^{r × n}`. -/
  Vbar : ℕ → Matrix (Fin r) (Fin n) ℝ
  /-- Global post-proximal iterates `V^s ∈ ℝ^{r × n}`. -/
  V : ℕ → Matrix (Fin r) (Fin n) ℝ
  /-- Client drift correction terms `C_p^s ∈ ℝ^{r × n}`. -/
  C : Fin m → ℕ → Matrix (Fin r) (Fin n) ℝ
  /-- Local step size `α > 0`. -/
  α : ℝ
  /-- Server step size `η_g > 0`. -/
  ηg : ℝ
  /-- Group-sparsity parameter `μ > 0`. -/
  μ : ℝ
  /-- Local basis proximal parameter `ρ_1 > 0`. -/
  ρ₁ : ℝ
  /-- Number of local alternating updates per communication round `τ ≥ 1`. -/
  τ : ℕ

namespace FedSONMFSeq

variable {m : ℕ} {d : Fin m → ℕ} {r n : ℕ} (seq : FedSONMFSeq m d r n)

/-- Effective global step size `\tilde{η} = η_g α τ`. -/
def ηTilde : ℝ := seq.ηg * seq.α * (seq.τ : ℝ)

/-- Definitional formula for `FedSONMFSeq.ηTilde`. -/
theorem ηTilde_def : seq.ηTilde = seq.ηg * seq.α * (seq.τ : ℝ) := (rfl)

/-- Local average gradient `G_p^s = τ⁻¹ ∑_{k=0}^{τ-1} ∇_V f_p(U_p^{s, k+1}, V_p^{s, k})`
for `s ≥ 1`, with convention `G_p^0 = 0`. -/
def localAvgGrad (p : Fin m) (s : ℕ) : Matrix (Fin r) (Fin n) ℝ :=
  if s = 0 then 0 else
    (seq.τ : ℝ)⁻¹ • ∑ k ∈ Finset.range seq.τ,
      gradVLocalLoss (seq.X p) (seq.U p s (k + 1)) (seq.Vloc p s k)

/-- Evaluation of `localAvgGrad` at `s = 0`. -/
@[simp]
theorem localAvgGrad_zero (p : Fin m) : seq.localAvgGrad p 0 = 0 := by
  simp [localAvgGrad]

/-- Evaluation of `localAvgGrad` for `1 ≤ s`. -/
theorem localAvgGrad_of_pos (p : Fin m) {s : ℕ} (hs : 1 ≤ s) :
    seq.localAvgGrad p s =
      (seq.τ : ℝ)⁻¹ • ∑ k ∈ Finset.range seq.τ,
        gradVLocalLoss (seq.X p) (seq.U p s (k + 1)) (seq.Vloc p s k) := by
  simp [localAvgGrad, Nat.ne_of_gt hs]

/-- Global averaged gradient direction `G^s = m⁻¹ ∑_p G_p^s`. -/
def globalAvgGrad (s : ℕ) : Matrix (Fin r) (Fin n) ℝ :=
  (m : ℝ)⁻¹ • ∑ p : Fin m, seq.localAvgGrad p s

/-- Definitional formula for `FedSONMFSeq.globalAvgGrad`. -/
theorem globalAvgGrad_def (s : ℕ) :
    seq.globalAvgGrad s = (m : ℝ)⁻¹ • ∑ p : Fin m, seq.localAvgGrad p s := (rfl)

/-- Round-start local gradient `H_p^s = ∇_V f_p(U_p^{s, 0}, V^s)`. -/
def H_local (p : Fin m) (s : ℕ) : Matrix (Fin r) (Fin n) ℝ :=
  gradVLocalLoss (seq.X p) (seq.U p s 0) (seq.V s)

/-- Definitional formula for `FedSONMFSeq.H_local`. -/
theorem H_local_def (p : Fin m) (s : ℕ) :
    seq.H_local p s = gradVLocalLoss (seq.X p) (seq.U p s 0) (seq.V s) := (rfl)

/-- Round-start global gradient `H^s = m⁻¹ ∑_p H_p^s = ∇_V f({U_p^{s, 0}}, V^s)`. -/
def H_global (s : ℕ) : Matrix (Fin r) (Fin n) ℝ :=
  (m : ℝ)⁻¹ • ∑ p : Fin m, seq.H_local p s

/-- Definitional formula for `FedSONMFSeq.H_global`. -/
theorem H_global_def (s : ℕ) :
    seq.H_global s = (m : ℝ)⁻¹ • ∑ p : Fin m, seq.H_local p s := (rfl)

/-- Exact equality `seq.H_global s = gradVAvgLocalLoss seq.X (fun p ↦ seq.U p s 0) (seq.V s)`. -/
theorem H_global_eq_gradVAvgLocalLoss (s : ℕ) :
    seq.H_global s = gradVAvgLocalLoss seq.X (fun p ↦ seq.U p s 0) (seq.V s) := by
  rfl

/-- Client drift direction matrix `Λ_p^s = α τ (H_p^s + m⁻¹ ∑_q G_q^{s-1} - G_p^{s-1})`. -/
def Λ (p : Fin m) (s : ℕ) : Matrix (Fin r) (Fin n) ℝ :=
  (seq.α * (seq.τ : ℝ)) •
    (seq.H_local p s + (m : ℝ)⁻¹ • ∑ q : Fin m, seq.localAvgGrad q (s - 1) -
      seq.localAvgGrad p (s - 1))

/-- Definitional formula for `FedSONMFSeq.Λ`. -/
theorem Λ_def (p : Fin m) (s : ℕ) :
    seq.Λ p s = (seq.α * (seq.τ : ℝ)) •
      (seq.H_local p s + (m : ℝ)⁻¹ • ∑ q : Fin m, seq.localAvgGrad q (s - 1) -
        seq.localAvgGrad p (s - 1)) := (rfl)

/-- Average drift vector `Λ_a^s = m⁻¹ ∑_p Λ_p^s`. -/
def Λ_avg (s : ℕ) : Matrix (Fin r) (Fin n) ℝ :=
  (m : ℝ)⁻¹ • ∑ p : Fin m, seq.Λ p s

/-- Definitional formula for `FedSONMFSeq.Λ_avg`. -/
theorem Λ_avg_def (s : ℕ) :
    seq.Λ_avg s = (m : ℝ)⁻¹ • ∑ p : Fin m, seq.Λ p s := (rfl)

/-- Local basis step difference `ΔU_p^{s, k} = U_p^{s, k+1} - U_p^{s, k}`. -/
def ΔU (p : Fin m) (s k : ℕ) : Matrix (Fin (d p)) (Fin r) ℝ :=
  seq.U p s (k + 1) - seq.U p s k

/-- Definitional formula for `FedSONMFSeq.ΔU`. -/
theorem ΔU_def (p : Fin m) (s k : ℕ) :
    seq.ΔU p s k = seq.U p s (k + 1) - seq.U p s k := (rfl)

/-- Virtual exact proximal iterate `\widetilde{V}^{s+1} = P_{\tilde{η} μ}(V^s - \tilde{η} H^s)`. -/
def Vtilde (s : ℕ) : Matrix (Fin r) (Fin n) ℝ :=
  sparseNonnegProx seq.μ seq.ηTilde (seq.V s - seq.ηTilde • seq.H_global s)

/-- Definitional formula for `FedSONMFSeq.Vtilde`. -/
theorem Vtilde_def (s : ℕ) :
    seq.Vtilde s = sparseNonnegProx seq.μ seq.ηTilde (seq.V s - seq.ηTilde • seq.H_global s) :=
  (rfl)

/-- Maximum `U`-cross Lipschitz constant `L_{1,a} = \max_p L_{1,p}`. -/
def L1_max [NeZero m] (L₁ : Fin m → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty L₁

/-- Definitional formula for `FedSONMFSeq.L1_max`. -/
theorem L1_max_def [NeZero m] (L₁ : Fin m → ℝ) :
    FedSONMFSeq.L1_max L₁ = Finset.univ.sup' Finset.univ_nonempty L₁ := (rfl)

/-- Every client cross-Lipschitz constant `L₁ p` is at most `FedSONMFSeq.L1_max L₁`. -/
theorem le_L1_max [NeZero m] (L₁ : Fin m → ℝ) (p : Fin m) :
    L₁ p ≤ FedSONMFSeq.L1_max L₁ :=
  Finset.le_sup' L₁ (Finset.mem_univ p)

/-- If every `L₁ p > 0`, then `0 < FedSONMFSeq.L1_max L₁`. -/
theorem L1_max_pos [NeZero m] {L₁ : Fin m → ℝ} (hL₁ : ∀ p, 0 < L₁ p) :
    0 < FedSONMFSeq.L1_max L₁ :=
  (hL₁ 0).trans_le (le_L1_max L₁ 0)

/-- Uniform upper bound `L_{3,a} = \max_p (2 ‖X_p‖_F)`. -/
def L3_max [NeZero m] : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun p ↦ localUGradLip (seq.X p)

/-- Definitional formula for `FedSONMFSeq.L3_max`. -/
theorem L3_max_def [NeZero m] :
    seq.L3_max = Finset.univ.sup' Finset.univ_nonempty fun p ↦ localUGradLip (seq.X p) := (rfl)

/-- Every client `localUGradLip (seq.X p)` is at most `seq.L3_max`. -/
theorem le_L3_max [NeZero m] (p : Fin m) : localUGradLip (seq.X p) ≤ seq.L3_max :=
  Finset.le_sup' (fun q ↦ localUGradLip (seq.X q)) (Finset.mem_univ p)

/-- `0 ≤ seq.L3_max`. -/
theorem L3_max_nonneg [NeZero m] : 0 ≤ seq.L3_max :=
  (localUGradLip_nonneg (seq.X 0)).trans (seq.le_L3_max 0)

/-- Uniform lower bound `L_{3,i} = \min_p (2 ‖X_p‖_F)`. -/
def L3_min [NeZero m] : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun p ↦ localUGradLip (seq.X p)

/-- Definitional formula for `FedSONMFSeq.L3_min`. -/
theorem L3_min_def [NeZero m] :
    seq.L3_min = Finset.univ.inf' Finset.univ_nonempty fun p ↦ localUGradLip (seq.X p) := (rfl)

/-- `seq.L3_min` is at most every client `localUGradLip (seq.X p)`. -/
theorem L3_min_le [NeZero m] (p : Fin m) : seq.L3_min ≤ localUGradLip (seq.X p) :=
  Finset.inf'_le (fun q ↦ localUGradLip (seq.X q)) (Finset.mem_univ p)

/-- `0 ≤ seq.L3_min`. -/
theorem L3_min_nonneg [NeZero m] : 0 ≤ seq.L3_min :=
  (Finset.le_inf'_iff Finset.univ_nonempty _).2 fun p _ ↦ localUGradLip_nonneg (seq.X p)

/-- If every client matrix `seq.X p ≠ 0`, then `0 < seq.L3_min`. -/
theorem L3_min_pos [NeZero m] (hX : ∀ p, seq.X p ≠ 0) : 0 < seq.L3_min :=
  (Finset.lt_inf'_iff Finset.univ_nonempty).2 fun p _ ↦ localUGradLip_pos (hX p)

/-- Stationarity residual
`r_p^{s, k+1} = \mathrm{dist}^2(0, ∇_U f_p(U_p^{s, k+1}, V^s) + N_{O_p})` at `(s, k+1)`. -/
def localUResidual (p : Fin m) (s k : ℕ) : ℝ :=
  (Metric.infDist (0 : Matrix (Fin (d p)) (Fin r) ℝ)
    {M | ∃ Z ∈ VariationalAnalysis.innerLimitingNormalCone
        (orthogonalNonnegSet (d p) r) (seq.U p s (k + 1)),
      M = gradULocalLoss (seq.X p) (seq.U p s (k + 1)) (seq.V s) + Z}) ^ 2

/-- Definitional formula for `FedSONMFSeq.localUResidual`. -/
theorem localUResidual_def (p : Fin m) (s k : ℕ) :
    seq.localUResidual p s k =
      (Metric.infDist (0 : Matrix (Fin (d p)) (Fin r) ℝ)
        {M | ∃ Z ∈ VariationalAnalysis.innerLimitingNormalCone
            (orthogonalNonnegSet (d p) r) (seq.U p s (k + 1)),
          M = gradULocalLoss (seq.X p) (seq.U p s (k + 1)) (seq.V s) + Z}) ^ 2 := (rfl)

end FedSONMFSeq

section AlgorithmTrajectory

/-- Federated alternating-minimization recurrence specification on `seq : FedSONMFSeq m d r n`. -/
def IsAlg2Trajectory {m : ℕ} {d : Fin m → ℕ} {r n : ℕ}
    (seq : FedSONMFSeq m d r n) : Prop :=
  0 < m ∧ 1 ≤ seq.τ ∧ 0 < seq.α ∧ 0 < seq.ηg ∧ 0 < seq.μ ∧ 0 < seq.ρ₁ ∧
    (∀ p, seq.X p ∈ nonnegMatrices (Fin (d p)) (Fin n)) ∧
    seq.Vbar 1 ∈ nonnegMatrices (Fin r) (Fin n) ∧
    (∀ s, 1 ≤ s → seq.V s = sparseNonnegProx seq.μ seq.ηTilde (seq.Vbar s)) ∧
    (∀ p, seq.C p 1 = 0) ∧
    (∀ p s, 1 ≤ s →
      seq.C p (s + 1) = seq.ηTilde⁻¹ • (seq.V s - seq.Vbar (s + 1)) - seq.localAvgGrad p s) ∧
    (∀ p, seq.U p 1 0 ∈ orthogonalNonnegSet (d p) r) ∧
    (∀ p s, 1 ≤ s → seq.U p (s + 1) 0 = seq.U p s seq.τ) ∧
    (∀ p s, 1 ≤ s → seq.Vhat p s 0 = seq.V s ∧ seq.Vloc p s 0 = seq.V s) ∧
    (∀ p s k, 1 ≤ s → k < seq.τ → seq.U p s (k + 1) ∈ orthogonalNonnegSet (d p) r) ∧
    (∀ p s k, 1 ≤ s → k < seq.τ →
      seq.Vhat p s (k + 1) = seq.Vhat p s k -
        seq.α • (gradVLocalLoss (seq.X p) (seq.U p s (k + 1)) (seq.Vloc p s k) + seq.C p s)) ∧
    (∀ p s k, 1 ≤ s → k < seq.τ →
      seq.Vloc p s (k + 1) =
        sparseNonnegProx seq.μ (((k : ℝ) + 1) * seq.α) (seq.Vhat p s (k + 1))) ∧
    (∀ s, 1 ≤ s →
      seq.Vbar (s + 1) =
        seq.V s + seq.ηg • ((m : ℝ)⁻¹ • ∑ p : Fin m, seq.Vhat p s seq.τ - seq.V s))

/-- Logical expansion of `IsAlg2Trajectory`. -/
theorem isAlg2Trajectory_iff {m : ℕ} {d : Fin m → ℕ} {r n : ℕ}
    {seq : FedSONMFSeq m d r n} :
    IsAlg2Trajectory seq ↔
      0 < m ∧ 1 ≤ seq.τ ∧ 0 < seq.α ∧ 0 < seq.ηg ∧ 0 < seq.μ ∧ 0 < seq.ρ₁ ∧
        (∀ p, seq.X p ∈ nonnegMatrices (Fin (d p)) (Fin n)) ∧
        seq.Vbar 1 ∈ nonnegMatrices (Fin r) (Fin n) ∧
        (∀ s, 1 ≤ s → seq.V s = sparseNonnegProx seq.μ seq.ηTilde (seq.Vbar s)) ∧
        (∀ p, seq.C p 1 = 0) ∧
        (∀ p s, 1 ≤ s →
          seq.C p (s + 1) = seq.ηTilde⁻¹ • (seq.V s - seq.Vbar (s + 1)) - seq.localAvgGrad p s) ∧
        (∀ p, seq.U p 1 0 ∈ orthogonalNonnegSet (d p) r) ∧
        (∀ p s, 1 ≤ s → seq.U p (s + 1) 0 = seq.U p s seq.τ) ∧
        (∀ p s, 1 ≤ s → seq.Vhat p s 0 = seq.V s ∧ seq.Vloc p s 0 = seq.V s) ∧
        (∀ p s k, 1 ≤ s → k < seq.τ → seq.U p s (k + 1) ∈ orthogonalNonnegSet (d p) r) ∧
        (∀ p s k, 1 ≤ s → k < seq.τ →
          seq.Vhat p s (k + 1) = seq.Vhat p s k -
            seq.α • (gradVLocalLoss (seq.X p) (seq.U p s (k + 1)) (seq.Vloc p s k) + seq.C p s)) ∧
        (∀ p s k, 1 ≤ s → k < seq.τ →
          seq.Vloc p s (k + 1) =
            sparseNonnegProx seq.μ (((k : ℝ) + 1) * seq.α) (seq.Vhat p s (k + 1))) ∧
        (∀ s, 1 ≤ s →
          seq.Vbar (s + 1) =
            seq.V s + seq.ηg • ((m : ℝ)⁻¹ • ∑ p : Fin m, seq.Vhat p s seq.τ - seq.V s)) :=
  Iff.rfl

/-- Predicate identifying all `V` matrices (`V^s` or `V_p^{s,k}`) generated along `seq`. -/
def IsGeneratedV {m : ℕ} {d : Fin m → ℕ} {r n : ℕ}
    (seq : FedSONMFSeq m d r n) (V : Matrix (Fin r) (Fin n) ℝ) : Prop :=
  ∃ p s k, 1 ≤ s ∧ k ≤ seq.τ ∧ (V = seq.V s ∨ V = seq.Vloc p s k)

/-- Logical expansion of `IsGeneratedV`. -/
theorem isGeneratedV_iff {m : ℕ} {d : Fin m → ℕ} {r n : ℕ}
    {seq : FedSONMFSeq m d r n} {V : Matrix (Fin r) (Fin n) ℝ} :
    IsGeneratedV seq V ↔ ∃ p s k, 1 ≤ s ∧ k ≤ seq.τ ∧ (V = seq.V s ∨ V = seq.Vloc p s k) :=
  Iff.rfl

/-- Cross-Lipschitz continuity of `∇_U f_p(U_p, ·)` on feasible `U_p ∈ orthogonalNonnegSet (d p) r`
and generated iterates `V_1, V_2`. -/
def HasCrossULip {m : ℕ} {d : Fin m → ℕ} {r n : ℕ}
    (seq : FedSONMFSeq m d r n) (L₁ : Fin m → ℝ) : Prop :=
  (∀ p, 0 < L₁ p) ∧
    ∀ p U V₁ V₂, U ∈ orthogonalNonnegSet (d p) r →
      IsGeneratedV seq V₁ → IsGeneratedV seq V₂ →
      ‖gradULocalLoss (seq.X p) U V₁ - gradULocalLoss (seq.X p) U V₂‖ ≤ L₁ p * ‖V₁ - V₂‖

/-- Logical expansion of `HasCrossULip`. -/
theorem hasCrossULip_iff {m : ℕ} {d : Fin m → ℕ} {r n : ℕ}
    {seq : FedSONMFSeq m d r n} {L₁ : Fin m → ℝ} :
    HasCrossULip seq L₁ ↔
      (∀ p, 0 < L₁ p) ∧
        ∀ p U V₁ V₂, U ∈ orthogonalNonnegSet (d p) r →
          IsGeneratedV seq V₁ → IsGeneratedV seq V₂ →
          ‖gradULocalLoss (seq.X p) U V₁ - gradULocalLoss (seq.X p) U V₂‖ ≤ L₁ p * ‖V₁ - V₂‖ :=
  Iff.rfl

/-- Positivity of client cross-Lipschitz constants under `HasCrossULip`. -/
theorem HasCrossULip.pos {m : ℕ} {d : Fin m → ℕ} {r n : ℕ}
    {seq : FedSONMFSeq m d r n} {L₁ : Fin m → ℝ} (hL₁ : HasCrossULip seq L₁) (p : Fin m) :
    0 < L₁ p := hL₁.1 p

/-- Global-minimizer optimality of every local basis update `U_p^{s, k+1}` for
`basisSubproblemObj` over `orthogonalNonnegSet (d p) r`. -/
def HasBasisGlobalMin {m : ℕ} {d : Fin m → ℕ} {r n : ℕ}
    (seq : FedSONMFSeq m d r n) : Prop :=
  ∀ p s k, 1 ≤ s → k < seq.τ →
    IsMinOn (fun U ↦ basisSubproblemObj (seq.X p) (seq.Vloc p s k) seq.ρ₁ (seq.U p s k) U)
      (orthogonalNonnegSet (d p) r) (seq.U p s (k + 1))

/-- Logical expansion of `HasBasisGlobalMin`. -/
theorem hasBasisGlobalMin_iff {m : ℕ} {d : Fin m → ℕ} {r n : ℕ}
    {seq : FedSONMFSeq m d r n} :
    HasBasisGlobalMin seq ↔
      ∀ p s k, 1 ≤ s → k < seq.τ →
        IsMinOn (fun U ↦ basisSubproblemObj (seq.X p) (seq.Vloc p s k) seq.ρ₁ (seq.U p s k) U)
          (orthogonalNonnegSet (d p) r) (seq.U p s (k + 1)) :=
  Iff.rfl

/-- Global minimality accessor for `HasBasisGlobalMin`. -/
theorem HasBasisGlobalMin.isMinOn {m : ℕ} {d : Fin m → ℕ} {r n : ℕ}
    {seq : FedSONMFSeq m d r n} (hmin : HasBasisGlobalMin seq)
    (p : Fin m) {s k : ℕ} (hs : 1 ≤ s) (hk : k < seq.τ) :
    IsMinOn (fun U ↦ basisSubproblemObj (seq.X p) (seq.Vloc p s k) seq.ρ₁ (seq.U p s k) U)
      (orthogonalNonnegSet (d p) r) (seq.U p s (k + 1)) :=
  hmin p s k hs hk

/-- Proximal subgradient norm bound `‖(Vbar^s - V^s) / ηTilde‖_F ≤ ch` across all server proximal
evaluations `V^s = P_{ηTilde μ}(Vbar^s)`. -/
def HasBoundedProxSubgrad {m : ℕ} {d : Fin m → ℕ} {r n : ℕ}
    (seq : FedSONMFSeq m d r n) (ch : ℝ) : Prop :=
  0 < ch ∧ ∀ s, 1 ≤ s → ‖seq.ηTilde⁻¹ • (seq.Vbar s - seq.V s)‖ ≤ ch

/-- Logical expansion of `HasBoundedProxSubgrad`. -/
theorem hasBoundedProxSubgrad_iff {m : ℕ} {d : Fin m → ℕ} {r n : ℕ}
    {seq : FedSONMFSeq m d r n} {ch : ℝ} :
    HasBoundedProxSubgrad seq ch ↔
      0 < ch ∧ ∀ s, 1 ≤ s → ‖seq.ηTilde⁻¹ • (seq.Vbar s - seq.V s)‖ ≤ ch :=
  Iff.rfl

section TrajectoryInvariants

variable {m : ℕ} {d : Fin m → ℕ} {r n : ℕ} {seq : FedSONMFSeq m d r n}

/-- `0 < m` under `IsAlg2Trajectory`. -/
theorem IsAlg2Trajectory.m_pos (htraj : IsAlg2Trajectory seq) : 0 < m := htraj.1

/-- `1 ≤ seq.τ` under `IsAlg2Trajectory`. -/
theorem IsAlg2Trajectory.tau_pos (htraj : IsAlg2Trajectory seq) : 1 ≤ seq.τ := htraj.2.1

/-- `0 < seq.α` under `IsAlg2Trajectory`. -/
theorem IsAlg2Trajectory.α_pos (htraj : IsAlg2Trajectory seq) : 0 < seq.α := htraj.2.2.1

/-- `0 < seq.ηg` under `IsAlg2Trajectory`. -/
theorem IsAlg2Trajectory.ηg_pos (htraj : IsAlg2Trajectory seq) : 0 < seq.ηg := htraj.2.2.2.1

/-- `0 < seq.μ` under `IsAlg2Trajectory`. -/
theorem IsAlg2Trajectory.μ_pos (htraj : IsAlg2Trajectory seq) : 0 < seq.μ := htraj.2.2.2.2.1

/-- `0 < seq.ρ₁` under `IsAlg2Trajectory`. -/
theorem IsAlg2Trajectory.ρ₁_pos (htraj : IsAlg2Trajectory seq) : 0 < seq.ρ₁ := htraj.2.2.2.2.2.1

/-- Round carry-over `U_p^{s+1, 0} = U_p^{s, τ}` (`1 ≤ s`). -/
theorem IsAlg2Trajectory.U_succ_zero (htraj : IsAlg2Trajectory seq) (p : Fin m)
    {s : ℕ} (hs : 1 ≤ s) : seq.U p (s + 1) 0 = seq.U p s seq.τ :=
  htraj.2.2.2.2.2.2.2.2.2.2.2.2.1 p s hs

/-- Local initialization `Vloc p s 0 = V s` (`1 ≤ s`). -/
theorem IsAlg2Trajectory.Vloc_zero_eq (htraj : IsAlg2Trajectory seq) (p : Fin m)
    {s : ℕ} (hs : 1 ≤ s) : seq.Vloc p s 0 = seq.V s :=
  (htraj.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p s hs).2

/-- Local post-proximal update rule (`1 ≤ s`, `k < τ`). -/
theorem IsAlg2Trajectory.Vloc_step_eq (htraj : IsAlg2Trajectory seq) (p : Fin m)
    {s k : ℕ} (hs : 1 ≤ s) (hk : k < seq.τ) :
    seq.Vloc p s (k + 1) =
      sparseNonnegProx seq.μ (((k : ℝ) + 1) * seq.α) (seq.Vhat p s (k + 1)) :=
  htraj.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p s k hs hk

/-- Effective global step size `seq.ηTilde` is positive under `IsAlg2Trajectory`. -/
theorem IsAlg2Trajectory.ηTilde_pos (htraj : IsAlg2Trajectory seq) : 0 < seq.ηTilde := by
  rcases htraj with ⟨_, hτ, hα, hηg, _⟩
  have hτ_pos : (0 : ℝ) < seq.τ := Nat.cast_pos.2 hτ
  rw [FedSONMFSeq.ηTilde]
  positivity

/-- For every `s ≥ 1` and `k ≤ seq.τ`, `seq.U p s k ∈ orthogonalNonnegSet (d p) r`. -/
theorem IsAlg2Trajectory.U_mem (htraj : IsAlg2Trajectory seq) (p : Fin m) :
    ∀ s k, 1 ≤ s → k ≤ seq.τ → seq.U p s k ∈ orthogonalNonnegSet (d p) r := by
  intro s k hs hk
  induction s, hs using Nat.le_induction generalizing k with
  | base =>
    rcases k with _ | k'
    · exact htraj.2.2.2.2.2.2.2.2.2.2.2.1 p
    · exact htraj.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p 1 k' le_rfl hk
  | succ s hs ih =>
    rcases k with _ | k'
    · rw [htraj.2.2.2.2.2.2.2.2.2.2.2.2.1 p s hs]
      exact ih seq.τ le_rfl
    · exact htraj.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p (s + 1) k' (Nat.le_add_left 1 s) hk

/-- Every global iterate `seq.V s` (`1 ≤ s`) belongs to `nonnegMatrices (Fin r) (Fin n)`. -/
theorem IsAlg2Trajectory.V_mem_nonneg (htraj : IsAlg2Trajectory seq) {s : ℕ} (hs : 1 ≤ s) :
    seq.V s ∈ nonnegMatrices (Fin r) (Fin n) := by
  rw [htraj.2.2.2.2.2.2.2.2.1 s hs]
  exact sparseNonnegProx_mem_nonnegMatrices htraj.2.2.2.2.1.le htraj.ηTilde_pos _

/-- Every local post-proximal iterate `seq.Vloc p s k` (`1 ≤ s`, `k ≤ τ`) belongs to
`nonnegMatrices (Fin r) (Fin n)`. -/
theorem IsAlg2Trajectory.Vloc_mem_nonneg (htraj : IsAlg2Trajectory seq) (p : Fin m)
    {s k : ℕ} (hs : 1 ≤ s) (hk : k ≤ seq.τ) :
    seq.Vloc p s k ∈ nonnegMatrices (Fin r) (Fin n) := by
  rcases k with _ | k'
  · rw [(htraj.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p s hs).2]
    exact htraj.V_mem_nonneg hs
  · rw [htraj.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p s k' hs hk]
    have hstep : 0 < ((k' : ℝ) + 1) * seq.α := mul_pos (by positivity) htraj.2.2.1
    exact sparseNonnegProx_mem_nonnegMatrices htraj.2.2.2.2.1.le hstep _

/-- Every `seq.V s` (`1 ≤ s`) satisfies `IsGeneratedV seq`. -/
theorem IsAlg2Trajectory.isGeneratedV_V (htraj : IsAlg2Trajectory seq)
    {s : ℕ} (hs : 1 ≤ s) : IsGeneratedV seq (seq.V s) :=
  ⟨⟨0, htraj.1⟩, s, 0, hs, Nat.zero_le _, Or.inl rfl⟩

/-- Every `seq.Vloc p s k` (`1 ≤ s`, `k ≤ τ`) satisfies `IsGeneratedV seq`. -/
theorem isGeneratedV_Vloc {p : Fin m} {s k : ℕ} (hs : 1 ≤ s) (hk : k ≤ seq.τ) :
    IsGeneratedV seq (seq.Vloc p s k) :=
  ⟨p, s, k, hs, hk, Or.inr rfl⟩

/-- Accumulated local pre-proximal update identity: for `1 ≤ s` and `k ≤ seq.τ`,
`\widehat{V}_p^{s, k} = V^s - α ∑_{l=0}^{k-1} (∇_V f_p(U_p^{s, l+1}, V_p^{s, l}) + C_p^s)`. -/
theorem IsAlg2Trajectory.Vhat_eq_sub_sum (htraj : IsAlg2Trajectory seq) (p : Fin m)
    {s : ℕ} (hs : 1 ≤ s) :
    ∀ k ≤ seq.τ, seq.Vhat p s k =
      seq.V s - seq.α • ∑ l ∈ Finset.range k,
        (gradVLocalLoss (seq.X p) (seq.U p s (l + 1)) (seq.Vloc p s l) + seq.C p s) := by
  intro k hk
  induction k with
  | zero =>
    simp [(htraj.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p s hs).1]
  | succ k ih =>
    have hprev := ih (Nat.le_of_succ_le hk)
    rw [htraj.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p s k hs hk, hprev, Finset.sum_range_succ]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring

/-- End-of-round pre-proximal identity:
`\widehat{V}_p^{s, τ} = V^s - α τ (G_p^s + C_p^s)` for `1 ≤ s`. -/
theorem IsAlg2Trajectory.Vhat_tau_eq (htraj : IsAlg2Trajectory seq) (p : Fin m)
    {s : ℕ} (hs : 1 ≤ s) :
    seq.Vhat p s seq.τ =
      seq.V s - (seq.α * (seq.τ : ℝ)) • (seq.localAvgGrad p s + seq.C p s) := by
  rw [htraj.Vhat_eq_sub_sum p hs seq.τ le_rfl, seq.localAvgGrad_of_pos p hs]
  have hτ_ne : (seq.τ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.ne_of_gt htraj.2.1)
  have hsumC : ∑ _l ∈ Finset.range seq.τ, seq.C p s = (seq.τ : ℝ) • seq.C p s := by
    ext i j; simp
  rw [Finset.sum_add_distrib, hsumC]
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  field_simp [hτ_ne]

/-- Zero-sum invariant `∑_p C_p^s = 0`, global pre-proximal update
`\overline{V}^{s+1} = V^s - \tilde{η} G^s`, and round-`s+1` control-variate formula
`C_p^{s+1} = G^s - G_p^s` for all `1 ≤ s`. -/
theorem IsAlg2Trajectory.sum_C_eq_zero_and_succ (htraj : IsAlg2Trajectory seq) :
    ∀ s, 1 ≤ s →
      (∑ p : Fin m, seq.C p s = 0) ∧
      seq.Vbar (s + 1) = seq.V s - seq.ηTilde • seq.globalAvgGrad s ∧
      (∀ p, seq.C p (s + 1) = seq.globalAvgGrad s - seq.localAvgGrad p s) := by
  have hconst_sum : ∀ A : Matrix (Fin r) (Fin n) ℝ, ∑ _p : Fin m, A = (m : ℝ) • A := fun A ↦ by
    ext i j; simp
  have hstep : ∀ s, 1 ≤ s → ∑ p : Fin m, seq.C p s = 0 →
      seq.Vbar (s + 1) = seq.V s - seq.ηTilde • seq.globalAvgGrad s ∧
      (∀ p, seq.C p (s + 1) = seq.globalAvgGrad s - seq.localAvgGrad p s) := by
    intro s hs hsumC
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.ne_of_gt htraj.1)
    have hη_ne : seq.ηTilde ≠ 0 := htraj.ηTilde_pos.ne'
    have havg_Vhat : (m : ℝ)⁻¹ • ∑ p : Fin m, seq.Vhat p s seq.τ =
        seq.V s - (seq.α * (seq.τ : ℝ)) • seq.globalAvgGrad s := by
      have hsum_Vhat : ∑ p : Fin m, seq.Vhat p s seq.τ =
          (m : ℝ) • seq.V s -
            (seq.α * (seq.τ : ℝ)) • ∑ p : Fin m, seq.localAvgGrad p s := by
        simp_rw [htraj.Vhat_tau_eq _ hs, Finset.sum_sub_distrib, hconst_sum, ← Finset.smul_sum,
          Finset.sum_add_distrib, hsumC, add_zero]
      rw [hsum_Vhat, smul_sub, smul_smul, inv_mul_cancel₀ hm_ne, one_smul,
        smul_comm (m : ℝ)⁻¹, FedSONMFSeq.globalAvgGrad]
    have hVbar : seq.Vbar (s + 1) = seq.V s - seq.ηTilde • seq.globalAvgGrad s := by
      rw [htraj.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 s hs, havg_Vhat, sub_sub_cancel_left,
        smul_neg, smul_smul, ← mul_assoc, ← seq.ηTilde_def, sub_eq_add_neg]
    refine ⟨hVbar, fun p ↦ ?_⟩
    have hsubV : seq.V s - (seq.V s - seq.ηTilde • seq.globalAvgGrad s) =
        seq.ηTilde • seq.globalAvgGrad s := sub_sub_self _ _
    rw [htraj.2.2.2.2.2.2.2.2.2.2.1 p s hs, hVbar, hsubV, smul_smul, inv_mul_cancel₀ hη_ne,
      one_smul]
  intro s hs
  induction s, hs using Nat.le_induction with
  | base =>
    have hsum1 : ∑ p : Fin m, seq.C p 1 = 0 := by
      simp [htraj.2.2.2.2.2.2.2.2.2.1]
    exact ⟨hsum1, hstep 1 le_rfl hsum1⟩
  | succ s hs ih =>
    have hsum_succ : ∑ p : Fin m, seq.C p (s + 1) = 0 := by
      simp_rw [ih.2.2, Finset.sum_sub_distrib, hconst_sum, FedSONMFSeq.globalAvgGrad, smul_smul]
      have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.ne_of_gt htraj.1)
      rw [mul_inv_cancel₀ hm_ne, one_smul, sub_self]
    exact ⟨hsum_succ, hstep (s + 1) (Nat.le_add_left 1 s) hsum_succ⟩

/-- Zero-sum property `∑_p C_p^s = 0` for all `1 ≤ s`. -/
theorem IsAlg2Trajectory.sum_C_eq_zero (htraj : IsAlg2Trajectory seq) {s : ℕ} (hs : 1 ≤ s) :
    ∑ p : Fin m, seq.C p s = 0 :=
  (htraj.sum_C_eq_zero_and_succ s hs).1

/-- Global pre-proximal reformulation `\overline{V}^{s+1} = V^s - \tilde{η} G^s` (`1 ≤ s`). -/
theorem IsAlg2Trajectory.Vbar_succ_eq (htraj : IsAlg2Trajectory seq) {s : ℕ} (hs : 1 ≤ s) :
    seq.Vbar (s + 1) = seq.V s - seq.ηTilde • seq.globalAvgGrad s :=
  (htraj.sum_C_eq_zero_and_succ s hs).2.1

/-- Global post-proximal reformulation
`V^{s+1} = P_{\tilde{η} μ}(V^s - \tilde{η} G^s)` (`1 ≤ s`). -/
theorem IsAlg2Trajectory.V_succ_eq (htraj : IsAlg2Trajectory seq) {s : ℕ} (hs : 1 ≤ s) :
    seq.V (s + 1) =
      sparseNonnegProx seq.μ seq.ηTilde (seq.V s - seq.ηTilde • seq.globalAvgGrad s) := by
  rw [htraj.2.2.2.2.2.2.2.2.1 (s + 1) (Nat.le_add_left 1 s), htraj.Vbar_succ_eq hs]

/-- Exact formula `C_p^s = m⁻¹ ∑_q G_q^{s-1} - G_p^{s-1}` valid for all `1 ≤ s`. -/
theorem IsAlg2Trajectory.C_eq_diff (htraj : IsAlg2Trajectory seq) (p : Fin m)
    {s : ℕ} (hs : 1 ≤ s) :
    seq.C p s =
      (m : ℝ)⁻¹ • ∑ q : Fin m, seq.localAvgGrad q (s - 1) - seq.localAvgGrad p (s - 1) := by
  rcases Nat.eq_or_lt_of_le hs with rfl | hgt
  · simp [htraj.2.2.2.2.2.2.2.2.2.1 p]
  · have hs1 : 1 ≤ s - 1 := Nat.le_sub_of_add_le hgt
    have hsucc := (htraj.sum_C_eq_zero_and_succ (s - 1) hs1).2.2 p
    rwa [Nat.sub_add_cancel hs] at hsucc

/-- Drift-to-`Λ` identity: for `1 ≤ s`,
`H_p^s + C_p^s - H^s = (α τ)⁻¹ (Λ_p^s - Λ_a^s)`. -/
theorem IsAlg2Trajectory.H_local_add_C_sub_H_global (htraj : IsAlg2Trajectory seq) (p : Fin m)
    {s : ℕ} (hs : 1 ≤ s) :
    seq.H_local p s + seq.C p s - seq.H_global s =
      (seq.α * (seq.τ : ℝ))⁻¹ • (seq.Λ p s - seq.Λ_avg s) := by
  have hατ_pos : 0 < seq.α * (seq.τ : ℝ) := mul_pos htraj.2.2.1 (Nat.cast_pos.2 htraj.2.1)
  have hsumC := htraj.sum_C_eq_zero hs
  have hΛ : ∀ q : Fin m, seq.Λ q s = (seq.α * (seq.τ : ℝ)) • (seq.H_local q s + seq.C q s) := by
    intro q
    rw [FedSONMFSeq.Λ, htraj.C_eq_diff q hs]
    congr 1; abel
  have hΛ_avg : seq.Λ_avg s = (seq.α * (seq.τ : ℝ)) • seq.H_global s := by
    rw [FedSONMFSeq.Λ_avg]
    simp_rw [hΛ]
    rw [← Finset.smul_sum, Finset.sum_add_distrib, hsumC, add_zero, smul_comm,
      ← FedSONMFSeq.H_global]
  rw [hΛ p, hΛ_avg, ← smul_sub, smul_smul, inv_mul_cancel₀ hατ_pos.ne', one_smul]

end TrajectoryInvariants

end AlgorithmTrajectory

section CrossLipSegment

/-- Affine-in-`U` propagation of `HasCrossULip`: even though a Euclidean line segment between
`U₁, U₂ ∈ orthogonalNonnegSet (d p) r` may leave `orthogonalNonnegSet (d p) r`,
`U ↦ ∇_U f_p(U, V₁) - ∇_U f_p(U, V₂)` is affine in `U`, so cross-Lipschitz continuity propagates
to `(1 - t) • U₁ + t • U₂` for all `t ∈ [0, 1]`. -/
theorem norm_gradULocalLoss_diff_le_on_segment {m : ℕ} {d : Fin m → ℕ} {r n : ℕ}
    {seq : FedSONMFSeq m d r n} {L₁ : Fin m → ℝ} (hL₁ : HasCrossULip seq L₁)
    (p : Fin m) {U₁ U₂ : Matrix (Fin (d p)) (Fin r) ℝ}
    (hU₁ : U₁ ∈ orthogonalNonnegSet (d p) r) (hU₂ : U₂ ∈ orthogonalNonnegSet (d p) r)
    {V₁ V₂ : Matrix (Fin r) (Fin n) ℝ}
    (hV₁ : IsGeneratedV seq V₁) (hV₂ : IsGeneratedV seq V₂)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ‖gradULocalLoss (seq.X p) (U₁ + t • (U₂ - U₁)) V₁ -
        gradULocalLoss (seq.X p) (U₁ + t • (U₂ - U₁)) V₂‖ ≤
      L₁ p * ‖V₁ - V₂‖ := by
  have hlin : U₁ + t • (U₂ - U₁) = (1 - t) • U₁ + t • U₂ := by
    rw [sub_smul, one_smul, smul_sub]; abel
  have heq : gradULocalLoss (seq.X p) (U₁ + t • (U₂ - U₁)) V₁ -
        gradULocalLoss (seq.X p) (U₁ + t • (U₂ - U₁)) V₂ =
      (1 - t) • (gradULocalLoss (seq.X p) U₁ V₁ - gradULocalLoss (seq.X p) U₁ V₂) +
        t • (gradULocalLoss (seq.X p) U₂ V₁ - gradULocalLoss (seq.X p) U₂ V₂) := by
    rw [hlin]
    ext i j
    simp only [gradULocalLoss, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.mul_apply, Matrix.transpose_apply, smul_eq_mul]
    have hcell : ∀ k : Fin n,
        (∑ l : Fin r, ((1 - t) * U₁ i l + t * U₂ i l) * V₁ l k - seq.X p i k) * V₁ j k -
          (∑ l : Fin r, ((1 - t) * U₁ i l + t * U₂ i l) * V₂ l k - seq.X p i k) * V₂ j k =
        (1 - t) * ((∑ l : Fin r, U₁ i l * V₁ l k - seq.X p i k) * V₁ j k -
          (∑ l : Fin r, U₁ i l * V₂ l k - seq.X p i k) * V₂ j k) +
        t * ((∑ l : Fin r, U₂ i l * V₁ l k - seq.X p i k) * V₁ j k -
          (∑ l : Fin r, U₂ i l * V₂ l k - seq.X p i k) * V₂ j k) := by
      intro k
      have hV1 : ∑ l : Fin r, ((1 - t) * U₁ i l + t * U₂ i l) * V₁ l k =
          (1 - t) * ∑ l : Fin r, U₁ i l * V₁ l k + t * ∑ l : Fin r, U₂ i l * V₁ l k := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun l _ ↦ by ring
      have hV2 : ∑ l : Fin r, ((1 - t) * U₁ i l + t * U₂ i l) * V₂ l k =
          (1 - t) * ∑ l : Fin r, U₁ i l * V₂ l k + t * ∑ l : Fin r, U₂ i l * V₂ l k := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun l _ ↦ by ring
      rw [hV1, hV2]
      ring
    have hsum_eq :
        ∑ k : Fin n,
          ((∑ l : Fin r, ((1 - t) * U₁ i l + t * U₂ i l) * V₁ l k - seq.X p i k) * V₁ j k -
            (∑ l : Fin r, ((1 - t) * U₁ i l + t * U₂ i l) * V₂ l k - seq.X p i k) * V₂ j k) =
        (1 - t) * ∑ k : Fin n, ((∑ l : Fin r, U₁ i l * V₁ l k - seq.X p i k) * V₁ j k -
          (∑ l : Fin r, U₁ i l * V₂ l k - seq.X p i k) * V₂ j k) +
        t * ∑ k : Fin n, ((∑ l : Fin r, U₂ i l * V₁ l k - seq.X p i k) * V₁ j k -
          (∑ l : Fin r, U₂ i l * V₂ l k - seq.X p i k) * V₂ j k) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ hcell k
    have hsplit1 : ∑ k : Fin n, ((∑ l : Fin r, U₁ i l * V₁ l k - seq.X p i k) * V₁ j k -
        (∑ l : Fin r, U₁ i l * V₂ l k - seq.X p i k) * V₂ j k) =
        (∑ k : Fin n, (∑ l : Fin r, U₁ i l * V₁ l k - seq.X p i k) * V₁ j k) -
          ∑ k : Fin n, (∑ l : Fin r, U₁ i l * V₂ l k - seq.X p i k) * V₂ j k :=
      Finset.sum_sub_distrib _ _
    have hsplit2 : ∑ k : Fin n, ((∑ l : Fin r, U₂ i l * V₁ l k - seq.X p i k) * V₁ j k -
        (∑ l : Fin r, U₂ i l * V₂ l k - seq.X p i k) * V₂ j k) =
        (∑ k : Fin n, (∑ l : Fin r, U₂ i l * V₁ l k - seq.X p i k) * V₁ j k) -
          ∑ k : Fin n, (∑ l : Fin r, U₂ i l * V₂ l k - seq.X p i k) * V₂ j k :=
      Finset.sum_sub_distrib _ _
    have hsplit0 : ∑ k : Fin n,
        ((∑ l : Fin r, ((1 - t) * U₁ i l + t * U₂ i l) * V₁ l k - seq.X p i k) * V₁ j k -
          (∑ l : Fin r, ((1 - t) * U₁ i l + t * U₂ i l) * V₂ l k - seq.X p i k) * V₂ j k) =
        (∑ k : Fin n, (∑ l : Fin r, ((1 - t) * U₁ i l + t * U₂ i l) * V₁ l k - seq.X p i k) *
          V₁ j k) -
        ∑ k : Fin n, (∑ l : Fin r, ((1 - t) * U₁ i l + t * U₂ i l) * V₂ l k - seq.X p i k) *
          V₂ j k :=
      Finset.sum_sub_distrib _ _
    linear_combination 2 * (hsum_eq - hsplit0 + (1 - t) * hsplit1 + t * hsplit2)
  rw [heq]
  have h1 := hL₁.2 p U₁ V₁ V₂ hU₁ hV₁ hV₂
  have h2 := hL₁.2 p U₂ V₁ V₂ hU₂ hV₁ hV₂
  calc ‖(1 - t) • (gradULocalLoss (seq.X p) U₁ V₁ - gradULocalLoss (seq.X p) U₁ V₂) +
          t • (gradULocalLoss (seq.X p) U₂ V₁ - gradULocalLoss (seq.X p) U₂ V₂)‖
      ≤ ‖(1 - t) • (gradULocalLoss (seq.X p) U₁ V₁ - gradULocalLoss (seq.X p) U₁ V₂)‖ +
          ‖t • (gradULocalLoss (seq.X p) U₂ V₁ - gradULocalLoss (seq.X p) U₂ V₂)‖ :=
        norm_add_le _ _
    _ = (1 - t) * ‖gradULocalLoss (seq.X p) U₁ V₁ - gradULocalLoss (seq.X p) U₁ V₂‖ +
          t * ‖gradULocalLoss (seq.X p) U₂ V₁ - gradULocalLoss (seq.X p) U₂ V₂‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 ht1), Real.norm_of_nonneg ht0]
    _ ≤ (1 - t) * (L₁ p * ‖V₁ - V₂‖) + t * (L₁ p * ‖V₁ - V₂‖) :=
        add_le_add (mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 ht1))
          (mul_le_mul_of_nonneg_left h2 ht0)
    _ = L₁ p * ‖V₁ - V₂‖ := by ring

end CrossLipSegment

end Papers.arxiv_2610_21455
