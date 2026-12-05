module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elise Bonnet-Weill, Virginie Ehrlacher,
   and Luca Nenna, "A reduced-order model for parametrized Optimal Transport problems",
   arXiv:2604.09325v1, https://arxiv.org/abs/2604.09325v1. Original paper copyright (c) 2026
   Elise Bonnet-Weill, Virginie Ehrlacher, Luca Nenna, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
   CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_09325.HighDimTransfer
public import Papers.arxiv_2604_09325.ParamPolytope
public import Papers.arxiv_2604_09325.ReducedModel

/-!
# Feasibility, Compactness, Existence, and Low-Rank Gram–Schmidt Dual Bases

Formalization of the existence, compactness, and low-rank dual-basis theory from Sections 3.3 and
3.4 of Elise Bonnet-Weill, Virginie Ehrlacher, and Luca Nenna, *A reduced-order model for
parametrized Optimal Transport problems* (`arXiv:2604.09325v1`):

1. **Non-emptiness of the reduced and semi-reduced feasible sets**: convex decomposition over
   extreme points of $\mathcal{A}$ transfers primal feasibility at extreme parameters to every
   $\boldsymbol{\alpha} \in \mathcal{A}$, and snapshot semi-reduced feasibility is equivalent to
   representing $(\boldsymbol{\mu}(\boldsymbol{\alpha}), \boldsymbol{\nu}(\boldsymbol{\alpha}))$ as
   a convex combination of training marginal columns.
2. **Compactness and existence of reduced optimal solutions**: when the dual reduced space on the
   source or target side contains $\mathbb{1}$ (in particular when a column of
   $\widehat{\mathbf{U}}$ or $\widehat{\mathbf{V}}$ equals $\mathbb{1}$), every cone-feasible
   reduced plan is a probability vector, the cone-feasible set is compact, and both the reduced
   primal and reduced dual linear programs attain equal optimal values.
3. **Low-rank dual bases and Gram–Schmidt equivalence**: rank bounds
   $\mathrm{rank}((\mathbf{A}\widehat{\mathbf{W}})_x) \le K_x$ and
   $\mathrm{rank}((\mathbf{A}\widehat{\mathbf{W}})_y) \le K_y$, exact feasible-set and
   optimal-value equivalence between the reduced and semi-reduced primal models under rank
   preservation, boundedness and attainment without constant-vector augmentation, and verification
   that the Gram–Schmidt dual bases on linearly independent marginal generators satisfy the rank
   conditions.

## Main declarations (in `namespace Papers.arxiv_2604_09325`)

- **Non-emptiness of semi-reduced and reduced feasible sets**:
  `exists_isSemiPrimalConeFeasible_of_extremePoints`,
  `exists_isSemiPrimalFeasible_of_extremePoints`,
  `exists_isReducedPrimalConeFeasible_of_extremePoints`,
  `exists_isReducedPrimalFeasible_of_extremePoints`,
  `exists_isReducedPrimalConeFeasible_of_extremePoints_optimal`,
  `exists_isReducedPrimalFeasible_of_extremePoints_optimal`,
  `exists_isSemiPrimalConeFeasible_of_paramExtremePt`,
  `exists_isSemiPrimalFeasible_of_paramExtremePt`,
  `exists_isReducedPrimalConeFeasible_of_paramExtremePt`,
  `exists_isReducedPrimalFeasible_of_paramExtremePt`,
  `exists_isSemiPrimalFeasible_primalSnapshotMatrix_of_subset_range`,
  `exists_isReducedPrimalFeasible_primalSnapshotMatrix_of_subset_range`,
  `isSemiPrimalFeasible_primalSnapshotMatrix_iff`,
  `exists_isSemiPrimalFeasible_primalSnapshotMatrix_iff`,
  `isProbDist_of_colMatrix_paramMarginals_mulVec`,
  `isProbDist_of_isSemiPrimalFeasible_primalSnapshotMatrix`,
  `exists_isSemiPrimalFeasible_primalSnapshotMatrix_iff_isProbDist`.
- **Compactness and existence of reduced primal and dual optimal solutions**:
  `norm_le_one_of_isProbDist`,
  `isProbDist_of_isReducedPrimalConeFeasible_of_ones_mem`,
  `isProbDist_of_isReducedPrimalConeFeasible`,
  `norm_le_one_of_isReducedPrimalConeFeasible`,
  `isClosed_reducedPrimalConeFeasibleSet`,
  `isCompact_reducedPrimalConeFeasibleSet_of_ones_mem`,
  `isCompact_reducedPrimalConeFeasibleSet`,
  `isClosed_reducedPrimalFeasibleSet`,
  `isCompact_reducedPrimalFeasibleSet_of_ones_mem`,
  `isCompact_reducedPrimalFeasibleSet`,
  `isProbDist_of_isReducedPrimalFeasible_primalSnapshotMatrix`,
  `isCompact_reducedPrimalFeasibleSet_primalSnapshotMatrix`,
  `exists_isReducedPrimalConeOptimal_of_ones_mem`,
  `exists_isReducedPrimalConeOptimal`,
  `exists_isReducedPrimalOptimal_of_ones_mem`,
  `exists_isReducedPrimalOptimal`,
  `exists_isReducedDualOptimal`,
  `reducedPrimalVal_eq_reducedDualVal_of_compactness`.
- **Low-rank dual bases, boundedness without constant vectors, and Gram–Schmidt ROM equivalence**:
  `semiPrimalConstraintX`, `semiPrimalConstraintY`,
  `semiPrimalConstraintX_primalSnapshotMatrix`,
  `semiPrimalConstraintY_primalSnapshotMatrix`,
  `rank_semiPrimalConstraintX_le`,
  `rank_semiPrimalConstraintY_le`,
  `isReducedPrimalFeasible_iff_isSemiPrimalFeasible_of_rank_eq`,
  `isReducedPrimalOptimal_iff_isSemiPrimalOptimal_of_rank_eq`,
  `reducedPrimalVal_eq_semiPrimalVal_of_rank_eq`,
  `bddBelow_reducedPrimalObj_of_rank_eq`,
  `exists_isReducedPrimalOptimal_and_dual_of_rank_eq`,
  `isBounded_reducedPrimalFeasible_primalSnapshotMatrix_of_rank_eq`,
  `isCompact_reducedPrimalFeasible_primalSnapshotMatrix_of_rank_eq`,
  `rank_transpose_gramSchmidtMatrix_mul_semiPrimalConstraintX`,
  `rank_transpose_gramSchmidtMatrix_mul_semiPrimalConstraintY`,
  `isReducedPrimalFeasible_iff_isSemiPrimalFeasible_gramSchmidt`,
  `reducedPrimalVal_eq_semiPrimalVal_gramSchmidt`,
  `exists_isReducedPrimalOptimal_and_dual_gramSchmidt`,
  `isCompact_reducedPrimalFeasible_gramSchmidt`,
  `exists_isReducedPrimalOptimal_and_dual_gramSchmidt_of_subset_range`,
  `gramSchmidt_rom_fin2_witness`.

## Source correspondence

Compiled source `main.tex` (`arXiv:2604.09325v1`):
- `\label{prop: feasible set not empty}` and Remark (Section 3.3, lines 779–801):
  `exists_isSemiPrimalConeFeasible_of_extremePoints`,
  `exists_isSemiPrimalFeasible_of_extremePoints`,
  `exists_isReducedPrimalConeFeasible_of_extremePoints`,
  `exists_isReducedPrimalFeasible_of_extremePoints`,
  `exists_isReducedPrimalConeFeasible_of_extremePoints_optimal`,
  `exists_isReducedPrimalFeasible_of_extremePoints_optimal`,
  `exists_isSemiPrimalConeFeasible_of_paramExtremePt`,
  `exists_isSemiPrimalFeasible_of_paramExtremePt`,
  `exists_isReducedPrimalConeFeasible_of_paramExtremePt`,
  `exists_isReducedPrimalFeasible_of_paramExtremePt`,
  `exists_isSemiPrimalFeasible_primalSnapshotMatrix_of_subset_range`,
  `exists_isReducedPrimalFeasible_primalSnapshotMatrix_of_subset_range`.
- `\label{rmk : non emptyness = convex combination of columns.}` (Section 3.3, lines 803–809):
  `isSemiPrimalFeasible_primalSnapshotMatrix_iff`,
  `exists_isSemiPrimalFeasible_primalSnapshotMatrix_iff`,
  `isProbDist_of_colMatrix_paramMarginals_mulVec`,
  `isProbDist_of_isSemiPrimalFeasible_primalSnapshotMatrix`,
  `exists_isSemiPrimalFeasible_primalSnapshotMatrix_iff_isProbDist`.
- `\label{lemma: compactness}` and Remark (Section 3.3, lines 884–916):
  `isProbDist_of_isReducedPrimalConeFeasible_of_ones_mem`,
  `isProbDist_of_isReducedPrimalConeFeasible`,
  `norm_le_one_of_isReducedPrimalConeFeasible`,
  `isCompact_reducedPrimalConeFeasibleSet_of_ones_mem`,
  `isCompact_reducedPrimalConeFeasibleSet`,
  `isCompact_reducedPrimalFeasibleSet_of_ones_mem`,
  `isCompact_reducedPrimalFeasibleSet`,
  `isProbDist_of_isReducedPrimalFeasible_primalSnapshotMatrix`,
  `isCompact_reducedPrimalFeasibleSet_primalSnapshotMatrix`.
- `\label{prop: existence of a solution}` and Strong Duality Remark (Section 3.3, lines 921–931):
  `exists_isReducedPrimalConeOptimal_of_ones_mem`,
  `exists_isReducedPrimalConeOptimal`,
  `exists_isReducedPrimalOptimal_of_ones_mem`,
  `exists_isReducedPrimalOptimal`,
  `exists_isReducedDualOptimal`,
  `reducedPrimalVal_eq_reducedDualVal_of_compactness`.
- `\label{lemma: rank of cstr AW}` (Section 3.4.1, lines 957–975):
  `semiPrimalConstraintX`, `semiPrimalConstraintY`,
  `semiPrimalConstraintX_primalSnapshotMatrix`,
  `semiPrimalConstraintY_primalSnapshotMatrix`,
  `rank_semiPrimalConstraintX_le`,
  `rank_semiPrimalConstraintY_le`.
- `\label{prop: U and V low rank}` (Section 3.4.1, lines 980–993 and 1023–1057):
  `isReducedPrimalFeasible_iff_isSemiPrimalFeasible_of_rank_eq`,
  `isReducedPrimalOptimal_iff_isSemiPrimalOptimal_of_rank_eq`,
  `reducedPrimalVal_eq_semiPrimalVal_of_rank_eq`.
- Unlabelled Boundedness Corollary (Section 3.4.1, lines 1062–1068):
  `bddBelow_reducedPrimalObj_of_rank_eq`,
  `exists_isReducedPrimalOptimal_and_dual_of_rank_eq`,
  `isBounded_reducedPrimalFeasible_primalSnapshotMatrix_of_rank_eq`,
  `isCompact_reducedPrimalFeasible_primalSnapshotMatrix_of_rank_eq`.
- `\label{corollary: GS satisfies rank condition}` (Section 3.4.2, lines 1188–1222):
  `rank_transpose_gramSchmidtMatrix_mul_semiPrimalConstraintX`,
  `rank_transpose_gramSchmidtMatrix_mul_semiPrimalConstraintY`,
  `isReducedPrimalFeasible_iff_isSemiPrimalFeasible_gramSchmidt`,
  `reducedPrimalVal_eq_semiPrimalVal_gramSchmidt`,
  `exists_isReducedPrimalOptimal_and_dual_gramSchmidt`,
  `isCompact_reducedPrimalFeasible_gramSchmidt`,
  `exists_isReducedPrimalOptimal_and_dual_gramSchmidt_of_subset_range`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped BigOperators Matrix

namespace Papers.arxiv_2604_09325

open ProbabilityTheory (IsProbDist isProbDist_iff)

/-! ### 1. Non-Emptiness of the Semi-Reduced and Reduced Feasible Sets -/

section NonEmptinessGeneral
variable {κx κy ιx ιy νu νv ρ : Type*} [Fintype κx] [Fintype κy] [Fintype ιx] [Fintype ιy]
  [Fintype ρ] {W : Matrix (ιy × ιx) ρ ℝ} {μ : κx → ιx → ℝ} {ν : κy → ιy → ℝ} {α : κx ⊕ κy → ℝ}

private lemma isHFPrimalFeasible_sum_smul {ι : Type*} {s : Finset ι} {w : ι → ℝ}
    {f : ι → κx ⊕ κy → ℝ} {πf : ι → ιy × ιx → ℝ}
    (hw : ∀ a ∈ s, 0 ≤ w a) (hα : α = ∑ a ∈ s, w a • f a)
    (hπ : ∀ a ∈ s, IsHFPrimalFeasible μ ν (f a) (πf a)) :
    IsHFPrimalFeasible μ ν α (∑ a ∈ s, w a • πf a) := by
  rw [isHFPrimalFeasible_iff]
  refine ⟨fun q ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
  · rw [Finset.sum_apply]
    exact Finset.sum_nonneg fun a ha ↦ mul_nonneg (hw a ha) ((hπ a ha).nonneg q)
  · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm, hα, paramSource_sum_smul, Finset.sum_apply]
    exact Finset.sum_congr rfl fun a ha ↦ by
      rw [← Finset.mul_sum, (isHFPrimalFeasible_iff.mp (hπ a ha)).2.1 i, Pi.smul_apply, smul_eq_mul]
  · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm, hα, paramTarget_sum_smul, Finset.sum_apply]
    exact Finset.sum_congr rfl fun a ha ↦ by
      rw [← Finset.mul_sum, (isHFPrimalFeasible_iff.mp (hπ a ha)).2.2 j, Pi.smul_apply, smul_eq_mul]

/-- If every extreme point of `paramSet κx κy` admits a high-fidelity primal feasible plan in
`primalReducedCone W`, then the cone-form primal semi-reduced problem is feasible at `α`. -/
theorem exists_isSemiPrimalConeFeasible_of_extremePoints (hα : α ∈ paramSet κx κy)
    (hext : ∀ e ∈ (paramSet κx κy).extremePoints ℝ,
      ∃ π ∈ primalReducedCone W, IsHFPrimalFeasible μ ν e π) :
    ∃ π, IsSemiPrimalConeFeasible W μ ν α π := by
  obtain ⟨s, w, hs, hw_nn, -, hw_eq, -⟩ := exists_convex_combo_extremePoints_paramSet μ ν hα
  have hmem_s : ∀ e : s, (e : κx ⊕ κy → ℝ) ∈ (paramSet κx κy).extremePoints ℝ := fun e ↦ by
    rw [← hs]; exact e.2
  choose πe hπe_cone hπe_feas using fun e : s ↦ hext e (hmem_s e)
  classical
  let πext : (κx ⊕ κy → ℝ) → ιy × ιx → ℝ := fun e ↦ if h : e ∈ s then πe ⟨e, h⟩ else 0
  refine ⟨∑ e ∈ s, w e • πext e, isSemiPrimalConeFeasible_iff.mpr
    ⟨sum_smul_mem_primalReducedCone s hw_nn fun e he ↦ ?_,
      isHFPrimalFeasible_sum_smul hw_nn hw_eq fun e he ↦ ?_⟩⟩
  · simpa only [πext, he, ↓reduceDIte] using hπe_cone ⟨e, he⟩
  · simpa only [πext, he, ↓reduceDIte] using hπe_feas ⟨e, he⟩

/-- Indexed extreme-point criterion for cone-form semi-reduced primal feasibility via
`paramExtremePt k l`. -/
theorem exists_isSemiPrimalConeFeasible_of_paramExtremePt [DecidableEq κx] [DecidableEq κy]
    (hα : α ∈ paramSet κx κy)
    (hext : ∀ (k : κx) (l : κy),
      ∃ π ∈ primalReducedCone W, IsHFPrimalFeasible μ ν (paramExtremePt k l) π) :
    ∃ π, IsSemiPrimalConeFeasible W μ ν α π :=
  exists_isSemiPrimalConeFeasible_of_extremePoints hα <| by
    rw [extremePoints_paramSet]; rintro _ ⟨⟨k, l⟩, rfl⟩; exact hext k l

section DecidableGrid
variable [DecidableEq ιx] [DecidableEq ιy]

/-- If every extreme point of `paramSet κx κy` admits a high-fidelity primal feasible plan in
`primalReducedCone W`, then the coordinate primal semi-reduced problem is feasible at `α`. -/
theorem exists_isSemiPrimalFeasible_of_extremePoints (hα : α ∈ paramSet κx κy)
    (hext : ∀ e ∈ (paramSet κx κy).extremePoints ℝ,
      ∃ π ∈ primalReducedCone W, IsHFPrimalFeasible μ ν e π) :
    ∃ p, IsSemiPrimalFeasible W μ ν α p := by
  obtain ⟨π, hcone, hHF⟩ := exists_isSemiPrimalConeFeasible_of_extremePoints hα hext
  obtain ⟨p, hp0, rfl⟩ := mem_primalReducedCone_iff.mp hcone
  have hLP := isHFPrimalFeasible_iff_linearProgramming.mp hHF
  exact ⟨p, isSemiPrimalFeasible_iff.mpr ⟨by rw [← Matrix.mulVec_mulVec, hLP.mulVec_eq], hp0⟩⟩

/-- If every extreme point of `paramSet κx κy` admits a high-fidelity primal feasible plan in
`primalReducedCone W`, then the coordinate reduced primal problem is feasible at `α`. -/
theorem exists_isReducedPrimalFeasible_of_extremePoints (U : Matrix ιx νu ℝ) (V : Matrix ιy νv ℝ)
    (hα : α ∈ paramSet κx κy)
    (hext : ∀ e ∈ (paramSet κx κy).extremePoints ℝ,
      ∃ π ∈ primalReducedCone W, IsHFPrimalFeasible μ ν e π) :
    ∃ p, IsReducedPrimalFeasible U V W μ ν α p := by
  obtain ⟨p, hp⟩ := exists_isSemiPrimalFeasible_of_extremePoints hα hext
  exact ⟨p, hp.isReducedPrimalFeasible⟩

/-- If every extreme point of `paramSet κx κy` admits a high-fidelity primal feasible plan in
`primalReducedCone W`, then the cone-form reduced primal problem is feasible at `α`. -/
theorem exists_isReducedPrimalConeFeasible_of_extremePoints
    (U : Matrix ιx νu ℝ) (V : Matrix ιy νv ℝ) (hα : α ∈ paramSet κx κy)
    (hext : ∀ e ∈ (paramSet κx κy).extremePoints ℝ,
      ∃ π ∈ primalReducedCone W, IsHFPrimalFeasible μ ν e π) :
    ∃ π, IsReducedPrimalConeFeasible U V W μ ν α π := by
  obtain ⟨p, hp⟩ := exists_isReducedPrimalFeasible_of_extremePoints U V hα hext
  exact ⟨W *ᵥ p, hp.isReducedPrimalConeFeasible_mulVec⟩

/-- Cone-form reduced primal feasibility when high-fidelity optimal plans at all extreme points of
`paramSet κx κy` belong to `primalReducedCone W`. -/
theorem exists_isReducedPrimalConeFeasible_of_extremePoints_optimal {C : Matrix ιx ιy ℝ}
    (U : Matrix ιx νu ℝ) (V : Matrix ιy νv ℝ) (hα : α ∈ paramSet κx κy)
    (hext : ∀ e ∈ (paramSet κx κy).extremePoints ℝ,
      ∃ π ∈ primalReducedCone W, IsHFPrimalOptimal C μ ν e π) :
    ∃ π, IsReducedPrimalConeFeasible U V W μ ν α π :=
  exists_isReducedPrimalConeFeasible_of_extremePoints U V hα fun e he ↦
    let ⟨π, hc, hopt⟩ := hext e he; ⟨π, hc, hopt.isHFPrimalFeasible⟩

/-- Coordinate reduced primal feasibility when high-fidelity optimal plans at all extreme points of
`paramSet κx κy` belong to `primalReducedCone W`. -/
theorem exists_isReducedPrimalFeasible_of_extremePoints_optimal {C : Matrix ιx ιy ℝ}
    (U : Matrix ιx νu ℝ) (V : Matrix ιy νv ℝ) (hα : α ∈ paramSet κx κy)
    (hext : ∀ e ∈ (paramSet κx κy).extremePoints ℝ,
      ∃ π ∈ primalReducedCone W, IsHFPrimalOptimal C μ ν e π) :
    ∃ p, IsReducedPrimalFeasible U V W μ ν α p :=
  exists_isReducedPrimalFeasible_of_extremePoints U V hα fun e he ↦
    let ⟨π, hc, hopt⟩ := hext e he; ⟨π, hc, hopt.isHFPrimalFeasible⟩

/-- Indexed extreme-point criterion for coordinate semi-reduced primal feasibility via
`paramExtremePt k l`. -/
theorem exists_isSemiPrimalFeasible_of_paramExtremePt [DecidableEq κx] [DecidableEq κy]
    (hα : α ∈ paramSet κx κy)
    (hext : ∀ (k : κx) (l : κy),
      ∃ π ∈ primalReducedCone W, IsHFPrimalFeasible μ ν (paramExtremePt k l) π) :
    ∃ p, IsSemiPrimalFeasible W μ ν α p :=
  exists_isSemiPrimalFeasible_of_extremePoints hα <| by
    rw [extremePoints_paramSet]; rintro _ ⟨⟨k, l⟩, rfl⟩; exact hext k l

/-- Indexed extreme-point criterion for cone-form reduced primal feasibility via
`paramExtremePt k l`. -/
theorem exists_isReducedPrimalConeFeasible_of_paramExtremePt [DecidableEq κx] [DecidableEq κy]
    (U : Matrix ιx νu ℝ) (V : Matrix ιy νv ℝ) (hα : α ∈ paramSet κx κy)
    (hext : ∀ (k : κx) (l : κy),
      ∃ π ∈ primalReducedCone W, IsHFPrimalFeasible μ ν (paramExtremePt k l) π) :
    ∃ π, IsReducedPrimalConeFeasible U V W μ ν α π :=
  exists_isReducedPrimalConeFeasible_of_extremePoints U V hα <| by
    rw [extremePoints_paramSet]; rintro _ ⟨⟨k, l⟩, rfl⟩; exact hext k l

/-- Indexed extreme-point criterion for coordinate reduced primal feasibility via
`paramExtremePt k l`. -/
theorem exists_isReducedPrimalFeasible_of_paramExtremePt [DecidableEq κx] [DecidableEq κy]
    (U : Matrix ιx νu ℝ) (V : Matrix ιy νv ℝ) (hα : α ∈ paramSet κx κy)
    (hext : ∀ (k : κx) (l : κy),
      ∃ π ∈ primalReducedCone W, IsHFPrimalFeasible μ ν (paramExtremePt k l) π) :
    ∃ p, IsReducedPrimalFeasible U V W μ ν α p :=
  exists_isReducedPrimalFeasible_of_extremePoints U V hα <| by
    rw [extremePoints_paramSet]; rintro _ ⟨⟨k, l⟩, rfl⟩; exact hext k l

end DecidableGrid
end NonEmptinessGeneral

section SnapshotFeasibilityColumns

/-- Any nonnegative coefficient vector `p` expressing `paramMarginals μ ν α` as a combination of
`paramMarginals μ ν (αs r)` for `α ∈ paramSet κx κy` and `αs r ∈ paramSet κx κy` with probability
source marginals `μ` satisfies `IsProbDist p` (`∑ r, p r = 1`). -/
theorem isProbDist_of_colMatrix_paramMarginals_mulVec
    {κx κy ιx ιy ρ : Type*} [Fintype κx] [Fintype κy] [Fintype ιx] [Fintype ρ]
    {μ : κx → ιx → ℝ} (ν : κy → ιy → ℝ) {αs : ρ → κx ⊕ κy → ℝ} {α : κx ⊕ κy → ℝ} {p : ρ → ℝ}
    (hμ : ∀ k, IsProbDist (μ k)) (hα : α ∈ paramSet κx κy) (hαs : ∀ r, αs r ∈ paramSet κx κy)
    (hp : ∀ r, 0 ≤ p r)
    (hmul : colMatrix (fun r ↦ paramMarginals μ ν (αs r)) *ᵥ p = paramMarginals μ ν α) :
    IsProbDist p := by
  rw [isProbDist_iff]
  refine ⟨hp, ?_⟩
  have hsum_α : ∑ i : ιx, paramSource μ α i = 1 := (isProbDist_paramSource hμ hα).sum_eq_one
  have hsum_lhs : ∑ i : ιx, (colMatrix (fun r ↦ paramMarginals μ ν (αs r)) *ᵥ p) (.inl i) =
      ∑ r : ρ, p r := by
    simp only [colMatrix_mulVec, paramMarginals_apply_inl]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun r _ ↦ by
      rw [← Finset.mul_sum, (isProbDist_paramSource hμ (hαs r)).sum_eq_one, mul_one]
  have heq : ∑ i : ιx, (colMatrix (fun r ↦ paramMarginals μ ν (αs r)) *ᵥ p) (.inl i) =
      ∑ i : ιx, paramSource μ α i :=
    Finset.sum_congr rfl fun i _ ↦ by rw [hmul, paramMarginals_apply_inl]
  linarith

section WithGrid
variable {κx κy ιx ιy νu νv ρ : Type*} [Fintype κx] [Fintype κy] [Fintype ιx] [Fintype ιy]
  [Fintype ρ] [DecidableEq ιx] [DecidableEq ιy]
  {μ : κx → ιx → ℝ} {ν : κy → ιy → ℝ} {αs : ρ → κx ⊕ κy → ℝ} {πs : ρ → ιy × ιx → ℝ}
  {α : κx ⊕ κy → ℝ}

/-- Semi-reduced primal feasibility for `primalSnapshotMatrix πs` when the training parameter set
covers all elementary extreme points `paramExtremePt k l`. -/
theorem exists_isSemiPrimalFeasible_primalSnapshotMatrix_of_subset_range
    [DecidableEq κx] [DecidableEq κy] (hα : α ∈ paramSet κx κy)
    (hsnap : ∀ r, IsHFPrimalFeasible μ ν (αs r) (πs r))
    (htrain : Set.range (fun p : κx × κy ↦ paramExtremePt p.1 p.2) ⊆ Set.range αs) :
    ∃ p, IsSemiPrimalFeasible (primalSnapshotMatrix πs) μ ν α p :=
  exists_isSemiPrimalFeasible_of_paramExtremePt hα fun k l ↦ by
    obtain ⟨r, hr⟩ := htrain ⟨(k, l), rfl⟩
    dsimp only at hr
    refine ⟨πs r, ?_, by rw [← hr]; exact hsnap r⟩
    simpa only [col_primalSnapshotMatrix] using
      col_mem_primalReducedCone (primalSnapshotMatrix πs) r

/-- Reduced primal feasibility for `primalSnapshotMatrix πs` when the training parameter set covers
all elementary extreme points `paramExtremePt k l`. -/
theorem exists_isReducedPrimalFeasible_primalSnapshotMatrix_of_subset_range
    [DecidableEq κx] [DecidableEq κy] (U : Matrix ιx νu ℝ) (V : Matrix ιy νv ℝ)
    (hα : α ∈ paramSet κx κy) (hsnap : ∀ r, IsHFPrimalFeasible μ ν (αs r) (πs r))
    (htrain : Set.range (fun p : κx × κy ↦ paramExtremePt p.1 p.2) ⊆ Set.range αs) :
    ∃ p, IsReducedPrimalFeasible U V (primalSnapshotMatrix πs) μ ν α p := by
  obtain ⟨p, hp⟩ := exists_isSemiPrimalFeasible_primalSnapshotMatrix_of_subset_range hα hsnap htrain
  exact ⟨p, hp.isReducedPrimalFeasible⟩

/-- Pointwise characterization of semi-reduced primal feasibility for `primalSnapshotMatrix πs` as
a nonnegative combination of snapshot marginal columns matching `paramMarginals μ ν α`. -/
theorem isSemiPrimalFeasible_primalSnapshotMatrix_iff
    (hsnap : ∀ r, IsHFPrimalFeasible μ ν (αs r) (πs r)) (α : κx ⊕ κy → ℝ) (p : ρ → ℝ) :
    IsSemiPrimalFeasible (primalSnapshotMatrix πs) μ ν α p ↔
      (∀ r, 0 ≤ p r) ∧
        colMatrix (fun r ↦ paramMarginals μ ν (αs r)) *ᵥ p = paramMarginals μ ν α := by
  rw [isSemiPrimalFeasible_iff, otConstraintMatrix_mul_primalSnapshotMatrix hsnap, and_comm]

/-- Non-emptiness of the semi-reduced primal feasible set for `primalSnapshotMatrix πs` is
equivalent to expressing `paramMarginals μ ν α` as a nonnegative combination of the training
marginal columns `paramMarginals μ ν (αs r)`. -/
theorem exists_isSemiPrimalFeasible_primalSnapshotMatrix_iff
    (hsnap : ∀ r, IsHFPrimalFeasible μ ν (αs r) (πs r)) (α : κx ⊕ κy → ℝ) :
    (∃ p, IsSemiPrimalFeasible (primalSnapshotMatrix πs) μ ν α p) ↔
      ∃ p : ρ → ℝ, (∀ r, 0 ≤ p r) ∧
        colMatrix (fun r ↦ paramMarginals μ ν (αs r)) *ᵥ p = paramMarginals μ ν α :=
  exists_congr fun p ↦ isSemiPrimalFeasible_primalSnapshotMatrix_iff hsnap α p

/-- Every feasible vector `p` of the snapshot semi-reduced primal problem at `α ∈ paramSet κx κy`
with training parameters in `paramSet κx κy` and probability source marginals satisfies
`IsProbDist p`. -/
theorem isProbDist_of_isSemiPrimalFeasible_primalSnapshotMatrix {p : ρ → ℝ}
    (hμ : ∀ k, IsProbDist (μ k)) (hα : α ∈ paramSet κx κy) (hαs : ∀ r, αs r ∈ paramSet κx κy)
    (hsnap : ∀ r, IsHFPrimalFeasible μ ν (αs r) (πs r))
    (hp : IsSemiPrimalFeasible (primalSnapshotMatrix πs) μ ν α p) :
    IsProbDist p := by
  obtain ⟨hp0, hmul⟩ := (isSemiPrimalFeasible_primalSnapshotMatrix_iff hsnap α p).mp hp
  exact isProbDist_of_colMatrix_paramMarginals_mulVec ν hμ hα hαs hp0 hmul

/-- For `α ∈ paramSet κx κy` and training parameters in `paramSet κx κy`, feasibility of the
snapshot semi-reduced primal problem is equivalent to `paramMarginals μ ν α` being a convex
combination (`IsProbDist p`) of the training marginal columns. -/
theorem exists_isSemiPrimalFeasible_primalSnapshotMatrix_iff_isProbDist
    (hμ : ∀ k, IsProbDist (μ k)) (hα : α ∈ paramSet κx κy) (hαs : ∀ r, αs r ∈ paramSet κx κy)
    (hsnap : ∀ r, IsHFPrimalFeasible μ ν (αs r) (πs r)) :
    (∃ p, IsSemiPrimalFeasible (primalSnapshotMatrix πs) μ ν α p) ↔
      ∃ p : ρ → ℝ, IsProbDist p ∧
        colMatrix (fun r ↦ paramMarginals μ ν (αs r)) *ᵥ p = paramMarginals μ ν α := by
  rw [exists_isSemiPrimalFeasible_primalSnapshotMatrix_iff hsnap α]
  exact exists_congr fun p ↦ ⟨fun ⟨hp, hmul⟩ ↦
    ⟨isProbDist_of_colMatrix_paramMarginals_mulVec ν hμ hα hαs hp hmul, hmul⟩,
    fun ⟨hp, hmul⟩ ↦ ⟨hp.nonneg, hmul⟩⟩

end WithGrid
end SnapshotFeasibilityColumns

/-! ### 2. Compactness and Existence of Optimal Solutions for the Reduced Model -/

section ProbDistAndLinearHelpers

/-- Every finite probability distribution has $\ell_\infty$ sup norm at most `1`. -/
theorem norm_le_one_of_isProbDist {ι : Type*} [Fintype ι] {p : ι → ℝ} (hp : IsProbDist p) :
    ‖p‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro i; rw [Real.norm_eq_abs, abs_of_nonneg (hp.nonneg i)]; exact hp.le_one i

private lemma continuous_mulVec_const {m n : Type*} [Fintype n] (A : Matrix m n ℝ) :
    Continuous (fun x : n → ℝ ↦ A *ᵥ x) :=
  continuous_pi fun i ↦ ((LinearMap.proj i).comp A.mulVecLin).continuous_of_finiteDimensional

private lemma continuous_dotProduct_const {n : Type*} [Fintype n] (c : n → ℝ) :
    Continuous (fun x : n → ℝ ↦ c ⬝ᵥ x) :=
  LinearMap.continuous_of_finiteDimensional
    ({ toFun := (c ⬝ᵥ ·), map_add' := dotProduct_add c,
       map_smul' := fun (r : ℝ) x ↦ by simp [dotProduct_smul] } : (n → ℝ) →ₗ[ℝ] ℝ)

private lemma isClosed_lpPrimalFeasible {m n : Type*} [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) :
    IsClosed {x : n → ℝ | LinearProgramming.IsPrimalFeasible A b x} := by
  have hEq : {x : n → ℝ | LinearProgramming.IsPrimalFeasible A b x} =
      {x | A *ᵥ x = b} ∩ ⋂ j : n, {x | 0 ≤ x j} := by
    ext x; simp [LinearProgramming.isPrimalFeasible_iff]
  rw [hEq]
  exact (isClosed_eq (continuous_mulVec_const A) continuous_const).inter
    (isClosed_iInter fun j ↦ isClosed_le continuous_const (continuous_apply j))

private lemma norm_le_of_sum_mulVec_le {ιx ιy ρ : Type*} [Fintype ιx] [Fintype ιy] [Fintype ρ]
    {W : Matrix (ιy × ιx) ρ ℝ} {p : ρ → ℝ} {M : ℝ}
    (hWpos : ∀ r, 0 < ∑ q, W q r) (hM : 0 ≤ M)
    (hp : ∀ r, 0 ≤ p r) (hsum : ∑ q : ιy × ιx, (W *ᵥ p) q ≤ M) :
    ‖p‖ ≤ ∑ r' : ρ, M / (∑ q, W q r') := by
  have hB : 0 ≤ ∑ r' : ρ, M / (∑ q, W q r') :=
    Finset.sum_nonneg fun r' _ ↦ div_nonneg hM (hWpos r').le
  rw [pi_norm_le_iff_of_nonneg hB]
  intro r
  rw [Real.norm_eq_abs, abs_of_nonneg (hp r)]
  have hcol : ∑ q : ιy × ιx, (W *ᵥ p) q = ∑ r' : ρ, p r' * (∑ q, W q r') := by
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun r' _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ ↦ mul_comm _ _
  have hterm : p r * (∑ q, W q r) ≤ M :=
    (Finset.single_le_sum (fun r' _ ↦ mul_nonneg (hp r') (hWpos r').le)
      (Finset.mem_univ r)).trans (hcol.symm.trans_le hsum)
  exact ((le_div_iff₀ (hWpos r)).mpr hterm).trans
    (Finset.single_le_sum (fun r' _ ↦ div_nonneg hM (hWpos r').le) (Finset.mem_univ r))

private lemma sum_primalSnapshotMatrix_col_eq_one
    {κx κy ιx ιy ρ : Type*} [Fintype κx] [Fintype κy] [Fintype ιx] [Fintype ιy]
    {μ : κx → ιx → ℝ} {ν : κy → ιy → ℝ} {αs : ρ → κx ⊕ κy → ℝ} {πs : ρ → ιy × ιx → ℝ}
    (hμ : ∀ k, IsProbDist (μ k)) (hαs : ∀ r, αs r ∈ paramSet κx κy)
    (hsnap : ∀ r, IsHFPrimalFeasible μ ν (αs r) (πs r)) (r : ρ) :
    ∑ q : ιy × ιx, primalSnapshotMatrix πs q r = 1 := by
  simp only [primalSnapshotMatrix_apply]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  exact (Finset.sum_congr rfl fun i _ ↦ (isHFPrimalFeasible_iff.mp (hsnap r)).2.1 i).trans
    (isProbDist_paramSource hμ (hαs r)).sum_eq_one

end ProbDistAndLinearHelpers

section CompactnessAndExistence
variable {κx κy ιx ιy νu νv ρ : Type*} [Fintype κx] [Fintype κy] [Fintype ιx] [Fintype ιy]
  [Fintype ρ] [DecidableEq ιx] [DecidableEq ιy]
  {C : Matrix ιx ιy ℝ} {U : Matrix ιx νu ℝ} {V : Matrix ιy νv ℝ} {W : Matrix (ιy × ιx) ρ ℝ}
  {μ : κx → ιx → ℝ} {ν : κy → ιy → ℝ} {α : κx ⊕ κy → ℝ}

private lemma reducedPrimalConeFeasible_block_eq {π : ιy × ιx → ℝ}
    (hπ : IsReducedPrimalConeFeasible U V W μ ν α π) :
    Uᵀ *ᵥ (fun i ↦ ∑ j, π (j, i)) = Uᵀ *ᵥ paramSource μ α ∧
      Vᵀ *ᵥ (fun j ↦ ∑ i, π (j, i)) = Vᵀ *ᵥ paramTarget ν α := by
  have hmul := hπ.2
  have hA : otConstraintMatrix ιx ιy *ᵥ π =
      Sum.elim (fun i ↦ ∑ j, π (j, i)) (fun j ↦ ∑ i, π (j, i)) := by
    conv_lhs => rw [(Matrix.vecCol_unvecCol π).symm]
    rw [otConstraintMatrix_mulVec_vecCol]; rfl
  rw [hA, transpose_reducedDualBlock_mulVec_sumElim, reducedMarginals_def,
    reducedSource_def, reducedTarget_def] at hmul
  exact ⟨funext fun n ↦ congrFun hmul (.inl n), funext fun m ↦ congrFun hmul (.inr m)⟩

/-- If the all-ones vector belongs to `dualSubspaceU U` or `dualSubspaceV V` and `W` is entrywise
nonnegative, every cone-feasible reduced plan at `α ∈ paramSet κx κy` is a probability
distribution. -/
theorem isProbDist_of_isReducedPrimalConeFeasible_of_ones_mem [Fintype νu] [Fintype νv]
    {π : ιy × ιx → ℝ} (hα : α ∈ paramSet κx κy) (hμ : ∀ k, IsProbDist (μ k))
    (hν : ∀ l, IsProbDist (ν l)) (hW : ∀ q r, 0 ≤ W q r)
    (hOnes : (1 : ιx → ℝ) ∈ dualSubspaceU U ∨ (1 : ιy → ℝ) ∈ dualSubspaceV V)
    (hπ : IsReducedPrimalConeFeasible U V W μ ν α π) :
    IsProbDist π := by
  rw [isProbDist_iff]
  refine ⟨nonneg_of_mem_primalReducedCone hW hπ.1, ?_⟩
  obtain ⟨hU, hV⟩ := reducedPrimalConeFeasible_block_eq hπ
  rcases hOnes with hU1 | hV1
  · obtain ⟨a, ha⟩ := mem_dualSubspaceU_iff.mp hU1
    have hdot : a ⬝ᵥ (Uᵀ *ᵥ fun i ↦ ∑ j, π (j, i)) = a ⬝ᵥ (Uᵀ *ᵥ paramSource μ α) := by rw [hU]
    rw [dotProduct_comm a, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, ha,
      dotProduct_comm a, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, ha] at hdot
    simp only [dotProduct, Pi.one_apply, mul_one] at hdot
    rw [Fintype.sum_prod_type, Finset.sum_comm, hdot]
    exact (isProbDist_paramSource hμ hα).sum_eq_one
  · obtain ⟨b, hb⟩ := mem_dualSubspaceV_iff.mp hV1
    have hdot : b ⬝ᵥ (Vᵀ *ᵥ fun j ↦ ∑ i, π (j, i)) = b ⬝ᵥ (Vᵀ *ᵥ paramTarget ν α) := by rw [hV]
    rw [dotProduct_comm b, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, hb,
      dotProduct_comm b, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, hb] at hdot
    simp only [dotProduct, Pi.one_apply, mul_one] at hdot
    rw [Fintype.sum_prod_type, hdot]
    exact (isProbDist_paramTarget hν hα).sum_eq_one

/-- If `U` or `V` has an all-ones column and `W` is entrywise nonnegative, every cone-feasible
reduced plan at `α ∈ paramSet κx κy` is a probability distribution. -/
theorem isProbDist_of_isReducedPrimalConeFeasible {π : ιy × ιx → ℝ}
    (hα : α ∈ paramSet κx κy) (hμ : ∀ k, IsProbDist (μ k)) (hν : ∀ l, IsProbDist (ν l))
    (hW : ∀ q r, 0 ≤ W q r) (hOnes : (∃ n, U.col n = 1) ∨ (∃ m, V.col m = 1))
    (hπ : IsReducedPrimalConeFeasible U V W μ ν α π) :
    IsProbDist π := by
  rw [isProbDist_iff]
  refine ⟨nonneg_of_mem_primalReducedCone hW hπ.1, ?_⟩
  obtain ⟨hU, hV⟩ := reducedPrimalConeFeasible_block_eq hπ
  rcases hOnes with ⟨n, hn⟩ | ⟨m, hm⟩
  · have hn_eq := congrFun hU n
    have hlhs : (Uᵀ *ᵥ fun i ↦ ∑ j, π (j, i)) n = ∑ q : ιy × ιx, π q := by
      change U.col n ⬝ᵥ (fun i ↦ ∑ j, π (j, i)) = ∑ q : ιy × ιx, π q
      rw [hn, dotProduct, Fintype.sum_prod_type, Finset.sum_comm]
      simp only [Pi.one_apply, one_mul]
    have hrhs : (Uᵀ *ᵥ paramSource μ α) n = 1 := by
      change U.col n ⬝ᵥ paramSource μ α = 1
      rw [hn, dotProduct]
      simpa only [Pi.one_apply, one_mul] using (isProbDist_paramSource hμ hα).sum_eq_one
    linarith
  · have hm_eq := congrFun hV m
    have hlhs : (Vᵀ *ᵥ fun j ↦ ∑ i, π (j, i)) m = ∑ q : ιy × ιx, π q := by
      change V.col m ⬝ᵥ (fun j ↦ ∑ i, π (j, i)) = ∑ q : ιy × ιx, π q
      rw [hm, dotProduct, Fintype.sum_prod_type]
      simp only [Pi.one_apply, one_mul]
    have hrhs : (Vᵀ *ᵥ paramTarget ν α) m = 1 := by
      change V.col m ⬝ᵥ paramTarget ν α = 1
      rw [hm, dotProduct]
      simpa only [Pi.one_apply, one_mul] using (isProbDist_paramTarget hν hα).sum_eq_one
    linarith

/-- Sup-norm bound `‖π‖ ≤ 1` for every cone-feasible reduced plan when `U` or `V` has an all-ones
column and `W` is entrywise nonnegative. -/
theorem norm_le_one_of_isReducedPrimalConeFeasible {π : ιy × ιx → ℝ}
    (hα : α ∈ paramSet κx κy) (hμ : ∀ k, IsProbDist (μ k)) (hν : ∀ l, IsProbDist (ν l))
    (hW : ∀ q r, 0 ≤ W q r) (hOnes : (∃ n, U.col n = 1) ∨ (∃ m, V.col m = 1))
    (hπ : IsReducedPrimalConeFeasible U V W μ ν α π) :
    ‖π‖ ≤ 1 :=
  norm_le_one_of_isProbDist (isProbDist_of_isReducedPrimalConeFeasible hα hμ hν hW hOnes hπ)

/-- The cone-form reduced primal feasible set is closed for any matrices `U`, `V`, `W`. -/
theorem isClosed_reducedPrimalConeFeasibleSet (U : Matrix ιx νu ℝ) (V : Matrix ιy νv ℝ)
    (W : Matrix (ιy × ιx) ρ ℝ) (μ : κx → ιx → ℝ) (ν : κy → ιy → ℝ) (α : κx ⊕ κy → ℝ) :
    IsClosed {π | IsReducedPrimalConeFeasible U V W μ ν α π} := by
  have hEq : {π | IsReducedPrimalConeFeasible U V W μ ν α π} =
      primalReducedCone W ∩
        {π | ((reducedDualBlock U V)ᵀ * otConstraintMatrix ιx ιy) *ᵥ π =
          reducedMarginals U V μ ν α} := by
    ext π
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, isReducedPrimalConeFeasible_iff,
      Matrix.mulVec_mulVec]
  rw [hEq]
  exact (isClosed_primalReducedCone W).inter
    (isClosed_eq (continuous_mulVec_const _) continuous_const)

/-- Compactness of `{π | IsReducedPrimalConeFeasible U V W μ ν α π}` when `dualSubspaceU U` or
`dualSubspaceV V` contains the all-ones vector and `W` is entrywise nonnegative. -/
theorem isCompact_reducedPrimalConeFeasibleSet_of_ones_mem [Fintype νu] [Fintype νv]
    (hα : α ∈ paramSet κx κy) (hμ : ∀ k, IsProbDist (μ k)) (hν : ∀ l, IsProbDist (ν l))
    (hW : ∀ q r, 0 ≤ W q r)
    (hOnes : (1 : ιx → ℝ) ∈ dualSubspaceU U ∨ (1 : ιy → ℝ) ∈ dualSubspaceV V) :
    IsCompact {π | IsReducedPrimalConeFeasible U V W μ ν α π} :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_reducedPrimalConeFeasibleSet U V W μ ν α)
    (isBounded_iff_forall_norm_le.mpr ⟨1, fun _ hπ ↦
      norm_le_one_of_isProbDist
        (isProbDist_of_isReducedPrimalConeFeasible_of_ones_mem hα hμ hν hW hOnes hπ)⟩)

/-- Compactness of `{π | IsReducedPrimalConeFeasible U V W μ ν α π}` when `U` or `V` has an
all-ones column and `W` is entrywise nonnegative. -/
theorem isCompact_reducedPrimalConeFeasibleSet
    (hα : α ∈ paramSet κx κy) (hμ : ∀ k, IsProbDist (μ k)) (hν : ∀ l, IsProbDist (ν l))
    (hW : ∀ q r, 0 ≤ W q r) (hOnes : (∃ n, U.col n = 1) ∨ (∃ m, V.col m = 1)) :
    IsCompact {π | IsReducedPrimalConeFeasible U V W μ ν α π} :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_reducedPrimalConeFeasibleSet U V W μ ν α)
    (isBounded_iff_forall_norm_le.mpr
      ⟨1, fun _ hπ ↦ norm_le_one_of_isReducedPrimalConeFeasible hα hμ hν hW hOnes hπ⟩)

/-- The coordinate reduced primal feasible set `{p | IsReducedPrimalFeasible U V W μ ν α p}` is
closed. -/
theorem isClosed_reducedPrimalFeasibleSet (U : Matrix ιx νu ℝ) (V : Matrix ιy νv ℝ)
    (W : Matrix (ιy × ιx) ρ ℝ) (μ : κx → ιx → ℝ) (ν : κy → ιy → ℝ) (α : κx ⊕ κy → ℝ) :
    IsClosed {p | IsReducedPrimalFeasible U V W μ ν α p} := by
  simpa only [isReducedPrimalFeasible_def] using
    isClosed_lpPrimalFeasible (reducedConstraintMatrix U V W) (reducedMarginals U V μ ν α)

/-- Compactness of `{p | IsReducedPrimalFeasible U V W μ ν α p}` when `dualSubspaceU U` or
`dualSubspaceV V` contains the all-ones vector and `W` is entrywise nonnegative with positive
column sums. -/
theorem isCompact_reducedPrimalFeasibleSet_of_ones_mem [Fintype νu] [Fintype νv]
    (hα : α ∈ paramSet κx κy) (hμ : ∀ k, IsProbDist (μ k)) (hν : ∀ l, IsProbDist (ν l))
    (hW : ∀ q r, 0 ≤ W q r) (hWpos : ∀ r, 0 < ∑ q, W q r)
    (hOnes : (1 : ιx → ℝ) ∈ dualSubspaceU U ∨ (1 : ιy → ℝ) ∈ dualSubspaceV V) :
    IsCompact {p | IsReducedPrimalFeasible U V W μ ν α p} := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_reducedPrimalFeasibleSet U V W μ ν α)
    (isBounded_iff_forall_norm_le.mpr ⟨∑ r' : ρ, 1 / (∑ q, W q r'), fun p hp ↦ ?_⟩)
  have hprob := isProbDist_of_isReducedPrimalConeFeasible_of_ones_mem hα hμ hν hW hOnes
    hp.isReducedPrimalConeFeasible_mulVec
  exact norm_le_of_sum_mulVec_le hWpos zero_le_one hp.nonneg hprob.sum_eq_one.le

/-- Compactness of `{p | IsReducedPrimalFeasible U V W μ ν α p}` when `U` or `V` has an all-ones
column and `W` is entrywise nonnegative with positive column sums. -/
theorem isCompact_reducedPrimalFeasibleSet
    (hα : α ∈ paramSet κx κy) (hμ : ∀ k, IsProbDist (μ k)) (hν : ∀ l, IsProbDist (ν l))
    (hW : ∀ q r, 0 ≤ W q r) (hWpos : ∀ r, 0 < ∑ q, W q r)
    (hOnes : (∃ n, U.col n = 1) ∨ (∃ m, V.col m = 1)) :
    IsCompact {p | IsReducedPrimalFeasible U V W μ ν α p} := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_reducedPrimalFeasibleSet U V W μ ν α)
    (isBounded_iff_forall_norm_le.mpr ⟨∑ r' : ρ, 1 / (∑ q, W q r'), fun p hp ↦ ?_⟩)
  have hprob := isProbDist_of_isReducedPrimalConeFeasible hα hμ hν hW hOnes
    hp.isReducedPrimalConeFeasible_mulVec
  exact norm_le_of_sum_mulVec_le hWpos zero_le_one hp.nonneg hprob.sum_eq_one.le

/-- When `U` or `V` has an all-ones column and `primalSnapshotMatrix πs` is built from
high-fidelity feasible plans at parameters in `paramSet κx κy`, every reduced primal feasible
vector `p` at `α ∈ paramSet κx κy` is a probability distribution. -/
theorem isProbDist_of_isReducedPrimalFeasible_primalSnapshotMatrix
    {αs : ρ → κx ⊕ κy → ℝ} {πs : ρ → ιy × ιx → ℝ} {p : ρ → ℝ}
    (hα : α ∈ paramSet κx κy) (hαs : ∀ r, αs r ∈ paramSet κx κy)
    (hμ : ∀ k, IsProbDist (μ k)) (hν : ∀ l, IsProbDist (ν l))
    (hsnap : ∀ r, IsHFPrimalFeasible μ ν (αs r) (πs r))
    (hOnes : (∃ n, U.col n = 1) ∨ (∃ m, V.col m = 1))
    (hp : IsReducedPrimalFeasible U V (primalSnapshotMatrix πs) μ ν α p) :
    IsProbDist p := by
  have hW : ∀ q r, 0 ≤ primalSnapshotMatrix πs q r := fun q r ↦ by
    rw [primalSnapshotMatrix_apply]; exact (hsnap r).nonneg q
  have hprob := isProbDist_of_isReducedPrimalConeFeasible hα hμ hν hW hOnes
    hp.isReducedPrimalConeFeasible_mulVec
  rw [isProbDist_iff]
  refine ⟨hp.nonneg, ?_⟩
  have hsum : ∑ q : ιy × ιx, (primalSnapshotMatrix πs *ᵥ p) q = ∑ r : ρ, p r := by
    simp only [primalSnapshotMatrix_mulVec]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have h1 := sum_primalSnapshotMatrix_col_eq_one hμ hαs hsnap r
    simp only [primalSnapshotMatrix_apply] at h1
    rw [← Finset.mul_sum, h1, mul_one]
  linarith [hprob.sum_eq_one]

/-- Compactness of `{p | IsReducedPrimalFeasible U V (primalSnapshotMatrix πs) μ ν α p}` when `U`
or `V` has an all-ones column and `πs` consists of high-fidelity feasible plans at parameters in
`paramSet κx κy`. -/
theorem isCompact_reducedPrimalFeasibleSet_primalSnapshotMatrix
    {αs : ρ → κx ⊕ κy → ℝ} {πs : ρ → ιy × ιx → ℝ}
    (hα : α ∈ paramSet κx κy) (hαs : ∀ r, αs r ∈ paramSet κx κy)
    (hμ : ∀ k, IsProbDist (μ k)) (hν : ∀ l, IsProbDist (ν l))
    (hsnap : ∀ r, IsHFPrimalFeasible μ ν (αs r) (πs r))
    (hOnes : (∃ n, U.col n = 1) ∨ (∃ m, V.col m = 1)) :
    IsCompact {p | IsReducedPrimalFeasible U V (primalSnapshotMatrix πs) μ ν α p} :=
  isCompact_reducedPrimalFeasibleSet hα hμ hν
    (fun q r ↦ by rw [primalSnapshotMatrix_apply]; exact (hsnap r).nonneg q)
    (fun r ↦ by rw [sum_primalSnapshotMatrix_col_eq_one hμ hαs hsnap r]; exact zero_lt_one) hOnes

/-- Existence of a cone-form reduced primal optimal plan when `dualSubspaceU U` or `dualSubspaceV V`
contains the all-ones vector, `W` is entrywise nonnegative, and extreme-point plans lie in
`primalReducedCone W`. -/
theorem exists_isReducedPrimalConeOptimal_of_ones_mem [Fintype νu] [Fintype νv]
    (C : Matrix ιx ιy ℝ) (hα : α ∈ paramSet κx κy) (hμ : ∀ k, IsProbDist (μ k))
    (hν : ∀ l, IsProbDist (ν l)) (hW : ∀ q r, 0 ≤ W q r)
    (hext : ∀ e ∈ (paramSet κx κy).extremePoints ℝ,
      ∃ π ∈ primalReducedCone W, IsHFPrimalFeasible μ ν e π)
    (hOnes : (1 : ιx → ℝ) ∈ dualSubspaceU U ∨ (1 : ιy → ℝ) ∈ dualSubspaceV V) :
    ∃ π, IsReducedPrimalConeOptimal C U V W μ ν α π := by
  have hK := isCompact_reducedPrimalConeFeasibleSet_of_ones_mem hα hμ hν hW hOnes
  have hne : {π | IsReducedPrimalConeFeasible U V W μ ν α π}.Nonempty :=
    exists_isReducedPrimalConeFeasible_of_extremePoints U V hα hext
  obtain ⟨π, hπ_mem, hπ_min⟩ := hK.exists_isMinOn hne
    (continuous_dotProduct_const (Matrix.vecCol C)).continuousOn
  exact ⟨π, isReducedPrimalConeOptimal_iff.mpr ⟨hπ_mem, fun π' hπ' ↦ hπ_min hπ'⟩⟩

/-- Existence of a cone-form reduced primal optimal plan when `U` or `V` has an all-ones column,
`W` is entrywise nonnegative, and extreme-point plans lie in `primalReducedCone W`. -/
theorem exists_isReducedPrimalConeOptimal (C : Matrix ιx ιy ℝ)
    (hα : α ∈ paramSet κx κy) (hμ : ∀ k, IsProbDist (μ k)) (hν : ∀ l, IsProbDist (ν l))
    (hW : ∀ q r, 0 ≤ W q r)
    (hext : ∀ e ∈ (paramSet κx κy).extremePoints ℝ,
      ∃ π ∈ primalReducedCone W, IsHFPrimalFeasible μ ν e π)
    (hOnes : (∃ n, U.col n = 1) ∨ (∃ m, V.col m = 1)) :
    ∃ π, IsReducedPrimalConeOptimal C U V W μ ν α π := by
  have hK := isCompact_reducedPrimalConeFeasibleSet hα hμ hν hW hOnes
  have hne : {π | IsReducedPrimalConeFeasible U V W μ ν α π}.Nonempty :=
    exists_isReducedPrimalConeFeasible_of_extremePoints U V hα hext
  obtain ⟨π, hπ_mem, hπ_min⟩ := hK.exists_isMinOn hne
    (continuous_dotProduct_const (Matrix.vecCol C)).continuousOn
  exact ⟨π, isReducedPrimalConeOptimal_iff.mpr ⟨hπ_mem, fun π' hπ' ↦ hπ_min hπ'⟩⟩

/-- Existence of a coordinate reduced primal optimal vector when `dualSubspaceU U` or
`dualSubspaceV V` contains the all-ones vector, `W` is entrywise nonnegative, and extreme-point
plans lie in `primalReducedCone W`. -/
theorem exists_isReducedPrimalOptimal_of_ones_mem [Fintype νu] [Fintype νv]
    (C : Matrix ιx ιy ℝ) (hα : α ∈ paramSet κx κy) (hμ : ∀ k, IsProbDist (μ k))
    (hν : ∀ l, IsProbDist (ν l)) (hW : ∀ q r, 0 ≤ W q r)
    (hext : ∀ e ∈ (paramSet κx κy).extremePoints ℝ,
      ∃ π ∈ primalReducedCone W, IsHFPrimalFeasible μ ν e π)
    (hOnes : (1 : ιx → ℝ) ∈ dualSubspaceU U ∨ (1 : ιy → ℝ) ∈ dualSubspaceV V) :
    ∃ p, IsReducedPrimalOptimal C U V W μ ν α p := by
  obtain ⟨π, hπ⟩ := exists_isReducedPrimalConeOptimal_of_ones_mem C hα hμ hν hW hext hOnes
  obtain ⟨p, -, hp⟩ := exists_isReducedPrimalOptimal_of_isReducedPrimalConeOptimal hπ
  exact ⟨p, hp⟩

/-- Existence of a coordinate reduced primal optimal vector when `U` or `V` has an all-ones column,
`W` is entrywise nonnegative, and extreme-point plans lie in `primalReducedCone W` (without
requiring nonzero columns of `W`). -/
theorem exists_isReducedPrimalOptimal (C : Matrix ιx ιy ℝ)
    (hα : α ∈ paramSet κx κy) (hμ : ∀ k, IsProbDist (μ k)) (hν : ∀ l, IsProbDist (ν l))
    (hW : ∀ q r, 0 ≤ W q r)
    (hext : ∀ e ∈ (paramSet κx κy).extremePoints ℝ,
      ∃ π ∈ primalReducedCone W, IsHFPrimalFeasible μ ν e π)
    (hOnes : (∃ n, U.col n = 1) ∨ (∃ m, V.col m = 1)) :
    ∃ p, IsReducedPrimalOptimal C U V W μ ν α p := by
  obtain ⟨π, hπ⟩ := exists_isReducedPrimalConeOptimal C hα hμ hν hW hext hOnes
  obtain ⟨p, -, hp⟩ := exists_isReducedPrimalOptimal_of_isReducedPrimalConeOptimal hπ
  exact ⟨p, hp⟩

/-- Existence of a reduced dual optimal pair `(a, b)` under the compactness and extreme-point
feasibility hypotheses. -/
theorem exists_isReducedDualOptimal [Fintype νu] [Fintype νv] (C : Matrix ιx ιy ℝ)
    (hα : α ∈ paramSet κx κy) (hμ : ∀ k, IsProbDist (μ k)) (hν : ∀ l, IsProbDist (ν l))
    (hW : ∀ q r, 0 ≤ W q r)
    (hext : ∀ e ∈ (paramSet κx κy).extremePoints ℝ,
      ∃ π ∈ primalReducedCone W, IsHFPrimalFeasible μ ν e π)
    (hOnes : (∃ n, U.col n = 1) ∨ (∃ m, V.col m = 1)) :
    ∃ (a : νu → ℝ) (b : νv → ℝ), IsReducedDualOptimal C U V W μ ν α a b := by
  obtain ⟨p, hp⟩ := exists_isReducedPrimalOptimal C hα hμ hν hW hext hOnes
  obtain ⟨a, b, hd, -⟩ := exists_isReducedDualOptimal_of_isReducedPrimalOptimal hp
  exact ⟨a, b, hd⟩

/-- Strong duality `reducedPrimalVal = reducedDualVal` under the compactness and extreme-point
feasibility hypotheses. -/
theorem reducedPrimalVal_eq_reducedDualVal_of_compactness [Fintype νu] [Fintype νv]
    (C : Matrix ιx ιy ℝ) (hα : α ∈ paramSet κx κy) (hμ : ∀ k, IsProbDist (μ k))
    (hν : ∀ l, IsProbDist (ν l)) (hW : ∀ q r, 0 ≤ W q r)
    (hext : ∀ e ∈ (paramSet κx κy).extremePoints ℝ,
      ∃ π ∈ primalReducedCone W, IsHFPrimalFeasible μ ν e π)
    (hOnes : (∃ n, U.col n = 1) ∨ (∃ m, V.col m = 1)) :
    reducedPrimalVal C U V W μ ν α = reducedDualVal C U V W μ ν α :=
  reducedPrimalVal_eq_reducedDualVal_of_exists_optimal
    (exists_isReducedPrimalOptimal C hα hμ hν hW hext hOnes)

end CompactnessAndExistence

/-! ### 3. Semi-Primal Constraint Blocks, Rank Bounds, and Low-Rank Equivalence -/

section SemiPrimalConstraintBlocks
variable {κx κy ιx ιy ρ : Type*} [Fintype ιx] [Fintype ιy]

/-- Upper (source-marginal) block $(\mathbf{A}\widehat{\mathbf{W}})_x =
\mathrm{otRowSumBlock}\,\mathbf{W}$ of the semi-reduced constraint matrix. -/
def semiPrimalConstraintX [DecidableEq ιx] (W : Matrix (ιy × ιx) ρ ℝ) : Matrix ιx ρ ℝ :=
  otRowSumBlock ιx ιy * W

theorem semiPrimalConstraintX_def [DecidableEq ιx] (W : Matrix (ιy × ιx) ρ ℝ) :
    semiPrimalConstraintX W = otRowSumBlock ιx ιy * W := rfl

@[simp, grind =] theorem semiPrimalConstraintX_apply [DecidableEq ιx]
    (W : Matrix (ιy × ιx) ρ ℝ) (i : ιx) (r : ρ) :
    semiPrimalConstraintX W i r = ∑ j : ιy, W (j, i) r := by
  rw [semiPrimalConstraintX_def, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [otRowSumBlock_apply, ite_mul, one_mul, zero_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_eq_single i (fun i' _ hi' ↦ by simp [Ne.symm hi'])
    (fun hi ↦ False.elim (hi (Finset.mem_univ i)))]
  simp only [↓reduceIte]

/-- Lower (target-marginal) block $(\mathbf{A}\widehat{\mathbf{W}})_y =
\mathrm{otColSumBlock}\,\mathbf{W}$ of the semi-reduced constraint matrix. -/
def semiPrimalConstraintY [DecidableEq ιy] (W : Matrix (ιy × ιx) ρ ℝ) : Matrix ιy ρ ℝ :=
  otColSumBlock ιx ιy * W

theorem semiPrimalConstraintY_def [DecidableEq ιy] (W : Matrix (ιy × ιx) ρ ℝ) :
    semiPrimalConstraintY W = otColSumBlock ιx ιy * W := rfl

@[simp, grind =] theorem semiPrimalConstraintY_apply [DecidableEq ιy]
    (W : Matrix (ιy × ιx) ρ ℝ) (j : ιy) (r : ρ) :
    semiPrimalConstraintY W j r = ∑ i : ιx, W (j, i) r := by
  rw [semiPrimalConstraintY_def, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [otColSumBlock_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single j (fun j' _ hj' ↦ by simp [Ne.symm hj'])
    (fun hj ↦ False.elim (hj (Finset.mem_univ j)))]
  simp only [↓reduceIte]

variable [Fintype κx] [Fintype κy]
  {μ : κx → ιx → ℝ} {ν : κy → ιy → ℝ} {αs : ρ → κx ⊕ κy → ℝ} {πs : ρ → ιy × ιx → ℝ}

/-- When each `πs r` is high-fidelity primal feasible at `αs r`,
`semiPrimalConstraintX (primalSnapshotMatrix πs)` stacks `paramSource μ (αs r)` columnwise. -/
theorem semiPrimalConstraintX_primalSnapshotMatrix [DecidableEq ιx]
    (hsnap : ∀ r, IsHFPrimalFeasible μ ν (αs r) (πs r)) :
    semiPrimalConstraintX (primalSnapshotMatrix πs) =
      colMatrix (fun r ↦ paramSource μ (αs r)) := by
  rw [semiPrimalConstraintX_def, otRowSumBlock_mul_primalSnapshotMatrix hsnap]

/-- When each `πs r` is high-fidelity primal feasible at `αs r`,
`semiPrimalConstraintY (primalSnapshotMatrix πs)` stacks `paramTarget ν (αs r)` columnwise. -/
theorem semiPrimalConstraintY_primalSnapshotMatrix [DecidableEq ιy]
    (hsnap : ∀ r, IsHFPrimalFeasible μ ν (αs r) (πs r)) :
    semiPrimalConstraintY (primalSnapshotMatrix πs) =
      colMatrix (fun r ↦ paramTarget ν (αs r)) := by
  rw [semiPrimalConstraintY_def, otColSumBlock_mul_primalSnapshotMatrix hsnap]

/-- Factorization `semiPrimalConstraintX (primalSnapshotMatrix πs) =
colMatrix μ * colMatrix (fun r ↦ paramX (αs r))`. -/
theorem semiPrimalConstraintX_primalSnapshotMatrix_eq_mul [DecidableEq ιx]
    (hsnap : ∀ r, IsHFPrimalFeasible μ ν (αs r) (πs r)) :
    semiPrimalConstraintX (primalSnapshotMatrix πs) =
      colMatrix μ * colMatrix (fun r ↦ paramX (αs r)) := by
  rw [semiPrimalConstraintX_primalSnapshotMatrix hsnap]
  ext i r
  simp only [colMatrix_apply, paramSource_apply, Matrix.mul_apply, paramX_apply, mul_comm]

/-- Factorization `semiPrimalConstraintY (primalSnapshotMatrix πs) =
colMatrix ν * colMatrix (fun r ↦ paramY (αs r))`. -/
theorem semiPrimalConstraintY_primalSnapshotMatrix_eq_mul [DecidableEq ιy]
    (hsnap : ∀ r, IsHFPrimalFeasible μ ν (αs r) (πs r)) :
    semiPrimalConstraintY (primalSnapshotMatrix πs) =
      colMatrix ν * colMatrix (fun r ↦ paramY (αs r)) := by
  rw [semiPrimalConstraintY_primalSnapshotMatrix hsnap]
  ext j r
  simp only [colMatrix_apply, paramTarget_apply, Matrix.mul_apply, paramY_apply, mul_comm]

/-- Upper source-marginal rank bound: for any primal snapshot matrix of high-fidelity feasible
plans, `(semiPrimalConstraintX (primalSnapshotMatrix πs)).rank ≤ Fintype.card κx`. -/
theorem rank_semiPrimalConstraintX_le [Fintype ρ] [DecidableEq ιx]
    (hsnap : ∀ r, IsHFPrimalFeasible μ ν (αs r) (πs r)) :
    (semiPrimalConstraintX (primalSnapshotMatrix πs)).rank ≤ Fintype.card κx := by
  rw [semiPrimalConstraintX_primalSnapshotMatrix_eq_mul hsnap]
  refine (Matrix.rank_mul_le_left _ _).trans ?_
  simpa only [Matrix.rank, Module.finrank_pi] using
    LinearMap.finrank_range_le (colMatrix μ).mulVecLin

/-- Lower target-marginal rank bound: for any primal snapshot matrix of high-fidelity feasible
plans, `(semiPrimalConstraintY (primalSnapshotMatrix πs)).rank ≤ Fintype.card κy`. -/
theorem rank_semiPrimalConstraintY_le [Fintype ρ] [DecidableEq ιy]
    (hsnap : ∀ r, IsHFPrimalFeasible μ ν (αs r) (πs r)) :
    (semiPrimalConstraintY (primalSnapshotMatrix πs)).rank ≤ Fintype.card κy := by
  rw [semiPrimalConstraintY_primalSnapshotMatrix_eq_mul hsnap]
  refine (Matrix.rank_mul_le_left _ _).trans ?_
  simpa only [Matrix.rank, Module.finrank_pi] using
    LinearMap.finrank_range_le (colMatrix ν).mulVecLin

end SemiPrimalConstraintBlocks

section LowRankEquivalence
variable {κx κy ιx ιy νu νv ρ : Type*} [Fintype κx] [Fintype κy] [Fintype ιx] [Fintype ιy]
  [Fintype ρ] [DecidableEq ιx] [DecidableEq ιy]
  {C : Matrix ιx ιy ℝ} {U : Matrix ιx νu ℝ} {V : Matrix ιy νv ℝ} {W : Matrix (ιy × ιx) ρ ℝ}
  {μ : κx → ιx → ℝ} {ν : κy → ιy → ℝ} {α : κx ⊕ κy → ℝ}

/-- Block-row characterization of `IsSemiPrimalFeasible` in terms of `semiPrimalConstraintX W` and
`semiPrimalConstraintY W`. -/
theorem isSemiPrimalFeasible_iff_constraints (W : Matrix (ιy × ιx) ρ ℝ)
    (μ : κx → ιx → ℝ) (ν : κy → ιy → ℝ) (α : κx ⊕ κy → ℝ) (p : ρ → ℝ) :
    IsSemiPrimalFeasible W μ ν α p ↔
      semiPrimalConstraintX W *ᵥ p = paramSource μ α ∧
        semiPrimalConstraintY W *ᵥ p = paramTarget ν α ∧ ∀ r, 0 ≤ p r := by
  rw [isSemiPrimalFeasible_iff]
  have hX : ∀ i, ((otConstraintMatrix ιx ιy * W) *ᵥ p) (.inl i) =
      (semiPrimalConstraintX W *ᵥ p) i := fun i ↦ by
    rw [semiPrimalConstraintX_def]; simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply,
      otConstraintMatrix_inl]
  have hY : ∀ j, ((otConstraintMatrix ιx ιy * W) *ᵥ p) (.inr j) =
      (semiPrimalConstraintY W *ᵥ p) j := fun j ↦ by
    rw [semiPrimalConstraintY_def]; simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply,
      otConstraintMatrix_inr]
  refine ⟨fun ⟨hmul, hnn⟩ ↦ ⟨funext fun i ↦ ?_, funext fun j ↦ ?_, hnn⟩,
    fun ⟨hx, hy, hnn⟩ ↦ ⟨?_, hnn⟩⟩
  · rw [← hX i, hmul, paramMarginals_apply_inl]
  · rw [← hY j, hmul, paramMarginals_apply_inr]
  · ext (i | j)
    · rw [hX i, hx, paramMarginals_apply_inl]
    · rw [hY j, hy, paramMarginals_apply_inr]

/-- Block-row characterization of `IsReducedPrimalFeasible` in terms of
`Uᵀ * semiPrimalConstraintX W` and `Vᵀ * semiPrimalConstraintY W`. -/
theorem isReducedPrimalFeasible_iff_constraints (U : Matrix ιx νu ℝ) (V : Matrix ιy νv ℝ)
    (W : Matrix (ιy × ιx) ρ ℝ) (μ : κx → ιx → ℝ) (ν : κy → ιy → ℝ) (α : κx ⊕ κy → ℝ)
    (p : ρ → ℝ) :
    IsReducedPrimalFeasible U V W μ ν α p ↔
      (Uᵀ * semiPrimalConstraintX W) *ᵥ p = Uᵀ *ᵥ paramSource μ α ∧
        (Vᵀ * semiPrimalConstraintY W) *ᵥ p = Vᵀ *ᵥ paramTarget ν α ∧ ∀ r, 0 ≤ p r := by
  rw [isReducedPrimalFeasible_iff]
  have hX : ∀ n, (reducedConstraintMatrix U V W *ᵥ p) (.inl n) =
      ((Uᵀ * semiPrimalConstraintX W) *ᵥ p) n := fun n ↦ by
    rw [semiPrimalConstraintX_def]
    simp only [Matrix.mulVec, dotProduct, reducedConstraintMatrix_inl]
  have hY : ∀ m, (reducedConstraintMatrix U V W *ᵥ p) (.inr m) =
      ((Vᵀ * semiPrimalConstraintY W) *ᵥ p) m := fun m ↦ by
    rw [semiPrimalConstraintY_def]
    simp only [Matrix.mulVec, dotProduct, reducedConstraintMatrix_inr]
  refine ⟨fun ⟨hmul, hnn⟩ ↦ ⟨funext fun n ↦ ?_, funext fun m ↦ ?_, hnn⟩,
    fun ⟨hx, hy, hnn⟩ ↦ ⟨?_, hnn⟩⟩
  · rw [← hX n, hmul, reducedMarginals_apply_inl, reducedSource_def]
  · rw [← hY m, hmul, reducedMarginals_apply_inr, reducedTarget_def]
  · ext (n | m)
    · rw [hX n, hx, reducedMarginals_apply_inl, reducedSource_def]
    · rw [hY m, hy, reducedMarginals_apply_inr, reducedTarget_def]

/-- Whenever `W` is entrywise nonnegative, the semi-reduced primal objective image is bounded
below. -/
theorem bddBelow_semiPrimalObj (C : Matrix ιx ιy ℝ) (hW : ∀ q r, 0 ≤ W q r)
    (μ : κx → ιx → ℝ) (ν : κy → ιy → ℝ) (α : κx ⊕ κy → ℝ) :
    BddBelow ((reducedCost W C ⬝ᵥ ·) '' {p | IsSemiPrimalFeasible W μ ν α p}) := by
  refine (bddBelow_hfPrimalObj_image C μ ν α).mono ?_
  rintro _ ⟨p, hp, rfl⟩
  exact ⟨W *ᵥ p, (hp.isSemiPrimalConeFeasible_mulVec hW).isHFPrimalFeasible,
    (reducedCost_dotProduct W C p).symm⟩

/-- Closedness of the coordinate semi-reduced primal feasible set. -/
theorem isClosed_semiPrimalFeasibleSet (W : Matrix (ιy × ιx) ρ ℝ)
    (μ : κx → ιx → ℝ) (ν : κy → ιy → ℝ) (α : κx ⊕ κy → ℝ) :
    IsClosed {p | IsSemiPrimalFeasible W μ ν α p} := by
  simpa only [isSemiPrimalFeasible_def] using
    isClosed_lpPrimalFeasible (otConstraintMatrix ιx ιy * W) (paramMarginals μ ν α)

/-- Metric boundedness of `{p | IsSemiPrimalFeasible W μ ν α p}` when `W` is entrywise nonnegative
with positive column sums. -/
theorem isBounded_semiPrimalFeasible (hW : ∀ q r, 0 ≤ W q r) (hWpos : ∀ r, 0 < ∑ q, W q r)
    (μ : κx → ιx → ℝ) (ν : κy → ιy → ℝ) (α : κx ⊕ κy → ℝ) :
    Bornology.IsBounded {p | IsSemiPrimalFeasible W μ ν α p} := by
  refine isBounded_iff_forall_norm_le.mpr
    ⟨∑ r' : ρ, l1Norm (paramSource μ α) / (∑ q, W q r'), fun p hp ↦ ?_⟩
  have hHF := (hp.isSemiPrimalConeFeasible_mulVec hW).isHFPrimalFeasible
  have hsum : ∑ q : ιy × ιx, (W *ᵥ p) q ≤ l1Norm (paramSource μ α) := by
    rw [Fintype.sum_prod_type, Finset.sum_comm, l1Norm_def]
    exact (Finset.sum_congr rfl fun i _ ↦ (isHFPrimalFeasible_iff.mp hHF).2.1 i).trans_le
      (Finset.sum_le_sum fun i _ ↦ le_abs_self _)
  exact norm_le_of_sum_mulVec_le hWpos (l1Norm_nonneg _) hp.nonneg hsum

/-- Compactness of `{p | IsSemiPrimalFeasible W μ ν α p}` when `W` is entrywise nonnegative with
positive column sums. -/
theorem isCompact_semiPrimalFeasible (hW : ∀ q r, 0 ≤ W q r) (hWpos : ∀ r, 0 < ∑ q, W q r)
    (μ : κx → ιx → ℝ) (ν : κy → ιy → ℝ) (α : κx ⊕ κy → ℝ) :
    IsCompact {p | IsSemiPrimalFeasible W μ ν α p} :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_semiPrimalFeasibleSet W μ ν α)
    (isBounded_semiPrimalFeasible hW hWpos μ ν α)

section FiniteDualBases
variable [Finite νu] [Finite νv]

/-- If the semi-reduced primal problem is feasible at `α` and `Uᵀ`, `Vᵀ` preserve the ranks of
`semiPrimalConstraintX W` and `semiPrimalConstraintY W`, then the reduced and semi-reduced primal
problems have identical feasible sets. -/
theorem isReducedPrimalFeasible_iff_isSemiPrimalFeasible_of_rank_eq
    (hfeas : ∃ p, IsSemiPrimalFeasible W μ ν α p)
    (hrankX : (Uᵀ * semiPrimalConstraintX W).rank = (semiPrimalConstraintX W).rank)
    (hrankY : (Vᵀ * semiPrimalConstraintY W).rank = (semiPrimalConstraintY W).rank)
    (p : ρ → ℝ) :
    IsReducedPrimalFeasible U V W μ ν α p ↔ IsSemiPrimalFeasible W μ ν α p := by
  let _ := Fintype.ofFinite νu
  let _ := Fintype.ofFinite νv
  refine ⟨fun hp ↦ ?_, fun hp ↦ hp.isReducedPrimalFeasible⟩
  obtain ⟨s, hs⟩ := hfeas
  obtain ⟨hsX, hsY, -⟩ := (isSemiPrimalFeasible_iff_constraints W μ ν α s).mp hs
  obtain ⟨hpX, hpY, hp0⟩ := (isReducedPrimalFeasible_iff_constraints U V W μ ν α p).mp hp
  obtain ⟨Gx, hGx⟩ := exists_left_mul_eq_self_of_rank_eq hrankX
  obtain ⟨Gy, hGy⟩ := exists_left_mul_eq_self_of_rank_eq hrankY
  rw [isSemiPrimalFeasible_iff_constraints]
  refine ⟨?_, ?_, hp0⟩
  · calc semiPrimalConstraintX W *ᵥ p
        = Gx *ᵥ ((Uᵀ * semiPrimalConstraintX W) *ᵥ p) := by rw [Matrix.mulVec_mulVec, hGx]
      _ = Gx *ᵥ (Uᵀ *ᵥ (semiPrimalConstraintX W *ᵥ s)) := by rw [hpX, hsX]
      _ = paramSource μ α := by rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
          Matrix.mul_assoc, hGx, hsX]
  · calc semiPrimalConstraintY W *ᵥ p
        = Gy *ᵥ ((Vᵀ * semiPrimalConstraintY W) *ᵥ p) := by rw [Matrix.mulVec_mulVec, hGy]
      _ = Gy *ᵥ (Vᵀ *ᵥ (semiPrimalConstraintY W *ᵥ s)) := by rw [hpY, hsY]
      _ = paramTarget ν α := by rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
          Matrix.mul_assoc, hGy, hsY]

/-- Under semi-reduced primal feasibility and rank preservation of `semiPrimalConstraintX W` and
`semiPrimalConstraintY W`, the reduced and semi-reduced primal problems have the same optimal
solutions. -/
theorem isReducedPrimalOptimal_iff_isSemiPrimalOptimal_of_rank_eq (C : Matrix ιx ιy ℝ)
    (hfeas : ∃ p, IsSemiPrimalFeasible W μ ν α p)
    (hrankX : (Uᵀ * semiPrimalConstraintX W).rank = (semiPrimalConstraintX W).rank)
    (hrankY : (Vᵀ * semiPrimalConstraintY W).rank = (semiPrimalConstraintY W).rank)
    (p : ρ → ℝ) :
    IsReducedPrimalOptimal C U V W μ ν α p ↔ IsSemiPrimalOptimal C W μ ν α p := by
  have hiff := isReducedPrimalFeasible_iff_isSemiPrimalFeasible_of_rank_eq hfeas hrankX hrankY
  simp only [isReducedPrimalOptimal_iff, isSemiPrimalOptimal_iff, hiff]

/-- Under semi-reduced primal feasibility and rank preservation of `semiPrimalConstraintX W` and
`semiPrimalConstraintY W`, the reduced primal optimal value equals the semi-reduced primal optimal
value. -/
theorem reducedPrimalVal_eq_semiPrimalVal_of_rank_eq (C : Matrix ιx ιy ℝ)
    (hfeas : ∃ p, IsSemiPrimalFeasible W μ ν α p)
    (hrankX : (Uᵀ * semiPrimalConstraintX W).rank = (semiPrimalConstraintX W).rank)
    (hrankY : (Vᵀ * semiPrimalConstraintY W).rank = (semiPrimalConstraintY W).rank) :
    reducedPrimalVal C U V W μ ν α = semiPrimalVal C W μ ν α :=
  reducedPrimalVal_eq_semiPrimalVal_of_feasible_iff C
    (isReducedPrimalFeasible_iff_isSemiPrimalFeasible_of_rank_eq hfeas hrankX hrankY)

/-- Under semi-reduced primal feasibility, entrywise nonnegativity of `W`, and rank preservation of
`semiPrimalConstraintX W` and `semiPrimalConstraintY W`, the reduced primal objective image is
bounded below without constant-vector augmentation. -/
theorem bddBelow_reducedPrimalObj_of_rank_eq (C : Matrix ιx ιy ℝ) (hW : ∀ q r, 0 ≤ W q r)
    (hfeas : ∃ p, IsSemiPrimalFeasible W μ ν α p)
    (hrankX : (Uᵀ * semiPrimalConstraintX W).rank = (semiPrimalConstraintX W).rank)
    (hrankY : (Vᵀ * semiPrimalConstraintY W).rank = (semiPrimalConstraintY W).rank) :
    BddBelow ((reducedCost W C ⬝ᵥ ·) '' {p | IsReducedPrimalFeasible U V W μ ν α p}) := by
  have hset : {p | IsReducedPrimalFeasible U V W μ ν α p} =
      {p | IsSemiPrimalFeasible W μ ν α p} :=
    Set.ext (isReducedPrimalFeasible_iff_isSemiPrimalFeasible_of_rank_eq hfeas hrankX hrankY)
  rw [hset]
  exact bddBelow_semiPrimalObj C hW μ ν α

/-- Metric boundedness of `{p | IsReducedPrimalFeasible U V W μ ν α p}` under the rank conditions
when `W` is entrywise nonnegative with positive column sums (without constant vectors). -/
theorem isBounded_reducedPrimalFeasible_of_rank_eq
    (hW : ∀ q r, 0 ≤ W q r) (hWpos : ∀ r, 0 < ∑ q, W q r)
    (hfeas : ∃ p, IsSemiPrimalFeasible W μ ν α p)
    (hrankX : (Uᵀ * semiPrimalConstraintX W).rank = (semiPrimalConstraintX W).rank)
    (hrankY : (Vᵀ * semiPrimalConstraintY W).rank = (semiPrimalConstraintY W).rank) :
    Bornology.IsBounded {p | IsReducedPrimalFeasible U V W μ ν α p} := by
  have hset : {p | IsReducedPrimalFeasible U V W μ ν α p} =
      {p | IsSemiPrimalFeasible W μ ν α p} :=
    Set.ext (isReducedPrimalFeasible_iff_isSemiPrimalFeasible_of_rank_eq hfeas hrankX hrankY)
  rw [hset]
  exact isBounded_semiPrimalFeasible hW hWpos μ ν α

/-- Compactness of `{p | IsReducedPrimalFeasible U V W μ ν α p}` under the rank conditions when `W`
is entrywise nonnegative with positive column sums (without constant vectors). -/
theorem isCompact_reducedPrimalFeasible_of_rank_eq
    (hW : ∀ q r, 0 ≤ W q r) (hWpos : ∀ r, 0 < ∑ q, W q r)
    (hfeas : ∃ p, IsSemiPrimalFeasible W μ ν α p)
    (hrankX : (Uᵀ * semiPrimalConstraintX W).rank = (semiPrimalConstraintX W).rank)
    (hrankY : (Vᵀ * semiPrimalConstraintY W).rank = (semiPrimalConstraintY W).rank) :
    IsCompact {p | IsReducedPrimalFeasible U V W μ ν α p} :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_reducedPrimalFeasibleSet U V W μ ν α)
    (isBounded_reducedPrimalFeasible_of_rank_eq hW hWpos hfeas hrankX hrankY)

/-- Under the rank conditions on `primalSnapshotMatrix πs`, every reduced primal feasible vector at
`α ∈ paramSet κx κy` is a probability distribution (`∑ r, p r = 1`). -/
theorem isProbDist_of_isReducedPrimalFeasible_primalSnapshotMatrix_of_rank_eq
    {αs : ρ → κx ⊕ κy → ℝ} {πs : ρ → ιy × ιx → ℝ} {p : ρ → ℝ}
    (hμ : ∀ k, IsProbDist (μ k)) (hα : α ∈ paramSet κx κy) (hαs : ∀ r, αs r ∈ paramSet κx κy)
    (hsnap : ∀ r, IsHFPrimalFeasible μ ν (αs r) (πs r))
    (hfeas : ∃ p, IsSemiPrimalFeasible (primalSnapshotMatrix πs) μ ν α p)
    (hrankX : (Uᵀ * semiPrimalConstraintX (primalSnapshotMatrix πs)).rank =
      (semiPrimalConstraintX (primalSnapshotMatrix πs)).rank)
    (hrankY : (Vᵀ * semiPrimalConstraintY (primalSnapshotMatrix πs)).rank =
      (semiPrimalConstraintY (primalSnapshotMatrix πs)).rank)
    (hp : IsReducedPrimalFeasible U V (primalSnapshotMatrix πs) μ ν α p) :
    IsProbDist p :=
  isProbDist_of_isSemiPrimalFeasible_primalSnapshotMatrix hμ hα hαs hsnap
    ((isReducedPrimalFeasible_iff_isSemiPrimalFeasible_of_rank_eq hfeas hrankX hrankY p).mp hp)

/-- Metric boundedness of `{p | IsReducedPrimalFeasible U V (primalSnapshotMatrix πs) μ ν α p}`
under the rank conditions (without constant-vector augmentation). -/
theorem isBounded_reducedPrimalFeasible_primalSnapshotMatrix_of_rank_eq
    {αs : ρ → κx ⊕ κy → ℝ} {πs : ρ → ιy × ιx → ℝ}
    (hμ : ∀ k, IsProbDist (μ k)) (hαs : ∀ r, αs r ∈ paramSet κx κy)
    (hsnap : ∀ r, IsHFPrimalFeasible μ ν (αs r) (πs r))
    (hfeas : ∃ p, IsSemiPrimalFeasible (primalSnapshotMatrix πs) μ ν α p)
    (hrankX : (Uᵀ * semiPrimalConstraintX (primalSnapshotMatrix πs)).rank =
      (semiPrimalConstraintX (primalSnapshotMatrix πs)).rank)
    (hrankY : (Vᵀ * semiPrimalConstraintY (primalSnapshotMatrix πs)).rank =
      (semiPrimalConstraintY (primalSnapshotMatrix πs)).rank) :
    Bornology.IsBounded {p | IsReducedPrimalFeasible U V (primalSnapshotMatrix πs) μ ν α p} :=
  isBounded_reducedPrimalFeasible_of_rank_eq
    (fun q r ↦ by rw [primalSnapshotMatrix_apply]; exact (hsnap r).nonneg q)
    (fun r ↦ by rw [sum_primalSnapshotMatrix_col_eq_one hμ hαs hsnap r]; exact zero_lt_one)
    hfeas hrankX hrankY

/-- Compactness of `{p | IsReducedPrimalFeasible U V (primalSnapshotMatrix πs) μ ν α p}` under the
rank conditions (without constant-vector augmentation). -/
theorem isCompact_reducedPrimalFeasible_primalSnapshotMatrix_of_rank_eq
    {αs : ρ → κx ⊕ κy → ℝ} {πs : ρ → ιy × ιx → ℝ}
    (hμ : ∀ k, IsProbDist (μ k)) (hαs : ∀ r, αs r ∈ paramSet κx κy)
    (hsnap : ∀ r, IsHFPrimalFeasible μ ν (αs r) (πs r))
    (hfeas : ∃ p, IsSemiPrimalFeasible (primalSnapshotMatrix πs) μ ν α p)
    (hrankX : (Uᵀ * semiPrimalConstraintX (primalSnapshotMatrix πs)).rank =
      (semiPrimalConstraintX (primalSnapshotMatrix πs)).rank)
    (hrankY : (Vᵀ * semiPrimalConstraintY (primalSnapshotMatrix πs)).rank =
      (semiPrimalConstraintY (primalSnapshotMatrix πs)).rank) :
    IsCompact {p | IsReducedPrimalFeasible U V (primalSnapshotMatrix πs) μ ν α p} :=
  Metric.isCompact_of_isClosed_isBounded
    (isClosed_reducedPrimalFeasibleSet U V (primalSnapshotMatrix πs) μ ν α)
    (isBounded_reducedPrimalFeasible_primalSnapshotMatrix_of_rank_eq
      hμ hαs hsnap hfeas hrankX hrankY)

end FiniteDualBases

/-- Under semi-reduced primal feasibility, entrywise nonnegativity of `W`, and rank preservation of
`semiPrimalConstraintX W` and `semiPrimalConstraintY W`, both the reduced primal and reduced dual
problems attain optimal solutions with `reducedPrimalVal = reducedDualVal = semiPrimalVal`. -/
theorem exists_isReducedPrimalOptimal_and_dual_of_rank_eq [Fintype νu] [Fintype νv]
    (C : Matrix ιx ιy ℝ) (hW : ∀ q r, 0 ≤ W q r)
    (hfeas : ∃ p, IsSemiPrimalFeasible W μ ν α p)
    (hrankX : (Uᵀ * semiPrimalConstraintX W).rank = (semiPrimalConstraintX W).rank)
    (hrankY : (Vᵀ * semiPrimalConstraintY W).rank = (semiPrimalConstraintY W).rank) :
    (∃ p, IsReducedPrimalOptimal C U V W μ ν α p) ∧
      (∃ a b, IsReducedDualOptimal C U V W μ ν α a b) ∧
      reducedPrimalVal C U V W μ ν α = reducedDualVal C U V W μ ν α ∧
      reducedPrimalVal C U V W μ ν α = semiPrimalVal C W μ ν α := by
  have hRPfeas : ∃ p, IsReducedPrimalFeasible U V W μ ν α p :=
    let ⟨p, hp⟩ := hfeas; ⟨p, hp.isReducedPrimalFeasible⟩
  have hbdd := bddBelow_reducedPrimalObj_of_rank_eq C hW hfeas hrankX hrankY
  obtain ⟨p, _, hp, -, -⟩ :=
    LinearProgramming.exists_isPrimalOptimal_and_isDualOptimal_eq_of_bddBelow hRPfeas hbdd
  have hp' : IsReducedPrimalOptimal C U V W μ ν α p := hp
  obtain ⟨a, b, hd, -⟩ := exists_isReducedDualOptimal_of_isReducedPrimalOptimal hp'
  exact ⟨⟨p, hp'⟩, ⟨a, b, hd⟩, reducedPrimalVal_eq_reducedDualVal_of_exists_optimal ⟨p, hp'⟩,
    reducedPrimalVal_eq_semiPrimalVal_of_rank_eq C hfeas hrankX hrankY⟩

end LowRankEquivalence

/-! ### 4. Gram–Schmidt Dual Bases Satisfying the Rank Condition and Concrete Witness -/

section GramSchmidtROM

/-- For linearly independent source basis vectors `μ : Fin Kx → ιx → ℝ` and any primal snapshot
matrix of high-fidelity feasible plans, left-multiplying `semiPrimalConstraintX` by
`(gramSchmidtMatrix μ)ᵀ` preserves its rank. -/
theorem rank_transpose_gramSchmidtMatrix_mul_semiPrimalConstraintX
    {κy ιx ιy ρ : Type*} {Kx : ℕ} [Fintype κy] [Fintype ιx] [Fintype ιy] [Fintype ρ]
    [DecidableEq ιx] {μ : Fin Kx → ιx → ℝ} {ν : κy → ιy → ℝ}
    {αs : ρ → Fin Kx ⊕ κy → ℝ} {πs : ρ → ιy × ιx → ℝ}
    (hμ_indep : LinearIndependent ℝ μ) (hsnap : ∀ r, IsHFPrimalFeasible μ ν (αs r) (πs r)) :
    ((gramSchmidtMatrix μ)ᵀ * semiPrimalConstraintX (primalSnapshotMatrix πs)).rank =
      (semiPrimalConstraintX (primalSnapshotMatrix πs)).rank := by
  rw [semiPrimalConstraintX_primalSnapshotMatrix_eq_mul hsnap, ← Matrix.mul_assoc]
  exact rank_mul_mul_eq_of_rank_mul_eq
    (rank_transpose_gramSchmidtMatrix_mul_colMatrix_eq_rank hμ_indep) _

/-- For linearly independent target basis vectors `ν : Fin Ky → ιy → ℝ` and any primal snapshot
matrix of high-fidelity feasible plans, left-multiplying `semiPrimalConstraintY` by
`(gramSchmidtMatrix ν)ᵀ` preserves its rank. -/
theorem rank_transpose_gramSchmidtMatrix_mul_semiPrimalConstraintY
    {κx ιx ιy ρ : Type*} {Ky : ℕ} [Fintype κx] [Fintype ιx] [Fintype ιy] [Fintype ρ]
    [DecidableEq ιy] {μ : κx → ιx → ℝ} {ν : Fin Ky → ιy → ℝ}
    {αs : ρ → κx ⊕ Fin Ky → ℝ} {πs : ρ → ιy × ιx → ℝ}
    (hν_indep : LinearIndependent ℝ ν) (hsnap : ∀ r, IsHFPrimalFeasible μ ν (αs r) (πs r)) :
    ((gramSchmidtMatrix ν)ᵀ * semiPrimalConstraintY (primalSnapshotMatrix πs)).rank =
      (semiPrimalConstraintY (primalSnapshotMatrix πs)).rank := by
  rw [semiPrimalConstraintY_primalSnapshotMatrix_eq_mul hsnap, ← Matrix.mul_assoc]
  exact rank_mul_mul_eq_of_rank_mul_eq
    (rank_transpose_gramSchmidtMatrix_mul_colMatrix_eq_rank hν_indep) _

section EndToEndGramSchmidt
variable {ιx ιy ρ : Type*} {Kx Ky : ℕ} [Fintype ιx] [Fintype ιy] [Fintype ρ]
  [DecidableEq ιx] [DecidableEq ιy]
  {μ : Fin Kx → ιx → ℝ} {ν : Fin Ky → ιy → ℝ}
  {αs : ρ → Fin Kx ⊕ Fin Ky → ℝ} {πs : ρ → ιy × ιx → ℝ} {α : Fin Kx ⊕ Fin Ky → ℝ}

/-- With Gram–Schmidt dual bases `gramSchmidtMatrix μ` and `gramSchmidtMatrix ν`
built from linearly independent marginal generators, the reduced primal and semi-reduced primal
feasible sets coincide whenever the semi-reduced problem is feasible. -/
theorem isReducedPrimalFeasible_iff_isSemiPrimalFeasible_gramSchmidt
    (hμ_indep : LinearIndependent ℝ μ) (hν_indep : LinearIndependent ℝ ν)
    (hsnap : ∀ r, IsHFPrimalFeasible μ ν (αs r) (πs r))
    (hfeas : ∃ p, IsSemiPrimalFeasible (primalSnapshotMatrix πs) μ ν α p) (p : ρ → ℝ) :
    IsReducedPrimalFeasible (gramSchmidtMatrix μ) (gramSchmidtMatrix ν)
        (primalSnapshotMatrix πs) μ ν α p ↔
      IsSemiPrimalFeasible (primalSnapshotMatrix πs) μ ν α p :=
  isReducedPrimalFeasible_iff_isSemiPrimalFeasible_of_rank_eq hfeas
    (rank_transpose_gramSchmidtMatrix_mul_semiPrimalConstraintX hμ_indep hsnap)
    (rank_transpose_gramSchmidtMatrix_mul_semiPrimalConstraintY hν_indep hsnap) p

/-- With Gram–Schmidt dual bases built from linearly independent marginal generators, the reduced
primal optimal value equals the semi-reduced primal optimal value whenever the semi-reduced problem
is feasible. -/
theorem reducedPrimalVal_eq_semiPrimalVal_gramSchmidt (C : Matrix ιx ιy ℝ)
    (hμ_indep : LinearIndependent ℝ μ) (hν_indep : LinearIndependent ℝ ν)
    (hsnap : ∀ r, IsHFPrimalFeasible μ ν (αs r) (πs r))
    (hfeas : ∃ p, IsSemiPrimalFeasible (primalSnapshotMatrix πs) μ ν α p) :
    reducedPrimalVal C (gramSchmidtMatrix μ) (gramSchmidtMatrix ν)
        (primalSnapshotMatrix πs) μ ν α =
      semiPrimalVal C (primalSnapshotMatrix πs) μ ν α :=
  reducedPrimalVal_eq_semiPrimalVal_of_rank_eq C hfeas
    (rank_transpose_gramSchmidtMatrix_mul_semiPrimalConstraintX hμ_indep hsnap)
    (rank_transpose_gramSchmidtMatrix_mul_semiPrimalConstraintY hν_indep hsnap)

/-- End-to-end Gram–Schmidt ROM attainment and strong duality: under linearly independent marginal
generators and semi-reduced feasibility, the reduced primal and dual problems attain optimal
solutions and `reducedPrimalVal = reducedDualVal = semiPrimalVal`. -/
theorem exists_isReducedPrimalOptimal_and_dual_gramSchmidt (C : Matrix ιx ιy ℝ)
    (hμ_indep : LinearIndependent ℝ μ) (hν_indep : LinearIndependent ℝ ν)
    (hsnap : ∀ r, IsHFPrimalFeasible μ ν (αs r) (πs r))
    (hfeas : ∃ p, IsSemiPrimalFeasible (primalSnapshotMatrix πs) μ ν α p) :
    (∃ p, IsReducedPrimalOptimal C (gramSchmidtMatrix μ) (gramSchmidtMatrix ν)
        (primalSnapshotMatrix πs) μ ν α p ∧
      IsSemiPrimalOptimal C (primalSnapshotMatrix πs) μ ν α p) ∧
    (∃ a b, IsReducedDualOptimal C (gramSchmidtMatrix μ) (gramSchmidtMatrix ν)
        (primalSnapshotMatrix πs) μ ν α a b) ∧
    reducedPrimalVal C (gramSchmidtMatrix μ) (gramSchmidtMatrix ν)
        (primalSnapshotMatrix πs) μ ν α =
      reducedDualVal C (gramSchmidtMatrix μ) (gramSchmidtMatrix ν)
        (primalSnapshotMatrix πs) μ ν α ∧
    reducedPrimalVal C (gramSchmidtMatrix μ) (gramSchmidtMatrix ν)
        (primalSnapshotMatrix πs) μ ν α =
      semiPrimalVal C (primalSnapshotMatrix πs) μ ν α := by
  have hrX := rank_transpose_gramSchmidtMatrix_mul_semiPrimalConstraintX hμ_indep hsnap
  have hrY := rank_transpose_gramSchmidtMatrix_mul_semiPrimalConstraintY hν_indep hsnap
  have hW : ∀ q r, 0 ≤ primalSnapshotMatrix πs q r := fun q r ↦ by
    rw [primalSnapshotMatrix_apply]; exact (hsnap r).nonneg q
  obtain ⟨⟨p, hp⟩, hdual, hPD, hPS⟩ :=
    exists_isReducedPrimalOptimal_and_dual_of_rank_eq C hW hfeas hrX hrY
  have hp_semi :=
    (isReducedPrimalOptimal_iff_isSemiPrimalOptimal_of_rank_eq C hfeas hrX hrY p).mp hp
  exact ⟨⟨p, hp, hp_semi⟩, hdual, hPD, hPS⟩

/-- Compactness of the Gram–Schmidt reduced primal feasible set when `μ` consists of linearly
independent probability distributions, `ν` is linearly independent, and snapshots are feasible at
parameters in `paramSet (Fin Kx) (Fin Ky)`. -/
theorem isCompact_reducedPrimalFeasible_gramSchmidt
    (hμ : ∀ k, IsProbDist (μ k)) (hμ_indep : LinearIndependent ℝ μ)
    (hν_indep : LinearIndependent ℝ ν) (hαs : ∀ r, αs r ∈ paramSet (Fin Kx) (Fin Ky))
    (hsnap : ∀ r, IsHFPrimalFeasible μ ν (αs r) (πs r))
    (hfeas : ∃ p, IsSemiPrimalFeasible (primalSnapshotMatrix πs) μ ν α p) :
    IsCompact {p | IsReducedPrimalFeasible (gramSchmidtMatrix μ)
      (gramSchmidtMatrix ν) (primalSnapshotMatrix πs) μ ν α p} :=
  isCompact_reducedPrimalFeasible_primalSnapshotMatrix_of_rank_eq hμ hαs hsnap hfeas
    (rank_transpose_gramSchmidtMatrix_mul_semiPrimalConstraintX hμ_indep hsnap)
    (rank_transpose_gramSchmidtMatrix_mul_semiPrimalConstraintY hν_indep hsnap)

/-- Global-in-parameter Gram–Schmidt ROM attainment and strong duality when the training parameter
set covers all elementary extreme points `paramExtremePt k l`. -/
theorem exists_isReducedPrimalOptimal_and_dual_gramSchmidt_of_subset_range (C : Matrix ιx ιy ℝ)
    (hμ_indep : LinearIndependent ℝ μ) (hν_indep : LinearIndependent ℝ ν)
    (hα : α ∈ paramSet (Fin Kx) (Fin Ky))
    (hsnap : ∀ r, IsHFPrimalFeasible μ ν (αs r) (πs r))
    (htrain : Set.range (fun p : Fin Kx × Fin Ky ↦ paramExtremePt p.1 p.2) ⊆ Set.range αs) :
    (∃ p, IsReducedPrimalOptimal C (gramSchmidtMatrix μ) (gramSchmidtMatrix ν)
        (primalSnapshotMatrix πs) μ ν α p ∧
      IsSemiPrimalOptimal C (primalSnapshotMatrix πs) μ ν α p) ∧
    (∃ a b, IsReducedDualOptimal C (gramSchmidtMatrix μ) (gramSchmidtMatrix ν)
        (primalSnapshotMatrix πs) μ ν α a b) ∧
    reducedPrimalVal C (gramSchmidtMatrix μ) (gramSchmidtMatrix ν)
        (primalSnapshotMatrix πs) μ ν α =
      reducedDualVal C (gramSchmidtMatrix μ) (gramSchmidtMatrix ν)
        (primalSnapshotMatrix πs) μ ν α ∧
    reducedPrimalVal C (gramSchmidtMatrix μ) (gramSchmidtMatrix ν)
        (primalSnapshotMatrix πs) μ ν α =
      semiPrimalVal C (primalSnapshotMatrix πs) μ ν α :=
  exists_isReducedPrimalOptimal_and_dual_gramSchmidt C hμ_indep hν_indep hsnap
    (exists_isSemiPrimalFeasible_primalSnapshotMatrix_of_subset_range hα hsnap htrain)

end EndToEndGramSchmidt

/-- Non-degenerate benchmark on $K_x = K_y = \mathcal{N}_x = \mathcal{N}_y = 2$: linearly
independent non-orthogonal probability marginals $\mu, \nu$, high-fidelity transport snapshots at
all four extreme parameters, and an interior parameter $\alpha = (1/3, 2/3;\, 1/4, 3/4) \in
\mathcal{A}$ on which the Gram–Schmidt reduced-order model has a compact nonempty feasible set,
attains primal and dual optima, and satisfies `reducedPrimalVal = reducedDualVal = semiPrimalVal`.
-/
theorem gramSchmidt_rom_fin2_witness :
    ∃ (C : Matrix (Fin 2) (Fin 2) ℝ)
      (μ ν : Fin 2 → Fin 2 → ℝ)
      (αs : Fin 2 × Fin 2 → Fin 2 ⊕ Fin 2 → ℝ)
      (πs : Fin 2 × Fin 2 → Fin 2 × Fin 2 → ℝ)
      (α : Fin 2 ⊕ Fin 2 → ℝ),
      (∀ k, IsProbDist (μ k)) ∧ (∀ l, IsProbDist (ν l)) ∧
      LinearIndependent ℝ μ ∧ LinearIndependent ℝ ν ∧
      α ∈ paramSet (Fin 2) (Fin 2) ∧ α ∉ (paramSet (Fin 2) (Fin 2)).extremePoints ℝ ∧
      (∀ r, αs r ∈ paramSet (Fin 2) (Fin 2)) ∧
      (∀ r, IsHFPrimalFeasible μ ν (αs r) (πs r)) ∧
      IsCompact {p | IsReducedPrimalFeasible (gramSchmidtMatrix μ)
        (gramSchmidtMatrix ν) (primalSnapshotMatrix πs) μ ν α p} ∧
      (∃ p, IsReducedPrimalOptimal C (gramSchmidtMatrix μ) (gramSchmidtMatrix ν)
        (primalSnapshotMatrix πs) μ ν α p) ∧
      (∃ a b, IsReducedDualOptimal C (gramSchmidtMatrix μ) (gramSchmidtMatrix ν)
        (primalSnapshotMatrix πs) μ ν α a b) ∧
      reducedPrimalVal C (gramSchmidtMatrix μ) (gramSchmidtMatrix ν)
          (primalSnapshotMatrix πs) μ ν α =
        reducedDualVal C (gramSchmidtMatrix μ) (gramSchmidtMatrix ν)
          (primalSnapshotMatrix πs) μ ν α ∧
      reducedPrimalVal C (gramSchmidtMatrix μ) (gramSchmidtMatrix ν)
          (primalSnapshotMatrix πs) μ ν α =
        semiPrimalVal C (primalSnapshotMatrix πs) μ ν α := by
  let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else 1
  let μ : Fin 2 → Fin 2 → ℝ := ![![3 / 4, 1 / 4], ![1 / 4, 3 / 4]]
  let ν : Fin 2 → Fin 2 → ℝ := ![![2 / 3, 1 / 3], ![1 / 5, 4 / 5]]
  let αs : Fin 2 × Fin 2 → Fin 2 ⊕ Fin 2 → ℝ := fun r ↦ paramExtremePt r.1 r.2
  let πs : Fin 2 × Fin 2 → Fin 2 × Fin 2 → ℝ :=
    fun r ↦ Matrix.vecCol (indepPlan (μ r.1) (ν r.2))
  let α : Fin 2 ⊕ Fin 2 → ℝ := Sum.elim ![1 / 3, 2 / 3] ![1 / 4, 3 / 4]
  have hμ : ∀ k, IsProbDist (μ k) := fun k ↦ by
    rw [isProbDist_iff]
    fin_cases k <;> exact ⟨fun i ↦ by fin_cases i <;> norm_num [μ],
      by simp [Fin.sum_univ_two, μ]; norm_num⟩
  have hν : ∀ l, IsProbDist (ν l) := fun l ↦ by
    rw [isProbDist_iff]
    fin_cases l <;> exact ⟨fun j ↦ by fin_cases j <;> norm_num [ν],
      by simp [Fin.sum_univ_two, ν]; norm_num⟩
  have hμ_indep : LinearIndependent ℝ μ := by
    rw [Fintype.linearIndependent_iff]
    intro c hc k
    have h0 := congrFun hc 0; have h1 := congrFun hc 1
    simp only [Fin.sum_univ_two, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      μ, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    have hc0 : c 0 = 0 := by linarith
    have hc1 : c 1 = 0 := by linarith
    fin_cases k; exacts [hc0, hc1]
  have hν_indep : LinearIndependent ℝ ν := by
    rw [Fintype.linearIndependent_iff]
    intro c hc l
    have h0 := congrFun hc 0; have h1 := congrFun hc 1
    simp only [Fin.sum_univ_two, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      ν, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    have hc0 : c 0 = 0 := by linarith
    have hc1 : c 1 = 0 := by linarith
    fin_cases l; exacts [hc0, hc1]
  have hα : α ∈ paramSet (Fin 2) (Fin 2) := by
    rw [sumElim_mem_paramSet_iff, isProbDist_iff, isProbDist_iff]
    exact ⟨⟨fun k ↦ by fin_cases k <;> norm_num, by simp [Fin.sum_univ_two]; norm_num⟩,
      ⟨fun l ↦ by fin_cases l <;> norm_num, by simp [Fin.sum_univ_two]; norm_num⟩⟩
  have hα_not_ext : α ∉ (paramSet (Fin 2) (Fin 2)).extremePoints ℝ := by
    rw [extremePoints_paramSet]
    rintro ⟨⟨k, l⟩, hkl⟩
    have hk := congrFun hkl (.inl k)
    simp only [paramExtremePt_inl, ↓reduceIte, α, Sum.elim_inl] at hk
    fin_cases k <;> norm_num at hk
  have hαs : ∀ r, αs r ∈ paramSet (Fin 2) (Fin 2) := fun r ↦ paramExtremePt_mem_paramSet r.1 r.2
  have hsnap : ∀ r, IsHFPrimalFeasible μ ν (αs r) (πs r) := fun r ↦ by
    dsimp only [αs, πs]
    rw [isHFPrimalFeasible_vecCol_iff, paramSource_paramExtremePt, paramTarget_paramExtremePt]
    exact isMatrixTransportPlan_indepPlan (hμ r.1) (hν r.2)
  have htrain : Set.range (fun p : Fin 2 × Fin 2 ↦ paramExtremePt p.1 p.2) ⊆ Set.range αs :=
    Set.Subset.rfl
  have hfeas := exists_isSemiPrimalFeasible_primalSnapshotMatrix_of_subset_range hα hsnap htrain
  have hK := isCompact_reducedPrimalFeasible_gramSchmidt hμ hμ_indep hν_indep hαs hsnap hfeas
  obtain ⟨⟨p, hp, -⟩, hdual, hPD, hPS⟩ :=
    exists_isReducedPrimalOptimal_and_dual_gramSchmidt_of_subset_range
      C hμ_indep hν_indep hα hsnap htrain
  exact ⟨C, μ, ν, αs, πs, α, hμ, hν, hμ_indep, hν_indep, hα, hα_not_ext, hαs, hsnap, hK,
    ⟨p, hp⟩, hdual, hPD, hPS⟩

end GramSchmidtROM

end Papers.arxiv_2604_09325
