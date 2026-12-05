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

public import Papers.arxiv_2604_09325.ReducedModel

/-!
# A Posteriori Error Estimators and Fast EIM Evaluation for Reduced Optimal Transport

Formalization of Section 4 (Sections 4.1 and 4.2) of Elise Bonnet-Weill, Virginie Ehrlacher, and
Luca Nenna, *A reduced-order model for parametrized Optimal Transport problems*
(`arXiv:2604.09325v1`): reconstructed reduced Kantorovich potentials, certified a posteriori upper
and two-sided error bounds via discrete $c$- and $\bar{c}$-transforms, offline–online pairing
decompositions, fast reduced-index $c$-transforms and Empirical Interpolation Method (EIM) online
evaluation with exactness and perturbation stability, and continuity-based a posteriori error
estimators over finite training sets.

## Main declarations (in `namespace Papers.arxiv_2604_09325`)

- **Reconstructed Kantorovich potentials and $c$-transform error estimator**:
  `reducedPotentialPhi`, `reducedPotentialPsi`,
  `reducedPotentialPhi_eq_sum_col`,
  `reducedPotentialPsi_eq_sum_col`,
  `reducedPotential_dotProduct_eq_reducedDualVal`,
  `reducedPotential_dotProduct_eq_reducedPrimalVal`,
  `reducedPotential_dotProduct_eq_reducedPrimalVal_of_exists_optimal`,
  `hfPrimalVal_le_reducedPrimalVal_of_eq_semiPrimalVal`,
  `sub_hfPrimalVal_nonneg_of_eq_semiPrimalVal`,
  `sub_hfPrimalVal_nonneg_of_eq_semiPrimalConeVal`,
  `cTransform_pair_le_hfPrimalVal`,
  `barCTransform_pair_le_hfPrimalVal`,
  `cTransformUpperBoundY`, `barCTransformUpperBoundX`,
  `cTransformErrorEst`, `literalEq41ErrorEst`,
  `literalEq41ErrorEst_eq_neg_max`,
  `reducedDualVal_sub_hfPrimalVal_le_cTransformErrorEst`,
  `reducedPrimalVal_sub_hfPrimalVal_le_cTransformUpperBoundY`,
  `reducedPrimalVal_sub_hfPrimalVal_le_barCTransformUpperBoundX`,
  `reducedPrimalVal_sub_hfPrimalVal_le_cTransformErrorEst`,
  `reducedPrimalVal_sub_hfPrimalVal_le_cTransformErrorEst_of_exists_optimal`,
  `abs_hfPrimalVal_sub_reducedPrimalVal_le_cTransformErrorEst`,
  `abs_hfPrimalVal_sub_reducedPrimalVal_le_cTransformErrorEst_of_exists_optimal`,
  `literalEq41ErrorEst_lt_zero_of_hfPrimalVal_lt`,
  `erratum_eq_41_sign_counterexample`.
- **Offline–online decompositions and fast EIM evaluation**:
  `reducedPotentialPsi_dotProduct_paramTarget`,
  `reducedPotentialPhi_dotProduct_paramSource`,
  `discreteCTransform_dotProduct_paramTarget`,
  `discreteBarCTransform_dotProduct_paramSource`,
  `fastDiscreteCTransform`,
  `discreteCTransform_le_fastDiscreteCTransform`,
  `fastDiscreteCTransform_eq_discreteCTransform_iff`,
  `fastDiscreteCTransform_eq_discreteCTransform_of_exists_mem`,
  `fastDiscreteCTransform_eimSourceIndexSet_eq`,
  `abs_fastDiscreteCTransform_sub_le`,
  `fastDiscreteCTransform_eimSource_sub_le`,
  `fastEIMCoeffs`, `fastEIMCTransformApprox`,
  `fastEIMCTransformPairing`, `fastEIMCoeffs_sum_eq`,
  `eq_fastEIMCoeffs_iff`, `existsUnique_fastEIMCoeffs`,
  `fastEIMCTransformApprox_dotProduct_paramTarget`,
  `fastEIMCTransformApprox_eq_discreteCTransform`,
  `fastEIMCTransformPairing_eq_exact`,
  `discreteCTransform_sub_fastEIMCTransformApprox`,
  `abs_cTransform_pairing_sub_fastEIM_le_residual`,
  `abs_cTransform_pairing_sub_fastEIM_le`.
- **Continuity-based a posteriori error estimation**:
  `continuityLipConst`, `continuityPointErrorEst`,
  `abs_hfPrimalVal_sub_le_triangle`,
  `abs_hfPrimalVal_sub_reducedPrimalVal_le_triangle`,
  `abs_hfPrimalVal_sub_le_continuityPointErrorEst`,
  `abs_hfPrimalVal_sub_reducedPrimalVal_le_continuityPointErrorEst`,
  `continuityTrainErrorEst`,
  `exists_mem_eq_continuityTrainErrorEst`,
  `exists_mem_argmin_continuityTrain_norm`,
  `abs_hfPrimalVal_sub_le_continuityTrainErrorEst`,
  `abs_hfPrimalVal_sub_reducedPrimalVal_le_continuityTrainErrorEst`,
  `continuityTrainErrorEst_eq_zero_of_mem_of_eq`,
  `continuityTrainErrorEst_reducedPrimalVal_eq_zero`.

## Source correspondence

Compiled source `main.tex` (`arXiv:2604.09325v1`):
- `\label{subsection : error approximation $c$-transform}` (lines 1239–1300):
  - Nonnegativity (line 1244):
    `hfPrimalVal_le_reducedPrimalVal_of_eq_semiPrimalVal`,
    `sub_hfPrimalVal_nonneg_of_eq_semiPrimalVal`,
    `sub_hfPrimalVal_nonneg_of_eq_semiPrimalConeVal`.
  - `\label{eq: bound below phi psi definition}` (lines 1251–1256):
    `reducedPotentialPhi`, `reducedPotentialPsi`,
    `reducedPotentialPhi_eq_sum_col`,
    `reducedPotentialPsi_eq_sum_col`.
  - `\label{eq: proof reduced cost}` (line 1261):
    `reducedPotential_dotProduct_eq_reducedDualVal`,
    `reducedPotential_dotProduct_eq_reducedPrimalVal`,
    `reducedPotential_dotProduct_eq_reducedPrimalVal_of_exists_optimal`.
  - `\label{eq: proof inequality opt value}` (lines 1266–1274) and upper bounds (lines 1280–1295):
    `cTransform_pair_le_hfPrimalVal`,
    `barCTransform_pair_le_hfPrimalVal`, `cTransformUpperBoundY`,
    `barCTransformUpperBoundX`, `cTransformErrorEst`,
    `literalEq41ErrorEst`,
    `reducedPrimalVal_sub_hfPrimalVal_le_cTransformUpperBoundY`,
    `reducedPrimalVal_sub_hfPrimalVal_le_barCTransformUpperBoundX`,
    `reducedPrimalVal_sub_hfPrimalVal_le_cTransformErrorEst`,
    `abs_hfPrimalVal_sub_reducedPrimalVal_le_cTransformErrorEst`,
    `erratum_eq_41_sign_counterexample`.
- Offline–online decompositions and `\label{subsection: EIM}` (lines 1301–1388) including
  `\label{eq: EIM cost}` (line 1383):
  `reducedPotentialPsi_dotProduct_paramTarget`,
  `reducedPotentialPhi_dotProduct_paramSource`,
  `discreteCTransform_dotProduct_paramTarget`,
  `discreteBarCTransform_dotProduct_paramSource`,
  `fastDiscreteCTransform`, `fastEIMCoeffs`,
  `fastEIMCTransformApprox`, `fastEIMCTransformPairing`,
  `eq_fastEIMCoeffs_iff`,
  `fastEIMCTransformApprox_dotProduct_paramTarget`,
  `fastEIMCTransformPairing_eq_exact`,
  `abs_cTransform_pairing_sub_fastEIM_le`.
- `\label{subsection: erorr estimation continuity}` (lines 1391–1413):
  `continuityLipConst`, `continuityPointErrorEst`,
  `abs_hfPrimalVal_sub_le_triangle`,
  `abs_hfPrimalVal_sub_reducedPrimalVal_le_continuityPointErrorEst`,
  `continuityTrainErrorEst`,
  `abs_hfPrimalVal_sub_reducedPrimalVal_le_continuityTrainErrorEst`.

## Formalization Notes

1. Combined $c$-transform estimator display (Section 4.1, line 1295 of `arXiv:2604.09325v1`): while
   the two preceding individual bounds (lines 1280 and 1288) write
   $\widehat{\boldsymbol{\psi}}_*(\boldsymbol{\alpha}) -
   \widehat{\boldsymbol{\varphi}}_*^c(\boldsymbol{\alpha})$ and
   $\widehat{\boldsymbol{\varphi}}_*(\boldsymbol{\alpha}) -
   \widehat{\boldsymbol{\psi}}_*^{\bar{c}}(\boldsymbol{\alpha})$, the combined minimum on line 1295
   reverses both differences to $\widehat{\boldsymbol{\varphi}}_*^c - \widehat{\boldsymbol{\psi}}_*$
   and $\widehat{\boldsymbol{\psi}}_*^{\bar{c}} - \widehat{\boldsymbol{\varphi}}_*$. That literal
   expression (`literalEq41ErrorEst`) equals
   $-\max(\text{bound}_Y, \text{bound}_X)$ (`literalEq41ErrorEst_eq_neg_max`),
   which is strictly negative whenever $I(\boldsymbol{\alpha}) < I_R(\boldsymbol{\alpha})$
   (`literalEq41ErrorEst_lt_zero_of_hfPrimalVal_lt` and
   `erratum_eq_41_sign_counterexample`), whereas the unreversed minimum
   `cTransformErrorEst` certifies the upper bound.
2. Fast $c$-transform display (Section 4.1, line 1344 of `arXiv:2604.09325v1`): writes `\arg\min`
   in place of `\min` in $\widehat{\boldsymbol{\varphi}}^{\mathrm{Fast-C}}_{*j}$ (formalized with
   `Finset.inf'` in `fastDiscreteCTransform` to supply the real right-hand side of
   the EIM interpolation system).
3. Minor typographical notes in Section 4 of `arXiv:2604.09325v1`: line 1309 writes
   $\mathbf{v}^*_m$ for $\mathbf{v}_m$, line 1393 writes $I_R'(\boldsymbol{\alpha})$ for
   $I_R(\boldsymbol{\alpha})$, and line 1397 writes "for very" for "for every".
-/

@[expose] public section

noncomputable section

open scoped BigOperators Matrix

namespace Papers.arxiv_2604_09325

open ProbabilityTheory (IsProbDist isProbDist_iff)

/-! ### 1. Reconstructed Kantorovich Potentials and $c$-Transform Error Estimators -/

section ReconstructedPotentials

/-- Reconstructed source Kantorovich potential
$\widehat{\boldsymbol{\varphi}}_* = \widehat{\mathbf{U}}\mathbf{a}$ associated with `a`. -/
def reducedPotentialPhi {ιx νu : Type*} [Fintype νu] (U : Matrix ιx νu ℝ) (a : νu → ℝ) : ιx → ℝ :=
  U *ᵥ a
theorem reducedPotentialPhi_def {ιx νu : Type*} [Fintype νu] (U : Matrix ιx νu ℝ) (a : νu → ℝ) :
    reducedPotentialPhi U a = U *ᵥ a := rfl
@[simp, grind =] theorem reducedPotentialPhi_apply {ιx νu : Type*} [Fintype νu]
    (U : Matrix ιx νu ℝ) (a : νu → ℝ) (i : ιx) : reducedPotentialPhi U a i = (U *ᵥ a) i := rfl

/-- Column-expansion formula $\widehat{\boldsymbol{\varphi}}_* = \sum_n a_n \mathbf{u}_n$. -/
theorem reducedPotentialPhi_eq_sum_col {ιx νu : Type*} [Fintype νu]
    (U : Matrix ιx νu ℝ) (a : νu → ℝ) :
    reducedPotentialPhi U a = ∑ n : νu, a n • U.col n := by
  ext i; simp only [reducedPotentialPhi_apply, Matrix.mulVec, dotProduct, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, Matrix.col_apply, mul_comm]

/-- Every reconstructed potential `reducedPotentialPhi U a` lies in `dualSubspaceU U`. -/
theorem reducedPotentialPhi_mem_dualSubspaceU {ιx νu : Type*} [Fintype νu]
    (U : Matrix ιx νu ℝ) (a : νu → ℝ) : reducedPotentialPhi U a ∈ dualSubspaceU U :=
  mem_dualSubspaceU_iff.mpr ⟨a, rfl⟩

/-- Reconstructed target Kantorovich potential
$\widehat{\boldsymbol{\psi}}_* = \widehat{\mathbf{V}}\mathbf{b}$ associated with `b`. -/
def reducedPotentialPsi {ιy νv : Type*} [Fintype νv] (V : Matrix ιy νv ℝ) (b : νv → ℝ) : ιy → ℝ :=
  V *ᵥ b
theorem reducedPotentialPsi_def {ιy νv : Type*} [Fintype νv] (V : Matrix ιy νv ℝ) (b : νv → ℝ) :
    reducedPotentialPsi V b = V *ᵥ b := rfl
@[simp, grind =] theorem reducedPotentialPsi_apply {ιy νv : Type*} [Fintype νv]
    (V : Matrix ιy νv ℝ) (b : νv → ℝ) (j : ιy) : reducedPotentialPsi V b j = (V *ᵥ b) j := rfl

/-- Column-expansion formula $\widehat{\boldsymbol{\psi}}_* = \sum_m b_m \mathbf{v}_m$. -/
theorem reducedPotentialPsi_eq_sum_col {ιy νv : Type*} [Fintype νv]
    (V : Matrix ιy νv ℝ) (b : νv → ℝ) :
    reducedPotentialPsi V b = ∑ m : νv, b m • V.col m := by
  ext j; simp only [reducedPotentialPsi_apply, Matrix.mulVec, dotProduct, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, Matrix.col_apply, mul_comm]

/-- Every reconstructed potential `reducedPotentialPsi V b` lies in `dualSubspaceV V`. -/
theorem reducedPotentialPsi_mem_dualSubspaceV {ιy νv : Type*} [Fintype νv]
    (V : Matrix ιy νv ℝ) (b : νv → ℝ) : reducedPotentialPsi V b ∈ dualSubspaceV V :=
  mem_dualSubspaceV_iff.mpr ⟨b, rfl⟩

/-- Pairing `reducedPotentialPhi U a` against `paramSource μ α` equals pairing `a` against
`reducedSource U μ α`. -/
theorem reducedPotentialPhi_dotProduct_paramSource_eq {κx κy ιx νu : Type*}
    [Fintype κx] [Fintype ιx] [Fintype νu]
    (U : Matrix ιx νu ℝ) (μ : κx → ιx → ℝ) (α : κx ⊕ κy → ℝ) (a : νu → ℝ) :
    reducedPotentialPhi U a ⬝ᵥ paramSource μ α = a ⬝ᵥ reducedSource U μ α := by
  rw [reducedPotentialPhi_def, dotProduct_reducedSource]

/-- Pairing `reducedPotentialPsi V b` against `paramTarget ν α` equals pairing `b` against
`reducedTarget V ν α`. -/
theorem reducedPotentialPsi_dotProduct_paramTarget_eq {κx κy ιy νv : Type*}
    [Fintype κy] [Fintype ιy] [Fintype νv]
    (V : Matrix ιy νv ℝ) (ν : κy → ιy → ℝ) (α : κx ⊕ κy → ℝ) (b : νv → ℝ) :
    reducedPotentialPsi V b ⬝ᵥ paramTarget ν α = b ⬝ᵥ reducedTarget V ν α := by
  rw [reducedPotentialPsi_def, dotProduct_reducedTarget]

section Optimality
variable {κx κy ιx ιy νu νv ρ : Type*}
  [Fintype κx] [Fintype κy] [Fintype ιx] [Fintype ιy] [Fintype νu] [Fintype νv]
  [DecidableEq ιx] [DecidableEq ιy]
  {C : Matrix ιx ιy ℝ} {U : Matrix ιx νu ℝ} {V : Matrix ιy νv ℝ} {W : Matrix (ιy × ιx) ρ ℝ}
  {μ : κx → ιx → ℝ} {ν : κy → ιy → ℝ} {α : κx ⊕ κy → ℝ} {a : νu → ℝ} {b : νv → ℝ}

/-- For any optimal solution `(a, b)` of the reduced dual problem, the reconstructed Kantorovich
potentials satisfy $\langle \widehat{\boldsymbol{\varphi}}_*, \boldsymbol{\mu}(\boldsymbol{\alpha})
\rangle + \langle \widehat{\boldsymbol{\psi}}_*, \boldsymbol{\nu}(\boldsymbol{\alpha}) \rangle =
J_R(\boldsymbol{\alpha})$. -/
theorem reducedPotential_dotProduct_eq_reducedDualVal
    (hd : IsReducedDualOptimal C U V W μ ν α a b) :
    reducedPotentialPhi U a ⬝ᵥ paramSource μ α + reducedPotentialPsi V b ⬝ᵥ paramTarget ν α =
      reducedDualVal C U V W μ ν α := by
  rw [reducedPotentialPhi_def, reducedPotentialPsi_def]
  exact hd.potentials_dotProduct_eq_reducedDualVal

end Optimality

section OptimalityPrimal
variable {κx κy ιx ιy νu νv ρ : Type*}
  [Fintype κx] [Fintype κy] [Fintype ιx] [Fintype ιy] [Fintype νu] [Fintype νv] [Fintype ρ]
  [DecidableEq ιx] [DecidableEq ιy]
  {C : Matrix ιx ιy ℝ} {U : Matrix ιx νu ℝ} {V : Matrix ιy νv ℝ} {W : Matrix (ιy × ιx) ρ ℝ}
  {μ : κx → ιx → ℝ} {ν : κy → ιy → ℝ} {α : κx ⊕ κy → ℝ} {a : νu → ℝ} {b : νv → ℝ}

/-- When strong duality `reducedPrimalVal = reducedDualVal` holds, the reconstructed potentials of
any reduced dual optimizer `(a, b)` evaluate to `reducedPrimalVal`. -/
theorem reducedPotential_dotProduct_eq_reducedPrimalVal
    (hd : IsReducedDualOptimal C U V W μ ν α a b)
    (hduality : reducedPrimalVal C U V W μ ν α = reducedDualVal C U V W μ ν α) :
    reducedPotentialPhi U a ⬝ᵥ paramSource μ α + reducedPotentialPsi V b ⬝ᵥ paramTarget ν α =
      reducedPrimalVal C U V W μ ν α := by
  rw [hduality]; exact reducedPotential_dotProduct_eq_reducedDualVal hd

/-- Whenever the reduced primal problem admits an optimal solution, the reconstructed potentials of
any reduced dual optimizer `(a, b)` evaluate to `reducedPrimalVal`. -/
theorem reducedPotential_dotProduct_eq_reducedPrimalVal_of_exists_optimal
    (hd : IsReducedDualOptimal C U V W μ ν α a b)
    (hopt : ∃ p, IsReducedPrimalOptimal C U V W μ ν α p) :
    reducedPotentialPhi U a ⬝ᵥ paramSource μ α + reducedPotentialPsi V b ⬝ᵥ paramTarget ν α =
      reducedPrimalVal C U V W μ ν α :=
  reducedPotential_dotProduct_eq_reducedPrimalVal hd
    (reducedPrimalVal_eq_reducedDualVal_of_exists_optimal hopt)

end OptimalityPrimal
end ReconstructedPotentials

section CTransformEstimator

section NonnegGap
variable {κx κy ιx ιy νu νv ρ : Type*}
  [Fintype κx] [Fintype κy] [Fintype ιx] [Fintype ιy] [Fintype ρ] [DecidableEq ιx] [DecidableEq ιy]
  (C : Matrix ιx ιy ℝ) {U : Matrix ιx νu ℝ} {V : Matrix ιy νv ℝ} {W : Matrix (ιy × ιx) ρ ℝ}

/-- When `W` is entrywise nonnegative, the semi-reduced primal problem is feasible, and
`reducedPrimalVal = semiPrimalVal`, `hfPrimalVal` does not exceed `reducedPrimalVal`. -/
theorem hfPrimalVal_le_reducedPrimalVal_of_eq_semiPrimalVal (hW : ∀ q r, 0 ≤ W q r)
    (μ : κx → ιx → ℝ) (ν : κy → ιy → ℝ) (α : κx ⊕ κy → ℝ)
    (hfeas : ∃ p, IsSemiPrimalFeasible W μ ν α p)
    (hsemi : reducedPrimalVal C U V W μ ν α = semiPrimalVal C W μ ν α) :
    hfPrimalVal C μ ν α ≤ reducedPrimalVal C U V W μ ν α := by
  rw [hsemi]; exact hfPrimalVal_le_semiPrimalVal C hW μ ν α hfeas

/-- Nonnegativity $0 \le I_R(\boldsymbol{\alpha}) - I(\boldsymbol{\alpha})$ when `W` is entrywise
nonnegative, the semi-reduced primal problem is feasible, and `reducedPrimalVal = semiPrimalVal`. -/
theorem sub_hfPrimalVal_nonneg_of_eq_semiPrimalVal (hW : ∀ q r, 0 ≤ W q r)
    (μ : κx → ιx → ℝ) (ν : κy → ιy → ℝ) (α : κx ⊕ κy → ℝ)
    (hfeas : ∃ p, IsSemiPrimalFeasible W μ ν α p)
    (hsemi : reducedPrimalVal C U V W μ ν α = semiPrimalVal C W μ ν α) :
    0 ≤ reducedPrimalVal C U V W μ ν α - hfPrimalVal C μ ν α :=
  sub_nonneg.mpr (hfPrimalVal_le_reducedPrimalVal_of_eq_semiPrimalVal C hW μ ν α hfeas hsemi)

/-- Cone-form nonnegativity $0 \le I_R(\boldsymbol{\alpha}) - I(\boldsymbol{\alpha})$ whenever the
cone-form semi-reduced primal problem is feasible and shares the reduced primal optimal value. -/
theorem sub_hfPrimalVal_nonneg_of_eq_semiPrimalConeVal
    (μ : κx → ιx → ℝ) (ν : κy → ιy → ℝ) (α : κx ⊕ κy → ℝ)
    (hfeas : ∃ π, IsSemiPrimalConeFeasible W μ ν α π)
    (hsemi : reducedPrimalConeVal C U V W μ ν α = semiPrimalConeVal C W μ ν α) :
    0 ≤ reducedPrimalConeVal C U V W μ ν α - hfPrimalVal C μ ν α := by
  rw [hsemi, sub_nonneg, hfPrimalVal_def, semiPrimalConeVal_def]
  obtain ⟨π, hπ⟩ := hfeas
  exact csInf_le_csInf (bddBelow_hfPrimalObj_image C μ ν α) ⟨Matrix.vecCol C ⬝ᵥ π, π, hπ, rfl⟩
    (Set.image_mono fun _ h ↦ h.isHFPrimalFeasible)

end NonnegGap

/-- Dual admissibility lower bound on $I(\boldsymbol{\alpha})$ from any source potential `φ_hat`
paired with its discrete $c$-transform `discreteCTransform C φ_hat`. -/
theorem cTransform_pair_le_hfPrimalVal {κx κy ιx ιy : Type*}
    [Fintype κx] [Fintype κy] [Fintype ιx] [Nonempty ιx] [Fintype ιy]
    (C : Matrix ιx ιy ℝ) {μ : κx → ιx → ℝ} {ν : κy → ιy → ℝ} {α : κx ⊕ κy → ℝ}
    (hμ : ∀ k, IsProbDist (μ k)) (hν : ∀ l, IsProbDist (ν l)) (hα : α ∈ paramSet κx κy)
    (φ_hat : ιx → ℝ) :
    φ_hat ⬝ᵥ paramSource μ α + discreteCTransform C φ_hat ⬝ᵥ paramTarget ν α ≤
      hfPrimalVal C μ ν α := by
  obtain ⟨π, hπ⟩ := exists_isHFPrimalOptimal C hμ hν hα
  rw [← hπ.dotProduct_eq_hfPrimalVal]
  exact hf_weak_duality hπ.isHFPrimalFeasible (isHFDualFeasible_discreteCTransform C φ_hat)

/-- Dual admissibility lower bound on $I(\boldsymbol{\alpha})$ from any target potential `ψ_hat`
paired with its discrete $\bar{c}$-transform `discreteBarCTransform C ψ_hat`. -/
theorem barCTransform_pair_le_hfPrimalVal {κx κy ιx ιy : Type*}
    [Fintype κx] [Fintype κy] [Fintype ιx] [Fintype ιy] [Nonempty ιy]
    (C : Matrix ιx ιy ℝ) {μ : κx → ιx → ℝ} {ν : κy → ιy → ℝ} {α : κx ⊕ κy → ℝ}
    (hμ : ∀ k, IsProbDist (μ k)) (hν : ∀ l, IsProbDist (ν l)) (hα : α ∈ paramSet κx κy)
    (ψ_hat : ιy → ℝ) :
    discreteBarCTransform C ψ_hat ⬝ᵥ paramSource μ α + ψ_hat ⬝ᵥ paramTarget ν α ≤
      hfPrimalVal C μ ν α := by
  obtain ⟨π, hπ⟩ := exists_isHFPrimalOptimal C hμ hν hα
  rw [← hπ.dotProduct_eq_hfPrimalVal]
  exact hf_weak_duality hπ.isHFPrimalFeasible (isHFDualFeasible_discreteBarCTransform C ψ_hat)

/-- Target-side $c$-transform upper-bound estimator
$\langle \widehat{\boldsymbol{\psi}}_* - \widehat{\boldsymbol{\varphi}}_*^c,
\boldsymbol{\nu}(\boldsymbol{\alpha}) \rangle$. -/
def cTransformUpperBoundY {κx κy ιx ιy νu νv : Type*}
    [Fintype κy] [Fintype ιx] [Nonempty ιx] [Fintype ιy] [Fintype νu] [Fintype νv]
    (C : Matrix ιx ιy ℝ) (U : Matrix ιx νu ℝ) (V : Matrix ιy νv ℝ)
    (ν : κy → ιy → ℝ) (α : κx ⊕ κy → ℝ) (a : νu → ℝ) (b : νv → ℝ) : ℝ :=
  (reducedPotentialPsi V b - discreteCTransform C (reducedPotentialPhi U a)) ⬝ᵥ paramTarget ν α
theorem cTransformUpperBoundY_def {κx κy ιx ιy νu νv : Type*}
    [Fintype κy] [Fintype ιx] [Nonempty ιx] [Fintype ιy] [Fintype νu] [Fintype νv]
    (C : Matrix ιx ιy ℝ) (U : Matrix ιx νu ℝ) (V : Matrix ιy νv ℝ)
    (ν : κy → ιy → ℝ) (α : κx ⊕ κy → ℝ) (a : νu → ℝ) (b : νv → ℝ) :
    cTransformUpperBoundY C U V ν α a b =
      (reducedPotentialPsi V b - discreteCTransform C (reducedPotentialPhi U a)) ⬝ᵥ
        paramTarget ν α := rfl

/-- Source-side $\bar{c}$-transform upper-bound estimator
$\langle \widehat{\boldsymbol{\varphi}}_* - \widehat{\boldsymbol{\psi}}_*^{\bar{c}},
\boldsymbol{\mu}(\boldsymbol{\alpha}) \rangle$. -/
def barCTransformUpperBoundX {κx κy ιx ιy νu νv : Type*}
    [Fintype κx] [Fintype ιx] [Fintype ιy] [Nonempty ιy] [Fintype νu] [Fintype νv]
    (C : Matrix ιx ιy ℝ) (U : Matrix ιx νu ℝ) (V : Matrix ιy νv ℝ)
    (μ : κx → ιx → ℝ) (α : κx ⊕ κy → ℝ) (a : νu → ℝ) (b : νv → ℝ) : ℝ :=
  (reducedPotentialPhi U a - discreteBarCTransform C (reducedPotentialPsi V b)) ⬝ᵥ paramSource μ α
theorem barCTransformUpperBoundX_def {κx κy ιx ιy νu νv : Type*}
    [Fintype κx] [Fintype ιx] [Fintype ιy] [Nonempty ιy] [Fintype νu] [Fintype νv]
    (C : Matrix ιx ιy ℝ) (U : Matrix ιx νu ℝ) (V : Matrix ιy νv ℝ)
    (μ : κx → ιx → ℝ) (α : κx ⊕ κy → ℝ) (a : νu → ℝ) (b : νv → ℝ) :
    barCTransformUpperBoundX C U V μ α a b =
      (reducedPotentialPhi U a - discreteBarCTransform C (reducedPotentialPsi V b)) ⬝ᵥ
        paramSource μ α := rfl

section CombinedDefs
variable {κx κy ιx ιy νu νv : Type*}
  [Fintype κx] [Fintype κy] [Fintype ιx] [Nonempty ιx] [Fintype ιy] [Nonempty ιy]
  [Fintype νu] [Fintype νv]
  (C : Matrix ιx ιy ℝ) (U : Matrix ιx νu ℝ) (V : Matrix ιy νv ℝ)
  (μ : κx → ιx → ℝ) (ν : κy → ιy → ℝ) (α : κx ⊕ κy → ℝ) (a : νu → ℝ) (b : νv → ℝ)

/-- Sharp combined $c$-transform a posteriori error estimator
$\min\big(\langle \widehat{\boldsymbol{\psi}}_* - \widehat{\boldsymbol{\varphi}}_*^c,
\boldsymbol{\nu}(\boldsymbol{\alpha}) \rangle, \langle \widehat{\boldsymbol{\varphi}}_* -
\widehat{\boldsymbol{\psi}}_*^{\bar{c}}, \boldsymbol{\mu}(\boldsymbol{\alpha}) \rangle\big)$. -/
def cTransformErrorEst : ℝ :=
  min (cTransformUpperBoundY C U V ν α a b) (barCTransformUpperBoundX C U V μ α a b)
theorem cTransformErrorEst_def : cTransformErrorEst C U V μ ν α a b =
    min (cTransformUpperBoundY C U V ν α a b) (barCTransformUpperBoundX C U V μ α a b) := rfl

/-- Literal reversed-difference expression printed in the combined $c$-transform display of the
source paper. -/
def literalEq41ErrorEst : ℝ :=
  min ((discreteCTransform C (reducedPotentialPhi U a) - reducedPotentialPsi V b) ⬝ᵥ
        paramTarget ν α)
      ((discreteBarCTransform C (reducedPotentialPsi V b) - reducedPotentialPhi U a) ⬝ᵥ
        paramSource μ α)
theorem literalEq41ErrorEst_def : literalEq41ErrorEst C U V μ ν α a b =
    min ((discreteCTransform C (reducedPotentialPhi U a) - reducedPotentialPsi V b) ⬝ᵥ
          paramTarget ν α)
        ((discreteBarCTransform C (reducedPotentialPsi V b) - reducedPotentialPhi U a) ⬝ᵥ
          paramSource μ α) := rfl

/-- Algebraic relation identifying `literalEq41ErrorEst` with the negative of the maximum of the
two individual upper bounds. -/
theorem literalEq41ErrorEst_eq_neg_max :
    literalEq41ErrorEst C U V μ ν α a b =
      -max (cTransformUpperBoundY C U V ν α a b) (barCTransformUpperBoundX C U V μ α a b) := by
  rw [literalEq41ErrorEst_def, cTransformUpperBoundY_def, barCTransformUpperBoundX_def]
  rw [← neg_sub (reducedPotentialPsi V b), neg_dotProduct,
    ← neg_sub (reducedPotentialPhi U a), neg_dotProduct, min_neg_neg]

end CombinedDefs

section EstimatorBounds
variable {κx κy ιx ιy νu νv ρ : Type*}
  [Fintype κx] [Fintype κy] [Fintype ιx] [Fintype ιy] [Fintype νu] [Fintype νv]
  [DecidableEq ιx] [DecidableEq ιy]
  {C : Matrix ιx ιy ℝ} {U : Matrix ιx νu ℝ} {V : Matrix ιy νv ℝ} {W : Matrix (ιy × ιx) ρ ℝ}
  {μ : κx → ιx → ℝ} {ν : κy → ιy → ℝ} {α : κx ⊕ κy → ℝ} {a : νu → ℝ} {b : νv → ℝ}

/-- Target-side $c$-transform upper bound on $J_R(\boldsymbol{\alpha}) - I(\boldsymbol{\alpha})$
for any optimal reduced dual pair `(a, b)`. -/
theorem reducedDualVal_sub_hfPrimalVal_le_cTransformUpperBoundY [Nonempty ιx]
    (hμ : ∀ k, IsProbDist (μ k)) (hν : ∀ l, IsProbDist (ν l)) (hα : α ∈ paramSet κx κy)
    (hd : IsReducedDualOptimal C U V W μ ν α a b) :
    reducedDualVal C U V W μ ν α - hfPrimalVal C μ ν α ≤
      cTransformUpperBoundY C U V ν α a b := by
  have hcost := (reducedPotential_dotProduct_eq_reducedDualVal hd).symm
  have hadm := cTransform_pair_le_hfPrimalVal C hμ hν hα (reducedPotentialPhi U a)
  rw [hcost, cTransformUpperBoundY_def, sub_dotProduct]; linarith

/-- Source-side $\bar{c}$-transform upper bound on
$J_R(\boldsymbol{\alpha}) - I(\boldsymbol{\alpha})$ for any optimal reduced dual pair `(a, b)`. -/
theorem reducedDualVal_sub_hfPrimalVal_le_barCTransformUpperBoundX [Nonempty ιy]
    (hμ : ∀ k, IsProbDist (μ k)) (hν : ∀ l, IsProbDist (ν l)) (hα : α ∈ paramSet κx κy)
    (hd : IsReducedDualOptimal C U V W μ ν α a b) :
    reducedDualVal C U V W μ ν α - hfPrimalVal C μ ν α ≤
      barCTransformUpperBoundX C U V μ α a b := by
  have hcost := (reducedPotential_dotProduct_eq_reducedDualVal hd).symm
  have hadm := barCTransform_pair_le_hfPrimalVal C hμ hν hα (reducedPotentialPsi V b)
  rw [hcost, barCTransformUpperBoundX_def, sub_dotProduct]; linarith

/-- Combined $c$-transform upper bound on $J_R(\boldsymbol{\alpha}) - I(\boldsymbol{\alpha})$ for
any optimal reduced dual pair `(a, b)`. -/
theorem reducedDualVal_sub_hfPrimalVal_le_cTransformErrorEst [Nonempty ιx] [Nonempty ιy]
    (hμ : ∀ k, IsProbDist (μ k)) (hν : ∀ l, IsProbDist (ν l)) (hα : α ∈ paramSet κx κy)
    (hd : IsReducedDualOptimal C U V W μ ν α a b) :
    reducedDualVal C U V W μ ν α - hfPrimalVal C μ ν α ≤
      cTransformErrorEst C U V μ ν α a b :=
  le_min (reducedDualVal_sub_hfPrimalVal_le_cTransformUpperBoundY hμ hν hα hd)
    (reducedDualVal_sub_hfPrimalVal_le_barCTransformUpperBoundX hμ hν hα hd)

end EstimatorBounds

section EstimatorPrimalBounds
variable {κx κy ιx ιy νu νv ρ : Type*}
  [Fintype κx] [Fintype κy] [Fintype ιx] [Fintype ιy] [Fintype νu] [Fintype νv] [Fintype ρ]
  [DecidableEq ιx] [DecidableEq ιy]
  {C : Matrix ιx ιy ℝ} {U : Matrix ιx νu ℝ} {V : Matrix ιy νv ℝ} {W : Matrix (ιy × ιx) ρ ℝ}
  {μ : κx → ιx → ℝ} {ν : κy → ιy → ℝ} {α : κx ⊕ κy → ℝ} {a : νu → ℝ} {b : νv → ℝ}

/-- Target-side $c$-transform upper bound on $I_R(\boldsymbol{\alpha}) - I(\boldsymbol{\alpha})$
under reduced strong duality. -/
theorem reducedPrimalVal_sub_hfPrimalVal_le_cTransformUpperBoundY [Nonempty ιx]
    (hμ : ∀ k, IsProbDist (μ k)) (hν : ∀ l, IsProbDist (ν l)) (hα : α ∈ paramSet κx κy)
    (hd : IsReducedDualOptimal C U V W μ ν α a b)
    (hduality : reducedPrimalVal C U V W μ ν α = reducedDualVal C U V W μ ν α) :
    reducedPrimalVal C U V W μ ν α - hfPrimalVal C μ ν α ≤
      cTransformUpperBoundY C U V ν α a b := by
  rw [hduality]; exact reducedDualVal_sub_hfPrimalVal_le_cTransformUpperBoundY hμ hν hα hd

/-- Source-side $\bar{c}$-transform upper bound on
$I_R(\boldsymbol{\alpha}) - I(\boldsymbol{\alpha})$ under reduced strong duality. -/
theorem reducedPrimalVal_sub_hfPrimalVal_le_barCTransformUpperBoundX [Nonempty ιy]
    (hμ : ∀ k, IsProbDist (μ k)) (hν : ∀ l, IsProbDist (ν l)) (hα : α ∈ paramSet κx κy)
    (hd : IsReducedDualOptimal C U V W μ ν α a b)
    (hduality : reducedPrimalVal C U V W μ ν α = reducedDualVal C U V W μ ν α) :
    reducedPrimalVal C U V W μ ν α - hfPrimalVal C μ ν α ≤
      barCTransformUpperBoundX C U V μ α a b := by
  rw [hduality]; exact reducedDualVal_sub_hfPrimalVal_le_barCTransformUpperBoundX hμ hν hα hd

/-- Combined $c$-transform a posteriori upper bound on
$I_R(\boldsymbol{\alpha}) - I(\boldsymbol{\alpha})$ under reduced strong duality. -/
theorem reducedPrimalVal_sub_hfPrimalVal_le_cTransformErrorEst [Nonempty ιx] [Nonempty ιy]
    (hμ : ∀ k, IsProbDist (μ k)) (hν : ∀ l, IsProbDist (ν l)) (hα : α ∈ paramSet κx κy)
    (hd : IsReducedDualOptimal C U V W μ ν α a b)
    (hduality : reducedPrimalVal C U V W μ ν α = reducedDualVal C U V W μ ν α) :
    reducedPrimalVal C U V W μ ν α - hfPrimalVal C μ ν α ≤
      cTransformErrorEst C U V μ ν α a b := by
  rw [hduality]; exact reducedDualVal_sub_hfPrimalVal_le_cTransformErrorEst hμ hν hα hd

/-- Combined $c$-transform a posteriori upper bound on
$I_R(\boldsymbol{\alpha}) - I(\boldsymbol{\alpha})$ whenever the reduced primal problem admits an
optimal solution. -/
theorem reducedPrimalVal_sub_hfPrimalVal_le_cTransformErrorEst_of_exists_optimal
    [Nonempty ιx] [Nonempty ιy]
    (hμ : ∀ k, IsProbDist (μ k)) (hν : ∀ l, IsProbDist (ν l)) (hα : α ∈ paramSet κx κy)
    (hd : IsReducedDualOptimal C U V W μ ν α a b)
    (hopt : ∃ p, IsReducedPrimalOptimal C U V W μ ν α p) :
    reducedPrimalVal C U V W μ ν α - hfPrimalVal C μ ν α ≤
      cTransformErrorEst C U V μ ν α a b :=
  reducedPrimalVal_sub_hfPrimalVal_le_cTransformErrorEst hμ hν hα hd
    (reducedPrimalVal_eq_reducedDualVal_of_exists_optimal hopt)

/-- Two-sided certified bound $|I(\boldsymbol{\alpha}) - I_R(\boldsymbol{\alpha})| \le
\text{cTransformErrorEst}$ when `W` is entrywise nonnegative, the semi-reduced primal problem is
feasible, `reducedPrimalVal = semiPrimalVal`, and reduced strong duality holds. -/
theorem abs_hfPrimalVal_sub_reducedPrimalVal_le_cTransformErrorEst [Nonempty ιx] [Nonempty ιy]
    (hW : ∀ q r, 0 ≤ W q r)
    (hμ : ∀ k, IsProbDist (μ k)) (hν : ∀ l, IsProbDist (ν l)) (hα : α ∈ paramSet κx κy)
    (hfeas : ∃ p, IsSemiPrimalFeasible W μ ν α p)
    (hsemi : reducedPrimalVal C U V W μ ν α = semiPrimalVal C W μ ν α)
    (hd : IsReducedDualOptimal C U V W μ ν α a b)
    (hduality : reducedPrimalVal C U V W μ ν α = reducedDualVal C U V W μ ν α) :
    |hfPrimalVal C μ ν α - reducedPrimalVal C U V W μ ν α| ≤
      cTransformErrorEst C U V μ ν α a b := by
  rw [abs_sub_comm, abs_of_nonneg (sub_hfPrimalVal_nonneg_of_eq_semiPrimalVal C hW μ ν α hfeas
    hsemi)]
  exact reducedPrimalVal_sub_hfPrimalVal_le_cTransformErrorEst hμ hν hα hd hduality

/-- Two-sided certified bound $|I(\boldsymbol{\alpha}) - I_R(\boldsymbol{\alpha})| \le
\text{cTransformErrorEst}$ deduced directly from existence of a reduced primal optimizer and
`reducedPrimalVal = semiPrimalVal`. -/
theorem abs_hfPrimalVal_sub_reducedPrimalVal_le_cTransformErrorEst_of_exists_optimal
    [Nonempty ιx] [Nonempty ιy]
    (hW : ∀ q r, 0 ≤ W q r)
    (hμ : ∀ k, IsProbDist (μ k)) (hν : ∀ l, IsProbDist (ν l)) (hα : α ∈ paramSet κx κy)
    (hfeas : ∃ p, IsSemiPrimalFeasible W μ ν α p)
    (hsemi : reducedPrimalVal C U V W μ ν α = semiPrimalVal C W μ ν α)
    (hd : IsReducedDualOptimal C U V W μ ν α a b)
    (hopt : ∃ p, IsReducedPrimalOptimal C U V W μ ν α p) :
    |hfPrimalVal C μ ν α - reducedPrimalVal C U V W μ ν α| ≤
      cTransformErrorEst C U V μ ν α a b :=
  abs_hfPrimalVal_sub_reducedPrimalVal_le_cTransformErrorEst hW hμ hν hα hfeas hsemi hd
    (reducedPrimalVal_eq_reducedDualVal_of_exists_optimal hopt)

/-- Whenever the reduction gap is strictly positive ($I(\boldsymbol{\alpha}) <
I_R(\boldsymbol{\alpha})$), the literal reversed-sign expression `literalEq41ErrorEst` is strictly
negative and strictly smaller than $I_R(\boldsymbol{\alpha}) - I(\boldsymbol{\alpha})$. -/
theorem literalEq41ErrorEst_lt_zero_of_hfPrimalVal_lt [Nonempty ιx] [Nonempty ιy]
    (hμ : ∀ k, IsProbDist (μ k)) (hν : ∀ l, IsProbDist (ν l)) (hα : α ∈ paramSet κx κy)
    (hd : IsReducedDualOptimal C U V W μ ν α a b)
    (hduality : reducedPrimalVal C U V W μ ν α = reducedDualVal C U V W μ ν α)
    (hlt : hfPrimalVal C μ ν α < reducedPrimalVal C U V W μ ν α) :
    literalEq41ErrorEst C U V μ ν α a b < 0 ∧
      literalEq41ErrorEst C U V μ ν α a b <
        reducedPrimalVal C U V W μ ν α - hfPrimalVal C μ ν α := by
  have hpos : 0 < reducedPrimalVal C U V W μ ν α - hfPrimalVal C μ ν α := sub_pos.mpr hlt
  have hub := reducedPrimalVal_sub_hfPrimalVal_le_cTransformUpperBoundY hμ hν hα hd hduality
  have hmax : 0 < max (cTransformUpperBoundY C U V ν α a b)
      (barCTransformUpperBoundX C U V μ α a b) :=
    lt_of_lt_of_le hpos (hub.trans (le_max_left _ _))
  rw [literalEq41ErrorEst_eq_neg_max]
  exact ⟨neg_lt_zero.mpr hmax, by linarith⟩

end EstimatorPrimalBounds

private lemma fin2_antiDiag_hf_setup :
    let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else 1
    let μ : Fin 2 → Fin 2 → ℝ := ![![1, 0], ![0, 1]]
    let ν : Fin 2 → Fin 2 → ℝ := ![![1, 0], ![0, 1]]
    let α₁ : Fin 2 ⊕ Fin 2 → ℝ := Sum.elim ![1, 0] ![0, 1]
    let α₂ : Fin 2 ⊕ Fin 2 → ℝ := Sum.elim ![0, 1] ![1, 0]
    let α : Fin 2 ⊕ Fin 2 → ℝ := Sum.elim ![1 / 2, 1 / 2] ![1 / 2, 1 / 2]
    let π₁ : Fin 2 × Fin 2 → ℝ := Matrix.vecCol (indepPlan ![1, 0] ![0, 1])
    let π₂ : Fin 2 × Fin 2 → ℝ := Matrix.vecCol (indepPlan ![0, 1] ![1, 0])
    (∀ k, IsProbDist (μ k)) ∧ (∀ l, IsProbDist (ν l)) ∧
      α₁ ∈ paramSet (Fin 2) (Fin 2) ∧ α₂ ∈ paramSet (Fin 2) (Fin 2) ∧
      α ∈ paramSet (Fin 2) (Fin 2) ∧
      paramSource μ α₁ = ![1, 0] ∧ paramTarget ν α₁ = ![0, 1] ∧
      paramSource μ α₂ = ![0, 1] ∧ paramTarget ν α₂ = ![1, 0] ∧
      paramSource μ α = ![1 / 2, 1 / 2] ∧ paramTarget ν α = ![1 / 2, 1 / 2] ∧
      Matrix.vecCol C ⬝ᵥ π₁ = 1 ∧ Matrix.vecCol C ⬝ᵥ π₂ = 1 ∧
      IsHFPrimalOptimal C μ ν α₁ π₁ ∧ IsHFPrimalOptimal C μ ν α₂ π₂ ∧
      hfPrimalVal C μ ν α = 0 := by
  dsimp only
  let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else 1
  let μ : Fin 2 → Fin 2 → ℝ := ![![1, 0], ![0, 1]]
  let ν : Fin 2 → Fin 2 → ℝ := ![![1, 0], ![0, 1]]
  let α₁ : Fin 2 ⊕ Fin 2 → ℝ := Sum.elim ![1, 0] ![0, 1]
  let α₂ : Fin 2 ⊕ Fin 2 → ℝ := Sum.elim ![0, 1] ![1, 0]
  let α : Fin 2 ⊕ Fin 2 → ℝ := Sum.elim ![1 / 2, 1 / 2] ![1 / 2, 1 / 2]
  let π₁ : Fin 2 × Fin 2 → ℝ := Matrix.vecCol (indepPlan ![1, 0] ![0, 1])
  let π₂ : Fin 2 × Fin 2 → ℝ := Matrix.vecCol (indepPlan ![0, 1] ![1, 0])
  have hp10 : IsProbDist (![1, 0] : Fin 2 → ℝ) :=
    isProbDist_iff.mpr ⟨fun i ↦ by fin_cases i <;> norm_num, by simp [Fin.sum_univ_two]⟩
  have hp01 : IsProbDist (![0, 1] : Fin 2 → ℝ) :=
    isProbDist_iff.mpr ⟨fun i ↦ by fin_cases i <;> norm_num, by simp [Fin.sum_univ_two]⟩
  have hphalf : IsProbDist (![1 / 2, 1 / 2] : Fin 2 → ℝ) :=
    isProbDist_iff.mpr
      ⟨fun i ↦ by fin_cases i <;> norm_num, by simp [Fin.sum_univ_two]; norm_num⟩
  have hμ : ∀ k, IsProbDist (μ k) := fun k ↦ by fin_cases k; exacts [hp10, hp01]
  have hν : ∀ l, IsProbDist (ν l) := fun l ↦ by fin_cases l; exacts [hp10, hp01]
  have hsrc₁ : paramSource μ α₁ = ![1, 0] := by
    ext i; fin_cases i <;> simp [Fin.sum_univ_two, μ, α₁]
  have htgt₁ : paramTarget ν α₁ = ![0, 1] := by
    ext j; fin_cases j <;> simp [Fin.sum_univ_two, ν, α₁]
  have hsrc₂ : paramSource μ α₂ = ![0, 1] := by
    ext i; fin_cases i <;> simp [Fin.sum_univ_two, μ, α₂]
  have htgt₂ : paramTarget ν α₂ = ![1, 0] := by
    ext j; fin_cases j <;> simp [Fin.sum_univ_two, ν, α₂]
  have hsrc : paramSource μ α = ![1 / 2, 1 / 2] := by
    ext i; fin_cases i <;> simp [Fin.sum_univ_two, μ, α]
  have htgt : paramTarget ν α = ![1 / 2, 1 / 2] := by
    ext j; fin_cases j <;> simp [Fin.sum_univ_two, ν, α]
  have hP₁f : IsHFPrimalFeasible μ ν α₁ π₁ := by
    rw [isHFPrimalFeasible_vecCol_iff, hsrc₁, htgt₁]
    exact isMatrixTransportPlan_indepPlan hp10 hp01
  have hP₂f : IsHFPrimalFeasible μ ν α₂ π₂ := by
    rw [isHFPrimalFeasible_vecCol_iff, hsrc₂, htgt₂]
    exact isMatrixTransportPlan_indepPlan hp01 hp10
  have hCost₁ : Matrix.vecCol C ⬝ᵥ π₁ = 1 := by
    rw [← frobeniusInner_eq_vecCol_dotProduct, frobeniusInner_def]
    simp [Fin.sum_univ_two, C]
  have hCost₂ : Matrix.vecCol C ⬝ᵥ π₂ = 1 := by
    rw [← frobeniusInner_eq_vecCol_dotProduct, frobeniusInner_def]
    simp [Fin.sum_univ_two, C]
  have hP₁opt : IsHFPrimalOptimal C μ ν α₁ π₁ := ⟨hP₁f, fun π' hπ' ↦ by
    have hD₁ : IsHFDualFeasible C ![0, -1] ![0, 1] := fun i j ↦ by
      fin_cases i <;> fin_cases j <;> norm_num [C]
    have hwd := hf_weak_duality hπ' hD₁
    have hD₁_obj : (![0, -1] : Fin 2 → ℝ) ⬝ᵥ ![1, 0] + (![0, 1] : Fin 2 → ℝ) ⬝ᵥ ![0, 1] = 1 := by
      simp [dotProduct, Fin.sum_univ_two]
    rw [hsrc₁, htgt₁, hD₁_obj] at hwd; linarith [hCost₁]⟩
  have hP₂opt : IsHFPrimalOptimal C μ ν α₂ π₂ := ⟨hP₂f, fun π' hπ' ↦ by
    have hD₂ : IsHFDualFeasible C ![-1, 0] ![1, 0] := fun i j ↦ by
      fin_cases i <;> fin_cases j <;> norm_num [C]
    have hwd := hf_weak_duality hπ' hD₂
    have hD₂_obj : (![-1, 0] : Fin 2 → ℝ) ⬝ᵥ ![0, 1] + (![1, 0] : Fin 2 → ℝ) ⬝ᵥ ![1, 0] = 1 := by
      simp [dotProduct, Fin.sum_univ_two]
    rw [hsrc₂, htgt₂, hD₂_obj] at hwd; linarith [hCost₂]⟩
  have hHF0 : hfPrimalVal C μ ν α = 0 := by
    let Pid : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 1 / 2 else 0
    have hPidf : IsHFPrimalFeasible μ ν α (Matrix.vecCol Pid) := by
      rw [isHFPrimalFeasible_vecCol_iff, hsrc, htgt, isMatrixTransportPlan_iff]
      refine ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [Pid],
        fun i ↦ by fin_cases i <;> simp [Pid], fun j ↦ by fin_cases j <;> simp [Pid]⟩
    have hPidc : Matrix.vecCol C ⬝ᵥ Matrix.vecCol Pid = 0 := by
      rw [← frobeniusInner_eq_vecCol_dotProduct, frobeniusInner_def]; simp [C, Pid]
    have hD0 : IsHFDualFeasible C 0 0 := fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [C]
    have hPidopt : IsHFPrimalOptimal C μ ν α (Matrix.vecCol Pid) := ⟨hPidf, fun π' hπ' ↦ by
      have hwd := hf_weak_duality hπ' hD0
      simp only [zero_dotProduct, add_zero] at hwd; linarith [hPidc]⟩
    rw [← hPidopt.dotProduct_eq_hfPrimalVal, hPidc]
  exact ⟨hμ, hν, sumElim_mem_paramSet_iff.mpr ⟨hp10, hp01⟩,
    sumElim_mem_paramSet_iff.mpr ⟨hp01, hp10⟩, sumElim_mem_paramSet_iff.mpr ⟨hphalf, hphalf⟩,
    hsrc₁, htgt₁, hsrc₂, htgt₂, hsrc, htgt, hCost₁, hCost₂, hP₁opt, hP₂opt, hHF0⟩

/-- Concrete reduced-order optimal transport instance on `Fin 2` built from two genuine
high-fidelity optimal transport snapshots at extreme parameters on which
`reducedPrimalVal = semiPrimalVal = reducedDualVal = 1`, `hfPrimalVal = 0`, the repaired estimator
`cTransformErrorEst` is tight (`= 1`), and `literalEq41ErrorEst = -1 < 0 < 1`. -/
theorem erratum_eq_41_sign_counterexample :
    ∃ (C : Matrix (Fin 2) (Fin 2) ℝ)
      (μ : Fin 2 → Fin 2 → ℝ) (ν : Fin 2 → Fin 2 → ℝ) (α₁ α₂ α : Fin 2 ⊕ Fin 2 → ℝ)
      (π₁ π₂ : Fin 2 × Fin 2 → ℝ) (a b : Fin 2 → ℝ),
      (∀ k, IsProbDist (μ k)) ∧ (∀ l, IsProbDist (ν l)) ∧
      α₁ ∈ paramSet (Fin 2) (Fin 2) ∧ α₂ ∈ paramSet (Fin 2) (Fin 2) ∧
      α ∈ paramSet (Fin 2) (Fin 2) ∧
      IsHFPrimalOptimal C μ ν α₁ π₁ ∧ IsHFPrimalOptimal C μ ν α₂ π₂ ∧
      (let W := colMatrix ![π₁, π₂]
       let U := (1 : Matrix (Fin 2) (Fin 2) ℝ)
       let V := (1 : Matrix (Fin 2) (Fin 2) ℝ)
       (∀ q r, 0 ≤ W q r) ∧ (∃ p, IsSemiPrimalFeasible W μ ν α p) ∧
       (∃ p, IsReducedPrimalOptimal C U V W μ ν α p) ∧
       IsReducedDualOptimal C U V W μ ν α a b ∧
       reducedPrimalVal C U V W μ ν α = semiPrimalVal C W μ ν α ∧
       hfPrimalVal C μ ν α = 0 ∧ reducedPrimalVal C U V W μ ν α = 1 ∧
       cTransformErrorEst C U V μ ν α a b = 1 ∧ literalEq41ErrorEst C U V μ ν α a b = -1 ∧
       literalEq41ErrorEst C U V μ ν α a b < 0 ∧
       0 < reducedPrimalVal C U V W μ ν α - hfPrimalVal C μ ν α) := by
  let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else 1
  let μ : Fin 2 → Fin 2 → ℝ := ![![1, 0], ![0, 1]]
  let ν : Fin 2 → Fin 2 → ℝ := ![![1, 0], ![0, 1]]
  let α₁ : Fin 2 ⊕ Fin 2 → ℝ := Sum.elim ![1, 0] ![0, 1]
  let α₂ : Fin 2 ⊕ Fin 2 → ℝ := Sum.elim ![0, 1] ![1, 0]
  let α : Fin 2 ⊕ Fin 2 → ℝ := Sum.elim ![1 / 2, 1 / 2] ![1 / 2, 1 / 2]
  let π₁ : Fin 2 × Fin 2 → ℝ := Matrix.vecCol (indepPlan ![1, 0] ![0, 1])
  let π₂ : Fin 2 × Fin 2 → ℝ := Matrix.vecCol (indepPlan ![0, 1] ![1, 0])
  let a : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  obtain ⟨hμ, hν, hα₁, hα₂, hα, hsrc₁, htgt₁, hsrc₂, htgt₂, hsrc, htgt, hCost₁, hCost₂,
    hP₁opt, hP₂opt, hHF0⟩ := fin2_antiDiag_hf_setup
  have hP₁f := hP₁opt.isHFPrimalFeasible
  have hP₂f := hP₂opt.isHFPrimalFeasible
  let W : Matrix (Fin 2 × Fin 2) (Fin 2) ℝ := colMatrix ![π₁, π₂]
  let U : Matrix (Fin 2) (Fin 2) ℝ := 1
  have hWnn : ∀ q r, 0 ≤ W q r := fun q r ↦ by
    dsimp only [W]; rw [colMatrix_apply]
    match r with
    | 0 => exact hP₁f.nonneg q
    | 1 => exact hP₂f.nonneg q
  have hS_one : reducedDualBlock U U = 1 := by
    ext s₁ s₂; cases s₁ <;> cases s₂ <;> simp [reducedDualBlock_def, U, Matrix.one_apply]
  have hRC_eq : reducedConstraintMatrix U U W = otConstraintMatrix (Fin 2) (Fin 2) * W := by
    rw [reducedConstraintMatrix_def, hS_one, Matrix.transpose_one, Matrix.one_mul]
  have hRM_eq : reducedMarginals U U μ ν α = paramMarginals μ ν α := by
    rw [reducedMarginals_eq_transpose_mulVec, hS_one, Matrix.transpose_one, Matrix.one_mulVec]
  have hsemi_eq : reducedPrimalVal C U U W μ ν α = semiPrimalVal C W μ ν α :=
    reducedPrimalVal_eq_semiPrimalVal_of_feasible_iff C fun p ↦ by
      rw [isReducedPrimalFeasible_iff, isSemiPrimalFeasible_iff, hRC_eq, hRM_eq]
  have hWpstar : (otConstraintMatrix (Fin 2) (Fin 2) * W) *ᵥ a = paramMarginals μ ν α := by
    rw [← Matrix.mulVec_mulVec]
    have hWp : W *ᵥ a = (1 / 2 : ℝ) • π₁ + (1 / 2 : ℝ) • π₂ := by
      ext q; simp [W, a, colMatrix_mulVec, Fin.sum_univ_two]
    rw [hWp, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      (isHFPrimalFeasible_iff_linearProgramming.mp hP₁f).mulVec_eq,
      (isHFPrimalFeasible_iff_linearProgramming.mp hP₂f).mulVec_eq]
    ext s; cases s with
    | inl i =>
      rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, paramMarginals_apply_inl,
        paramMarginals_apply_inl, paramMarginals_apply_inl, hsrc₁, hsrc₂, hsrc]
      fin_cases i <;> norm_num
    | inr j =>
      rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, paramMarginals_apply_inr,
        paramMarginals_apply_inr, paramMarginals_apply_inr, htgt₁, htgt₂, htgt]
      fin_cases j <;> norm_num
  have hSPstar : IsSemiPrimalFeasible W μ ν α a :=
    ⟨hWpstar, fun r ↦ by fin_cases r <;> norm_num [a]⟩
  have hRPstar : IsReducedPrimalFeasible U U W μ ν α a := hSPstar.isReducedPrimalFeasible
  have hWcol : W.col = ![π₁, π₂] := col_colMatrix ![π₁, π₂]
  have hrc : reducedCost W C = ![1, 1] := by
    ext r; rw [reducedCost_apply, hWcol]
    match r with
    | 0 => exact (dotProduct_comm π₁ C.vecCol).trans hCost₁
    | 1 => exact (dotProduct_comm π₂ C.vecCol).trans hCost₂
  have hRDab : IsReducedDualFeasible C U U W a a := by
    rw [isReducedDualFeasible_iff_isSemiPrimalDualFeasible, isSemiPrimalDualFeasible_iff]
    intro r
    rw [Matrix.transpose_mul, ← Matrix.mulVec_mulVec, show U *ᵥ a = a from Matrix.one_mulVec a,
      show (otConstraintMatrix (Fin 2) (Fin 2))ᵀ *ᵥ Sum.elim a a = fun p ↦ a p.2 + a p.1 from
        funext (transpose_otConstraintMatrix_mulVec_sumElim a a), hrc]
    fin_cases r <;>
      simp [W, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, π₁, π₂, a] <;>
      norm_num
  have hab_obj : a ⬝ᵥ reducedSource U μ α + a ⬝ᵥ reducedTarget U ν α = 1 := by
    rw [dotProduct_reducedSource, dotProduct_reducedTarget, Matrix.one_mulVec, hsrc, htgt]
    simp only [dotProduct, Fin.sum_univ_two, a, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  have hpstar_obj : reducedCost W C ⬝ᵥ a = 1 := by
    rw [hrc]; simp only [dotProduct, Fin.sum_univ_two, a, Matrix.cons_val_zero,
      Matrix.cons_val_one]; norm_num
  have hRPopt : IsReducedPrimalOptimal C U U W μ ν α a :=
    ⟨hRPstar, fun p' hp' ↦ by linarith [reduced_weak_duality hp' hRDab, hab_obj, hpstar_obj]⟩
  have hRDopt : IsReducedDualOptimal C U U W μ ν α a a :=
    ⟨hRDab, fun a' b' hd' ↦ by linarith [reduced_weak_duality hRPstar hd', hab_obj, hpstar_obj]⟩
  have hRPval : reducedPrimalVal C U U W μ ν α = 1 := by
    rw [← hRPopt.dotProduct_eq_reducedPrimalVal, hpstar_obj]
  have hcT : discreteCTransform C (reducedPotentialPhi U a) = ![-1 / 2, -1 / 2] := by
    ext j; rw [discreteCTransform_apply, reducedPotentialPhi_def, Matrix.one_mulVec]
    fin_cases j <;> refine le_antisymm ?_ (Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ ?_)
    · exact (Finset.inf'_le (fun i : Fin 2 ↦ C i 0 - a i) (Finset.mem_univ 0)).trans
        (by norm_num [C, a])
    · fin_cases i <;> norm_num [C, a]
    · exact (Finset.inf'_le (fun i : Fin 2 ↦ C i 1 - a i) (Finset.mem_univ 1)).trans
        (by norm_num [C, a])
    · fin_cases i <;> norm_num [C, a]
  have hbcT : discreteBarCTransform C (reducedPotentialPsi U a) = ![-1 / 2, -1 / 2] := by
    ext i; rw [discreteBarCTransform_apply, reducedPotentialPsi_def, Matrix.one_mulVec]
    fin_cases i <;> refine le_antisymm ?_ (Finset.le_inf' Finset.univ_nonempty _ fun j _ ↦ ?_)
    · exact (Finset.inf'_le (fun j : Fin 2 ↦ C 0 j - a j) (Finset.mem_univ 0)).trans
        (by norm_num [C, a])
    · fin_cases j <;> norm_num [C, a]
    · exact (Finset.inf'_le (fun j : Fin 2 ↦ C 1 j - a j) (Finset.mem_univ 1)).trans
        (by norm_num [C, a])
    · fin_cases j <;> norm_num [C, a]
  have hubY : cTransformUpperBoundY C U U ν α a a = 1 := by
    rw [cTransformUpperBoundY_def, reducedPotentialPsi_def, Matrix.one_mulVec, hcT, htgt]
    simp only [dotProduct, Pi.sub_apply, Fin.sum_univ_two, a, Matrix.cons_val_zero,
      Matrix.cons_val_one]; norm_num
  have hubX : barCTransformUpperBoundX C U U μ α a a = 1 := by
    rw [barCTransformUpperBoundX_def, reducedPotentialPhi_def, Matrix.one_mulVec, hbcT, hsrc]
    simp only [dotProduct, Pi.sub_apply, Fin.sum_univ_two, a, Matrix.cons_val_zero,
      Matrix.cons_val_one]; norm_num
  have hest : cTransformErrorEst C U U μ ν α a a = 1 := by
    rw [cTransformErrorEst_def, hubY, hubX, min_self]
  have hlit : literalEq41ErrorEst C U U μ ν α a a = -1 := by
    rw [literalEq41ErrorEst_eq_neg_max, hubY, hubX, max_self]
  exact ⟨C, μ, ν, α₁, α₂, α, π₁, π₂, a, a, hμ, hν, hα₁, hα₂, hα, hP₁opt, hP₂opt, hWnn,
    ⟨a, hSPstar⟩, ⟨a, hRPopt⟩, hRDopt, hsemi_eq, hHF0, hRPval, hest, hlit,
    by linarith [hlit], by linarith [hHF0, hRPval]⟩

end CTransformEstimator

/-! ### 2. Offline–Online Decompositions and Fast EIM Evaluation -/

section OnlineDecompositions

private lemma dotProduct_paramTarget_eq_sum {κx κy ιy : Type*} [Fintype κy] [Fintype ιy]
    (w : ιy → ℝ) (ν : κy → ιy → ℝ) (α : κx ⊕ κy → ℝ) :
    w ⬝ᵥ paramTarget ν α = ∑ l : κy, α (.inr l) * (w ⬝ᵥ ν l) := by
  simp only [dotProduct, paramTarget_apply]
  calc ∑ j : ιy, w j * ∑ l : κy, α (.inr l) * ν l j
      = ∑ j : ιy, ∑ l : κy, α (.inr l) * (w j * ν l j) :=
        Finset.sum_congr rfl fun j _ ↦ by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by ring
    _ = ∑ l : κy, ∑ j : ιy, α (.inr l) * (w j * ν l j) := Finset.sum_comm
    _ = ∑ l : κy, α (.inr l) * ∑ j : ιy, w j * ν l j :=
        Finset.sum_congr rfl fun l _ ↦ (Finset.mul_sum ..).symm

private lemma dotProduct_paramSource_eq_sum {κx κy ιx : Type*} [Fintype κx] [Fintype ιx]
    (w : ιx → ℝ) (μ : κx → ιx → ℝ) (α : κx ⊕ κy → ℝ) :
    w ⬝ᵥ paramSource μ α = ∑ k : κx, α (.inl k) * (w ⬝ᵥ μ k) := by
  simp only [dotProduct, paramSource_apply]
  calc ∑ i : ιx, w i * ∑ k : κx, α (.inl k) * μ k i
      = ∑ i : ιx, ∑ k : κx, α (.inl k) * (w i * μ k i) :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    _ = ∑ k : κx, ∑ i : ιx, α (.inl k) * (w i * μ k i) := Finset.sum_comm
    _ = ∑ k : κx, α (.inl k) * ∑ i : ιx, w i * μ k i :=
        Finset.sum_congr rfl fun k _ ↦ (Finset.mul_sum ..).symm

/-- Offline–online double-sum expansion of
$\langle \widehat{\boldsymbol{\psi}}_*, \boldsymbol{\nu}(\boldsymbol{\alpha}) \rangle$ in terms of
precomputable basis-marginal pairings `V.col m ⬝ᵥ ν l`. -/
theorem reducedPotentialPsi_dotProduct_paramTarget {κx κy ιy νv : Type*}
    [Fintype κy] [Fintype ιy] [Fintype νv]
    (V : Matrix ιy νv ℝ) (ν : κy → ιy → ℝ) (α : κx ⊕ κy → ℝ) (b : νv → ℝ) :
    reducedPotentialPsi V b ⬝ᵥ paramTarget ν α =
      ∑ m : νv, ∑ l : κy, α (.inr l) * b m * (V.col m ⬝ᵥ ν l) := by
  rw [dotProduct_paramTarget_eq_sum]
  have hcol : ∀ l : κy, reducedPotentialPsi V b ⬝ᵥ ν l = ∑ m : νv, b m * (V.col m ⬝ᵥ ν l) :=
    fun l ↦ by
      rw [reducedPotentialPsi_eq_sum_col, sum_dotProduct]
      exact Finset.sum_congr rfl fun m _ ↦ smul_dotProduct (b m) (V.col m) (ν l)
  simp_rw [hcol, Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring

/-- Symmetric offline–online double-sum expansion of
$\langle \widehat{\boldsymbol{\varphi}}_*, \boldsymbol{\mu}(\boldsymbol{\alpha}) \rangle$ in terms
of precomputable basis-marginal pairings `U.col n ⬝ᵥ μ k`. -/
theorem reducedPotentialPhi_dotProduct_paramSource {κx κy ιx νu : Type*}
    [Fintype κx] [Fintype ιx] [Fintype νu]
    (U : Matrix ιx νu ℝ) (μ : κx → ιx → ℝ) (α : κx ⊕ κy → ℝ) (a : νu → ℝ) :
    reducedPotentialPhi U a ⬝ᵥ paramSource μ α =
      ∑ n : νu, ∑ k : κx, α (.inl k) * a n * (U.col n ⬝ᵥ μ k) := by
  rw [dotProduct_paramSource_eq_sum]
  have hcol : ∀ k : κx, reducedPotentialPhi U a ⬝ᵥ μ k = ∑ n : νu, a n * (U.col n ⬝ᵥ μ k) :=
    fun k ↦ by
      rw [reducedPotentialPhi_eq_sum_col, sum_dotProduct]
      exact Finset.sum_congr rfl fun n _ ↦ smul_dotProduct (a n) (U.col n) (μ k)
  simp_rw [hcol, Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

/-- Linear expansion of $\langle \widehat{\boldsymbol{\varphi}}^c,
\boldsymbol{\nu}(\boldsymbol{\alpha}) \rangle$ across target marginal basis components. -/
theorem discreteCTransform_dotProduct_paramTarget {κx κy ιx ιy : Type*}
    [Fintype κy] [Fintype ιx] [Nonempty ιx] [Fintype ιy]
    (C : Matrix ιx ιy ℝ) (ν : κy → ιy → ℝ) (α : κx ⊕ κy → ℝ) (φ_hat : ιx → ℝ) :
    discreteCTransform C φ_hat ⬝ᵥ paramTarget ν α =
      ∑ l : κy, α (.inr l) * (discreteCTransform C φ_hat ⬝ᵥ ν l) :=
  dotProduct_paramTarget_eq_sum (discreteCTransform C φ_hat) ν α

/-- Symmetric linear expansion of $\langle \widehat{\boldsymbol{\psi}}^{\bar{c}},
\boldsymbol{\mu}(\boldsymbol{\alpha}) \rangle$ across source marginal basis components. -/
theorem discreteBarCTransform_dotProduct_paramSource {κx κy ιx ιy : Type*}
    [Fintype κx] [Fintype ιx] [Fintype ιy] [Nonempty ιy]
    (C : Matrix ιx ιy ℝ) (μ : κx → ιx → ℝ) (α : κx ⊕ κy → ℝ) (ψ_hat : ιy → ℝ) :
    discreteBarCTransform C ψ_hat ⬝ᵥ paramSource μ α =
      ∑ k : κx, α (.inl k) * (discreteBarCTransform C ψ_hat ⬝ᵥ μ k) :=
  dotProduct_paramSource_eq_sum (discreteBarCTransform C ψ_hat) μ α

end OnlineDecompositions

section FastEIM

section FastMin
variable {ιx ιy : Type*} (C : Matrix ιx ιy ℝ)

/-- Fast reduced-index discrete $c$-transform
$\widehat{\boldsymbol{\varphi}}^{\mathrm{Fast-C}}_{*j} = \min_{i \in I^{\mathrm{eim}}}
(\mathbf{C}_{i,j} - \widehat{\boldsymbol{\varphi}}_i)$ minimizing over a nonempty subset `I_eim` of
source indices. -/
def fastDiscreteCTransform (I_eim : Finset ιx) (hI : I_eim.Nonempty) (φ_hat : ιx → ℝ) : ιy → ℝ :=
  fun j ↦ I_eim.inf' hI (fun i ↦ C i j - φ_hat i)
theorem fastDiscreteCTransform_def (I_eim : Finset ιx) (hI : I_eim.Nonempty) (φ_hat : ιx → ℝ) :
    fastDiscreteCTransform C I_eim hI φ_hat =
      fun j ↦ I_eim.inf' hI (fun i ↦ C i j - φ_hat i) := rfl
@[simp, grind =] theorem fastDiscreteCTransform_apply
    (I_eim : Finset ιx) (hI : I_eim.Nonempty) (φ_hat : ιx → ℝ) (j : ιy) :
    fastDiscreteCTransform C I_eim hI φ_hat j = I_eim.inf' hI (fun i ↦ C i j - φ_hat i) := rfl

/-- Enlarging the reduced source-index set `I_eim` can only decrease `fastDiscreteCTransform`. -/
theorem fastDiscreteCTransform_le_of_subset {I₁ I₂ : Finset ιx}
    (hI₁ : I₁.Nonempty) (hI₂ : I₂.Nonempty) (hsub : I₁ ⊆ I₂) (φ_hat : ιx → ℝ) (j : ιy) :
    fastDiscreteCTransform C I₂ hI₂ φ_hat j ≤ fastDiscreteCTransform C I₁ hI₁ φ_hat j :=
  Finset.le_inf' hI₁ _ fun _ hi ↦ Finset.inf'_le (fun i' ↦ C i' j - φ_hat i') (hsub hi)

end FastMin

section FastMinFintype
variable {ιx ιy : Type*} [Fintype ιx] (C : Matrix ιx ιy ℝ)

/-- Non-expansiveness of `fastDiscreteCTransform` in the $\ell_\infty$ norm with respect to the
input potential. -/
theorem abs_fastDiscreteCTransform_sub_le (I_eim : Finset ιx) (hI : I_eim.Nonempty)
    (φ₁ φ₂ : ιx → ℝ) (j : ιy) :
    |fastDiscreteCTransform C I_eim hI φ₁ j - fastDiscreteCTransform C I_eim hI φ₂ j| ≤
      ‖φ₁ - φ₂‖ := by
  have hstep : ∀ u v : ιx → ℝ, fastDiscreteCTransform C I_eim hI u j ≤
      fastDiscreteCTransform C I_eim hI v j + ‖u - v‖ := fun u v ↦ by
    obtain ⟨i₀, hi₀, hmin⟩ := Finset.exists_mem_eq_inf' hI (fun i ↦ C i j - v i)
    have hle : fastDiscreteCTransform C I_eim hI u j ≤ C i₀ j - u i₀ :=
      Finset.inf'_le (fun i ↦ C i j - u i) hi₀
    have hn : |u i₀ - v i₀| ≤ ‖u - v‖ := by
      simpa only [Real.norm_eq_abs, Pi.sub_apply] using norm_le_pi_norm (u - v) i₀
    rw [fastDiscreteCTransform_apply C I_eim hI v j, hmin]; linarith [(abs_le.mp hn).1]
  have hsymm : ‖φ₂ - φ₁‖ = ‖φ₁ - φ₂‖ := norm_sub_rev φ₂ φ₁
  exact abs_le.mpr ⟨by linarith [hstep φ₂ φ₁, hsymm], by linarith [hstep φ₁ φ₂]⟩

end FastMinFintype

section FastMinNonempty
variable {ιx ιy : Type*} [Fintype ιx] [Nonempty ιx] (C : Matrix ιx ιy ℝ)

/-- Pointwise dominance: the exact `discreteCTransform` over all source indices never exceeds
`fastDiscreteCTransform` over `I_eim`. -/
theorem discreteCTransform_le_fastDiscreteCTransform
    (I_eim : Finset ιx) (hI : I_eim.Nonempty) (φ_hat : ιx → ℝ) (j : ιy) :
    discreteCTransform C φ_hat j ≤ fastDiscreteCTransform C I_eim hI φ_hat j :=
  Finset.le_inf' hI _ fun i _ ↦ Finset.inf'_le (fun i' ↦ C i' j - φ_hat i') (Finset.mem_univ i)

/-- Over `Finset.univ`, `fastDiscreteCTransform` coincides with `discreteCTransform`. -/
@[simp] theorem fastDiscreteCTransform_univ (φ_hat : ιx → ℝ) :
    fastDiscreteCTransform C Finset.univ Finset.univ_nonempty φ_hat =
      discreteCTransform C φ_hat := rfl

/-- Exactness characterization: `fastDiscreteCTransform` equals `discreteCTransform` at `j` iff
`I_eim` contains a global minimizer of `i ↦ C i j - φ_hat i`. -/
theorem fastDiscreteCTransform_eq_discreteCTransform_iff
    (I_eim : Finset ιx) (hI : I_eim.Nonempty) (φ_hat : ιx → ℝ) (j : ιy) :
    fastDiscreteCTransform C I_eim hI φ_hat j = discreteCTransform C φ_hat j ↔
      ∃ i ∈ I_eim, C i j - φ_hat i = discreteCTransform C φ_hat j := by
  constructor
  · intro heq
    obtain ⟨i₀, hi₀, hmin⟩ := Finset.exists_mem_eq_inf' hI (fun i ↦ C i j - φ_hat i)
    exact ⟨i₀, hi₀, by rw [← hmin, ← fastDiscreteCTransform_apply, heq]⟩
  · rintro ⟨i₀, hi₀, hmin⟩
    refine le_antisymm ?_ (discreteCTransform_le_fastDiscreteCTransform C I_eim hI φ_hat j)
    rw [← hmin, fastDiscreteCTransform_apply]; exact Finset.inf'_le (fun i ↦ C i j - φ_hat i) hi₀

/-- Pointwise exactness of `fastDiscreteCTransform` when `I_eim` contains a global minimizer at
`j`. -/
theorem fastDiscreteCTransform_eq_discreteCTransform_of_exists_mem
    (I_eim : Finset ιx) (hI : I_eim.Nonempty) (φ_hat : ιx → ℝ) (j : ιy)
    (hmem : ∃ i ∈ I_eim, C i j - φ_hat i = discreteCTransform C φ_hat j) :
    fastDiscreteCTransform C I_eim hI φ_hat j = discreteCTransform C φ_hat j :=
  (fastDiscreteCTransform_eq_discreteCTransform_iff C I_eim hI φ_hat j).mpr hmem

end FastMinNonempty

section FastMinEIMSource
variable {ιx ιy κ κ' : Type*} [Fintype ιx] [Nonempty ιx] [DecidableEq ιx] [Fintype κ] [Fintype κ']
  (C : Matrix ιx ιy ℝ)

/-- Exactness of `fastDiscreteCTransform` on `eimSourceIndexSet` at every snapshot potential
`φ_snap k` and every magic target index `j_eim l`. -/
theorem fastDiscreteCTransform_eimSourceIndexSet_eq
    (φ_snap : κ → ιx → ℝ) (j_eim : κ' → ιy)
    (hI : (eimSourceIndexSet C φ_snap j_eim).Nonempty) (k : κ) (l : κ') :
    fastDiscreteCTransform C (eimSourceIndexSet C φ_snap j_eim) hI (φ_snap k) (j_eim l) =
      discreteCTransform C (φ_snap k) (j_eim l) :=
  eimSourceIndexSet_inf'_eq_univ_inf' C φ_snap j_eim k l hI

/-- Quantitative fast-minimum discrepancy bound on `eimSourceIndexSet`: for any potential
`φ_hat`, any training snapshot `φ_snap k`, and any magic target index `j_eim l`,
`fastDiscreteCTransform ... φ_hat (j_eim l) - discreteCTransform C φ_hat (j_eim l) ≤
2 * ‖φ_hat - φ_snap k‖`. -/
theorem fastDiscreteCTransform_eimSource_sub_le
    (φ_snap : κ → ιx → ℝ) (j_eim : κ' → ιy)
    (hI : (eimSourceIndexSet C φ_snap j_eim).Nonempty)
    (φ_hat : ιx → ℝ) (k : κ) (l : κ') :
    fastDiscreteCTransform C (eimSourceIndexSet C φ_snap j_eim) hI φ_hat (j_eim l) -
        discreteCTransform C φ_hat (j_eim l) ≤
      2 * ‖φ_hat - φ_snap k‖ := by
  let I_eim := eimSourceIndexSet C φ_snap j_eim
  have h1 := (le_abs_self _).trans
    (abs_fastDiscreteCTransform_sub_le C I_eim hI φ_hat (φ_snap k) (j_eim l))
  have h2 := fastDiscreteCTransform_eimSourceIndexSet_eq C φ_snap j_eim hI k l
  have h3 : discreteCTransform C (φ_snap k) (j_eim l) - discreteCTransform C φ_hat (j_eim l) ≤
      ‖φ_hat - φ_snap k‖ := by
    have hu := (le_abs_self _).trans
      (abs_fastDiscreteCTransform_sub_le C Finset.univ Finset.univ_nonempty
        (φ_snap k) φ_hat (j_eim l))
    rwa [fastDiscreteCTransform_univ, fastDiscreteCTransform_univ,
      norm_sub_rev (φ_snap k) φ_hat] at hu
  linarith

end FastMinEIMSource

section EIMPairing
variable {ιx ιy : Type*} {M_eim : ℕ}

/-- Online EIM coefficient vector $\boldsymbol{\beta}(\boldsymbol{\alpha})$ obtained by solving the
triangular EIM interpolation system against `fastDiscreteCTransform` at `j_eim`. -/
def fastEIMCoeffs (q : Fin M_eim → ιy → ℝ) (j_eim : Fin M_eim → ιy)
    (C : Matrix ιx ιy ℝ) (I_eim : Finset ιx) (hI : I_eim.Nonempty) (φ_hat : ιx → ℝ) :
    Fin M_eim → ℝ :=
  eimCoeffs q j_eim (fastDiscreteCTransform C I_eim hI φ_hat ∘ j_eim)
theorem fastEIMCoeffs_def (q : Fin M_eim → ιy → ℝ) (j_eim : Fin M_eim → ιy)
    (C : Matrix ιx ιy ℝ) (I_eim : Finset ιx) (hI : I_eim.Nonempty) (φ_hat : ιx → ℝ) :
    fastEIMCoeffs q j_eim C I_eim hI φ_hat =
      eimCoeffs q j_eim (fastDiscreteCTransform C I_eim hI φ_hat ∘ j_eim) := rfl

/-- EIM basis approximation $\sum_{\ell} \beta_\ell \mathbf{q}^\ell$ of the discrete $c$-transform
constructed from `fastDiscreteCTransform` evaluations at `j_eim`. -/
def fastEIMCTransformApprox (q : Fin M_eim → ιy → ℝ) (j_eim : Fin M_eim → ιy)
    (C : Matrix ιx ιy ℝ) (I_eim : Finset ιx) (hI : I_eim.Nonempty) (φ_hat : ιx → ℝ) : ιy → ℝ :=
  eimInterpolant q j_eim (fastDiscreteCTransform C I_eim hI φ_hat)
theorem fastEIMCTransformApprox_def (q : Fin M_eim → ιy → ℝ) (j_eim : Fin M_eim → ιy)
    (C : Matrix ιx ιy ℝ) (I_eim : Finset ιx) (hI : I_eim.Nonempty) (φ_hat : ιx → ℝ) :
    fastEIMCTransformApprox q j_eim C I_eim hI φ_hat =
      eimInterpolant q j_eim (fastDiscreteCTransform C I_eim hI φ_hat) := rfl

/-- Linear-combination expansion $\sum_{\ell} \beta_\ell \mathbf{q}^\ell$ of
`fastEIMCTransformApprox`. -/
theorem fastEIMCTransformApprox_eq_sum (q : Fin M_eim → ιy → ℝ) (j_eim : Fin M_eim → ιy)
    (C : Matrix ιx ιy ℝ) (I_eim : Finset ιx) (hI : I_eim.Nonempty) (φ_hat : ιx → ℝ) :
    fastEIMCTransformApprox q j_eim C I_eim hI φ_hat =
      ∑ ℓ : Fin M_eim, fastEIMCoeffs q j_eim C I_eim hI φ_hat ℓ • q ℓ := by
  rw [fastEIMCTransformApprox_def, fastEIMCoeffs_def, eimInterpolant_eq_sum]

/-- Fast online EIM pairing formula
$\sum_{l=1}^{K_y} \sum_{\ell=1}^{M^{\mathrm{eim}}} \beta_\ell \alpha^y_l
\langle \mathbf{q}^\ell, \boldsymbol{\nu}_l \rangle$. -/
def fastEIMCTransformPairing {κx κy : Type*} [Fintype κy] [Fintype ιy]
    (q : Fin M_eim → ιy → ℝ) (j_eim : Fin M_eim → ιy)
    (C : Matrix ιx ιy ℝ) (I_eim : Finset ιx) (hI : I_eim.Nonempty)
    (ν : κy → ιy → ℝ) (α : κx ⊕ κy → ℝ) (φ_hat : ιx → ℝ) : ℝ :=
  ∑ l : κy, ∑ ℓ : Fin M_eim,
    fastEIMCoeffs q j_eim C I_eim hI φ_hat ℓ * α (.inr l) * (q ℓ ⬝ᵥ ν l)
theorem fastEIMCTransformPairing_def {κx κy : Type*} [Fintype κy] [Fintype ιy]
    (q : Fin M_eim → ιy → ℝ) (j_eim : Fin M_eim → ιy)
    (C : Matrix ιx ιy ℝ) (I_eim : Finset ιx) (hI : I_eim.Nonempty)
    (ν : κy → ιy → ℝ) (α : κx ⊕ κy → ℝ) (φ_hat : ιx → ℝ) :
    fastEIMCTransformPairing q j_eim C I_eim hI ν α φ_hat =
      ∑ l : κy, ∑ ℓ : Fin M_eim,
        fastEIMCoeffs q j_eim C I_eim hI φ_hat ℓ * α (.inr l) * (q ℓ ⬝ᵥ ν l) := rfl

/-- Under `IsEIMTriangularBasis q j_eim`, `fastEIMCoeffs` satisfies the matrix EIM
interpolation system. -/
theorem eimSystemMatrix_mulVec_fastEIMCoeffs {q : Fin M_eim → ιy → ℝ} {j_eim : Fin M_eim → ιy}
    (hq : IsEIMTriangularBasis q j_eim)
    (C : Matrix ιx ιy ℝ) (I_eim : Finset ιx) (hI : I_eim.Nonempty) (φ_hat : ιx → ℝ) :
    eimSystemMatrix q j_eim *ᵥ fastEIMCoeffs q j_eim C I_eim hI φ_hat =
      fastDiscreteCTransform C I_eim hI φ_hat ∘ j_eim := by
  rw [fastEIMCoeffs_def]; exact eimSystemMatrix_mulVec_eimCoeffs hq _

/-- Under `IsEIMTriangularBasis q j_eim`, `fastEIMCoeffs` satisfies the coordinate
interpolation equations
$\sum_\ell q_\ell(j_l) \beta_\ell = \widehat{\varphi}^{\mathrm{Fast-C}}_{j_l}$ at every magic point
`j_eim l`. -/
theorem fastEIMCoeffs_sum_eq {q : Fin M_eim → ιy → ℝ} {j_eim : Fin M_eim → ιy}
    (hq : IsEIMTriangularBasis q j_eim)
    (C : Matrix ιx ιy ℝ) (I_eim : Finset ιx) (hI : I_eim.Nonempty) (φ_hat : ιx → ℝ)
    (l : Fin M_eim) :
    ∑ ℓ : Fin M_eim, q ℓ (j_eim l) * fastEIMCoeffs q j_eim C I_eim hI φ_hat ℓ =
      fastDiscreteCTransform C I_eim hI φ_hat (j_eim l) := by
  simpa only [Matrix.mulVec, dotProduct, eimSystemMatrix_apply, Function.comp_apply] using
    congrFun (eimSystemMatrix_mulVec_fastEIMCoeffs hq C I_eim hI φ_hat) l

/-- Unique-solution characterization of the triangular EIM system: under
`IsEIMTriangularBasis q j_eim`, `β` solves the magic-point interpolation equations iff
`β = fastEIMCoeffs q j_eim C I_eim hI φ_hat`. -/
theorem eq_fastEIMCoeffs_iff {q : Fin M_eim → ιy → ℝ} {j_eim : Fin M_eim → ιy}
    (hq : IsEIMTriangularBasis q j_eim)
    (C : Matrix ιx ιy ℝ) (I_eim : Finset ιx) (hI : I_eim.Nonempty) (φ_hat : ιx → ℝ)
    (β : Fin M_eim → ℝ) :
    (∀ l : Fin M_eim, ∑ ℓ : Fin M_eim, q ℓ (j_eim l) * β ℓ =
      fastDiscreteCTransform C I_eim hI φ_hat (j_eim l)) ↔
      β = fastEIMCoeffs q j_eim C I_eim hI φ_hat := by
  refine ⟨fun hβ ↦ ?_, fun hEq ↦ hEq ▸ fastEIMCoeffs_sum_eq hq C I_eim hI φ_hat⟩
  have hmul : eimSystemMatrix q j_eim *ᵥ β =
      eimSystemMatrix q j_eim *ᵥ fastEIMCoeffs q j_eim C I_eim hI φ_hat := by
    rw [eimSystemMatrix_mulVec_fastEIMCoeffs hq]; ext l
    simpa only [Matrix.mulVec, dotProduct, eimSystemMatrix_apply, Function.comp_apply] using
      hβ l
  exact Matrix.mulVec_injective_of_isUnit (isUnit_eimSystemMatrix hq) hmul

/-- Existence and uniqueness of the solution `β` to the fast EIM triangular interpolation system
under `IsEIMTriangularBasis q j_eim`. -/
theorem existsUnique_fastEIMCoeffs {q : Fin M_eim → ιy → ℝ} {j_eim : Fin M_eim → ιy}
    (hq : IsEIMTriangularBasis q j_eim)
    (C : Matrix ιx ιy ℝ) (I_eim : Finset ιx) (hI : I_eim.Nonempty) (φ_hat : ιx → ℝ) :
    ∃! β : Fin M_eim → ℝ, ∀ l : Fin M_eim, ∑ ℓ : Fin M_eim, q ℓ (j_eim l) * β ℓ =
      fastDiscreteCTransform C I_eim hI φ_hat (j_eim l) :=
  ⟨fastEIMCoeffs q j_eim C I_eim hI φ_hat, fastEIMCoeffs_sum_eq hq C I_eim hI φ_hat,
    fun _ hβ ↦ (eq_fastEIMCoeffs_iff hq C I_eim hI φ_hat _).mp hβ⟩

/-- Magic-point interpolation property of `fastEIMCTransformApprox`. -/
theorem fastEIMCTransformApprox_apply_magic {q : Fin M_eim → ιy → ℝ} {j_eim : Fin M_eim → ιy}
    (hq : IsEIMTriangularBasis q j_eim)
    (C : Matrix ιx ιy ℝ) (I_eim : Finset ιx) (hI : I_eim.Nonempty) (φ_hat : ιx → ℝ)
    (l : Fin M_eim) :
    fastEIMCTransformApprox q j_eim C I_eim hI φ_hat (j_eim l) =
      fastDiscreteCTransform C I_eim hI φ_hat (j_eim l) := by
  rw [fastEIMCTransformApprox_def]; exact eimInterpolant_apply_magic hq _ l

/-- Exact offline–online pairing identity equating the inner product of `fastEIMCTransformApprox`
against `paramTarget ν α` with `fastEIMCTransformPairing`. -/
theorem fastEIMCTransformApprox_dotProduct_paramTarget {κx κy : Type*} [Fintype κy] [Fintype ιy]
    (q : Fin M_eim → ιy → ℝ) (j_eim : Fin M_eim → ιy)
    (C : Matrix ιx ιy ℝ) (I_eim : Finset ιx) (hI : I_eim.Nonempty)
    (ν : κy → ιy → ℝ) (α : κx ⊕ κy → ℝ) (φ_hat : ιx → ℝ) :
    fastEIMCTransformApprox q j_eim C I_eim hI φ_hat ⬝ᵥ paramTarget ν α =
      fastEIMCTransformPairing q j_eim C I_eim hI ν α φ_hat := by
  rw [fastEIMCTransformApprox_def, paramTarget_def, eimInterpolant_dotProduct_sum,
    fastEIMCTransformPairing_def, fastEIMCoeffs_def]

variable [Fintype ιx] [Nonempty ιx]

/-- Exact vector recovery: when `discreteCTransform C φ_hat` belongs to `span ℝ (Set.range q)` and
`fastDiscreteCTransform` agrees with `discreteCTransform` at every magic point `j_eim l`,
`fastEIMCTransformApprox` recovers `discreteCTransform C φ_hat` identically. -/
theorem fastEIMCTransformApprox_eq_discreteCTransform
    {q : Fin M_eim → ιy → ℝ} {j_eim : Fin M_eim → ιy}
    (hq : IsEIMTriangularBasis q j_eim)
    (C : Matrix ιx ιy ℝ) (I_eim : Finset ιx) (hI : I_eim.Nonempty) (φ_hat : ιx → ℝ)
    (hspan : discreteCTransform C φ_hat ∈ Submodule.span ℝ (Set.range q))
    (hmagic : ∀ l : Fin M_eim,
      fastDiscreteCTransform C I_eim hI φ_hat (j_eim l) = discreteCTransform C φ_hat (j_eim l)) :
    fastEIMCTransformApprox q j_eim C I_eim hI φ_hat = discreteCTransform C φ_hat := by
  have hcomp : fastDiscreteCTransform C I_eim hI φ_hat ∘ j_eim =
      discreteCTransform C φ_hat ∘ j_eim := funext hmagic
  rw [fastEIMCTransformApprox_def, eimInterpolant_def, hcomp, ← eimInterpolant_def]
  exact eimInterpolant_eq_self_of_mem_span hq hspan

/-- Exact pairing recovery: under `IsEIMTriangularBasis q j_eim`, when
`discreteCTransform C φ_hat ∈ span ℝ (Set.range q)` and `fastDiscreteCTransform` matches
`discreteCTransform` at every magic point `j_eim l`, `fastEIMCTransformPairing` equals the exact
pairing `discreteCTransform C φ_hat ⬝ᵥ paramTarget ν α`. -/
theorem fastEIMCTransformPairing_eq_exact {κx κy : Type*} [Fintype κy] [Fintype ιy]
    {q : Fin M_eim → ιy → ℝ} {j_eim : Fin M_eim → ιy}
    (hq : IsEIMTriangularBasis q j_eim)
    (C : Matrix ιx ιy ℝ) (I_eim : Finset ιx) (hI : I_eim.Nonempty)
    (ν : κy → ιy → ℝ) (α : κx ⊕ κy → ℝ) (φ_hat : ιx → ℝ)
    (hspan : discreteCTransform C φ_hat ∈ Submodule.span ℝ (Set.range q))
    (hmagic : ∀ l : Fin M_eim,
      fastDiscreteCTransform C I_eim hI φ_hat (j_eim l) = discreteCTransform C φ_hat (j_eim l)) :
    fastEIMCTransformPairing q j_eim C I_eim hI ν α φ_hat =
      discreteCTransform C φ_hat ⬝ᵥ paramTarget ν α := by
  rw [← fastEIMCTransformApprox_dotProduct_paramTarget,
    fastEIMCTransformApprox_eq_discreteCTransform hq C I_eim hI φ_hat hspan hmagic]

/-- Exact error decomposition splitting `discreteCTransform - fastEIMCTransformApprox` into the
EIM interpolation residual of `discreteCTransform` minus the EIM interpolant of the fast-minimum
discrepancy `fastDiscreteCTransform - discreteCTransform`. -/
theorem discreteCTransform_sub_fastEIMCTransformApprox
    (q : Fin M_eim → ιy → ℝ) (j_eim : Fin M_eim → ιy)
    (C : Matrix ιx ιy ℝ) (I_eim : Finset ιx) (hI : I_eim.Nonempty) (φ_hat : ιx → ℝ) :
    discreteCTransform C φ_hat - fastEIMCTransformApprox q j_eim C I_eim hI φ_hat =
      eimResidual q j_eim (discreteCTransform C φ_hat) -
        eimInterpolant q j_eim
          (fastDiscreteCTransform C I_eim hI φ_hat - discreteCTransform C φ_hat) := by
  have hlin : ∀ u v : ιy → ℝ, eimInterpolant q j_eim (u - v) =
      eimInterpolant q j_eim u - eimInterpolant q j_eim v := fun u v ↦ by
    have hcomp : (u - v) ∘ j_eim = u ∘ j_eim - v ∘ j_eim := rfl
    rw [eimInterpolant_def, eimInterpolant_def, eimInterpolant_def,
      eimInterpolantFromVals_def, eimInterpolantFromVals_def,
      eimInterpolantFromVals_def, eimCoeffs_def, eimCoeffs_def,
      eimCoeffs_def, hcomp, Matrix.mulVec_sub, Matrix.mulVec_sub]
  rw [fastEIMCTransformApprox_def, eimResidual_def, hlin]; abel

private lemma norm_eimInterpolantFromVals_le [Fintype ιy]
    (q : Fin M_eim → ιy → ℝ) (j_eim : Fin M_eim → ιy) (δ : Fin M_eim → ℝ) :
    ‖eimInterpolantFromVals q j_eim δ‖ ≤
      (∑ ℓ : Fin M_eim, ‖q ℓ‖ * ∑ l : Fin M_eim, |(eimSystemMatrix q j_eim)⁻¹ ℓ l|) *
        ‖δ‖ := by
  have hcoeff : ∀ ℓ : Fin M_eim, |eimCoeffs q j_eim δ ℓ| ≤
      (∑ l : Fin M_eim, |(eimSystemMatrix q j_eim)⁻¹ ℓ l|) * ‖δ‖ := fun ℓ ↦ by
    rw [eimCoeffs_def]
    calc |((eimSystemMatrix q j_eim)⁻¹ *ᵥ δ) ℓ|
        = |∑ l : Fin M_eim, (eimSystemMatrix q j_eim)⁻¹ ℓ l * δ l| := rfl
      _ ≤ ∑ l : Fin M_eim, |(eimSystemMatrix q j_eim)⁻¹ ℓ l * δ l| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ l : Fin M_eim, |(eimSystemMatrix q j_eim)⁻¹ ℓ l| * |δ l| := by simp [abs_mul]
      _ ≤ ∑ l : Fin M_eim, |(eimSystemMatrix q j_eim)⁻¹ ℓ l| * ‖δ‖ :=
          Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_left
            (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm δ l) (abs_nonneg _)
      _ = (∑ l : Fin M_eim, |(eimSystemMatrix q j_eim)⁻¹ ℓ l|) * ‖δ‖ :=
          (Finset.sum_mul ..).symm
  rw [eimInterpolantFromVals_eq_sum]
  calc ‖∑ ℓ : Fin M_eim, eimCoeffs q j_eim δ ℓ • q ℓ‖
      ≤ ∑ ℓ : Fin M_eim, ‖eimCoeffs q j_eim δ ℓ • q ℓ‖ := norm_sum_le _ _
    _ = ∑ ℓ : Fin M_eim, |eimCoeffs q j_eim δ ℓ| * ‖q ℓ‖ := by
        simp only [norm_smul, Real.norm_eq_abs]
    _ ≤ ∑ ℓ : Fin M_eim,
          ((∑ l : Fin M_eim, |(eimSystemMatrix q j_eim)⁻¹ ℓ l|) * ‖δ‖) * ‖q ℓ‖ :=
        Finset.sum_le_sum fun ℓ _ ↦ mul_le_mul_of_nonneg_right (hcoeff ℓ) (norm_nonneg _)
    _ = (∑ ℓ : Fin M_eim, ‖q ℓ‖ * ∑ l : Fin M_eim, |(eimSystemMatrix q j_eim)⁻¹ ℓ l|) *
          ‖δ‖ := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun ℓ _ ↦ by ring

/-- Pairing approximation error bound in terms of the $\ell_\infty$ norm of the EIM interpolation
residual plus the $\ell_\infty$ norm of the EIM-interpolated fast-minimum discrepancy. -/
theorem abs_cTransform_pairing_sub_fastEIM_le_residual {κx κy : Type*}
    [Fintype κx] [Fintype κy] [Fintype ιy]
    (q : Fin M_eim → ιy → ℝ) (j_eim : Fin M_eim → ιy)
    (C : Matrix ιx ιy ℝ) (I_eim : Finset ιx) (hI : I_eim.Nonempty)
    {ν : κy → ιy → ℝ} {α : κx ⊕ κy → ℝ}
    (hν : ∀ l, IsProbDist (ν l)) (hα : α ∈ paramSet κx κy) (φ_hat : ιx → ℝ) :
    |discreteCTransform C φ_hat ⬝ᵥ paramTarget ν α -
        fastEIMCTransformPairing q j_eim C I_eim hI ν α φ_hat| ≤
      ‖eimResidual q j_eim (discreteCTransform C φ_hat)‖ +
        ‖eimInterpolant q j_eim
          (fastDiscreteCTransform C I_eim hI φ_hat - discreteCTransform C φ_hat)‖ := by
  rw [← fastEIMCTransformApprox_dotProduct_paramTarget, ← sub_dotProduct]
  have hprob := isProbDist_paramTarget hν hα
  calc |(discreteCTransform C φ_hat - fastEIMCTransformApprox q j_eim C I_eim hI φ_hat) ⬝ᵥ
          paramTarget ν α|
      ≤ ‖discreteCTransform C φ_hat - fastEIMCTransformApprox q j_eim C I_eim hI φ_hat‖ *
          l1Norm (paramTarget ν α) := abs_dotProduct_le_norm_mul_l1Norm _ _
    _ = ‖discreteCTransform C φ_hat - fastEIMCTransformApprox q j_eim C I_eim hI φ_hat‖ := by
        rw [l1Norm_eq_one_of_isProbDist hprob, mul_one]
    _ ≤ ‖eimResidual q j_eim (discreteCTransform C φ_hat)‖ +
          ‖eimInterpolant q j_eim
            (fastDiscreteCTransform C I_eim hI φ_hat - discreteCTransform C φ_hat)‖ := by
        rw [discreteCTransform_sub_fastEIMCTransformApprox]; exact norm_sub_le _ _

/-- Explicit stability error bound for `fastEIMCTransformPairing` in terms of the $\ell_\infty$ EIM
residual norm of `discreteCTransform C φ_hat` and the $\ell_\infty$ magic-point fast-minimum
residual `‖(fastDiscreteCTransform - discreteCTransform) ∘ j_eim‖`. -/
theorem abs_cTransform_pairing_sub_fastEIM_le {κx κy : Type*}
    [Fintype κx] [Fintype κy] [Fintype ιy]
    (q : Fin M_eim → ιy → ℝ) (j_eim : Fin M_eim → ιy)
    (C : Matrix ιx ιy ℝ) (I_eim : Finset ιx) (hI : I_eim.Nonempty)
    {ν : κy → ιy → ℝ} {α : κx ⊕ κy → ℝ}
    (hν : ∀ l, IsProbDist (ν l)) (hα : α ∈ paramSet κx κy) (φ_hat : ιx → ℝ) :
    |discreteCTransform C φ_hat ⬝ᵥ paramTarget ν α -
        fastEIMCTransformPairing q j_eim C I_eim hI ν α φ_hat| ≤
      ‖eimResidual q j_eim (discreteCTransform C φ_hat)‖ +
        (∑ ℓ : Fin M_eim, ‖q ℓ‖ * ∑ l : Fin M_eim, |(eimSystemMatrix q j_eim)⁻¹ ℓ l|) *
          ‖(fastDiscreteCTransform C I_eim hI φ_hat - discreteCTransform C φ_hat) ∘ j_eim‖ := by
  have h1 := abs_cTransform_pairing_sub_fastEIM_le_residual q j_eim C I_eim hI hν hα φ_hat
  rw [eimInterpolant_def] at h1
  have h2 := norm_eimInterpolantFromVals_le q j_eim
    ((fastDiscreteCTransform C I_eim hI φ_hat - discreteCTransform C φ_hat) ∘ j_eim)
  linarith

end EIMPairing
end FastEIM

/-! ### 3. Continuity-Based A Posteriori Error Estimation -/

section ContinuityEstimator
open scoped Matrix.Norms.Elementwise

section PointEst
variable {ιx ιy : Type*} [Fintype ιx] [Fintype ιy]

/-- Quantitative Lipschitz constant
$\|\mathbf{C}\|_\infty (2 \max(K_x, K_y) + 3 \min(K_x, K_y))$ governing the parameter dependence of
the high-fidelity optimal transport value on $\mathcal{A}$. -/
def continuityLipConst (C : Matrix ιx ιy ℝ) (κx κy : Type*) [Fintype κx] [Fintype κy] : ℝ :=
  ‖C‖ * (2 * (max (Fintype.card κx) (Fintype.card κy) : ℝ) +
    3 * (min (Fintype.card κx) (Fintype.card κy) : ℝ))
theorem continuityLipConst_def (C : Matrix ιx ιy ℝ) (κx κy : Type*) [Fintype κx] [Fintype κy] :
    continuityLipConst C κx κy =
      ‖C‖ * (2 * (max (Fintype.card κx) (Fintype.card κy) : ℝ) +
        3 * (min (Fintype.card κx) (Fintype.card κy) : ℝ)) := rfl

/-- Nonnegativity of `continuityLipConst`. -/
theorem continuityLipConst_nonneg (C : Matrix ιx ιy ℝ) (κx κy : Type*) [Fintype κx] [Fintype κy] :
    0 ≤ continuityLipConst C κx κy := by rw [continuityLipConst_def]; positivity

/-- Transpose symmetry of `continuityLipConst`. -/
theorem continuityLipConst_transpose (C : Matrix ιx ιy ℝ) (κx κy : Type*)
    [Fintype κx] [Fintype κy] :
    continuityLipConst Cᵀ κy κx = continuityLipConst C κx κy := by
  rw [continuityLipConst_def, continuityLipConst_def, Matrix.norm_transpose, max_comm, min_comm]

/-- Pointwise continuity-based error estimator
$|I(\boldsymbol{\alpha}') - I_R(\boldsymbol{\alpha})| +
L_{\mathbf{C}, K_x, K_y} \|\boldsymbol{\alpha} - \boldsymbol{\alpha}'\|_\infty$ anchored at `α'`. -/
def continuityPointErrorEst (C : Matrix ιx ιy ℝ) (κx κy : Type*) [Fintype κx] [Fintype κy]
    (hf_α' ir_α : ℝ) (α α' : κx ⊕ κy → ℝ) : ℝ :=
  |hf_α' - ir_α| + continuityLipConst C κx κy * ‖α - α'‖
theorem continuityPointErrorEst_def (C : Matrix ιx ιy ℝ) (κx κy : Type*) [Fintype κx] [Fintype κy]
    (hf_α' ir_α : ℝ) (α α' : κx ⊕ κy → ℝ) :
    continuityPointErrorEst C κx κy hf_α' ir_α α α' =
      |hf_α' - ir_α| + continuityLipConst C κx κy * ‖α - α'‖ := rfl

/-- Nonnegativity of `continuityPointErrorEst`. -/
theorem continuityPointErrorEst_nonneg (C : Matrix ιx ιy ℝ) (κx κy : Type*)
    [Fintype κx] [Fintype κy] (hf_α' ir_α : ℝ) (α α' : κx ⊕ κy → ℝ) :
    0 ≤ continuityPointErrorEst C κx κy hf_α' ir_α α α' :=
  add_nonneg (abs_nonneg _) (mul_nonneg (continuityLipConst_nonneg C κx κy) (norm_nonneg _))

@[simp, grind =] theorem continuityPointErrorEst_self (C : Matrix ιx ιy ℝ) (κx κy : Type*)
    [Fintype κx] [Fintype κy] (hf_α ir_α : ℝ) (α : κx ⊕ κy → ℝ) :
    continuityPointErrorEst C κx κy hf_α ir_α α α = |hf_α - ir_α| := by
  rw [continuityPointErrorEst_def, sub_self, norm_zero, mul_zero, add_zero]

end PointEst

section TrainEst
variable {κx κy ιx ιy : Type*} [Fintype κx] [Fintype κy] [Fintype ιx] [Fintype ιy]

/-- Triangle-inequality decomposition $|I(\boldsymbol{\alpha}) - I_R| \le
|I(\boldsymbol{\alpha}) - I(\boldsymbol{\alpha}')| + |I(\boldsymbol{\alpha}') - I_R|$ with respect
to any reference parameter `α'`. -/
theorem abs_hfPrimalVal_sub_le_triangle (C : Matrix ιx ιy ℝ)
    (μ : κx → ιx → ℝ) (ν : κy → ιy → ℝ) (α α' : κx ⊕ κy → ℝ) (ir_α : ℝ) :
    |hfPrimalVal C μ ν α - ir_α| ≤
      |hfPrimalVal C μ ν α - hfPrimalVal C μ ν α'| + |hfPrimalVal C μ ν α' - ir_α| :=
  abs_sub_le (hfPrimalVal C μ ν α) (hfPrimalVal C μ ν α') ir_α

/-- Triangle-inequality decomposition specialized to `reducedPrimalVal`. -/
theorem abs_hfPrimalVal_sub_reducedPrimalVal_le_triangle {νu νv ρ : Type*} [Fintype ρ]
    [DecidableEq ιx] [DecidableEq ιy]
    (C : Matrix ιx ιy ℝ) (U : Matrix ιx νu ℝ) (V : Matrix ιy νv ℝ) (W : Matrix (ιy × ιx) ρ ℝ)
    (μ : κx → ιx → ℝ) (ν : κy → ιy → ℝ) (α α' : κx ⊕ κy → ℝ) :
    |hfPrimalVal C μ ν α - reducedPrimalVal C U V W μ ν α| ≤
      |hfPrimalVal C μ ν α - hfPrimalVal C μ ν α'| +
        |hfPrimalVal C μ ν α' - reducedPrimalVal C U V W μ ν α| :=
  abs_hfPrimalVal_sub_le_triangle C μ ν α α' (reducedPrimalVal C U V W μ ν α)

/-- Pointwise continuity-based a posteriori upper bound on $|I(\boldsymbol{\alpha}) - I_R|$ for any
`α, α' ∈ paramSet κx κy` and any scalar approximation `ir_α`. -/
theorem abs_hfPrimalVal_sub_le_continuityPointErrorEst (C : Matrix ιx ιy ℝ)
    {μ : κx → ιx → ℝ} {ν : κy → ιy → ℝ}
    (hμ : ∀ k, IsProbDist (μ k)) (hν : ∀ l, IsProbDist (ν l))
    {α α' : κx ⊕ κy → ℝ} (hα : α ∈ paramSet κx κy) (hα' : α' ∈ paramSet κx κy) (ir_α : ℝ) :
    |hfPrimalVal C μ ν α - ir_α| ≤
      continuityPointErrorEst C κx κy (hfPrimalVal C μ ν α') ir_α α α' := by
  have htri := abs_hfPrimalVal_sub_le_triangle C μ ν α α' ir_α
  have hlip := abs_hfPrimalVal_sub_le C hμ hν hα hα'
  rw [continuityPointErrorEst_def, continuityLipConst_def]; linarith

/-- Pointwise continuity-based a posteriori upper bound on
$|I(\boldsymbol{\alpha}) - I_R(\boldsymbol{\alpha})|$ for all `α, α' ∈ paramSet κx κy`. -/
theorem abs_hfPrimalVal_sub_reducedPrimalVal_le_continuityPointErrorEst {νu νv ρ : Type*}
    [Fintype ρ] [DecidableEq ιx] [DecidableEq ιy]
    (C : Matrix ιx ιy ℝ) (U : Matrix ιx νu ℝ) (V : Matrix ιy νv ℝ) (W : Matrix (ιy × ιx) ρ ℝ)
    {μ : κx → ιx → ℝ} {ν : κy → ιy → ℝ}
    (hμ : ∀ k, IsProbDist (μ k)) (hν : ∀ l, IsProbDist (ν l))
    {α α' : κx ⊕ κy → ℝ} (hα : α ∈ paramSet κx κy) (hα' : α' ∈ paramSet κx κy) :
    |hfPrimalVal C μ ν α - reducedPrimalVal C U V W μ ν α| ≤
      continuityPointErrorEst C κx κy (hfPrimalVal C μ ν α')
        (reducedPrimalVal C U V W μ ν α) α α' :=
  abs_hfPrimalVal_sub_le_continuityPointErrorEst C hμ hν hα hα' (reducedPrimalVal C U V W μ ν α)

/-- Finite-training-set continuity error estimator minimizing `continuityPointErrorEst` over a
nonempty finite set `A_train` of precomputed training parameters. -/
def continuityTrainErrorEst (C : Matrix ιx ιy ℝ) (μ : κx → ιx → ℝ) (ν : κy → ιy → ℝ)
    (A_train : Finset (κx ⊕ κy → ℝ)) (hA : A_train.Nonempty) (ir_α : ℝ)
    (α : κx ⊕ κy → ℝ) : ℝ :=
  A_train.inf' hA (fun α' ↦ continuityPointErrorEst C κx κy (hfPrimalVal C μ ν α') ir_α α α')
theorem continuityTrainErrorEst_def (C : Matrix ιx ιy ℝ) (μ : κx → ιx → ℝ) (ν : κy → ιy → ℝ)
    (A_train : Finset (κx ⊕ κy → ℝ)) (hA : A_train.Nonempty) (ir_α : ℝ)
    (α : κx ⊕ κy → ℝ) :
    continuityTrainErrorEst C μ ν A_train hA ir_α α =
      A_train.inf' hA
        (fun α' ↦ continuityPointErrorEst C κx κy (hfPrimalVal C μ ν α') ir_α α α') := rfl

/-- `continuityTrainErrorEst` is bounded above by `continuityPointErrorEst` at every training
parameter `α' ∈ A_train`. -/
theorem continuityTrainErrorEst_le_of_mem (C : Matrix ιx ιy ℝ)
    (μ : κx → ιx → ℝ) (ν : κy → ιy → ℝ)
    {A_train : Finset (κx ⊕ κy → ℝ)} (hA : A_train.Nonempty) (ir_α : ℝ)
    (α : κx ⊕ κy → ℝ) {α' : κx ⊕ κy → ℝ} (hmem : α' ∈ A_train) :
    continuityTrainErrorEst C μ ν A_train hA ir_α α ≤
      continuityPointErrorEst C κx κy (hfPrimalVal C μ ν α') ir_α α α' :=
  Finset.inf'_le (fun α'' ↦ continuityPointErrorEst C κx κy (hfPrimalVal C μ ν α'') ir_α α α'')
    hmem

/-- Nonnegativity of `continuityTrainErrorEst`. -/
theorem continuityTrainErrorEst_nonneg (C : Matrix ιx ιy ℝ)
    (μ : κx → ιx → ℝ) (ν : κy → ιy → ℝ)
    (A_train : Finset (κx ⊕ κy → ℝ)) (hA : A_train.Nonempty) (ir_α : ℝ)
    (α : κx ⊕ κy → ℝ) :
    0 ≤ continuityTrainErrorEst C μ ν A_train hA ir_α α :=
  Finset.le_inf' hA _ fun α' _ ↦ continuityPointErrorEst_nonneg C κx κy _ ir_α α α'

/-- Attainment of `continuityTrainErrorEst` at an optimal training parameter `α' ∈ A_train`. -/
theorem exists_mem_eq_continuityTrainErrorEst (C : Matrix ιx ιy ℝ)
    (μ : κx → ιx → ℝ) (ν : κy → ιy → ℝ)
    (A_train : Finset (κx ⊕ κy → ℝ)) (hA : A_train.Nonempty) (ir_α : ℝ)
    (α : κx ⊕ κy → ℝ) :
    ∃ α' ∈ A_train,
      continuityPointErrorEst C κx κy (hfPrimalVal C μ ν α') ir_α α α' =
        continuityTrainErrorEst C μ ν A_train hA ir_α α := by
  obtain ⟨α', hmem, heq⟩ := Finset.exists_mem_eq_inf' hA
    (fun α'' ↦ continuityPointErrorEst C κx κy (hfPrimalVal C μ ν α'') ir_α α α'')
  exact ⟨α', hmem, heq.symm⟩

/-- Existence of a nearest-neighbor training parameter `α' ∈ A_train` minimizing `‖α - α'‖`, whose
pointwise continuity estimator upper-bounds `continuityTrainErrorEst`. -/
theorem exists_mem_argmin_continuityTrain_norm (C : Matrix ιx ιy ℝ)
    (μ : κx → ιx → ℝ) (ν : κy → ιy → ℝ)
    (A_train : Finset (κx ⊕ κy → ℝ)) (hA : A_train.Nonempty) (ir_α : ℝ)
    (α : κx ⊕ κy → ℝ) :
    ∃ α' ∈ A_train, (∀ α'' ∈ A_train, ‖α - α'‖ ≤ ‖α - α''‖) ∧
      continuityTrainErrorEst C μ ν A_train hA ir_α α ≤
        continuityPointErrorEst C κx κy (hfPrimalVal C μ ν α') ir_α α α' := by
  obtain ⟨α', hmem, hmin⟩ := Finset.exists_min_image A_train (fun α'' ↦ ‖α - α''‖) hA
  exact ⟨α', hmem, hmin, continuityTrainErrorEst_le_of_mem C μ ν hA ir_α α hmem⟩

/-- Certified finite-training-set continuity bound $|I(\boldsymbol{\alpha}) - I_R| \le
\text{continuityTrainErrorEst}$ whenever `A_train ⊆ paramSet κx κy` and `α ∈ paramSet κx κy`. -/
theorem abs_hfPrimalVal_sub_le_continuityTrainErrorEst (C : Matrix ιx ιy ℝ)
    {μ : κx → ιx → ℝ} {ν : κy → ιy → ℝ}
    (hμ : ∀ k, IsProbDist (μ k)) (hν : ∀ l, IsProbDist (ν l))
    {A_train : Finset (κx ⊕ κy → ℝ)} (hA : A_train.Nonempty)
    (hA_sub : (↑A_train : Set (κx ⊕ κy → ℝ)) ⊆ paramSet κx κy)
    {α : κx ⊕ κy → ℝ} (hα : α ∈ paramSet κx κy) (ir_α : ℝ) :
    |hfPrimalVal C μ ν α - ir_α| ≤ continuityTrainErrorEst C μ ν A_train hA ir_α α :=
  Finset.le_inf' hA _ fun _ hmem ↦
    abs_hfPrimalVal_sub_le_continuityPointErrorEst C hμ hν hα (hA_sub hmem) ir_α

/-- Certified finite-training-set continuity bound
$|I(\boldsymbol{\alpha}) - I_R(\boldsymbol{\alpha})| \le \text{continuityTrainErrorEst}$ for
`reducedPrimalVal` whenever `A_train ⊆ paramSet κx κy` and `α ∈ paramSet κx κy`. -/
theorem abs_hfPrimalVal_sub_reducedPrimalVal_le_continuityTrainErrorEst {νu νv ρ : Type*}
    [Fintype ρ] [DecidableEq ιx] [DecidableEq ιy]
    (C : Matrix ιx ιy ℝ) (U : Matrix ιx νu ℝ) (V : Matrix ιy νv ℝ) (W : Matrix (ιy × ιx) ρ ℝ)
    {μ : κx → ιx → ℝ} {ν : κy → ιy → ℝ}
    (hμ : ∀ k, IsProbDist (μ k)) (hν : ∀ l, IsProbDist (ν l))
    {A_train : Finset (κx ⊕ κy → ℝ)} (hA : A_train.Nonempty)
    (hA_sub : (↑A_train : Set (κx ⊕ κy → ℝ)) ⊆ paramSet κx κy)
    {α : κx ⊕ κy → ℝ} (hα : α ∈ paramSet κx κy) :
    |hfPrimalVal C μ ν α - reducedPrimalVal C U V W μ ν α| ≤
      continuityTrainErrorEst C μ ν A_train hA (reducedPrimalVal C U V W μ ν α) α :=
  abs_hfPrimalVal_sub_le_continuityTrainErrorEst C hμ hν hA hA_sub hα
    (reducedPrimalVal C U V W μ ν α)

/-- Exact zero-error recovery at a training parameter: if `α ∈ A_train` and `ir_α = hfPrimalVal`,
then `continuityTrainErrorEst` vanishes. -/
theorem continuityTrainErrorEst_eq_zero_of_mem_of_eq (C : Matrix ιx ιy ℝ)
    (μ : κx → ιx → ℝ) (ν : κy → ιy → ℝ)
    {A_train : Finset (κx ⊕ κy → ℝ)} (hA : A_train.Nonempty)
    {ir_α : ℝ} {α : κx ⊕ κy → ℝ} (hmem : α ∈ A_train) (heq : ir_α = hfPrimalVal C μ ν α) :
    continuityTrainErrorEst C μ ν A_train hA ir_α α = 0 := by
  refine le_antisymm ?_ (continuityTrainErrorEst_nonneg C μ ν A_train hA ir_α α)
  refine (continuityTrainErrorEst_le_of_mem C μ ν hA ir_α α hmem).trans_eq ?_
  rw [continuityPointErrorEst_self, heq, sub_self, abs_zero]

/-- Exact zero-error recovery for `reducedPrimalVal` at any training parameter `α ∈ A_train` where
`reducedPrimalVal = hfPrimalVal`. -/
theorem continuityTrainErrorEst_reducedPrimalVal_eq_zero {νu νv ρ : Type*}
    [Fintype ρ] [DecidableEq ιx] [DecidableEq ιy]
    (C : Matrix ιx ιy ℝ) (U : Matrix ιx νu ℝ) (V : Matrix ιy νv ℝ) (W : Matrix (ιy × ιx) ρ ℝ)
    (μ : κx → ιx → ℝ) (ν : κy → ιy → ℝ)
    {A_train : Finset (κx ⊕ κy → ℝ)} (hA : A_train.Nonempty)
    {α : κx ⊕ κy → ℝ} (hmem : α ∈ A_train)
    (heq : reducedPrimalVal C U V W μ ν α = hfPrimalVal C μ ν α) :
    continuityTrainErrorEst C μ ν A_train hA (reducedPrimalVal C U V W μ ν α) α = 0 :=
  continuityTrainErrorEst_eq_zero_of_mem_of_eq C μ ν hA hmem heq

end TrainEst
end ContinuityEstimator

end Papers.arxiv_2604_09325
