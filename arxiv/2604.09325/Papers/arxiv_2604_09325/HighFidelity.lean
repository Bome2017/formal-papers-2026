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

public import PaperLib.Optimization.LinearProgramming.RobustDuality
public import PaperLib.Optimization.LinearProgramming.StrongDuality
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Analysis.Matrix.Normed
public import TauCeti.MeasureTheory.OptimalTransport.Finite.Duality

/-!
# Parametrized High-Fidelity Discrete Optimal Transport and Parameter Regularity

Formalization of Notations and Section 2 (High-fidelity Optimal Transport Problem) of
Elise Bonnet-Weill, Virginie Ehrlacher, and Luca Nenna, *A reduced-order model for parametrized
Optimal Transport problems* (`arXiv:2604.09325v1`).

## Main declarations (in `namespace Papers.arxiv_2604_09325`)

- `frobeniusInner`, `norm_vecCol`, `l1Norm`,
  `abs_dotProduct_le_norm_mul_l1Norm`, `l1Norm_eq_piLp_norm`,
  `l1Norm_eq_one_of_isProbDist`.
- `paramSet`, `paramX`, `paramY`, `paramSource`, `paramTarget`,
  `paramMarginals`, `isProbDist_paramSource`, `isProbDist_paramTarget`.
- `IsMatrixTransportPlan`, `indepPlan`,
  `IsMatrixTransportPlan.toTransportMatrix`, `onesRow`,
  `onesCol`, `otRowSumBlock`, `otColSumBlock`,
  `otConstraintMatrix`, `literalEq3UpperBlock`,
  `literalEq3LowerBlock`, `literalEq3Matrix`,
  `erratum_eq_A_kronecker_counterexample`.
- `IsHFPrimalFeasible`, `IsHFPrimalOptimal`,
  `IsHFDualFeasible`, `IsHFDualOptimal`,
  `hfPrimalVal`, `hfDualVal`, `hf_weak_duality`,
  `exists_isHFPrimalOptimal_and_isHFDualOptimal`,
  `hfPrimalVal_eq_hfDualVal`.
- `abs_hfDualVal_sub_le_of_isHFDualOptimal`,
  `abs_hfPrimalVal_sub_le_of_isHFDualOptimal`,
  `l1Norm_paramSource_sub_le`, `l1Norm_paramTarget_sub_le`,
  `discreteCTransform`, `discreteBarCTransform`,
  `abs_discreteCTransform_sub_le`,
  `abs_discreteBarCTransform_sub_le`,
  `exists_isHFDualOptimal_bounds`,
  `exists_isHFDualOptimal_symm_bounds`, `abs_hfDualVal_sub_le`,
  `abs_hfPrimalVal_sub_le`, `continuousOn_hfDualVal`,
  `continuousOn_hfPrimalVal`.

## Source correspondence

Compiled source `main.tex` (`arXiv:2604.09325v1`):
- Notations (lines 32–48): `frobeniusInner`, `norm_vecCol`, `l1Norm`,
  `abs_dotProduct_le_norm_mul_l1Norm`, `l1Norm_eq_piLp_norm`.
- Section 2.1 (lines 118–136): `ProbabilityTheory.IsProbDist`, `paramSet`,
  `paramX`, `paramY`, `paramSource`,
  `paramTarget`, `paramMarginals`.
- `\label{eq: primal matrix}`: `IsMatrixTransportPlan`,
  `indepPlan`, and bridges to `TauCeti.RealPlans` and `TauCeti.TransportMatrix`.
- `\label{eq: A}`: `onesRow`, `onesCol`,
  `otRowSumBlock`, `otColSumBlock`,
  `otConstraintMatrix`,
  `isPrimalFeasible_otConstraintMatrix_vecCol_iff`,
  `isDualFeasible_otConstraintMatrix_sumElim_iff`,
  `erratum_eq_A_kronecker_counterexample`.
- `\label{eq: primal}`, `\label{eq: dual}`: `IsHFPrimalFeasible`,
  `IsHFPrimalOptimal`, `IsHFDualFeasible`,
  `IsHFDualOptimal`, `hfPrimalVal`, `hfDualVal`,
  `hfPrimalVal_eq_hfDualVal`.
- `\label{prop: alpha dependency - bound with potentials}`:
  `abs_hfDualVal_sub_le_of_isHFDualOptimal`,
  `abs_hfPrimalVal_sub_le_of_isHFDualOptimal`.
- `\label{lemma: bound on the marginals}`: `l1Norm_paramSource_sub_le`,
  `l1Norm_paramTarget_sub_le`.
- `\label{def: $c$-transform}`: `discreteCTransform`,
  `discreteBarCTransform`.
- `\label{lemma: $c$-transform continuity}`, `\label{rmk : bar $c$-transform continuity}`:
  `abs_discreteCTransform_sub_le`,
  `abs_discreteBarCTransform_sub_le`.
- `\label{cor: bound on potential}`, `\label{rmk: bound on potential}`:
  `exists_isHFDualOptimal_bounds`,
  `exists_isHFDualOptimal_symm_bounds`.
- `\label{prop: contiuity with respect to alpha}`: `abs_hfDualVal_sub_le`,
  `abs_hfPrimalVal_sub_le`, `continuousOn_hfDualVal`,
  `continuousOn_hfPrimalVal`.

## Formalization Notes

1. Equation `\label{eq: A}` (Section 2.1 of `arXiv:2604.09325v1`): the displayed matrix
   $\mathbf{A} = (\mathbb{1}_{\mathcal{N}_x}^T \otimes \mathbf{Id}_{\mathcal{N}_y};\,
   \mathbf{Id}_{\mathcal{N}_x} \otimes \mathbb{1}_{\mathcal{N}_y}^T)$ has block heights
   $(\mathcal{N}_y, \mathcal{N}_x)$, whereas column-stacking $\mathbf{\Pi} \in
   \mathbb{R}^{\mathcal{N}_x \times \mathcal{N}_y}$ with RHS
   $(\boldsymbol{\mu}(\boldsymbol{\alpha}), \boldsymbol{\nu}(\boldsymbol{\alpha})) \in
   \mathbb{R}^{\mathcal{N}_x + \mathcal{N}_y}$ requires
   $(\mathbb{1}_{\mathcal{N}_y}^T \otimes \mathbf{Id}_{\mathcal{N}_x};\,
   \mathbf{Id}_{\mathcal{N}_y} \otimes \mathbb{1}_{\mathcal{N}_x}^T)$
   (`otConstraintMatrix`). See
   `erratum_eq_A_kronecker_counterexample` at
   $\mathcal{N}_x = 2, \mathcal{N}_y = 3$.
2. Minor typographical notes in Section 2.2 of `arXiv:2604.09325v1`:
   Remark `\label{rmk : bar $c$-transform continuity}` writes $\psi^c$ for $\psi^{\bar{c}}$;
   the proof of Corollary `\label{cor: bound on potential}` calls $\varphi_*(\boldsymbol{\alpha})^c$
   the $\bar{c}$-transform of $\varphi_*(\boldsymbol{\alpha})$; and
   Proposition `\label{prop: contiuity with respect to alpha}` writes $\min(K_x + K_y)$ for
   $\min(K_x, K_y)$ with its proof ending mid-sentence.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal Kronecker Matrix NNReal

namespace Papers.arxiv_2604_09325

open ProbabilityTheory (IsProbDist isProbDist_def isProbDist_iff isProbDist_pi_single)

/-! ### 1. Matrix Frobenius inner product, $\ell_1$, and $\ell_\infty$ norms -/

section FrobeniusInner
variable {m n : Type*} [Fintype m] [Fintype n]

/-- The Frobenius scalar product $\langle B, E \rangle = \sum_{i,j} B_{i,j} E_{i,j}$. -/
def frobeniusInner (B E : Matrix m n ℝ) : ℝ := ∑ i, ∑ j, B i j * E i j

theorem frobeniusInner_def (B E : Matrix m n ℝ) :
    frobeniusInner B E = ∑ i, ∑ j, B i j * E i j := rfl
/-- Symmetry of the Frobenius scalar product. -/
theorem frobeniusInner_comm (B E : Matrix m n ℝ) : frobeniusInner B E = frobeniusInner E B := by
  simp only [frobeniusInner_def, mul_comm]
/-- Left additivity of the Frobenius scalar product. -/
theorem frobeniusInner_add_left (B₁ B₂ E : Matrix m n ℝ) :
    frobeniusInner (B₁ + B₂) E = frobeniusInner B₁ E + frobeniusInner B₂ E := by
  simp [frobeniusInner_def, add_mul, Finset.sum_add_distrib]
/-- Left scalar homogeneity of the Frobenius scalar product. -/
theorem frobeniusInner_smul_left (r : ℝ) (B E : Matrix m n ℝ) :
    frobeniusInner (r • B) E = r * frobeniusInner B E := by
  simp [frobeniusInner_def, mul_assoc, ← Finset.mul_sum]
/-- Nonnegativity of the Frobenius scalar product for entrywise nonnegative matrices. -/
theorem frobeniusInner_nonneg_of_nonneg {B E : Matrix m n ℝ}
    (hB : ∀ i j, 0 ≤ B i j) (hE : ∀ i j, 0 ≤ E i j) : 0 ≤ frobeniusInner B E :=
  Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg (hB i j) (hE i j)
/-- The Frobenius scalar product equals the trace `(Bᵀ * E).trace`. -/
theorem frobeniusInner_eq_trace_transpose_mul (B E : Matrix m n ℝ) :
    frobeniusInner B E = (Bᵀ * E).trace := by
  rw [frobeniusInner_def, Matrix.trace, Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [Matrix.diag_apply, Matrix.mul_apply]; simp only [Matrix.transpose_apply]
/-- The Frobenius scalar product equals the dot product of column-major vectorizations. -/
theorem frobeniusInner_eq_vecCol_dotProduct (B E : Matrix m n ℝ) :
    frobeniusInner B E = Matrix.vecCol B ⬝ᵥ Matrix.vecCol E := by
  rw [frobeniusInner_def, dotProduct, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [Matrix.vecCol_apply]

end FrobeniusInner

section NormVecCol
open scoped Matrix.Norms.Elementwise

/-- The $\ell_\infty$ norm of `Matrix.vecCol C` equals the entrywise $\ell_\infty$ norm of `C`. -/
theorem norm_vecCol {ιx ιy : Type*} [Fintype ιx] [Fintype ιy] (C : Matrix ιx ιy ℝ) :
    ‖Matrix.vecCol C‖ = ‖C‖ := by
  refine le_antisymm ?_ ?_
  · rw [pi_norm_le_iff_of_nonneg (norm_nonneg C)]
    intro p; rw [Matrix.vecCol_apply]; exact Matrix.norm_apply_le_norm C
  · rw [Matrix.norm_le_iff (norm_nonneg (Matrix.vecCol C))]
    intro i j; simpa only [Matrix.vecCol_apply] using norm_le_pi_norm (Matrix.vecCol C) (j, i)

end NormVecCol


section L1Norm
variable {ι : Type*} [Fintype ι]

/-- The $\ell_1$ norm $\|\mathbf{w}\|_1 = \sum_i |w_i|$ on a finite real vector space. -/
def l1Norm (w : ι → ℝ) : ℝ := ∑ i, |w i|

theorem l1Norm_def (w : ι → ℝ) : l1Norm w = ∑ i, |w i| := rfl
@[simp] theorem l1Norm_zero : l1Norm (0 : ι → ℝ) = 0 := by simp [l1Norm_def]
@[simp] theorem l1Norm_neg (w : ι → ℝ) : l1Norm (-w) = l1Norm w := by simp [l1Norm_def]
@[simp] theorem l1Norm_smul (c : ℝ) (w : ι → ℝ) : l1Norm (c • w) = |c| * l1Norm w := by
  simp only [l1Norm_def, Pi.smul_apply, smul_eq_mul, abs_mul, ← Finset.mul_sum]
@[simp] theorem l1Norm_nonneg (w : ι → ℝ) : 0 ≤ l1Norm w := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
/-- Triangle inequality for the $\ell_1$ norm. -/
theorem l1Norm_add_le (u w : ι → ℝ) : l1Norm (u + w) ≤ l1Norm u + l1Norm w := by
  simp only [l1Norm_def, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ abs_add_le (u i) (w i)
/-- Triangle inequality for a finite sum in the $\ell_1$ norm. -/
theorem l1Norm_sum_le {κ : Type*} (s : Finset κ) (f : κ → ι → ℝ) :
    l1Norm (∑ k ∈ s, f k) ≤ ∑ k ∈ s, l1Norm (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (l1Norm_add_le _ _).trans (add_le_add_right ih _)
/-- Dual $\ell_\infty$–$\ell_1$ Hölder bound `|u ⬝ᵥ w| ≤ ‖u‖ * l1Norm w`. -/
theorem abs_dotProduct_le_norm_mul_l1Norm (u w : ι → ℝ) : |u ⬝ᵥ w| ≤ ‖u‖ * l1Norm w := by
  calc
    |u ⬝ᵥ w| = |∑ i, u i * w i| := rfl
    _ ≤ ∑ i, |u i * w i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, |u i| * |w i| := by simp only [abs_mul]
    _ ≤ ∑ i, ‖u‖ * |w i| := Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
      (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm u i) (abs_nonneg _)
    _ = ‖u‖ * l1Norm w := by rw [← Finset.mul_sum, l1Norm_def]
/-- Bridge identifying `l1Norm` with the `PiLp 1` norm. -/
theorem l1Norm_eq_piLp_norm (w : ι → ℝ) : l1Norm w = ‖WithLp.toLp 1 w‖ := by
  rw [PiLp.norm_eq_of_L1]; simp [l1Norm_def, Real.norm_eq_abs]

end L1Norm

/-! ### 2. Probability vectors, parameter domain, and parametrized marginals -/

section ProbDistL1
variable {ι : Type*} [Fintype ι]

/-- Every finite probability distribution has $\ell_1$ norm equal to `1`. -/
theorem l1Norm_eq_one_of_isProbDist {p : ι → ℝ} (hp : IsProbDist p) : l1Norm p = 1 := by
  rw [l1Norm_def]; simp_rw [abs_of_nonneg (hp.nonneg _)]; exact hp.sum_eq_one

end ProbDistL1

section ParamSet
/-- Source component $\boldsymbol{\alpha}^x$ of a parameter $\boldsymbol{\alpha}$. -/
def paramX {κx κy : Type*} (α : κx ⊕ κy → ℝ) : κx → ℝ := fun k ↦ α (.inl k)
/-- Target component $\boldsymbol{\alpha}^y$ of a parameter $\boldsymbol{\alpha}$. -/
def paramY {κx κy : Type*} (α : κx ⊕ κy → ℝ) : κy → ℝ := fun l ↦ α (.inr l)

theorem paramX_def {κx κy : Type*} (α : κx ⊕ κy → ℝ) : paramX α = fun k ↦ α (.inl k) := rfl
@[simp, grind =] theorem paramX_apply {κx κy : Type*} (α : κx ⊕ κy → ℝ) (k : κx) :
    paramX α k = α (.inl k) := rfl
theorem paramY_def {κx κy : Type*} (α : κx ⊕ κy → ℝ) : paramY α = fun l ↦ α (.inr l) := rfl
@[simp, grind =] theorem paramY_apply {κx κy : Type*} (α : κx ⊕ κy → ℝ) (l : κy) :
    paramY α l = α (.inr l) := rfl

variable (κx κy : Type*) [Fintype κx] [Fintype κy]
/-- The parameter simplex $\mathcal{A}$ of nonnegative vectors
$\boldsymbol{\alpha} = (\boldsymbol{\alpha}^x, \boldsymbol{\alpha}^y)$ with unit block sums. -/
def paramSet : Set (κx ⊕ κy → ℝ) :=
  {α | (∀ s, 0 ≤ α s) ∧ (∑ k : κx, α (.inl k) = 1) ∧ (∑ l : κy, α (.inr l) = 1)}
theorem paramSet_def : paramSet κx κy =
    {α | (∀ s, 0 ≤ α s) ∧ (∑ k : κx, α (.inl k) = 1) ∧ (∑ l : κy, α (.inr l) = 1)} := rfl

variable {κx κy}
@[simp, grind =] theorem mem_paramSet_iff {α : κx ⊕ κy → ℝ} :
    α ∈ paramSet κx κy ↔
      (∀ s, 0 ≤ α s) ∧ (∑ k : κx, α (.inl k) = 1) ∧ (∑ l : κy, α (.inr l) = 1) := Iff.rfl
/-- The source component of any parameter in `paramSet κx κy` is a probability distribution. -/
theorem isProbDist_paramX {α : κx ⊕ κy → ℝ} (hα : α ∈ paramSet κx κy) : IsProbDist (paramX α) :=
  isProbDist_iff.mpr ⟨fun k ↦ hα.1 (.inl k), hα.2.1⟩
/-- The target component of any parameter in `paramSet κx κy` is a probability distribution. -/
theorem isProbDist_paramY {α : κx ⊕ κy → ℝ} (hα : α ∈ paramSet κx κy) : IsProbDist (paramY α) :=
  isProbDist_iff.mpr ⟨fun l ↦ hα.1 (.inr l), hα.2.2⟩
/-- Membership in `paramSet κx κy` is equivalent to both components satisfying `IsProbDist`. -/
theorem mem_paramSet_iff_isProbDist {α : κx ⊕ κy → ℝ} :
    α ∈ paramSet κx κy ↔ IsProbDist (paramX α) ∧ IsProbDist (paramY α) := by
  refine ⟨fun hα ↦ ⟨isProbDist_paramX hα, isProbDist_paramY hα⟩, fun ⟨hx, hy⟩ ↦ ?_⟩
  refine ⟨fun s ↦ ?_, hx.sum_eq_one, hy.sum_eq_one⟩
  cases s with | inl k => exact hx.nonneg k | inr l => exact hy.nonneg l
/-- `Sum.elim αx αy` belongs to `paramSet κx κy` iff `αx` and `αy` satisfy `IsProbDist`. -/
theorem sumElim_mem_paramSet_iff {αx : κx → ℝ} {αy : κy → ℝ} :
    Sum.elim αx αy ∈ paramSet κx κy ↔ IsProbDist αx ∧ IsProbDist αy := by
  rw [mem_paramSet_iff_isProbDist]; rfl

end ParamSet

section ParamSource
variable {κx κy ιx : Type*} [Fintype κx]
/-- Parametrized source measure $\boldsymbol{\mu}(\boldsymbol{\alpha})$. -/
def paramSource (μ : κx → ιx → ℝ) (α : κx ⊕ κy → ℝ) : ιx → ℝ :=
  fun i ↦ ∑ k : κx, α (.inl k) * μ k i
theorem paramSource_def (μ : κx → ιx → ℝ) (α : κx ⊕ κy → ℝ) :
    paramSource μ α = fun i ↦ ∑ k : κx, α (.inl k) * μ k i := rfl
@[simp, grind =] theorem paramSource_apply (μ : κx → ιx → ℝ) (α : κx ⊕ κy → ℝ) (i : ιx) :
    paramSource μ α i = ∑ k : κx, α (.inl k) * μ k i := rfl
@[simp] theorem paramSource_zero (μ : κx → ιx → ℝ) :
    paramSource μ (0 : κx ⊕ κy → ℝ) = 0 := by ext i; simp
theorem paramSource_add (μ : κx → ιx → ℝ) (α β : κx ⊕ κy → ℝ) :
    paramSource μ (α + β) = paramSource μ α + paramSource μ β := by
  ext i; simp [add_mul, Finset.sum_add_distrib]
theorem paramSource_sub (μ : κx → ιx → ℝ) (α β : κx ⊕ κy → ℝ) :
    paramSource μ (α - β) = paramSource μ α - paramSource μ β := by
  ext i; simp [sub_mul, Finset.sum_sub_distrib]
theorem paramSource_smul (μ : κx → ιx → ℝ) (c : ℝ) (α : κx ⊕ κy → ℝ) :
    paramSource μ (c • α) = c • paramSource μ α := by
  ext i; simp [mul_assoc, ← Finset.mul_sum]
end ParamSource

section ParamTarget
variable {κx κy ιy : Type*} [Fintype κy]
/-- Parametrized target measure $\boldsymbol{\nu}(\boldsymbol{\alpha})$. -/
def paramTarget (ν : κy → ιy → ℝ) (α : κx ⊕ κy → ℝ) : ιy → ℝ :=
  fun j ↦ ∑ l : κy, α (.inr l) * ν l j
theorem paramTarget_def (ν : κy → ιy → ℝ) (α : κx ⊕ κy → ℝ) :
    paramTarget ν α = fun j ↦ ∑ l : κy, α (.inr l) * ν l j := rfl
@[simp, grind =] theorem paramTarget_apply (ν : κy → ιy → ℝ) (α : κx ⊕ κy → ℝ) (j : ιy) :
    paramTarget ν α j = ∑ l : κy, α (.inr l) * ν l j := rfl
@[simp] theorem paramTarget_zero (ν : κy → ιy → ℝ) :
    paramTarget ν (0 : κx ⊕ κy → ℝ) = 0 := by ext j; simp
theorem paramTarget_add (ν : κy → ιy → ℝ) (α β : κx ⊕ κy → ℝ) :
    paramTarget ν (α + β) = paramTarget ν α + paramTarget ν β := by
  ext j; simp [add_mul, Finset.sum_add_distrib]
theorem paramTarget_sub (ν : κy → ιy → ℝ) (α β : κx ⊕ κy → ℝ) :
    paramTarget ν (α - β) = paramTarget ν α - paramTarget ν β := by
  ext j; simp [sub_mul, Finset.sum_sub_distrib]
theorem paramTarget_smul (ν : κy → ιy → ℝ) (c : ℝ) (α : κx ⊕ κy → ℝ) :
    paramTarget ν (c • α) = c • paramTarget ν α := by
  ext j; simp [mul_assoc, ← Finset.mul_sum]
end ParamTarget

section ParamMarginals
variable {κx κy ιx ιy : Type*} [Fintype κx] [Fintype κy]
/-- Stacked marginal vector $(\boldsymbol{\mu}(\boldsymbol{\alpha}),
\boldsymbol{\nu}(\boldsymbol{\alpha}))$. -/
def paramMarginals (μ : κx → ιx → ℝ) (ν : κy → ιy → ℝ) (α : κx ⊕ κy → ℝ) : ιx ⊕ ιy → ℝ :=
  Sum.elim (paramSource μ α) (paramTarget ν α)
theorem paramMarginals_def (μ : κx → ιx → ℝ) (ν : κy → ιy → ℝ) (α : κx ⊕ κy → ℝ) :
    paramMarginals μ ν α = Sum.elim (paramSource μ α) (paramTarget ν α) := rfl
@[simp, grind =] theorem paramMarginals_apply_inl (μ : κx → ιx → ℝ) (ν : κy → ιy → ℝ)
    (α : κx ⊕ κy → ℝ) (i : ιx) : paramMarginals μ ν α (.inl i) = paramSource μ α i := rfl
@[simp, grind =] theorem paramMarginals_apply_inr (μ : κx → ιx → ℝ) (ν : κy → ιy → ℝ)
    (α : κx ⊕ κy → ℝ) (j : ιy) : paramMarginals μ ν α (.inr j) = paramTarget ν α j := rfl
@[simp] theorem paramMarginals_zero (μ : κx → ιx → ℝ) (ν : κy → ιy → ℝ) :
    paramMarginals μ ν (0 : κx ⊕ κy → ℝ) = 0 := by
  ext s; cases s <;> simp
theorem paramMarginals_add (μ : κx → ιx → ℝ) (ν : κy → ιy → ℝ) (α β : κx ⊕ κy → ℝ) :
    paramMarginals μ ν (α + β) = paramMarginals μ ν α + paramMarginals μ ν β := by
  ext s; cases s <;>
    simp only [paramMarginals_apply_inl, paramMarginals_apply_inr, Pi.add_apply,
      paramSource_add, paramTarget_add]
theorem paramMarginals_sub (μ : κx → ιx → ℝ) (ν : κy → ιy → ℝ) (α β : κx ⊕ κy → ℝ) :
    paramMarginals μ ν (α - β) = paramMarginals μ ν α - paramMarginals μ ν β := by
  ext s; cases s <;>
    simp only [paramMarginals_apply_inl, paramMarginals_apply_inr, Pi.sub_apply,
      paramSource_sub, paramTarget_sub]
theorem paramMarginals_smul (μ : κx → ιx → ℝ) (ν : κy → ιy → ℝ) (c : ℝ) (α : κx ⊕ κy → ℝ) :
    paramMarginals μ ν (c • α) = c • paramMarginals μ ν α := by
  ext s; cases s <;>
    simp only [paramMarginals_apply_inl, paramMarginals_apply_inr, Pi.smul_apply,
      paramSource_smul, paramTarget_smul]
/-- For any parameter in `paramSet`, `paramSource μ α` is a probability distribution. -/
theorem isProbDist_paramSource [Fintype ιx] {μ : κx → ιx → ℝ} (hμ : ∀ k, IsProbDist (μ k))
    {α : κx ⊕ κy → ℝ} (hα : α ∈ paramSet κx κy) : IsProbDist (paramSource μ α) := by
  refine isProbDist_iff.mpr
    ⟨fun i ↦ Finset.sum_nonneg fun k _ ↦ mul_nonneg (hα.1 (.inl k)) ((hμ k).nonneg i), ?_⟩
  simp only [paramSource_apply]; rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, (hμ _).sum_eq_one, mul_one]; exact hα.2.1
/-- For any parameter in `paramSet`, `paramTarget ν α` is a probability distribution. -/
theorem isProbDist_paramTarget [Fintype ιy] {ν : κy → ιy → ℝ} (hν : ∀ l, IsProbDist (ν l))
    {α : κx ⊕ κy → ℝ} (hα : α ∈ paramSet κx κy) : IsProbDist (paramTarget ν α) := by
  refine isProbDist_iff.mpr
    ⟨fun j ↦ Finset.sum_nonneg fun l _ ↦ mul_nonneg (hα.1 (.inr l)) ((hν l).nonneg j), ?_⟩
  simp only [paramTarget_apply]; rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, (hν _).sum_eq_one, mul_one]; exact hα.2.2
end ParamMarginals

/-! ### 3. Matrix transport plans, Kronecker constraint matrix, and counterexample -/

section MatrixPlan
/-- The independent transport matrix `(i, j) ↦ p i * q j`. -/
def indepPlan {ιx ιy : Type*} (p : ιx → ℝ) (q : ιy → ℝ) : Matrix ιx ιy ℝ :=
  Matrix.of fun i j ↦ p i * q j
theorem indepPlan_def {ιx ιy : Type*} (p : ιx → ℝ) (q : ιy → ℝ) :
    indepPlan p q = Matrix.of fun i j ↦ p i * q j := rfl
@[simp, grind =] theorem indepPlan_apply {ιx ιy : Type*} (p : ιx → ℝ) (q : ιy → ℝ)
    (i : ιx) (j : ιy) : indepPlan p q i j = p i * q j := rfl

variable {ιx ιy : Type*} [Fintype ιx] [Fintype ιy]
/-- Matrix transport plan predicate: `P` is nonnegative with row sums `p` and column sums `q`. -/
def IsMatrixTransportPlan (p : ιx → ℝ) (q : ιy → ℝ) (P : Matrix ιx ιy ℝ) : Prop :=
  (∀ i j, 0 ≤ P i j) ∧ (∀ i, ∑ j, P i j = p i) ∧ (∀ j, ∑ i, P i j = q j)
theorem isMatrixTransportPlan_def (p : ιx → ℝ) (q : ιy → ℝ) (P : Matrix ιx ιy ℝ) :
    IsMatrixTransportPlan p q P =
      ((∀ i j, 0 ≤ P i j) ∧ (∀ i, ∑ j, P i j = p i) ∧ (∀ j, ∑ i, P i j = q j)) := rfl
@[simp, grind =] theorem isMatrixTransportPlan_iff (p : ιx → ℝ) (q : ιy → ℝ)
    (P : Matrix ιx ιy ℝ) : IsMatrixTransportPlan p q P ↔
      (∀ i j, 0 ≤ P i j) ∧ (∀ i, ∑ j, P i j = p i) ∧ (∀ j, ∑ i, P i j = q j) := Iff.rfl
theorem IsMatrixTransportPlan.nonneg {p : ιx → ℝ} {q : ιy → ℝ} {P : Matrix ιx ιy ℝ}
    (hP : IsMatrixTransportPlan p q P) (i : ιx) (j : ιy) : 0 ≤ P i j := hP.1 i j
theorem IsMatrixTransportPlan.row_sum {p : ιx → ℝ} {q : ιy → ℝ} {P : Matrix ιx ιy ℝ}
    (hP : IsMatrixTransportPlan p q P) (i : ιx) : ∑ j, P i j = p i := hP.2.1 i
theorem IsMatrixTransportPlan.col_sum {p : ιx → ℝ} {q : ιy → ℝ} {P : Matrix ιx ιy ℝ}
    (hP : IsMatrixTransportPlan p q P) (j : ιy) : ∑ i, P i j = q j := hP.2.2 j
/-- `indepPlan p q` is a matrix transport plan between probability distributions `p` and `q`. -/
theorem isMatrixTransportPlan_indepPlan {p : ιx → ℝ} {q : ιy → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q) : IsMatrixTransportPlan p q (indepPlan p q) := by
  refine ⟨fun i j ↦ mul_nonneg (hp.nonneg i) (hq.nonneg j), fun i ↦ ?_, fun j ↦ ?_⟩
  · simp [← Finset.mul_sum, hq.sum_eq_one]
  · simp [← Finset.sum_mul, hp.sum_eq_one]
/-- Row-major vectorization `Matrix.vecRow P` belongs to `TauCeti.RealPlans hp.toPMF hq.toPMF`
iff `P` is a matrix transport plan with marginals `p` and `q`. -/
theorem vecRow_mem_realPlans_iff {p : ιx → ℝ} {q : ιy → ℝ} (hp : IsProbDist p) (hq : IsProbDist q)
    (P : Matrix ιx ιy ℝ) :
    Matrix.vecRow P ∈ TauCeti.RealPlans hp.toPMF hq.toPMF ↔ IsMatrixTransportPlan p q P := by
  change ((∀ qp : ιx × ιy, 0 ≤ Matrix.vecRow P qp) ∧
      (∀ i, ∑ j, Matrix.vecRow P (i, j) = (hp.toPMF i).toReal) ∧
      ∀ j, ∑ i, Matrix.vecRow P (i, j) = (hq.toPMF j).toReal) ↔ IsMatrixTransportPlan p q P
  simp_rw [hp.toReal_toPMF_apply, hq.toReal_toPMF_apply]
  simp [Prod.forall]
/-- Convert a matrix transport plan into a `TauCeti.TransportMatrix`. -/
def IsMatrixTransportPlan.toTransportMatrix {p : ιx → ℝ} {q : ιy → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q) {P : Matrix ιx ιy ℝ}
    (hP : IsMatrixTransportPlan p q P) : TauCeti.TransportMatrix hp.toPMF hq.toPMF :=
  TauCeti.TransportMatrix.ofRealFun ((vecRow_mem_realPlans_iff hp hq P).2 hP)
@[simp] theorem IsMatrixTransportPlan.toTransportMatrix_toRealFun {p : ιx → ℝ} {q : ιy → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q) {P : Matrix ιx ιy ℝ}
    (hP : IsMatrixTransportPlan p q P) :
    (hP.toTransportMatrix hp hq).toRealFun = Matrix.vecRow P :=
  TauCeti.TransportMatrix.toRealFun_ofRealFun _
/-- The `TauCeti.TransportMatrix.cost` of a converted plan matches `frobeniusInner P C`. -/
theorem IsMatrixTransportPlan.toTransportMatrix_cost {p : ιx → ℝ} {q : ιy → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q) {P : Matrix ιx ιy ℝ}
    (hP : IsMatrixTransportPlan p q P) (C : Matrix ιx ιy ℝ) :
    (hP.toTransportMatrix hp hq).cost (fun qp ↦ C qp.1 qp.2) = frobeniusInner P C := by
  rw [TauCeti.TransportMatrix.cost_def, hP.toTransportMatrix_toRealFun, Fintype.sum_prod_type,
    frobeniusInner_def]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    rw [Matrix.vecRow_apply, mul_comm]
/-- Extracting the real entries of a `TauCeti.TransportMatrix` yields a matrix transport plan. -/
theorem transportMatrix_toRealMatrix_isMatrixTransportPlan {p : ιx → ℝ} {q : ιy → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q) (T : TauCeti.TransportMatrix hp.toPMF hq.toPMF) :
    IsMatrixTransportPlan p q (Matrix.of fun i j ↦ T.toRealFun (i, j)) :=
  (vecRow_mem_realPlans_iff hp hq _).1 T.toRealFun_mem_realPlans
/-- The `TauCeti.TransportMatrix.cost` of `T` equals `frobeniusInner` with `C`. -/
theorem transportMatrix_cost_eq_frobeniusInner {p : ιx → ℝ} {q : ιy → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q)
    (T : TauCeti.TransportMatrix hp.toPMF hq.toPMF) (C : Matrix ιx ιy ℝ) :
    T.cost (fun qp ↦ C qp.1 qp.2) =
      frobeniusInner (Matrix.of fun i j ↦ T.toRealFun (i, j)) C := by
  rw [TauCeti.TransportMatrix.cost_def, Fintype.sum_prod_type, frobeniusInner_def]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    rw [Matrix.of_apply, mul_comm]
end MatrixPlan

section KroneckerConstraint
/-- Row vector of all ones `1 × ι`. -/
def onesRow (ι : Type*) : Matrix Unit ι ℝ := Matrix.of fun _ _ ↦ 1
/-- Column vector of all ones `ι × 1`. -/
def onesCol (ι : Type*) : Matrix ι Unit ℝ := Matrix.of fun _ _ ↦ 1
theorem onesRow_def (ι : Type*) : onesRow ι = Matrix.of fun _ _ ↦ 1 := rfl
@[simp, grind =] theorem onesRow_apply (ι : Type*) (u : Unit) (i : ι) : onesRow ι u i = 1 := rfl
theorem onesCol_def (ι : Type*) : onesCol ι = Matrix.of fun _ _ ↦ 1 := rfl
@[simp, grind =] theorem onesCol_apply (ι : Type*) (i : ι) (u : Unit) : onesCol ι i u = 1 := rfl
theorem transpose_onesCol (ι : Type*) : (onesCol ι)ᵀ = onesRow ι := rfl

/-- Upper block $\mathbb{1}_{\mathcal{N}_y}^T \otimes \mathbf{Id}_{\mathcal{N}_x}$ computing row
sums of a column-stacked $\mathcal{N}_x \times \mathcal{N}_y$ matrix. -/
def otRowSumBlock (ιx ιy : Type*) [DecidableEq ιx] : Matrix ιx (ιy × ιx) ℝ :=
  ((onesCol ιy)ᵀ ⊗ₖ (1 : Matrix ιx ιx ℝ)).submatrix (fun i ↦ ((), i)) id
theorem otRowSumBlock_def (ιx ιy : Type*) [DecidableEq ιx] : otRowSumBlock ιx ιy =
    ((onesCol ιy)ᵀ ⊗ₖ (1 : Matrix ιx ιx ℝ)).submatrix (fun i ↦ ((), i)) id := rfl
@[simp, grind =] theorem otRowSumBlock_apply (ιx ιy : Type*) [DecidableEq ιx]
    (i : ιx) (p : ιy × ιx) : otRowSumBlock ιx ιy i p = if i = p.2 then 1 else 0 := by
  simp [otRowSumBlock_def, Matrix.one_apply]

/-- Lower block $\mathbf{Id}_{\mathcal{N}_y} \otimes \mathbb{1}_{\mathcal{N}_x}^T$ computing
column sums of a column-stacked $\mathcal{N}_x \times \mathcal{N}_y$ matrix. -/
def otColSumBlock (ιx ιy : Type*) [DecidableEq ιy] : Matrix ιy (ιy × ιx) ℝ :=
  ((1 : Matrix ιy ιy ℝ) ⊗ₖ (onesCol ιx)ᵀ).submatrix (fun j ↦ (j, ())) id
theorem otColSumBlock_def (ιx ιy : Type*) [DecidableEq ιy] : otColSumBlock ιx ιy =
    ((1 : Matrix ιy ιy ℝ) ⊗ₖ (onesCol ιx)ᵀ).submatrix (fun j ↦ (j, ())) id := rfl
@[simp, grind =] theorem otColSumBlock_apply (ιx ιy : Type*) [DecidableEq ιy]
    (j : ιy) (p : ιy × ιx) : otColSumBlock ιx ιy j p = if j = p.1 then 1 else 0 := by
  simp [otColSumBlock_def, Matrix.one_apply]

/-- Standard-form OT marginal constraint matrix stacking `otRowSumBlock` over `otColSumBlock`. -/
def otConstraintMatrix (ιx ιy : Type*) [DecidableEq ιx] [DecidableEq ιy] :
    Matrix (ιx ⊕ ιy) (ιy × ιx) ℝ :=
  Matrix.of (Sum.elim (otRowSumBlock ιx ιy) (otColSumBlock ιx ιy))
theorem otConstraintMatrix_def (ιx ιy : Type*) [DecidableEq ιx] [DecidableEq ιy] :
    otConstraintMatrix ιx ιy = Matrix.of (Sum.elim (otRowSumBlock ιx ιy) (otColSumBlock ιx ιy)) :=
  rfl
@[simp, grind =] theorem otConstraintMatrix_inl (ιx ιy : Type*) [DecidableEq ιx] [DecidableEq ιy]
    (i : ιx) (p : ιy × ιx) : otConstraintMatrix ιx ιy (.inl i) p = otRowSumBlock ιx ιy i p := rfl
@[simp, grind =] theorem otConstraintMatrix_inr (ιx ιy : Type*) [DecidableEq ιx] [DecidableEq ιy]
    (j : ιy) (p : ιy × ιx) : otConstraintMatrix ιx ιy (.inr j) p = otColSumBlock ιx ιy j p := rfl

@[simp] theorem otRowSumBlock_mulVec_vecCol {ιx ιy : Type*} [Fintype ιx] [Fintype ιy]
    [DecidableEq ιx] (P : Matrix ιx ιy ℝ) (i : ιx) :
    (otRowSumBlock ιx ιy *ᵥ Matrix.vecCol P) i = ∑ j, P i j := by
  simp only [Matrix.mulVec, dotProduct, otRowSumBlock_apply, Matrix.vecCol_apply,
    Fintype.sum_prod_type, ite_mul, one_mul, zero_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_eq_single i (fun i' _ hi' ↦ by simp [Ne.symm hi'])
    (fun hi ↦ False.elim (hi (Finset.mem_univ i)))]
  simp

@[simp] theorem otColSumBlock_mulVec_vecCol {ιx ιy : Type*} [Fintype ιx] [Fintype ιy]
    [DecidableEq ιy] (P : Matrix ιx ιy ℝ) (j : ιy) :
    (otColSumBlock ιx ιy *ᵥ Matrix.vecCol P) j = ∑ i, P i j := by
  simp only [Matrix.mulVec, dotProduct, otColSumBlock_apply, Matrix.vecCol_apply,
    Fintype.sum_prod_type, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single j (fun j' _ hj' ↦ by simp [Ne.symm hj'])
    (fun hj ↦ False.elim (hj (Finset.mem_univ j)))]
  simp

@[simp] theorem otConstraintMatrix_mulVec_vecCol {ιx ιy : Type*} [Fintype ιx] [Fintype ιy]
    [DecidableEq ιx] [DecidableEq ιy] (P : Matrix ιx ιy ℝ) :
    otConstraintMatrix ιx ιy *ᵥ Matrix.vecCol P =
      Sum.elim (fun i ↦ ∑ j, P i j) (fun j ↦ ∑ i, P i j) := by
  ext s; cases s with
  | inl i => simpa [Matrix.mulVec, dotProduct] using otRowSumBlock_mulVec_vecCol P i
  | inr j => simpa [Matrix.mulVec, dotProduct] using otColSumBlock_mulVec_vecCol P j

@[simp] theorem transpose_otConstraintMatrix_mulVec_sumElim {ιx ιy : Type*} [Fintype ιx]
    [Fintype ιy] [DecidableEq ιx] [DecidableEq ιy] (φ : ιx → ℝ) (ψ : ιy → ℝ) (p : ιy × ιx) :
    ((otConstraintMatrix ιx ιy)ᵀ *ᵥ Sum.elim φ ψ) p = φ p.2 + ψ p.1 := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_sum_type,
    otConstraintMatrix_inl, otConstraintMatrix_inr, otRowSumBlock_apply, otColSumBlock_apply,
    Sum.elim_inl, Sum.elim_inr, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]

/-- Standard-form LP primal feasibility for `otConstraintMatrix` at `Matrix.vecCol P` is
equivalent to `IsMatrixTransportPlan p q P`. -/
theorem isPrimalFeasible_otConstraintMatrix_vecCol_iff {ιx ιy : Type*} [Fintype ιx] [Fintype ιy]
    [DecidableEq ιx] [DecidableEq ιy] (p : ιx → ℝ) (q : ιy → ℝ) (P : Matrix ιx ιy ℝ) :
    LinearProgramming.IsPrimalFeasible (otConstraintMatrix ιx ιy) (Sum.elim p q)
        (Matrix.vecCol P) ↔ IsMatrixTransportPlan p q P := by
  rw [LinearProgramming.isPrimalFeasible_iff, otConstraintMatrix_mulVec_vecCol,
    isMatrixTransportPlan_iff]
  refine ⟨fun ⟨hmul, hnn⟩ ↦ ⟨fun i j ↦ hnn (j, i), fun i ↦ congrFun hmul (.inl i),
    fun j ↦ congrFun hmul (.inr j)⟩, fun ⟨hnn, hr, hc⟩ ↦ ⟨?_, fun p ↦ hnn p.2 p.1⟩⟩
  ext s; cases s with | inl i => exact hr i | inr j => exact hc j

/-- Standard-form LP dual feasibility for `otConstraintMatrix` at `Sum.elim φ ψ` is equivalent
to the pointwise Kantorovich constraint `∀ i j, φ i + ψ j ≤ C i j`. -/
theorem isDualFeasible_otConstraintMatrix_sumElim_iff {ιx ιy : Type*} [Fintype ιx] [Fintype ιy]
    [DecidableEq ιx] [DecidableEq ιy] (C : Matrix ιx ιy ℝ) (φ : ιx → ℝ) (ψ : ιy → ℝ) :
    LinearProgramming.IsDualFeasible (otConstraintMatrix ιx ιy) (Matrix.vecCol C)
        (Sum.elim φ ψ) ↔ ∀ i j, φ i + ψ j ≤ C i j := by
  rw [LinearProgramming.isDualFeasible_iff]
  simp only [transpose_otConstraintMatrix_mulVec_sumElim, Matrix.vecCol_apply, Prod.forall]
  exact forall_comm
end KroneckerConstraint

section Erratum1
/-- Literal upper Kronecker block $\mathbb{1}_{\mathcal{N}_x}^T \otimes \mathbf{Id}_{\mathcal{N}_y}$
as written in the source paper. -/
def literalEq3UpperBlock (ιx ιy : Type*) [DecidableEq ιy] : Matrix ιy (ιx × ιy) ℝ :=
  ((onesCol ιx)ᵀ ⊗ₖ (1 : Matrix ιy ιy ℝ)).submatrix (fun j ↦ ((), j)) id
/-- Literal lower Kronecker block $\mathbf{Id}_{\mathcal{N}_x} \otimes \mathbb{1}_{\mathcal{N}_y}^T$
as written in the source paper. -/
def literalEq3LowerBlock (ιx ιy : Type*) [DecidableEq ιx] : Matrix ιx (ιx × ιy) ℝ :=
  ((1 : Matrix ιx ιx ℝ) ⊗ₖ (onesCol ιy)ᵀ).submatrix (fun i ↦ (i, ())) id
/-- Literal stacked Kronecker constraint matrix from the source paper. -/
def literalEq3Matrix (ιx ιy : Type*) [DecidableEq ιx] [DecidableEq ιy] :
    Matrix (ιy ⊕ ιx) (ιx × ιy) ℝ :=
  Matrix.of (Sum.elim (literalEq3UpperBlock ιx ιy) (literalEq3LowerBlock ιx ιy))
@[simp] theorem literalEq3UpperBlock_apply (ιx ιy : Type*) [DecidableEq ιy]
    (j : ιy) (p : ιx × ιy) : literalEq3UpperBlock ιx ιy j p = if j = p.2 then 1 else 0 := by
  simp [literalEq3UpperBlock, Matrix.one_apply]
@[simp] theorem literalEq3LowerBlock_apply (ιx ιy : Type*) [DecidableEq ιx]
    (i : ιx) (p : ιx × ιy) : literalEq3LowerBlock ιx ιy i p = if i = p.1 then 1 else 0 := by
  simp [literalEq3LowerBlock, Matrix.one_apply]
@[simp] theorem literalEq3Matrix_inl (ιx ιy : Type*) [DecidableEq ιx] [DecidableEq ιy]
    (j : ιy) (p : ιx × ιy) :
    literalEq3Matrix ιx ιy (.inl j) p = literalEq3UpperBlock ιx ιy j p := rfl
@[simp] theorem literalEq3Matrix_inr (ιx ιy : Type*) [DecidableEq ιx] [DecidableEq ιy]
    (i : ιx) (p : ιx × ιy) :
    literalEq3Matrix ιx ιy (.inr i) p = literalEq3LowerBlock ιx ιy i p := rfl

/-- Counterexample at $\mathcal{N}_x = 2, \mathcal{N}_y = 3$ showing that the literal matrix
$\binom{\mathbb{1}_2^T \otimes \mathbf{Id}_3}{\mathbf{Id}_2 \otimes \mathbb{1}_3^T}$ applied to
the column-stacked vector of a genuine transport plan $\mathbf{P} \in \mathbb{R}^{2 \times 3}$
neither has block sizes $(2, 3)$ nor equals $\binom{\mathbf{p}}{\mathbf{q}}$ in $\mathbb{R}^5$. -/
theorem erratum_eq_A_kronecker_counterexample :
    ∃ (p : Fin 2 → ℝ) (q : Fin 3 → ℝ) (P : Matrix (Fin 2) (Fin 3) ℝ),
      IsProbDist p ∧ IsProbDist q ∧ IsMatrixTransportPlan p q P ∧
      Fintype.card (Fin 3) ≠ Fintype.card (Fin 2) ∧
      (let π6 : Fin (2 * 3) → ℝ := (Matrix.vecCol P) ∘
          (finProdFinEquiv (m := 3) (n := 2)).symm ∘ Fin.cast (Nat.mul_comm 2 3)
       let A56 : Matrix (Fin (3 + 2)) (Fin (2 * 3)) ℝ :=
          (literalEq3Matrix (Fin 2) (Fin 3)).submatrix
            (finSumFinEquiv (m := 3) (n := 2)).symm (finProdFinEquiv (m := 2) (n := 3)).symm
       let rhs5 : Fin (2 + 3) → ℝ := Sum.elim p q ∘ (finSumFinEquiv (m := 2) (n := 3)).symm
       A56 *ᵥ π6 ≠ rhs5 ∘ Fin.cast (Nat.add_comm 3 2)) := by
  let p : Fin 2 → ℝ := ![1 / 3, 2 / 3]
  let q : Fin 3 → ℝ := ![1 / 2, 1 / 3, 1 / 6]
  let P : Matrix (Fin 2) (Fin 3) ℝ := indepPlan p q
  have hp : IsProbDist p := isProbDist_iff.mpr ⟨fun i ↦ by fin_cases i <;> norm_num [p], by
    simp [Fin.sum_univ_two, p]; norm_num⟩
  have hq : IsProbDist q := isProbDist_iff.mpr ⟨fun j ↦ by fin_cases j <;> norm_num [q], by
    simp [Fin.sum_univ_three, q]; norm_num⟩
  refine ⟨p, q, P, hp, hq, isMatrixTransportPlan_indepPlan hp hq, by decide, fun heq ↦ ?_⟩
  have h0 := congrFun heq 0
  simp only [Function.comp_apply, Matrix.mulVec, dotProduct, Matrix.submatrix_apply,
    finSumFinEquiv, finProdFinEquiv, Equiv.coe_fn_symm_mk, Fin.addCases,
    Matrix.vecCol_apply, Fin.divNat, Fin.modNat, Fin.val_cast, Fin.val_zero] at h0
  rw [Fin.sum_univ_six] at h0
  norm_num [p, q, P] at h0
end Erratum1

/-! ### 4. Standard-form high-fidelity primal, dual, and strong duality -/

section HighFidelityDualFeasible
/-- Feasibility for the high-fidelity Kantorovich dual problem: `φ i + ψ j ≤ C i j`. -/
def IsHFDualFeasible {ιx ιy : Type*} (C : Matrix ιx ιy ℝ) (φ : ιx → ℝ) (ψ : ιy → ℝ) : Prop :=
  ∀ i j, φ i + ψ j ≤ C i j
theorem isHFDualFeasible_def {ιx ιy : Type*} (C : Matrix ιx ιy ℝ) (φ : ιx → ℝ) (ψ : ιy → ℝ) :
    IsHFDualFeasible C φ ψ = (∀ i j, φ i + ψ j ≤ C i j) := rfl
@[simp, grind =] theorem isHFDualFeasible_iff {ιx ιy : Type*} {C : Matrix ιx ιy ℝ}
    {φ : ιx → ℝ} {ψ : ιy → ℝ} : IsHFDualFeasible C φ ψ ↔ ∀ i j, φ i + ψ j ≤ C i j := Iff.rfl
theorem IsHFDualFeasible.le {ιx ιy : Type*} {C : Matrix ιx ιy ℝ} {φ : ιx → ℝ} {ψ : ιy → ℝ}
    (h : IsHFDualFeasible C φ ψ) (i : ιx) (j : ιy) : φ i + ψ j ≤ C i j := h i j
/-- Exact equivalence between `IsHFDualFeasible` and standard-form LP dual feasibility. -/
theorem isHFDualFeasible_iff_linearProgramming {ιx ιy : Type*} [Fintype ιx] [Fintype ιy]
    [DecidableEq ιx] [DecidableEq ιy] {C : Matrix ιx ιy ℝ} {φ : ιx → ℝ} {ψ : ιy → ℝ} :
    IsHFDualFeasible C φ ψ ↔ LinearProgramming.IsDualFeasible (otConstraintMatrix ιx ιy)
      (Matrix.vecCol C) (Sum.elim φ ψ) := by
  rw [isHFDualFeasible_iff, isDualFeasible_otConstraintMatrix_sumElim_iff]
end HighFidelityDualFeasible

section HighFidelityLP
variable {κx κy ιx ιy : Type*} [Fintype κx] [Fintype κy] [Fintype ιx] [Fintype ιy]
variable (C : Matrix ιx ιy ℝ) (μ : κx → ιx → ℝ) (ν : κy → ιy → ℝ) (α : κx ⊕ κy → ℝ)

/-- Feasibility for the standard-form high-fidelity primal problem at parameter `α`. -/
def IsHFPrimalFeasible (π : ιy × ιx → ℝ) : Prop :=
  IsMatrixTransportPlan (paramSource μ α) (paramTarget ν α) (Matrix.unvecCol π)
theorem isHFPrimalFeasible_def (π : ιy × ιx → ℝ) : IsHFPrimalFeasible μ ν α π =
    IsMatrixTransportPlan (paramSource μ α) (paramTarget ν α) (Matrix.unvecCol π) := rfl

variable {C μ ν α}
@[simp, grind =] theorem isHFPrimalFeasible_iff {π : ιy × ιx → ℝ} :
    IsHFPrimalFeasible μ ν α π ↔ (∀ p, 0 ≤ π p) ∧ (∀ i, ∑ j, π (j, i) = paramSource μ α i) ∧
      (∀ j, ∑ i, π (j, i) = paramTarget ν α j) := by
  rw [isHFPrimalFeasible_def, isMatrixTransportPlan_iff]
  simp only [Matrix.unvecCol_apply, Prod.forall, forall_comm (α := ιy)]
theorem IsHFPrimalFeasible.nonneg {π : ιy × ιx → ℝ} (hπ : IsHFPrimalFeasible μ ν α π)
    (p : ιy × ιx) : 0 ≤ π p := (isHFPrimalFeasible_iff.mp hπ).1 p
theorem isHFPrimalFeasible_vecCol_iff {P : Matrix ιx ιy ℝ} :
    IsHFPrimalFeasible μ ν α (Matrix.vecCol P) ↔
      IsMatrixTransportPlan (paramSource μ α) (paramTarget ν α) P := by
  rw [isHFPrimalFeasible_def, Matrix.unvecCol_vecCol]
/-- Exact equivalence between `IsHFPrimalFeasible` and standard-form LP primal feasibility. -/
theorem isHFPrimalFeasible_iff_linearProgramming [DecidableEq ιx] [DecidableEq ιy]
    {π : ιy × ιx → ℝ} : IsHFPrimalFeasible μ ν α π ↔
      LinearProgramming.IsPrimalFeasible (otConstraintMatrix ιx ιy) (paramMarginals μ ν α) π := by
  have hπ : π = Matrix.vecCol (Matrix.unvecCol π) := (Matrix.vecCol_unvecCol π).symm
  rw [isHFPrimalFeasible_def]; nth_rw 2 [hπ]
  rw [paramMarginals_def, isPrimalFeasible_otConstraintMatrix_vecCol_iff]

variable (C μ ν α) in
/-- Optimality for the standard-form high-fidelity primal problem at parameter `α`. -/
def IsHFPrimalOptimal (π : ιy × ιx → ℝ) : Prop :=
  IsHFPrimalFeasible μ ν α π ∧
    ∀ π', IsHFPrimalFeasible μ ν α π' → Matrix.vecCol C ⬝ᵥ π ≤ Matrix.vecCol C ⬝ᵥ π'
theorem isHFPrimalOptimal_def (C : Matrix ιx ιy ℝ) (μ : κx → ιx → ℝ) (ν : κy → ιy → ℝ)
    (α : κx ⊕ κy → ℝ) (π : ιy × ιx → ℝ) : IsHFPrimalOptimal C μ ν α π =
      (IsHFPrimalFeasible μ ν α π ∧
        ∀ π', IsHFPrimalFeasible μ ν α π' → Matrix.vecCol C ⬝ᵥ π ≤ Matrix.vecCol C ⬝ᵥ π') := rfl
@[simp, grind =] theorem isHFPrimalOptimal_iff {π : ιy × ιx → ℝ} :
    IsHFPrimalOptimal C μ ν α π ↔ IsHFPrimalFeasible μ ν α π ∧
      ∀ π', IsHFPrimalFeasible μ ν α π' → Matrix.vecCol C ⬝ᵥ π ≤ Matrix.vecCol C ⬝ᵥ π' := Iff.rfl
theorem IsHFPrimalOptimal.isHFPrimalFeasible {π : ιy × ιx → ℝ}
    (hπ : IsHFPrimalOptimal C μ ν α π) : IsHFPrimalFeasible μ ν α π := hπ.1
theorem IsHFPrimalOptimal.le_dotProduct {π π' : ιy × ιx → ℝ}
    (hπ : IsHFPrimalOptimal C μ ν α π) (hπ' : IsHFPrimalFeasible μ ν α π') :
    Matrix.vecCol C ⬝ᵥ π ≤ Matrix.vecCol C ⬝ᵥ π' := hπ.2 π' hπ'
/-- Exact equivalence between `IsHFPrimalOptimal` and standard-form LP primal optimality. -/
theorem isHFPrimalOptimal_iff_linearProgramming [DecidableEq ιx] [DecidableEq ιy]
    {π : ιy × ιx → ℝ} : IsHFPrimalOptimal C μ ν α π ↔ LinearProgramming.IsPrimalOptimal
      (otConstraintMatrix ιx ιy) (paramMarginals μ ν α) (Matrix.vecCol C) π := by
  simp only [isHFPrimalOptimal_iff, LinearProgramming.isPrimalOptimal_iff,
    isHFPrimalFeasible_iff_linearProgramming]

variable (C μ ν α) in
/-- Optimality for the high-fidelity Kantorovich dual problem at parameter `α`. -/
def IsHFDualOptimal (φ : ιx → ℝ) (ψ : ιy → ℝ) : Prop :=
  IsHFDualFeasible C φ ψ ∧ ∀ φ' ψ', IsHFDualFeasible C φ' ψ' →
    φ' ⬝ᵥ paramSource μ α + ψ' ⬝ᵥ paramTarget ν α ≤
      φ ⬝ᵥ paramSource μ α + ψ ⬝ᵥ paramTarget ν α
theorem isHFDualOptimal_def (C : Matrix ιx ιy ℝ) (μ : κx → ιx → ℝ) (ν : κy → ιy → ℝ)
    (α : κx ⊕ κy → ℝ) (φ : ιx → ℝ) (ψ : ιy → ℝ) : IsHFDualOptimal C μ ν α φ ψ =
      (IsHFDualFeasible C φ ψ ∧ ∀ φ' ψ', IsHFDualFeasible C φ' ψ' →
        φ' ⬝ᵥ paramSource μ α + ψ' ⬝ᵥ paramTarget ν α ≤
          φ ⬝ᵥ paramSource μ α + ψ ⬝ᵥ paramTarget ν α) := rfl
@[simp, grind =] theorem isHFDualOptimal_iff {φ : ιx → ℝ} {ψ : ιy → ℝ} :
    IsHFDualOptimal C μ ν α φ ψ ↔ IsHFDualFeasible C φ ψ ∧ ∀ φ' ψ', IsHFDualFeasible C φ' ψ' →
      φ' ⬝ᵥ paramSource μ α + ψ' ⬝ᵥ paramTarget ν α ≤
        φ ⬝ᵥ paramSource μ α + ψ ⬝ᵥ paramTarget ν α := Iff.rfl
theorem IsHFDualOptimal.isHFDualFeasible {φ : ιx → ℝ} {ψ : ιy → ℝ}
    (h : IsHFDualOptimal C μ ν α φ ψ) : IsHFDualFeasible C φ ψ := h.1
theorem IsHFDualOptimal.le {φ φ' : ιx → ℝ} {ψ ψ' : ιy → ℝ}
    (h : IsHFDualOptimal C μ ν α φ ψ) (h' : IsHFDualFeasible C φ' ψ') :
    φ' ⬝ᵥ paramSource μ α + ψ' ⬝ᵥ paramTarget ν α ≤
      φ ⬝ᵥ paramSource μ α + ψ ⬝ᵥ paramTarget ν α := h.2 φ' ψ' h'

private lemma paramMarginals_dotProduct_sumElim (μ : κx → ιx → ℝ) (ν : κy → ιy → ℝ)
    (α : κx ⊕ κy → ℝ) (φ : ιx → ℝ) (ψ : ιy → ℝ) :
    paramMarginals μ ν α ⬝ᵥ Sum.elim φ ψ =
      φ ⬝ᵥ paramSource μ α + ψ ⬝ᵥ paramTarget ν α := by
  simp only [paramMarginals_def, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Exact equivalence between `IsHFDualOptimal` and standard-form LP dual optimality. -/
theorem isHFDualOptimal_iff_linearProgramming [DecidableEq ιx] [DecidableEq ιy]
    {φ : ιx → ℝ} {ψ : ιy → ℝ} : IsHFDualOptimal C μ ν α φ ψ ↔ LinearProgramming.IsDualOptimal
      (otConstraintMatrix ιx ιy) (paramMarginals μ ν α) (Matrix.vecCol C) (Sum.elim φ ψ) := by
  rw [isHFDualOptimal_iff, LinearProgramming.isDualOptimal_iff,
    isHFDualFeasible_iff_linearProgramming]
  refine and_congr_right fun _ ↦ ⟨fun h y hy ↦ ?_, fun h φ' ψ' h' ↦ ?_⟩
  · have hy' : IsHFDualFeasible C (y ∘ Sum.inl) (y ∘ Sum.inr) := by
      rw [isHFDualFeasible_iff_linearProgramming]
      convert hy using 1; ext s; cases s <;> rfl
    have hle := h (y ∘ Sum.inl) (y ∘ Sum.inr) hy'
    rw [← paramMarginals_dotProduct_sumElim, ← paramMarginals_dotProduct_sumElim] at hle
    have hy_eq : Sum.elim (y ∘ Sum.inl) (y ∘ Sum.inr) = y := by ext s; cases s <;> rfl
    rwa [hy_eq] at hle
  · have hle := h (Sum.elim φ' ψ') (isHFDualFeasible_iff_linearProgramming.mp h')
    rwa [paramMarginals_dotProduct_sumElim, paramMarginals_dotProduct_sumElim] at hle

variable (C μ ν α) in
/-- Optimal value $I(\boldsymbol{\alpha})$ of the high-fidelity primal problem. -/
def hfPrimalVal : ℝ := sInf ((Matrix.vecCol C ⬝ᵥ ·) '' {π | IsHFPrimalFeasible μ ν α π})
theorem hfPrimalVal_def (C : Matrix ιx ιy ℝ) (μ : κx → ιx → ℝ) (ν : κy → ιy → ℝ)
    (α : κx ⊕ κy → ℝ) :
    hfPrimalVal C μ ν α = sInf ((Matrix.vecCol C ⬝ᵥ ·) '' {π | IsHFPrimalFeasible μ ν α π}) := rfl

variable (C μ ν α) in
/-- Optimal value $J(\boldsymbol{\alpha})$ of the high-fidelity dual problem. -/
def hfDualVal : ℝ := sSup ((fun p : (ιx → ℝ) × (ιy → ℝ) ↦
  p.1 ⬝ᵥ paramSource μ α + p.2 ⬝ᵥ paramTarget ν α) '' {p | IsHFDualFeasible C p.1 p.2})
theorem hfDualVal_def (C : Matrix ιx ιy ℝ) (μ : κx → ιx → ℝ) (ν : κy → ιy → ℝ)
    (α : κx ⊕ κy → ℝ) : hfDualVal C μ ν α = sSup ((fun p : (ιx → ℝ) × (ιy → ℝ) ↦
      p.1 ⬝ᵥ paramSource μ α + p.2 ⬝ᵥ paramTarget ν α) '' {p | IsHFDualFeasible C p.1 p.2}) :=
  rfl

/-- Weak duality for the high-fidelity OT problem. -/
theorem hf_weak_duality {π : ιy × ιx → ℝ} {φ : ιx → ℝ} {ψ : ιy → ℝ}
    (hπ : IsHFPrimalFeasible μ ν α π) (hd : IsHFDualFeasible C φ ψ) :
    φ ⬝ᵥ paramSource μ α + ψ ⬝ᵥ paramTarget ν α ≤ Matrix.vecCol C ⬝ᵥ π := by
  classical
  have hwd := LinearProgramming.weak_duality (isHFPrimalFeasible_iff_linearProgramming.mp hπ)
    (isHFDualFeasible_iff_linearProgramming.mp hd)
  rwa [paramMarginals_dotProduct_sumElim] at hwd

/-- Any high-fidelity primal optimal plan attains `hfPrimalVal`. -/
theorem IsHFPrimalOptimal.isLeast_hfPrimalVal {π : ιy × ιx → ℝ}
    (hπ : IsHFPrimalOptimal C μ ν α π) : IsLeast ((Matrix.vecCol C ⬝ᵥ ·) ''
      {π' | IsHFPrimalFeasible μ ν α π'}) (Matrix.vecCol C ⬝ᵥ π) :=
  ⟨⟨π, hπ.isHFPrimalFeasible, rfl⟩, by rintro _ ⟨π', hπ', rfl⟩; exact hπ.le_dotProduct hπ'⟩

/-- The objective value of any high-fidelity primal optimal plan equals `hfPrimalVal`. -/
theorem IsHFPrimalOptimal.dotProduct_eq_hfPrimalVal {π : ιy × ιx → ℝ}
    (hπ : IsHFPrimalOptimal C μ ν α π) : Matrix.vecCol C ⬝ᵥ π = hfPrimalVal C μ ν α :=
  hπ.isLeast_hfPrimalVal.csInf_eq.symm

/-- Any high-fidelity dual optimal pair attains `hfDualVal`. -/
theorem IsHFDualOptimal.isGreatest_hfDualVal {φ : ιx → ℝ} {ψ : ιy → ℝ}
    (hd : IsHFDualOptimal C μ ν α φ ψ) : IsGreatest ((fun p : (ιx → ℝ) × (ιy → ℝ) ↦
      p.1 ⬝ᵥ paramSource μ α + p.2 ⬝ᵥ paramTarget ν α) '' {p | IsHFDualFeasible C p.1 p.2})
      (φ ⬝ᵥ paramSource μ α + ψ ⬝ᵥ paramTarget ν α) :=
  ⟨⟨(φ, ψ), hd.isHFDualFeasible, rfl⟩, by rintro _ ⟨⟨φ', ψ'⟩, h', rfl⟩; exact hd.le h'⟩

/-- The objective value of any high-fidelity dual optimal pair equals `hfDualVal`. -/
theorem IsHFDualOptimal.dotProduct_eq_hfDualVal {φ : ιx → ℝ} {ψ : ιy → ℝ}
    (hd : IsHFDualOptimal C μ ν α φ ψ) :
    φ ⬝ᵥ paramSource μ α + ψ ⬝ᵥ paramTarget ν α = hfDualVal C μ ν α :=
  hd.isGreatest_hfDualVal.csSup_eq.symm

/-- Simultaneous primal and dual attainment with zero duality gap for `α ∈ paramSet κx κy`. -/
theorem exists_isHFPrimalOptimal_and_isHFDualOptimal (C : Matrix ιx ιy ℝ)
    (hμ : ∀ k, IsProbDist (μ k)) (hν : ∀ l, IsProbDist (ν l)) (hα : α ∈ paramSet κx κy) :
    ∃ (π : ιy × ιx → ℝ) (φ : ιx → ℝ) (ψ : ιy → ℝ),
      IsHFPrimalOptimal C μ ν α π ∧ IsHFDualOptimal C μ ν α φ ψ ∧
        Matrix.vecCol C ⬝ᵥ π = φ ⬝ᵥ paramSource μ α + ψ ⬝ᵥ paramTarget ν α := by
  classical
  open scoped Matrix.Norms.Elementwise in
  have hP : ∃ π, LinearProgramming.IsPrimalFeasible (otConstraintMatrix ιx ιy)
      (paramMarginals μ ν α) π := by
    refine ⟨Matrix.vecCol (indepPlan (paramSource μ α) (paramTarget ν α)), ?_⟩
    rw [← isHFPrimalFeasible_iff_linearProgramming, isHFPrimalFeasible_vecCol_iff]
    exact isMatrixTransportPlan_indepPlan (isProbDist_paramSource hμ hα)
      (isProbDist_paramTarget hν hα)
  have hD : ∃ y, LinearProgramming.IsDualFeasible (otConstraintMatrix ιx ιy)
      (Matrix.vecCol C) y := by
    open scoped Matrix.Norms.Elementwise in
    refine ⟨Sum.elim (fun _ ↦ -‖C‖) (fun _ ↦ 0), ?_⟩
    rw [← isHFDualFeasible_iff_linearProgramming]
    intro i j; rw [add_zero]
    exact neg_le_of_abs_le (by simpa only [Real.norm_eq_abs] using Matrix.norm_apply_le_norm C)
  obtain ⟨π, y, hπ, hy, hEq⟩ :=
    LinearProgramming.exists_isPrimalOptimal_and_isDualOptimal_of_feasible hP hD
  have hy' : IsHFDualOptimal C μ ν α (y ∘ Sum.inl) (y ∘ Sum.inr) := by
    rw [isHFDualOptimal_iff_linearProgramming]
    have hy_eq : Sum.elim (y ∘ Sum.inl) (y ∘ Sum.inr) = y := by ext s; cases s <;> rfl
    rwa [hy_eq]
  refine ⟨π, y ∘ Sum.inl, y ∘ Sum.inr, isHFPrimalOptimal_iff_linearProgramming.mpr hπ, hy', ?_⟩
  rw [hEq, ← paramMarginals_dotProduct_sumElim]; congr 1; ext s; cases s <;> rfl

/-- Existence of an optimal primal plan for any parameter in `paramSet`. -/
theorem exists_isHFPrimalOptimal (C : Matrix ιx ιy ℝ) (hμ : ∀ k, IsProbDist (μ k))
    (hν : ∀ l, IsProbDist (ν l)) (hα : α ∈ paramSet κx κy) :
    ∃ π : ιy × ιx → ℝ, IsHFPrimalOptimal C μ ν α π := by
  obtain ⟨π, _, _, hπ, -, -⟩ := exists_isHFPrimalOptimal_and_isHFDualOptimal C hμ hν hα
  exact ⟨π, hπ⟩

/-- Existence of an optimal pair of dual potentials for any parameter in `paramSet`. -/
theorem exists_isHFDualOptimal (C : Matrix ιx ιy ℝ) (hμ : ∀ k, IsProbDist (μ k))
    (hν : ∀ l, IsProbDist (ν l)) (hα : α ∈ paramSet κx κy) :
    ∃ (φ : ιx → ℝ) (ψ : ιy → ℝ), IsHFDualOptimal C μ ν α φ ψ := by
  obtain ⟨_, φ, ψ, -, hd, -⟩ := exists_isHFPrimalOptimal_and_isHFDualOptimal C hμ hν hα
  exact ⟨φ, ψ, hd⟩

/-- Attainment of the primal optimal value `hfPrimalVal` as a minimum. -/
theorem isLeast_hfPrimalVal (C : Matrix ιx ιy ℝ) (hμ : ∀ k, IsProbDist (μ k))
    (hν : ∀ l, IsProbDist (ν l)) (hα : α ∈ paramSet κx κy) : IsLeast
      ((Matrix.vecCol C ⬝ᵥ ·) '' {π | IsHFPrimalFeasible μ ν α π}) (hfPrimalVal C μ ν α) := by
  obtain ⟨π, hπ⟩ := exists_isHFPrimalOptimal C hμ hν hα
  rw [← hπ.dotProduct_eq_hfPrimalVal]; exact hπ.isLeast_hfPrimalVal

/-- Attainment of the dual optimal value `hfDualVal` as a maximum. -/
theorem isGreatest_hfDualVal (C : Matrix ιx ιy ℝ) (hμ : ∀ k, IsProbDist (μ k))
    (hν : ∀ l, IsProbDist (ν l)) (hα : α ∈ paramSet κx κy) : IsGreatest
      ((fun p : (ιx → ℝ) × (ιy → ℝ) ↦ p.1 ⬝ᵥ paramSource μ α + p.2 ⬝ᵥ paramTarget ν α) ''
        {p | IsHFDualFeasible C p.1 p.2}) (hfDualVal C μ ν α) := by
  obtain ⟨φ, ψ, hd⟩ := exists_isHFDualOptimal C hμ hν hα
  rw [← hd.dotProduct_eq_hfDualVal]; exact hd.isGreatest_hfDualVal

/-- **Strong duality** $I(\boldsymbol{\alpha}) = J(\boldsymbol{\alpha})$ on `paramSet`. -/
theorem hfPrimalVal_eq_hfDualVal (C : Matrix ιx ιy ℝ) (hμ : ∀ k, IsProbDist (μ k))
    (hν : ∀ l, IsProbDist (ν l)) (hα : α ∈ paramSet κx κy) :
    hfPrimalVal C μ ν α = hfDualVal C μ ν α := by
  obtain ⟨π, φ, ψ, hπ, hd, hEq⟩ := exists_isHFPrimalOptimal_and_isHFDualOptimal C hμ hν hα
  rw [← hπ.dotProduct_eq_hfPrimalVal, ← hd.dotProduct_eq_hfDualVal, hEq]

/-- Equivalence between `hfPrimalVal` and the matrix primal infimum. -/
theorem hfPrimalVal_eq_sInf_matrix (C : Matrix ιx ιy ℝ) (μ : κx → ιx → ℝ) (ν : κy → ιy → ℝ)
    (α : κx ⊕ κy → ℝ) : hfPrimalVal C μ ν α = sInf ((fun P ↦ frobeniusInner P C) ''
      {P | IsMatrixTransportPlan (paramSource μ α) (paramTarget ν α) P}) := by
  rw [hfPrimalVal_def]; congr 1; ext r; constructor
  · rintro ⟨π, hπ, rfl⟩; refine ⟨Matrix.unvecCol π, hπ, ?_⟩; dsimp only
    rw [frobeniusInner_comm, frobeniusInner_eq_vecCol_dotProduct,
      Matrix.vecCol_unvecCol]
  · rintro ⟨P, hP, rfl⟩; refine ⟨Matrix.vecCol P, isHFPrimalFeasible_vecCol_iff.mpr hP, ?_⟩
    dsimp only; rw [frobeniusInner_comm, frobeniusInner_eq_vecCol_dotProduct]

/-- Bridge equating `hfPrimalVal` to the infimum of `TauCeti.TransportMatrix.cost`. -/
theorem hfPrimalVal_eq_sInf_tauCeti_cost (C : Matrix ιx ιy ℝ) (hμ : ∀ k, IsProbDist (μ k))
    (hν : ∀ l, IsProbDist (ν l)) (hα : α ∈ paramSet κx κy) :
    hfPrimalVal C μ ν α = sInf ((fun T : TauCeti.TransportMatrix
        (isProbDist_paramSource hμ hα).toPMF (isProbDist_paramTarget hν hα).toPMF ↦
      T.cost (fun qp ↦ C qp.1 qp.2)) '' Set.univ) := by
  rw [hfPrimalVal_eq_sInf_matrix]; congr 1; ext r; constructor
  · rintro ⟨P, hP, rfl⟩
    exact ⟨hP.toTransportMatrix (isProbDist_paramSource hμ hα) (isProbDist_paramTarget hν hα),
      Set.mem_univ _, hP.toTransportMatrix_cost _ _ C⟩
  · rintro ⟨T, -, rfl⟩
    exact ⟨Matrix.of (fun i j ↦ T.toRealFun (i, j)),
      transportMatrix_toRealMatrix_isMatrixTransportPlan _ _ T,
      (transportMatrix_cost_eq_frobeniusInner _ _ T C).symm⟩

/-- Bridge equating `hfDualVal` to the supremum of `TauCeti.finiteDualValue`. -/
theorem hfDualVal_eq_sSup_tauCeti_finiteDualValue (C : Matrix ιx ιy ℝ)
    (hμ : ∀ k, IsProbDist (μ k)) (hν : ∀ l, IsProbDist (ν l)) (hα : α ∈ paramSet κx κy) :
    hfDualVal C μ ν α = sSup ((fun p : (ιx → ℝ) × (ιy → ℝ) ↦ TauCeti.finiteDualValue
        (isProbDist_paramSource hμ hα).toPMF (isProbDist_paramTarget hν hα).toPMF p.1 p.2) ''
      {p | IsHFDualFeasible C p.1 p.2}) := by
  rw [hfDualVal_def]; congr 1; ext r
  simp only [Set.mem_image, Set.mem_ofPred_eq, TauCeti.finiteDualValue_def,
    IsProbDist.toReal_toPMF_apply, dotProduct]
  constructor <;>
  · rintro ⟨⟨φ, ψ⟩, hfeas, rfl⟩
    exact ⟨(φ, ψ), hfeas, by congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _⟩
end HighFidelityLP

/-! ### 5. Regularity with respect to $\boldsymbol{\alpha}$ and discrete $c$-transforms -/

section Regularity
variable {κx κy ιx ιy : Type*} [Fintype κx] [Fintype κy] [Fintype ιx] [Fintype ιy]
variable {C : Matrix ιx ιy ℝ} {μ : κx → ιx → ℝ} {ν : κy → ιy → ℝ} {α α' : κx ⊕ κy → ℝ}

/-- Dual-optimal stability bound for $|J(\boldsymbol{\alpha}) - J(\boldsymbol{\alpha}')|$
in terms of optimal dual potentials and $\ell_1$ marginal differences. -/
theorem abs_hfDualVal_sub_le_of_isHFDualOptimal {φ φ' : ιx → ℝ} {ψ ψ' : ιy → ℝ}
    (hopt : IsHFDualOptimal C μ ν α φ ψ) (hopt' : IsHFDualOptimal C μ ν α' φ' ψ') :
    |hfDualVal C μ ν α - hfDualVal C μ ν α'| ≤
      max ‖φ‖ ‖φ'‖ * l1Norm (paramSource μ α - paramSource μ α') +
        max ‖ψ‖ ‖ψ'‖ * l1Norm (paramTarget ν α - paramTarget ν α') := by
  have hJ := hopt.dotProduct_eq_hfDualVal.symm
  have hJ' := hopt'.dotProduct_eq_hfDualVal.symm
  have hle1 : hfDualVal C μ ν α - hfDualVal C μ ν α' ≤
      φ ⬝ᵥ (paramSource μ α - paramSource μ α') + ψ ⬝ᵥ (paramTarget ν α - paramTarget ν α') := by
    have hadm : φ ⬝ᵥ paramSource μ α' + ψ ⬝ᵥ paramTarget ν α' ≤ hfDualVal C μ ν α' := by
      rw [hJ']; exact hopt'.le hopt.isHFDualFeasible
    rw [hJ, dotProduct_sub, dotProduct_sub]; linarith
  have hle2 : hfDualVal C μ ν α' - hfDualVal C μ ν α ≤
      φ' ⬝ᵥ (paramSource μ α' - paramSource μ α) + ψ' ⬝ᵥ (paramTarget ν α' - paramTarget ν α) := by
    have hadm : φ' ⬝ᵥ paramSource μ α + ψ' ⬝ᵥ paramTarget ν α ≤ hfDualVal C μ ν α := by
      rw [hJ]; exact hopt.le hopt'.isHFDualFeasible
    rw [hJ', dotProduct_sub, dotProduct_sub]; linarith
  have hbd : ∀ (u : ιx → ℝ) (v : ιy → ℝ) {Mx My : ℝ}, ‖u‖ ≤ Mx → ‖v‖ ≤ My →
      u ⬝ᵥ (paramSource μ α - paramSource μ α') + v ⬝ᵥ (paramTarget ν α - paramTarget ν α') ≤
        Mx * l1Norm (paramSource μ α - paramSource μ α') +
          My * l1Norm (paramTarget ν α - paramTarget ν α') := fun u v _ _ hux hvy ↦ add_le_add
    (((le_abs_self _).trans (abs_dotProduct_le_norm_mul_l1Norm u _)).trans
      (mul_le_mul_of_nonneg_right hux (l1Norm_nonneg _)))
    (((le_abs_self _).trans (abs_dotProduct_le_norm_mul_l1Norm v _)).trans
      (mul_le_mul_of_nonneg_right hvy (l1Norm_nonneg _)))
  have hb1 := hbd φ ψ (le_max_left ‖φ‖ ‖φ'‖) (le_max_left ‖ψ‖ ‖ψ'‖)
  have hb2 := hbd (-φ') (-ψ') (Mx := max ‖φ‖ ‖φ'‖) (My := max ‖ψ‖ ‖ψ'‖)
    (by rw [norm_neg]; exact le_max_right _ _) (by rw [norm_neg]; exact le_max_right _ _)
  rw [neg_dotProduct, neg_dotProduct, ← dotProduct_neg, ← dotProduct_neg, neg_sub, neg_sub] at hb2
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- Primal-optimal-value stability bound in terms of dual optimal potentials and marginal
differences. -/
theorem abs_hfPrimalVal_sub_le_of_isHFDualOptimal {φ φ' : ιx → ℝ} {ψ ψ' : ιy → ℝ}
    (hμ : ∀ k, IsProbDist (μ k)) (hν : ∀ l, IsProbDist (ν l))
    (hα : α ∈ paramSet κx κy) (hα' : α' ∈ paramSet κx κy)
    (hopt : IsHFDualOptimal C μ ν α φ ψ) (hopt' : IsHFDualOptimal C μ ν α' φ' ψ') :
    |hfPrimalVal C μ ν α - hfPrimalVal C μ ν α'| ≤
      max ‖φ‖ ‖φ'‖ * l1Norm (paramSource μ α - paramSource μ α') +
        max ‖ψ‖ ‖ψ'‖ * l1Norm (paramTarget ν α - paramTarget ν α') := by
  rw [hfPrimalVal_eq_hfDualVal C hμ hν hα, hfPrimalVal_eq_hfDualVal C hμ hν hα']
  exact abs_hfDualVal_sub_le_of_isHFDualOptimal hopt hopt'

private lemma l1Norm_sum_smul_le {κ ι : Type*} [Fintype κ] [Fintype ι]
    {f : κ → ι → ℝ} (hf : ∀ k, IsProbDist (f k)) (w : κ → ℝ) {B : ℝ} (hw : ∀ k, |w k| ≤ B) :
    l1Norm (∑ k : κ, w k • f k) ≤ Fintype.card κ * B := by
  calc
    l1Norm (∑ k : κ, w k • f k) ≤ ∑ k : κ, l1Norm (w k • f k) := l1Norm_sum_le _ _
    _ = ∑ k : κ, |w k| := Finset.sum_congr rfl fun k _ ↦ by
      rw [l1Norm_smul, l1Norm_eq_one_of_isProbDist (hf k), mul_one]
    _ ≤ ∑ _k : κ, B := Finset.sum_le_sum fun k _ ↦ hw k
    _ = Fintype.card κ * B := by simp [Finset.sum_const, nsmul_eq_mul]

/-- Lipschitz bound on the parametrized source marginal:
$\|\boldsymbol{\mu}(\boldsymbol{\alpha}) - \boldsymbol{\mu}(\boldsymbol{\alpha}')\|_1 \le
K_x \|\boldsymbol{\alpha} - \boldsymbol{\alpha}'\|_\infty$. -/
theorem l1Norm_paramSource_sub_le (hμ : ∀ k, IsProbDist (μ k)) (α α' : κx ⊕ κy → ℝ) :
    l1Norm (paramSource μ α - paramSource μ α') ≤ Fintype.card κx * ‖α - α'‖ := by
  have hsub : paramSource μ α - paramSource μ α' = ∑ k : κx, ((α - α') (.inl k)) • μ k := by
    ext i; simp [Finset.sum_apply, sub_mul]
  rw [hsub]
  exact l1Norm_sum_smul_le hμ _ fun k ↦ by
    simpa only [Real.norm_eq_abs] using norm_le_pi_norm (α - α') (.inl k)

/-- Lipschitz bound on the parametrized target marginal:
$\|\boldsymbol{\nu}(\boldsymbol{\alpha}) - \boldsymbol{\nu}(\boldsymbol{\alpha}')\|_1 \le
K_y \|\boldsymbol{\alpha} - \boldsymbol{\alpha}'\|_\infty$. -/
theorem l1Norm_paramTarget_sub_le (hν : ∀ l, IsProbDist (ν l)) (α α' : κx ⊕ κy → ℝ) :
    l1Norm (paramTarget ν α - paramTarget ν α') ≤ Fintype.card κy * ‖α - α'‖ := by
  have hsub : paramTarget ν α - paramTarget ν α' = ∑ l : κy, ((α - α') (.inr l)) • ν l := by
    ext j; simp [Finset.sum_apply, sub_mul]
  rw [hsub]
  exact l1Norm_sum_smul_le hν _ fun l ↦ by
    simpa only [Real.norm_eq_abs] using norm_le_pi_norm (α - α') (.inr l)

end Regularity

section CTransform

/-- Discrete $c$-transform $\varphi^c_j = \min_i (\mathbf{C}_{i,j} - \varphi_i)$. -/
def discreteCTransform {ιx ιy : Type*} [Fintype ιx] [Nonempty ιx]
    (C : Matrix ιx ιy ℝ) (φ : ιx → ℝ) : ιy → ℝ :=
  fun j ↦ Finset.univ.inf' Finset.univ_nonempty (fun i ↦ C i j - φ i)
theorem discreteCTransform_def {ιx ιy : Type*} [Fintype ιx] [Nonempty ιx]
    (C : Matrix ιx ιy ℝ) (φ : ιx → ℝ) : discreteCTransform C φ =
      fun j ↦ Finset.univ.inf' Finset.univ_nonempty (fun i ↦ C i j - φ i) := rfl
@[simp, grind =] theorem discreteCTransform_apply {ιx ιy : Type*} [Fintype ιx] [Nonempty ιx]
    (C : Matrix ιx ιy ℝ) (φ : ιx → ℝ) (j : ιy) :
    discreteCTransform C φ j = Finset.univ.inf' Finset.univ_nonempty (fun i ↦ C i j - φ i) := rfl

/-- Discrete $\bar{c}$-transform $\psi^{\bar{c}}_i = \min_j (\mathbf{C}_{i,j} - \psi_j)$. -/
def discreteBarCTransform {ιx ιy : Type*} [Fintype ιy] [Nonempty ιy]
    (C : Matrix ιx ιy ℝ) (ψ : ιy → ℝ) : ιx → ℝ :=
  fun i ↦ Finset.univ.inf' Finset.univ_nonempty (fun j ↦ C i j - ψ j)
theorem discreteBarCTransform_def {ιx ιy : Type*} [Fintype ιy] [Nonempty ιy]
    (C : Matrix ιx ιy ℝ) (ψ : ιy → ℝ) : discreteBarCTransform C ψ =
      fun i ↦ Finset.univ.inf' Finset.univ_nonempty (fun j ↦ C i j - ψ j) := rfl
@[simp, grind =] theorem discreteBarCTransform_apply {ιx ιy : Type*} [Fintype ιy] [Nonempty ιy]
    (C : Matrix ιx ιy ℝ) (ψ : ιy → ℝ) (i : ιx) :
    discreteBarCTransform C ψ i = Finset.univ.inf' Finset.univ_nonempty (fun j ↦ C i j - ψ j) :=
  rfl

/-- The pair `(φ, discreteCTransform C φ)` is always dual feasible. -/
theorem isHFDualFeasible_discreteCTransform {ιx ιy : Type*} [Fintype ιx] [Nonempty ιx]
    (C : Matrix ιx ιy ℝ) (φ : ιx → ℝ) : IsHFDualFeasible C φ (discreteCTransform C φ) :=
  fun i j ↦ by
    have hle : discreteCTransform C φ j ≤ C i j - φ i :=
      Finset.inf'_le (fun i' ↦ C i' j - φ i') (Finset.mem_univ i)
    linarith
/-- The pair `(discreteBarCTransform C ψ, ψ)` is always dual feasible. -/
theorem isHFDualFeasible_discreteBarCTransform {ιx ιy : Type*} [Fintype ιy] [Nonempty ιy]
    (C : Matrix ιx ιy ℝ) (ψ : ιy → ℝ) : IsHFDualFeasible C (discreteBarCTransform C ψ) ψ :=
  fun i j ↦ by
    have hle : discreteBarCTransform C ψ i ≤ C i j - ψ j :=
      Finset.inf'_le (fun j' ↦ C i j' - ψ j') (Finset.mem_univ j)
    linarith
/-- Any dual feasible partner `ψ` of `φ` is dominated pointwise by `discreteCTransform C φ`. -/
theorem le_discreteCTransform_of_isHFDualFeasible {ιx ιy : Type*} [Fintype ιx] [Nonempty ιx]
    {C : Matrix ιx ιy ℝ} {φ : ιx → ℝ} {ψ : ιy → ℝ} (h : IsHFDualFeasible C φ ψ) (j : ιy) :
    ψ j ≤ discreteCTransform C φ j :=
  Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ by linarith [h.le i j]
/-- Any dual feasible partner `φ` of `ψ` is dominated pointwise by `discreteBarCTransform C ψ`. -/
theorem le_discreteBarCTransform_of_isHFDualFeasible {ιx ιy : Type*} [Fintype ιy] [Nonempty ιy]
    {C : Matrix ιx ιy ℝ} {φ : ιx → ℝ} {ψ : ιy → ℝ} (h : IsHFDualFeasible C φ ψ) (i : ιx) :
    φ i ≤ discreteBarCTransform C ψ i :=
  Finset.le_inf' Finset.univ_nonempty _ fun j _ ↦ by linarith [h.le i j]

/-- Replacing `ψ` by `discreteCTransform C φ` preserves dual optimality. -/
theorem IsHFDualOptimal.discreteCTransform {κx κy ιx ιy : Type*} [Fintype κx] [Fintype κy]
    [Fintype ιx] [Nonempty ιx] [Fintype ιy] {C : Matrix ιx ιy ℝ} {μ : κx → ιx → ℝ}
    {ν : κy → ιy → ℝ} {α : κx ⊕ κy → ℝ} {φ : ιx → ℝ} {ψ : ιy → ℝ}
    (hopt : IsHFDualOptimal C μ ν α φ ψ) (hν : ∀ l, IsProbDist (ν l))
    (hα : α ∈ paramSet κx κy) :
    IsHFDualOptimal C μ ν α φ (Papers.arxiv_2604_09325.discreteCTransform C φ) := by
  refine ⟨isHFDualFeasible_discreteCTransform C φ, fun φ' ψ' h' ↦ ?_⟩
  have hmono : ψ ⬝ᵥ paramTarget ν α ≤
      Papers.arxiv_2604_09325.discreteCTransform C φ ⬝ᵥ paramTarget ν α :=
    Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right
      (le_discreteCTransform_of_isHFDualFeasible hopt.isHFDualFeasible j)
      ((isProbDist_paramTarget hν hα).nonneg j)
  linarith [hopt.le h']

/-- Replacing `φ` by `discreteBarCTransform C ψ` preserves dual optimality. -/
theorem IsHFDualOptimal.discreteBarCTransform {κx κy ιx ιy : Type*} [Fintype κx] [Fintype κy]
    [Fintype ιx] [Fintype ιy] [Nonempty ιy] {C : Matrix ιx ιy ℝ} {μ : κx → ιx → ℝ}
    {ν : κy → ιy → ℝ} {α : κx ⊕ κy → ℝ} {φ : ιx → ℝ} {ψ : ιy → ℝ}
    (hopt : IsHFDualOptimal C μ ν α φ ψ) (hμ : ∀ k, IsProbDist (μ k))
    (hα : α ∈ paramSet κx κy) :
    IsHFDualOptimal C μ ν α (Papers.arxiv_2604_09325.discreteBarCTransform C ψ) ψ := by
  refine ⟨isHFDualFeasible_discreteBarCTransform C ψ, fun φ' ψ' h' ↦ ?_⟩
  have hmono : φ ⬝ᵥ paramSource μ α ≤
      Papers.arxiv_2604_09325.discreteBarCTransform C ψ ⬝ᵥ paramSource μ α :=
    Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
      (le_discreteBarCTransform_of_isHFDualFeasible hopt.isHFDualFeasible i)
      ((isProbDist_paramSource hμ hα).nonneg i)
  linarith [hopt.le h']

/-- Subtracting a constant `a` from `φ` adds `a` to `discreteCTransform C φ`. -/
theorem discreteCTransform_sub_const {ιx ιy : Type*} [Fintype ιx] [Nonempty ιx]
    (C : Matrix ιx ιy ℝ) (φ : ιx → ℝ) (a : ℝ) (j : ιy) :
    discreteCTransform C (fun i ↦ φ i - a) j = discreteCTransform C φ j + a := by
  refine le_antisymm ?_ (Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ ?_)
  · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i ↦ C i j - φ i)
    have h1 := Finset.inf'_le (fun i ↦ C i j - (φ i - a)) (Finset.mem_univ i₀)
    rw [← discreteCTransform_apply] at h1
    have h2 : discreteCTransform C φ j = C i₀ j - φ i₀ := by rw [discreteCTransform_apply, hi₀]
    linarith
  · have h1 : discreteCTransform C φ j ≤ C i j - φ i :=
      Finset.inf'_le (fun i' ↦ C i' j - φ i') (Finset.mem_univ i)
    linarith

/-- Subtracting a constant `a` from `ψ` adds `a` to `discreteBarCTransform C ψ`. -/
theorem discreteBarCTransform_sub_const {ιx ιy : Type*} [Fintype ιy] [Nonempty ιy]
    (C : Matrix ιx ιy ℝ) (ψ : ιy → ℝ) (a : ℝ) (i : ιx) :
    discreteBarCTransform C (fun j ↦ ψ j - a) i = discreteBarCTransform C ψ i + a := by
  simpa only [discreteBarCTransform_apply, discreteCTransform_apply, Matrix.transpose_apply] using
    discreteCTransform_sub_const Cᵀ ψ a i

/-- Shifting `(φ, ψ)` by `(-a, +a)` preserves dual optimality for any parameter in `paramSet`. -/
theorem IsHFDualOptimal.sub_add_const {κx κy ιx ιy : Type*} [Fintype κx] [Fintype κy]
    [Fintype ιx] [Fintype ιy] {C : Matrix ιx ιy ℝ} {μ : κx → ιx → ℝ} {ν : κy → ιy → ℝ}
    {α : κx ⊕ κy → ℝ} {φ : ιx → ℝ} {ψ : ιy → ℝ} (hopt : IsHFDualOptimal C μ ν α φ ψ)
    (hμ : ∀ k, IsProbDist (μ k)) (hν : ∀ l, IsProbDist (ν l)) (hα : α ∈ paramSet κx κy)
    (a : ℝ) : IsHFDualOptimal C μ ν α (fun i ↦ φ i - a) (fun j ↦ ψ j + a) := by
  refine ⟨fun i j ↦ by linarith [hopt.isHFDualFeasible.le i j], fun φ' ψ' h' ↦ ?_⟩
  have hshift :
      (fun i ↦ φ i - a) ⬝ᵥ paramSource μ α + (fun j ↦ ψ j + a) ⬝ᵥ paramTarget ν α =
        φ ⬝ᵥ paramSource μ α + ψ ⬝ᵥ paramTarget ν α := by
    simp only [dotProduct, sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, (isProbDist_paramSource hμ hα).sum_eq_one,
      (isProbDist_paramTarget hν hα).sum_eq_one]
    ring
  rw [hshift]; exact hopt.le h'

/-- Bridge identifying `discreteCTransform` with `TauCeti.cTransform`. -/
theorem coe_discreteCTransform_eq_tauCeti_cTransform {ιx ιy : Type*} [Fintype ιx] [Nonempty ιx]
    (C : Matrix ιx ιy ℝ) (φ : ιx → ℝ) (j : ιy) : ((discreteCTransform C φ j : ℝ) : EReal) =
      TauCeti.cTransform (fun qp : ιx × ιy ↦ C qp.1 qp.2) (fun i ↦ (φ i : EReal)) j := by
  have hbdd : BddBelow (Set.range fun i : ιx ↦ C i j - φ i) :=
    Set.Finite.bddBelow (Set.finite_range _)
  rw [TauCeti.cTransform_coe _ _ _ hbdd, EReal.coe_eq_coe_iff, discreteCTransform_apply]
  exact le_antisymm
    (le_ciInf fun i ↦ Finset.inf'_le (fun i' ↦ C i' j - φ i') (Finset.mem_univ i))
    (Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ ciInf_le hbdd i)

/-- Bridge identifying `discreteBarCTransform` with `TauCeti.cTransformSymm`. -/
theorem coe_discreteBarCTransform_eq_tauCeti_cTransformSymm {ιx ιy : Type*} [Fintype ιy]
    [Nonempty ιy] (C : Matrix ιx ιy ℝ) (ψ : ιy → ℝ) (i : ιx) :
    ((discreteBarCTransform C ψ i : ℝ) : EReal) =
      TauCeti.cTransformSymm (fun qp : ιx × ιy ↦ C qp.1 qp.2) (fun j ↦ (ψ j : EReal)) i := by
  have hbdd : BddBelow (Set.range fun j : ιy ↦ C i j - ψ j) :=
    Set.Finite.bddBelow (Set.finite_range _)
  rw [TauCeti.cTransformSymm_coe _ _ _ hbdd, EReal.coe_eq_coe_iff, discreteBarCTransform_apply]
  exact le_antisymm
    (le_ciInf fun j ↦ Finset.inf'_le (fun j' ↦ C i j' - ψ j') (Finset.mem_univ j))
    (Finset.le_inf' Finset.univ_nonempty _ fun j _ ↦ ciInf_le hbdd j)

open scoped Matrix.Norms.Elementwise in
/-- Oscillation bound for the discrete $c$-transform:
$|\varphi^c_j - \varphi^c_{j'}| \le 2 \|\mathbf{C}\|_\infty$. -/
theorem abs_discreteCTransform_sub_le {ιx ιy : Type*} [Fintype ιx] [Nonempty ιx] [Fintype ιy]
    (C : Matrix ιx ιy ℝ) (φ : ιx → ℝ) (j j' : ιy) :
    |discreteCTransform C φ j - discreteCTransform C φ j'| ≤ 2 * ‖C‖ := by
  have hkey : ∀ a b : ιy, discreteCTransform C φ a ≤ discreteCTransform C φ b + 2 * ‖C‖ :=
    fun a b ↦ by
      have hpt : ∀ i : ιx, discreteCTransform C φ a ≤ (C i b - φ i) + 2 * ‖C‖ := fun i ↦ by
        have ha : discreteCTransform C φ a ≤ C i a - φ i :=
          Finset.inf'_le (fun i' ↦ C i' a - φ i') (Finset.mem_univ i)
        have hca : C i a ≤ ‖C‖ :=
          (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using Matrix.norm_apply_le_norm C)
        have hcb : -‖C‖ ≤ C i b :=
          neg_le_of_abs_le (by simpa only [Real.norm_eq_abs] using Matrix.norm_apply_le_norm C)
        linarith
      obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i ↦ C i b - φ i)
      rw [discreteCTransform_apply C φ b, hi₀]; exact hpt i₀
  exact abs_le.2 ⟨by linarith [hkey j' j], by linarith [hkey j j']⟩

open scoped Matrix.Norms.Elementwise in
/-- Oscillation bound for the discrete $\bar{c}$-transform:
$|\psi^{\bar{c}}_i - \psi^{\bar{c}}_{i'}| \le 2 \|\mathbf{C}\|_\infty$. -/
theorem abs_discreteBarCTransform_sub_le {ιx ιy : Type*} [Fintype ιx] [Fintype ιy] [Nonempty ιy]
    (C : Matrix ιx ιy ℝ) (ψ : ιy → ℝ) (i i' : ιx) :
    |discreteBarCTransform C ψ i - discreteBarCTransform C ψ i'| ≤ 2 * ‖C‖ := by
  have h := abs_discreteCTransform_sub_le Cᵀ ψ i i'
  simpa only [Matrix.norm_transpose, discreteCTransform_apply, discreteBarCTransform_apply,
    Matrix.transpose_apply] using h
end CTransform

section PotentialBoundsAndContinuity
open scoped Matrix.Norms.Elementwise
variable {κx κy ιx ιy : Type*} [Fintype κx] [Fintype κy] [Fintype ιx] [Fintype ιy]
variable {μ : κx → ιx → ℝ} {ν : κy → ιy → ℝ} {α α' : κx ⊕ κy → ℝ}

/-- Existence of bounded dual optimal potentials $(\varphi_*(\boldsymbol{\alpha}),
\psi_*(\boldsymbol{\alpha}))$ satisfying $0 \le \varphi_* \le 2 \|\mathbf{C}\|_\infty$ and
$-3 \|\mathbf{C}\|_\infty \le \psi_* \le \|\mathbf{C}\|_\infty$. -/
theorem exists_isHFDualOptimal_bounds (C : Matrix ιx ιy ℝ)
    (hμ : ∀ k, IsProbDist (μ k)) (hν : ∀ l, IsProbDist (ν l)) (hα : α ∈ paramSet κx κy) :
    ∃ (φ : ιx → ℝ) (ψ : ιy → ℝ), IsHFDualOptimal C μ ν α φ ψ ∧
      (∀ i, 0 ≤ φ i ∧ φ i ≤ 2 * ‖C‖) ∧ (∀ j, -3 * ‖C‖ ≤ ψ j ∧ ψ j ≤ ‖C‖) ∧
      ‖φ‖ ≤ 2 * ‖C‖ ∧ ‖ψ‖ ≤ 3 * ‖C‖ := by
  have _hx : Nonempty ιx := (isProbDist_paramSource hμ hα).nonempty
  have _hy : Nonempty ιy := (isProbDist_paramTarget hν hα).nonempty
  obtain ⟨φ₀, ψ₀, hopt₀⟩ := exists_isHFDualOptimal C hμ hν hα
  let ψ₁ := discreteCTransform C φ₀
  let φ₁ := discreteBarCTransform C ψ₁
  have hopt₂ := (hopt₀.discreteCTransform hν hα).discreteBarCTransform hμ hα
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty φ₁
  let lam := φ₁ i₀
  let φ₂ : ιx → ℝ := fun i ↦ φ₁ i - lam
  let ψ₃ := discreteCTransform C φ₂
  have hopt₄ := (hopt₂.sub_add_const hμ hν hα lam).discreteCTransform hν hα
  have hφ_bounds : ∀ i, 0 ≤ φ₂ i ∧ φ₂ i ≤ 2 * ‖C‖ := fun i ↦ by
    have hmin : φ₁ i₀ ≤ φ₁ i := by rw [← hi₀]; exact Finset.inf'_le φ₁ (Finset.mem_univ i)
    have hosc := abs_discreteBarCTransform_sub_le C ψ₁ i i₀
    rw [abs_le] at hosc
    exact ⟨sub_nonneg.mpr hmin, by dsimp only [φ₂, lam]; linarith [hosc.2]⟩
  have hψ_bounds : ∀ j, -3 * ‖C‖ ≤ ψ₃ j ∧ ψ₃ j ≤ ‖C‖ := fun j ↦ by
    have hlb : -3 * ‖C‖ ≤ ψ₃ j := Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ by
      have hci : -‖C‖ ≤ C i j :=
        neg_le_of_abs_le (by simpa only [Real.norm_eq_abs] using Matrix.norm_apply_le_norm C)
      linarith [(hφ_bounds i).2]
    have hub : ψ₃ j ≤ ‖C‖ := by
      have h0 : ψ₃ j ≤ C i₀ j - φ₂ i₀ := Finset.inf'_le (fun i ↦ C i j - φ₂ i) (Finset.mem_univ i₀)
      have hφi₀ : φ₂ i₀ = 0 := sub_self (φ₁ i₀)
      have hci₀ : C i₀ j ≤ ‖C‖ :=
        (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using Matrix.norm_apply_le_norm C)
      linarith
    exact ⟨hlb, hub⟩
  have hφ_norm : ‖φ₂‖ ≤ 2 * ‖C‖ := by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i; rw [Real.norm_eq_abs, abs_of_nonneg (hφ_bounds i).1]; exact (hφ_bounds i).2
  have hψ_norm : ‖ψ₃‖ ≤ 3 * ‖C‖ := by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro j; rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [(hψ_bounds j).1], by linarith [(hψ_bounds j).2, norm_nonneg C]⟩
  exact ⟨φ₂, ψ₃, hopt₄, hφ_bounds, hψ_bounds, hφ_norm, hψ_norm⟩

/-- Symmetric existence of bounded dual optimal potentials $(\varphi_*(\boldsymbol{\alpha}),
\psi_*(\boldsymbol{\alpha}))$ satisfying $0 \le \psi_* \le 2 \|\mathbf{C}\|_\infty$ and
$-3 \|\mathbf{C}\|_\infty \le \varphi_* \le \|\mathbf{C}\|_\infty$. -/
theorem exists_isHFDualOptimal_symm_bounds (C : Matrix ιx ιy ℝ)
    (hμ : ∀ k, IsProbDist (μ k)) (hν : ∀ l, IsProbDist (ν l)) (hα : α ∈ paramSet κx κy) :
    ∃ (φ : ιx → ℝ) (ψ : ιy → ℝ), IsHFDualOptimal C μ ν α φ ψ ∧
      (∀ j, 0 ≤ ψ j ∧ ψ j ≤ 2 * ‖C‖) ∧ (∀ i, -3 * ‖C‖ ≤ φ i ∧ φ i ≤ ‖C‖) ∧
      ‖ψ‖ ≤ 2 * ‖C‖ ∧ ‖φ‖ ≤ 3 * ‖C‖ := by
  let αs : κy ⊕ κx → ℝ := α ∘ Sum.swap
  have hαs : αs ∈ paramSet κy κx := ⟨fun s ↦ hα.1 (Sum.swap s), hα.2.2, hα.2.1⟩
  obtain ⟨ψ, φ, hopt, hψb, hφb, hψn, hφn⟩ := exists_isHFDualOptimal_bounds Cᵀ hν hμ hαs
  rw [Matrix.norm_transpose] at hψb hφb hψn hφn
  refine ⟨φ, ψ, ⟨fun i j ↦ ?_, fun φ' ψ' h' ↦ ?_⟩, hψb, hφb, hψn, hφn⟩
  · simpa only [Matrix.transpose_apply, add_comm] using hopt.isHFDualFeasible.le j i
  · have hle := hopt.le (φ' := ψ') (ψ' := φ') fun j i ↦ by
      simpa only [Matrix.transpose_apply, add_comm] using h'.le i j
    have hsrc : paramSource ν αs = paramTarget ν α := by
      ext j; simp [paramSource_apply, paramTarget_apply, αs]
    have htgt : paramTarget μ αs = paramSource μ α := by
      ext i; simp [paramSource_apply, paramTarget_apply, αs]
    rw [hsrc, htgt] at hle; linarith

private lemma abs_hfDualVal_sub_le_of_bounds (C : Matrix ιx ιy ℝ)
    (hμ : ∀ k, IsProbDist (μ k)) (hν : ∀ l, IsProbDist (ν l))
    {Mφ Mψ : ℝ} (hMφ : 0 ≤ Mφ) (hMψ : 0 ≤ Mψ)
    (hα : ∃ φ ψ, IsHFDualOptimal C μ ν α φ ψ ∧ ‖φ‖ ≤ Mφ ∧ ‖ψ‖ ≤ Mψ)
    (hα' : ∃ φ' ψ', IsHFDualOptimal C μ ν α' φ' ψ' ∧ ‖φ'‖ ≤ Mφ ∧ ‖ψ'‖ ≤ Mψ) :
    |hfDualVal C μ ν α - hfDualVal C μ ν α'| ≤
      (Mφ * Fintype.card κx + Mψ * Fintype.card κy) * ‖α - α'‖ := by
  obtain ⟨φ, ψ, hopt, hφ, hψ⟩ := hα
  obtain ⟨φ', ψ', hopt', hφ', hψ'⟩ := hα'
  calc
    |hfDualVal C μ ν α - hfDualVal C μ ν α'|
        ≤ max ‖φ‖ ‖φ'‖ * l1Norm (paramSource μ α - paramSource μ α') +
            max ‖ψ‖ ‖ψ'‖ * l1Norm (paramTarget ν α - paramTarget ν α') :=
      abs_hfDualVal_sub_le_of_isHFDualOptimal hopt hopt'
    _ ≤ Mφ * (Fintype.card κx * ‖α - α'‖) + Mψ * (Fintype.card κy * ‖α - α'‖) :=
      add_le_add (mul_le_mul (max_le hφ hφ') (l1Norm_paramSource_sub_le hμ α α')
          (l1Norm_nonneg _) hMφ)
        (mul_le_mul (max_le hψ hψ') (l1Norm_paramTarget_sub_le hν α α')
          (l1Norm_nonneg _) hMψ)
    _ = (Mφ * Fintype.card κx + Mψ * Fintype.card κy) * ‖α - α'‖ := by ring

/-- Quantitative Lipschitz continuity of the dual optimal value $J(\boldsymbol{\alpha})$ on
$\mathcal{A}$. -/
theorem abs_hfDualVal_sub_le (C : Matrix ιx ιy ℝ) (hμ : ∀ k, IsProbDist (μ k))
    (hν : ∀ l, IsProbDist (ν l)) (hα : α ∈ paramSet κx κy) (hα' : α' ∈ paramSet κx κy) :
    |hfDualVal C μ ν α - hfDualVal C μ ν α'| ≤
      ‖C‖ * (2 * (max (Fintype.card κx) (Fintype.card κy) : ℝ) +
        3 * (min (Fintype.card κx) (Fintype.card κy) : ℝ)) * ‖α - α'‖ := by
  have h1 : |hfDualVal C μ ν α - hfDualVal C μ ν α'| ≤
      ‖C‖ * (2 * (Fintype.card κx : ℝ) + 3 * (Fintype.card κy : ℝ)) * ‖α - α'‖ := by
    have hb := abs_hfDualVal_sub_le_of_bounds C hμ hν (Mφ := 2 * ‖C‖) (Mψ := 3 * ‖C‖)
      (by positivity) (by positivity)
      (let ⟨φ, ψ, ho, _, _, hp, hq⟩ := exists_isHFDualOptimal_bounds C hμ hν hα
       ⟨φ, ψ, ho, hp, hq⟩)
      (let ⟨φ, ψ, ho, _, _, hp, hq⟩ := exists_isHFDualOptimal_bounds C hμ hν hα'
       ⟨φ, ψ, ho, hp, hq⟩)
    linarith
  have h2 : |hfDualVal C μ ν α - hfDualVal C μ ν α'| ≤
      ‖C‖ * (2 * (Fintype.card κy : ℝ) + 3 * (Fintype.card κx : ℝ)) * ‖α - α'‖ := by
    have hb := abs_hfDualVal_sub_le_of_bounds C hμ hν (Mφ := 3 * ‖C‖) (Mψ := 2 * ‖C‖)
      (by positivity) (by positivity)
      (let ⟨φ, ψ, ho, _, _, hq, hp⟩ := exists_isHFDualOptimal_symm_bounds C hμ hν hα
       ⟨φ, ψ, ho, hp, hq⟩)
      (let ⟨φ, ψ, ho, _, _, hq, hp⟩ := exists_isHFDualOptimal_symm_bounds C hμ hν hα'
       ⟨φ, ψ, ho, hp, hq⟩)
    linarith
  rcases le_total (Fintype.card κx) (Fintype.card κy) with hxy | hyx
  · have hxy' : (Fintype.card κx : ℝ) ≤ Fintype.card κy := Nat.cast_le.mpr hxy
    rwa [max_eq_right hxy', min_eq_left hxy']
  · have hyx' : (Fintype.card κy : ℝ) ≤ Fintype.card κx := Nat.cast_le.mpr hyx
    rwa [max_eq_left hyx', min_eq_right hyx']

/-- Quantitative Lipschitz continuity of the primal optimal value $I(\boldsymbol{\alpha})$ on
$\mathcal{A}$. -/
theorem abs_hfPrimalVal_sub_le (C : Matrix ιx ιy ℝ) (hμ : ∀ k, IsProbDist (μ k))
    (hν : ∀ l, IsProbDist (ν l)) (hα : α ∈ paramSet κx κy) (hα' : α' ∈ paramSet κx κy) :
    |hfPrimalVal C μ ν α - hfPrimalVal C μ ν α'| ≤
      ‖C‖ * (2 * (max (Fintype.card κx) (Fintype.card κy) : ℝ) +
        3 * (min (Fintype.card κx) (Fintype.card κy) : ℝ)) * ‖α - α'‖ := by
  rw [hfPrimalVal_eq_hfDualVal C hμ hν hα, hfPrimalVal_eq_hfDualVal C hμ hν hα']
  exact abs_hfDualVal_sub_le C hμ hν hα hα'

/-- Continuity of the dual optimal value $J(\boldsymbol{\alpha})$ on `paramSet κx κy`. -/
theorem continuousOn_hfDualVal (C : Matrix ιx ιy ℝ)
    (hμ : ∀ k, IsProbDist (μ k)) (hν : ∀ l, IsProbDist (ν l)) :
    ContinuousOn (hfDualVal C μ ν) (paramSet κx κy) := by
  let L : ℝ≥0 := ⟨‖C‖ * (2 * (max (Fintype.card κx) (Fintype.card κy) : ℝ) +
      3 * (min (Fintype.card κx) (Fintype.card κy) : ℝ)), by positivity⟩
  have hLip : LipschitzOnWith L (hfDualVal C μ ν) (paramSet κx κy) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro α hα α' hα'; rw [Real.dist_eq, dist_eq_norm]
    exact abs_hfDualVal_sub_le C hμ hν hα hα'
  exact hLip.continuousOn

/-- Continuity of the primal optimal value $I(\boldsymbol{\alpha})$ on `paramSet κx κy`. -/
theorem continuousOn_hfPrimalVal (C : Matrix ιx ιy ℝ)
    (hμ : ∀ k, IsProbDist (μ k)) (hν : ∀ l, IsProbDist (ν l)) :
    ContinuousOn (hfPrimalVal C μ ν) (paramSet κx κy) :=
  (continuousOn_hfDualVal C hμ hν).congr fun _ hα ↦ hfPrimalVal_eq_hfDualVal C hμ hν hα

end PotentialBoundsAndContinuity

end Papers.arxiv_2604_09325
