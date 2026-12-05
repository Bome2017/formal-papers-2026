module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abigail Langbridge, Martin Corless, Robert
   Shorten, "Sinkhorn-Knopp balancing with generalised martingale-type constraints",
   arXiv:2606.26739, https://arxiv.org/abs/2606.26739. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.EntropicMirror
public import Mathlib.Data.Matrix.Basic
public import TauCeti.Data.Matrix.Scaling.Basic

import Mathlib.Analysis.Convex.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Order.Basic

/-!
# Regularised Optimal Transport with Generalised Linear and Marginal Constraints

Core problem formulations for entropically regularised discrete optimal transport with hard zero
constraints on forbidden source-target pairs, general linear equality and KL-penalised
transportation constraints (including martingale-type constraints), and selectively relaxed
marginal constraints.

## Main declarations

- `AllowablePlans`, `PosSupportPlans`, `HasNonemptyRowsCols`: sets and support conditions for
  transport plans constrained to vanish outside an allowed index set `Z`.
- `PosOrthant`, `NonnegOrthant`, `weightedKL`: positive and nonnegative orthants and weighted
  vector Kullback-Leibler divergence.
- `matrixKL`, `gibbsKernel`, `cost_add_kl_eq_gibbs_kl`, `isMinOn_cost_add_kl_iff`: matrix
  Kullback-Leibler divergence and absorption of linear transport costs into the Gibbs kernel.
- `genOTObj`, `SatisfiesGenConst`, `GenOTFeasibleSet`, `genOTSlackObj`,
  `SatisfiesGenSlackConst`, `isMinOn_genOTObj_iff_slack`: general constrained regularised OT
  problem and its equivalent slack-variable formulation.
- `relaxedMarginalsObj`, `SatisfiesRelaxedMarginals`, `RelaxedMarginalsFeasibleSet`,
  `satisfiesRelaxedMarginals_univ_iff`: selectively relaxed marginal OT formulation and its
  bridge to `Matrix.HasMarginals`.
- `martingaleConstraint_iff`, `equalUtilityConstraint_iff`, `exsimple_infeasible`,
  `exsimple2_unique_feasible_boundary`: martingale and subgroup fairness constraints and
  benchmark examples.

## Source correspondence

- `arxiv.tex` (`arXiv:2606.26739`): Section 2,
  Eqs. `(1)`--`(20)`, Examples `\label{eq:exsimple}` and `\label{eq:exsimple2}`, Section 4, and
  Section 5.
-/

@[expose] public section

open Filter Finset Matrix Optimization Real Set

namespace Papers.arxiv_2606_26739

/-! ### Orthants and weighted vector KL divergence -/

section VectorKL

variable {ι : Type*}

/-- The strictly positive orthant `𝒳 = ℝ^ι_{++}`. -/
def PosOrthant (ι : Type*) : Set (ι → ℝ) :=
  {x | ∀ i : ι, 0 < x i}

/-- The nonnegative orthant `𝒳̄ = ℝ^ι_+`. -/
def NonnegOrthant (ι : Type*) : Set (ι → ℝ) :=
  {x | ∀ i : ι, 0 ≤ x i}

@[simp]
theorem mem_posOrthant_iff {x : ι → ℝ} : x ∈ PosOrthant ι ↔ ∀ i : ι, 0 < x i :=
  Iff.rfl

@[simp]
theorem mem_nonnegOrthant_iff {x : ι → ℝ} : x ∈ NonnegOrthant ι ↔ ∀ i : ι, 0 ≤ x i :=
  Iff.rfl

theorem posOrthant_subset_nonnegOrthant (ι : Type*) : PosOrthant ι ⊆ NonnegOrthant ι :=
  fun _ hx i ↦ (hx i).le

theorem convex_posOrthant (ι : Type*) : Convex ℝ (PosOrthant ι) := by
  intro x hx y hy a b ha hb hab i
  rcases eq_or_lt_of_le ha with rfl | ha'
  · have hb1 : b = 1 := by linarith
    subst hb1; simpa using hy i
  · exact add_pos_of_pos_of_nonneg (mul_pos ha' (hx i)) (mul_nonneg hb (hy i).le)

theorem convex_nonnegOrthant (ι : Type*) : Convex ℝ (NonnegOrthant ι) :=
  fun _ hx _ hy _ _ ha hb _ i ↦ add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i))

/-- Weighted scalar Kullback-Leibler divergence `∑_i γ_i kl(x_i | xtilde_i)`. -/
noncomputable def weightedKL [Fintype ι] (γ : ι → ℝ) (x xtilde : ι → ℝ) : ℝ :=
  ∑ i : ι, γ i * klDivergenceScalar (x i) (xtilde i)

theorem weightedKL_def [Fintype ι] (γ : ι → ℝ) (x xtilde : ι → ℝ) :
    weightedKL γ x xtilde = ∑ i : ι, γ i * klDivergenceScalar (x i) (xtilde i) :=
  rfl

@[simp]
theorem weightedKL_self [Fintype ι] (γ : ι → ℝ) (x : ι → ℝ) :
    weightedKL γ x x = 0 := by
  simp [weightedKL_def]

theorem weightedKL_nonneg [Fintype ι] {γ x xtilde : ι → ℝ}
    (hγ : ∀ i, 0 ≤ γ i) (hx : x ∈ NonnegOrthant ι) (hxtilde : xtilde ∈ PosOrthant ι) :
    0 ≤ weightedKL γ x xtilde :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (hγ i) (klDivergenceScalar_nonneg (hx i) (hxtilde i))

theorem weightedKL_eq_zero_iff [Fintype ι] {γ x xtilde : ι → ℝ}
    (hγ : ∀ i, 0 < γ i) (hx : x ∈ NonnegOrthant ι) (hxtilde : xtilde ∈ PosOrthant ι) :
    weightedKL γ x xtilde = 0 ↔ x = xtilde := by
  rw [weightedKL_def, Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ ↦ mul_nonneg (hγ i).le (klDivergenceScalar_nonneg (hx i) (hxtilde i)))]
  constructor
  · intro h
    ext i
    have hi : klDivergenceScalar (x i) (xtilde i) = 0 :=
      (mul_eq_zero.mp (h i (Finset.mem_univ i))).resolve_left (hγ i).ne'
    exact ((klDivergenceScalar_eq_zero_iff (hx i) (hxtilde i)).mp hi).symm
  · rintro rfl i _
    simp

end VectorKL

/-! ### Allowable transport plans and zero-pattern constraints -/

section ZeroConstraints

variable {ι κ : Type*}

/-- The set `𝒯` of allowable transport plans `T : Matrix ι κ ℝ` that are entrywise nonnegative
and vanish outside the allowed pair set `Z : Finset (ι × κ)`. -/
def AllowablePlans (Z : Finset (ι × κ)) : Set (Matrix ι κ ℝ) :=
  {T | (∀ i j, 0 ≤ T i j) ∧ ∀ i j, (i, j) ∉ Z → T i j = 0}

/-- The relative interior `𝒯₊₊` of `AllowablePlans Z`, consisting of plans strictly positive on
`Z` and zero outside `Z`. -/
def PosSupportPlans (Z : Finset (ι × κ)) : Set (Matrix ι κ ℝ) :=
  {T | (∀ p ∈ Z, 0 < T p.1 p.2) ∧ ∀ i j, (i, j) ∉ Z → T i j = 0}

/-- Non-degeneracy of the support `Z`: every source `i` has at least one allowed target `j` and
every target `j` has at least one allowed source `i`. -/
def HasNonemptyRowsCols (Z : Finset (ι × κ)) : Prop :=
  (∀ i : ι, ∃ j : κ, (i, j) ∈ Z) ∧ (∀ j : κ, ∃ i : ι, (i, j) ∈ Z)

@[simp]
theorem mem_allowablePlans_iff {Z : Finset (ι × κ)} {T : Matrix ι κ ℝ} :
    T ∈ AllowablePlans Z ↔ (∀ i j, 0 ≤ T i j) ∧ ∀ i j, (i, j) ∉ Z → T i j = 0 :=
  Iff.rfl

@[simp]
theorem mem_posSupportPlans_iff {Z : Finset (ι × κ)} {T : Matrix ι κ ℝ} :
    T ∈ PosSupportPlans Z ↔ (∀ p ∈ Z, 0 < T p.1 p.2) ∧ ∀ i j, (i, j) ∉ Z → T i j = 0 :=
  Iff.rfl

/-- Every strictly positive supported plan is an allowable plan. -/
theorem posSupportPlans_subset_allowablePlans (Z : Finset (ι × κ)) :
    PosSupportPlans Z ⊆ AllowablePlans Z := by
  intro T ⟨hpos, hzero⟩
  refine ⟨fun i j ↦ ?_, hzero⟩
  by_cases hij : (i, j) ∈ Z
  · exact (hpos (i, j) hij).le
  · exact (hzero i j hij).ge

/-- `AllowablePlans Z` is a convex subset of `Matrix ι κ ℝ`. -/
theorem convex_allowablePlans (Z : Finset (ι × κ)) : Convex ℝ (AllowablePlans Z) := by
  intro T₁ hT₁ T₂ hT₂ a b ha hb _
  refine ⟨fun i j ↦ ?_, fun i j hij ↦ ?_⟩
  · dsimp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hT₁.1 i j)) (mul_nonneg hb (hT₂.1 i j))
  · dsimp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    rw [hT₁.2 i j hij, hT₂.2 i j hij, mul_zero, mul_zero, add_zero]

/-- If `T ∈ AllowablePlans Z`, the row sum of row `i` restricts to pairs in `Z` with first
coordinate `i`. -/
theorem sum_row_eq_sum_filter_mem [Fintype κ] [DecidableEq ι]
    {Z : Finset (ι × κ)} {T : Matrix ι κ ℝ} (hT : T ∈ AllowablePlans Z) (i : ι) :
    ∑ j : κ, T i j = ∑ p ∈ Z with p.1 = i, T p.1 p.2 := by
  symm
  refine Finset.sum_bij_ne_zero (fun p _ _ ↦ p.2) (fun _ _ _ ↦ Finset.mem_univ _)
    (fun p₁ hp₁ _ p₂ hp₂ _ h ↦ Prod.ext
      ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm) h)
    (fun j _ hne ↦ ⟨(i, j), Finset.mem_filter.mpr ⟨?_, rfl⟩, hne, rfl⟩)
    (fun p hp _ ↦ by rw [(Finset.mem_filter.mp hp).2])
  by_contra hij
  exact hne (hT.2 i j hij)

/-- If `T ∈ AllowablePlans Z`, the column sum of column `j` restricts to pairs in `Z` with second
coordinate `j`. -/
theorem sum_col_eq_sum_filter_mem [Fintype ι] [DecidableEq κ]
    {Z : Finset (ι × κ)} {T : Matrix ι κ ℝ} (hT : T ∈ AllowablePlans Z) (j : κ) :
    ∑ i : ι, T i j = ∑ p ∈ Z with p.2 = j, T p.1 p.2 := by
  symm
  refine Finset.sum_bij_ne_zero (fun p _ _ ↦ p.1) (fun _ _ _ ↦ Finset.mem_univ _)
    (fun p₁ hp₁ _ p₂ hp₂ _ h ↦ Prod.ext h
      ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm))
    (fun i _ hne ↦ ⟨(i, j), Finset.mem_filter.mpr ⟨?_, rfl⟩, hne, rfl⟩)
    (fun p hp _ ↦ by rw [(Finset.mem_filter.mp hp).2])
  by_contra hij
  exact hne (hT.2 i j hij)

end ZeroConstraints

/-! ### Matrix KL divergence and Gibbs kernel reduction -/

section MatrixKL

variable {ι κ : Type*}

/-- Matrix Kullback-Leibler divergence `KL(T | Ttilde)` summed over allowed index pairs `Z`. -/
noncomputable def matrixKL (Z : Finset (ι × κ)) (T Ttilde : Matrix ι κ ℝ) : ℝ :=
  ∑ p ∈ Z, klDivergenceScalar (T p.1 p.2) (Ttilde p.1 p.2)

theorem matrixKL_def (Z : Finset (ι × κ)) (T Ttilde : Matrix ι κ ℝ) :
    matrixKL Z T Ttilde = ∑ p ∈ Z, klDivergenceScalar (T p.1 p.2) (Ttilde p.1 p.2) :=
  rfl

@[simp]
theorem matrixKL_self (Z : Finset (ι × κ)) (T : Matrix ι κ ℝ) :
    matrixKL Z T T = 0 := by
  simp [matrixKL_def]

/-- Nonnegativity of `matrixKL Z T Ttilde` for `T ∈ AllowablePlans Z` and `Ttilde > 0` on `Z`. -/
theorem matrixKL_nonneg {Z : Finset (ι × κ)} {T Ttilde : Matrix ι κ ℝ}
    (hT : T ∈ AllowablePlans Z) (hTtilde : ∀ p ∈ Z, 0 < Ttilde p.1 p.2) :
    0 ≤ matrixKL Z T Ttilde :=
  Finset.sum_nonneg fun p hp ↦ klDivergenceScalar_nonneg (hT.1 p.1 p.2) (hTtilde p hp)

/-- Definiteness of `matrixKL Z T Ttilde` for allowable plans with positive reference on `Z`. -/
theorem matrixKL_eq_zero_iff {Z : Finset (ι × κ)} {T Ttilde : Matrix ι κ ℝ}
    (hT : T ∈ AllowablePlans Z) (hTtilde_mem : Ttilde ∈ AllowablePlans Z)
    (hTtilde : ∀ p ∈ Z, 0 < Ttilde p.1 p.2) :
    matrixKL Z T Ttilde = 0 ↔ T = Ttilde := by
  rw [matrixKL_def, Finset.sum_eq_zero_iff_of_nonneg
    (fun p hp ↦ klDivergenceScalar_nonneg (hT.1 p.1 p.2) (hTtilde p hp))]
  constructor
  · intro h
    ext i j
    by_cases hij : (i, j) ∈ Z
    · exact ((klDivergenceScalar_eq_zero_iff (hT.1 i j) (hTtilde (i, j) hij)).mp
        (h (i, j) hij)).symm
    · rw [hT.2 i j hij, hTtilde_mem.2 i j hij]
  · rintro rfl p _
    exact klDivergenceScalar_self _

/-- The Gibbs kernel `K` obtained by absorbing transport costs `c` at regularisation `γ₀` into
the reference plan `Ttilde`: `K i j = Ttilde i j * exp (-c i j / γ₀)` for `(i, j) ∈ Z` and `0`
otherwise. -/
noncomputable def gibbsKernel [DecidableEq ι] [DecidableEq κ]
    (Z : Finset (ι × κ)) (Ttilde c : Matrix ι κ ℝ) (γ₀ : ℝ) : Matrix ι κ ℝ :=
  Matrix.of fun i j ↦ if (i, j) ∈ Z then Ttilde i j * Real.exp (-c i j / γ₀) else 0

@[simp]
theorem gibbsKernel_apply_of_mem [DecidableEq ι] [DecidableEq κ]
    {Z : Finset (ι × κ)} (Ttilde c : Matrix ι κ ℝ) (γ₀ : ℝ) {i : ι} {j : κ} (hij : (i, j) ∈ Z) :
    gibbsKernel Z Ttilde c γ₀ i j = Ttilde i j * Real.exp (-c i j / γ₀) := by
  simp [gibbsKernel, hij]

@[simp]
theorem gibbsKernel_apply_of_notMem [DecidableEq ι] [DecidableEq κ]
    {Z : Finset (ι × κ)} (Ttilde c : Matrix ι κ ℝ) (γ₀ : ℝ) {i : ι} {j : κ} (hij : (i, j) ∉ Z) :
    gibbsKernel Z Ttilde c γ₀ i j = 0 := by
  simp [gibbsKernel, hij]

/-- If `Ttilde > 0` on `Z`, then `gibbsKernel Z Ttilde c γ₀ ∈ PosSupportPlans Z`. -/
theorem gibbsKernel_mem_posSupportPlans [DecidableEq ι] [DecidableEq κ]
    {Z : Finset (ι × κ)} {Ttilde : Matrix ι κ ℝ}
    (hTtilde : ∀ p ∈ Z, 0 < Ttilde p.1 p.2) (c : Matrix ι κ ℝ) (γ₀ : ℝ) :
    gibbsKernel Z Ttilde c γ₀ ∈ PosSupportPlans Z := by
  refine ⟨fun p hp ↦ ?_, fun i j hij ↦ gibbsKernel_apply_of_notMem Ttilde c γ₀ hij⟩
  rw [gibbsKernel_apply_of_mem Ttilde c γ₀ hp]
  exact mul_pos (hTtilde p hp) (Real.exp_pos _)

/-- Exact identity relating `∑ c_{ij} t_{ij} + γ₀ KL(T | Ttilde)` to `γ₀ KL(T | K)` up to a
`T`-independent constant. -/
theorem cost_add_kl_eq_gibbs_kl [DecidableEq ι] [DecidableEq κ]
    {Z : Finset (ι × κ)} {T Ttilde : Matrix ι κ ℝ}
    (hT : T ∈ AllowablePlans Z) (hTtilde : ∀ p ∈ Z, 0 < Ttilde p.1 p.2)
    (c : Matrix ι κ ℝ) {γ₀ : ℝ} (hγ₀ : 0 < γ₀) :
    (∑ p ∈ Z, c p.1 p.2 * T p.1 p.2) + γ₀ * matrixKL Z T Ttilde =
      γ₀ * matrixKL Z T (gibbsKernel Z Ttilde c γ₀) +
        ∑ p ∈ Z, γ₀ * (Ttilde p.1 p.2 - gibbsKernel Z Ttilde c γ₀ p.1 p.2) := by
  rw [matrixKL_def, matrixKL_def, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hK : gibbsKernel Z Ttilde c γ₀ p.1 p.2 = Ttilde p.1 p.2 * Real.exp (-c p.1 p.2 / γ₀) :=
    gibbsKernel_apply_of_mem Ttilde c γ₀ hp
  rw [hK, klDivergenceScalar_def, klDivergenceScalar_def]
  rcases eq_or_lt_of_le (hT.1 p.1 p.2) with ht0 | htpos
  · simp [← ht0]; ring
  · have ht_ne : T p.1 p.2 ≠ 0 := htpos.ne'
    have hTt_ne : Ttilde p.1 p.2 ≠ 0 := (hTtilde p hp).ne'
    have hexp_ne : Real.exp (-c p.1 p.2 / γ₀) ≠ 0 := Real.exp_ne_zero _
    rw [div_mul_eq_div_div, Real.log_div (div_ne_zero ht_ne hTt_ne) hexp_ne, Real.log_exp]
    have hγ₀_ne : γ₀ ≠ 0 := hγ₀.ne'
    field_simp [hγ₀_ne]
    ring

/-- Minimising `∑ c_{ij} t_{ij} + γ₀ KL(T | Ttilde)` over any subset `S ⊆ AllowablePlans Z` is
equivalent at `T ∈ S` to minimising `KL(T | K)` over `S`. -/
theorem isMinOn_cost_add_kl_iff [DecidableEq ι] [DecidableEq κ]
    {Z : Finset (ι × κ)} {S : Set (Matrix ι κ ℝ)}
    (hS : S ⊆ AllowablePlans Z) {Ttilde : Matrix ι κ ℝ}
    (hTtilde : ∀ p ∈ Z, 0 < Ttilde p.1 p.2) (c : Matrix ι κ ℝ) {γ₀ : ℝ} (hγ₀ : 0 < γ₀)
    {T : Matrix ι κ ℝ} (hT : T ∈ S) :
    IsMinOn (fun M ↦ (∑ p ∈ Z, c p.1 p.2 * M p.1 p.2) + γ₀ * matrixKL Z M Ttilde) S T ↔
      IsMinOn (fun M ↦ matrixKL Z M (gibbsKernel Z Ttilde c γ₀)) S T := by
  simp only [isMinOn_iff]
  refine forall₂_congr fun M hM ↦ ?_
  rw [cost_add_kl_eq_gibbs_kl (hS hT) hTtilde c hγ₀,
    cost_add_kl_eq_gibbs_kl (hS hM) hTtilde c hγ₀]
  constructor
  · intro h
    exact le_of_mul_le_mul_left (by linarith) hγ₀
  · intro h
    exact add_le_add_left (mul_le_mul_of_nonneg_left h hγ₀.le) _

end MatrixKL

/-! ### Generalised regularised OT and slack-variable formulation -/

section GeneralOT

variable {ι κ : Type*} {N : ℕ}

/-- Objective function `L(T)` of the generalised constrained regularised OT problem, combining
`KL(T | K)` with `N₁` soft KL-penalised linear terms indexed by `l : Fin N` with `l.val < N₁`. -/
noncomputable def genOTObj (Z : Finset (ι × κ)) (K : Matrix ι κ ℝ) (a : Fin N → Matrix ι κ ℝ)
    (btilde γ : Fin N → ℝ) (N₁ : ℕ) (T : Matrix ι κ ℝ) : ℝ :=
  matrixKL Z T K +
    ∑ l : Fin N with l.val < N₁,
      γ l * klDivergenceScalar (∑ p ∈ Z, a l p.1 p.2 * T p.1 p.2) (btilde l)

theorem genOTObj_def (Z : Finset (ι × κ)) (K : Matrix ι κ ℝ) (a : Fin N → Matrix ι κ ℝ)
    (btilde γ : Fin N → ℝ) (N₁ : ℕ) (T : Matrix ι κ ℝ) :
    genOTObj Z K a btilde γ N₁ T =
      matrixKL Z T K +
        ∑ l : Fin N with l.val < N₁,
          γ l * klDivergenceScalar (∑ p ∈ Z, a l p.1 p.2 * T p.1 p.2) (btilde l) :=
  rfl

/-- Hard affine constraints `∑_{(i,j) ∈ Z} a^l_{ij} t_{ij} = \tilde{b}^l` for `N₁ ≤ l.val`. -/
def SatisfiesGenConst (Z : Finset (ι × κ)) (a : Fin N → Matrix ι κ ℝ) (btilde : Fin N → ℝ)
    (N₁ : ℕ) (T : Matrix ι κ ℝ) : Prop :=
  ∀ l : Fin N, N₁ ≤ l.val → ∑ p ∈ Z, a l p.1 p.2 * T p.1 p.2 = btilde l

/-- Feasible set of the generalised constrained regularised OT problem. -/
def GenOTFeasibleSet (Z : Finset (ι × κ)) (a : Fin N → Matrix ι κ ℝ) (btilde : Fin N → ℝ)
    (N₁ : ℕ) : Set (Matrix ι κ ℝ) :=
  AllowablePlans Z ∩ {T | SatisfiesGenConst Z a btilde N₁ T}

@[simp]
theorem mem_genOTFeasibleSet_iff {Z : Finset (ι × κ)} {a : Fin N → Matrix ι κ ℝ}
    {btilde : Fin N → ℝ} {N₁ : ℕ} {T : Matrix ι κ ℝ} :
    T ∈ GenOTFeasibleSet Z a btilde N₁ ↔
      T ∈ AllowablePlans Z ∧ SatisfiesGenConst Z a btilde N₁ T :=
  Iff.rfl

/-- `GenOTFeasibleSet Z a btilde N₁` is convex. -/
theorem convex_genOTFeasibleSet (Z : Finset (ι × κ)) (a : Fin N → Matrix ι κ ℝ)
    (btilde : Fin N → ℝ) (N₁ : ℕ) :
    Convex ℝ (GenOTFeasibleSet Z a btilde N₁) := by
  refine (convex_allowablePlans Z).inter fun T₁ hT₁ T₂ hT₂ u v _ _ huv l hl ↦ ?_
  calc ∑ p ∈ Z, a l p.1 p.2 * (u • T₁ + v • T₂) p.1 p.2
      = u * (∑ p ∈ Z, a l p.1 p.2 * T₁ p.1 p.2) + v * (∑ p ∈ Z, a l p.1 p.2 * T₂ p.1 p.2) := by
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ ↦ by ring
    _ = u * btilde l + v * btilde l := by rw [hT₁ l hl, hT₂ l hl]
    _ = btilde l := by linear_combination btilde l * huv

/-- Slack-variable objective `KL(T | K) + ∑_{l < N₁} γ_l kl(b^l | \tilde{b}^l)`. -/
noncomputable def genOTSlackObj (Z : Finset (ι × κ)) (K : Matrix ι κ ℝ) (btilde γ : Fin N → ℝ)
    {N₁ : ℕ} (hN : N₁ ≤ N) (T : Matrix ι κ ℝ) (b : Fin N₁ → ℝ) : ℝ :=
  matrixKL Z T K +
    ∑ l : Fin N₁, γ (Fin.castLE hN l) * klDivergenceScalar (b l) (btilde (Fin.castLE hN l))

theorem genOTSlackObj_def (Z : Finset (ι × κ)) (K : Matrix ι κ ℝ) (btilde γ : Fin N → ℝ)
    {N₁ : ℕ} (hN : N₁ ≤ N) (T : Matrix ι κ ℝ) (b : Fin N₁ → ℝ) :
    genOTSlackObj Z K btilde γ hN T b =
      matrixKL Z T K +
        ∑ l : Fin N₁, γ (Fin.castLE hN l) * klDivergenceScalar (b l) (btilde (Fin.castLE hN l)) :=
  rfl

/-- Slack-variable linear constraints `∑_{(i,j) ∈ Z} a^l_{ij} t_{ij} - b^l = 0` (`l < N₁`) and
`∑_{(i,j) ∈ Z} a^l_{ij} t_{ij} = \tilde{b}^l` (`N₁ ≤ l`). -/
def SatisfiesGenSlackConst (Z : Finset (ι × κ)) (a : Fin N → Matrix ι κ ℝ) (btilde : Fin N → ℝ)
    {N₁ : ℕ} (hN : N₁ ≤ N) (T : Matrix ι κ ℝ) (b : Fin N₁ → ℝ) : Prop :=
  (∀ l : Fin N₁, ∑ p ∈ Z, a (Fin.castLE hN l) p.1 p.2 * T p.1 p.2 - b l = 0) ∧
    SatisfiesGenConst Z a btilde N₁ T

/-- Feasible set of the slack-variable reformulation `(T, b) ∈ 𝒯 × ℝ^{N₁}_+`. -/
def GenOTSlackFeasibleSet (Z : Finset (ι × κ)) (a : Fin N → Matrix ι κ ℝ) (btilde : Fin N → ℝ)
    {N₁ : ℕ} (hN : N₁ ≤ N) : Set (Matrix ι κ ℝ × (Fin N₁ → ℝ)) :=
  {q | q.1 ∈ AllowablePlans Z ∧ (∀ l, 0 ≤ q.2 l) ∧ SatisfiesGenSlackConst Z a btilde hN q.1 q.2}

/-- Equivalence between the generalised constrained regularised OT problem and its slack-variable
formulation when `a^l_{ij} ≥ 0` for `l < N₁`. -/
theorem isMinOn_genOTObj_iff_slack {Z : Finset (ι × κ)} {K : Matrix ι κ ℝ}
    {a : Fin N → Matrix ι κ ℝ} {btilde γ : Fin N → ℝ} {N₁ : ℕ} (hN : N₁ ≤ N)
    (ha_nonneg : ∀ l : Fin N₁, ∀ p ∈ Z, 0 ≤ a (Fin.castLE hN l) p.1 p.2)
    (Tstar : Matrix ι κ ℝ) :
    IsMinOn (genOTObj Z K a btilde γ N₁) (GenOTFeasibleSet Z a btilde N₁) Tstar ↔
      IsMinOn (fun q : Matrix ι κ ℝ × (Fin N₁ → ℝ) ↦ genOTSlackObj Z K btilde γ hN q.1 q.2)
        (GenOTSlackFeasibleSet Z a btilde hN)
        (Tstar, fun l : Fin N₁ ↦ ∑ p ∈ Z, a (Fin.castLE hN l) p.1 p.2 * Tstar p.1 p.2) := by
  let bstar : Fin N₁ → ℝ := fun l ↦ ∑ p ∈ Z, a (Fin.castLE hN l) p.1 p.2 * Tstar p.1 p.2
  have hsum_eq : ∀ T : Matrix ι κ ℝ, ∀ b : Fin N₁ → ℝ,
      (∀ l : Fin N₁, ∑ p ∈ Z, a (Fin.castLE hN l) p.1 p.2 * T p.1 p.2 - b l = 0) →
      genOTSlackObj Z K btilde γ hN T b = genOTObj Z K a btilde γ N₁ T := by
    intro T b hb
    rw [genOTSlackObj, genOTObj_def]
    congr 1
    refine Finset.sum_bij (fun (l : Fin N₁) _ ↦ Fin.castLE hN l)
      (fun l _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.isLt⟩)
      (fun l₁ _ l₂ _ h ↦ Fin.castLE_injective hN h)
      (fun l hl ↦ ⟨⟨l.val, (Finset.mem_filter.mp hl).2⟩, Finset.mem_univ _, rfl⟩)
      (fun l _ ↦ ?_)
    have hbl : b l = ∑ p ∈ Z, a (Fin.castLE hN l) p.1 p.2 * T p.1 p.2 :=
      (sub_eq_zero.mp (hb l)).symm
    rw [hbl]
  have hbstar_eq : ∀ l : Fin N₁,
      ∑ p ∈ Z, a (Fin.castLE hN l) p.1 p.2 * Tstar p.1 p.2 - bstar l = 0 :=
    fun l ↦ sub_self _
  simp only [isMinOn_iff]
  constructor
  · intro h q hq
    rw [hsum_eq q.1 q.2 hq.2.2.1, hsum_eq Tstar bstar hbstar_eq]
    exact h q.1 ⟨hq.1, hq.2.2.2⟩
  · intro h T hT
    let b : Fin N₁ → ℝ := fun l ↦ ∑ p ∈ Z, a (Fin.castLE hN l) p.1 p.2 * T p.1 p.2
    have hb_nonneg : ∀ l : Fin N₁, 0 ≤ b l := fun l ↦
      Finset.sum_nonneg fun p hp ↦ mul_nonneg (ha_nonneg l p hp) (hT.1.1 p.1 p.2)
    have hq : (T, b) ∈ GenOTSlackFeasibleSet Z a btilde hN :=
      ⟨hT.1, hb_nonneg, fun l ↦ sub_self _, hT.2⟩
    have hle := h (T, b) hq
    rw [hsum_eq T b (fun _ ↦ sub_self _), hsum_eq Tstar bstar hbstar_eq] at hle
    exact hle

end GeneralOT

/-! ### Selectively relaxed marginal OT problem -/

section RelaxedMarginals

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Objective function `L(T)` for optimal transport with selectively enforced marginals `I`, `J`
and KL penalties on un-enforced rows `i ∉ I` and columns `j ∉ J`. -/
noncomputable def relaxedMarginalsObj [DecidableEq ι] [DecidableEq κ]
    (Z : Finset (ι × κ)) (K : Matrix ι κ ℝ)
    (utilde : ι → ℝ) (vtilde : κ → ℝ) (I : Finset ι) (J : Finset κ)
    (γ₁ : ι → ℝ) (γ₂ : κ → ℝ) (T : Matrix ι κ ℝ) : ℝ :=
  matrixKL Z T K +
    (∑ i : ι with i ∉ I, γ₁ i * klDivergenceScalar (∑ j : κ, T i j) (utilde i)) +
    (∑ j : κ with j ∉ J, γ₂ j * klDivergenceScalar (∑ i : ι, T i j) (vtilde j))

theorem relaxedMarginalsObj_def [DecidableEq ι] [DecidableEq κ]
    (Z : Finset (ι × κ)) (K : Matrix ι κ ℝ)
    (utilde : ι → ℝ) (vtilde : κ → ℝ) (I : Finset ι) (J : Finset κ)
    (γ₁ : ι → ℝ) (γ₂ : κ → ℝ) (T : Matrix ι κ ℝ) :
    relaxedMarginalsObj Z K utilde vtilde I J γ₁ γ₂ T =
      matrixKL Z T K +
        (∑ i : ι with i ∉ I, γ₁ i * klDivergenceScalar (∑ j : κ, T i j) (utilde i)) +
        (∑ j : κ with j ∉ J, γ₂ j * klDivergenceScalar (∑ i : ι, T i j) (vtilde j)) :=
  rfl

/-- Enforced row marginal constraints (`i ∈ I`) and column marginal constraints (`j ∈ J`). -/
def SatisfiesRelaxedMarginals (utilde : ι → ℝ) (vtilde : κ → ℝ) (I : Finset ι) (J : Finset κ)
    (T : Matrix ι κ ℝ) : Prop :=
  (∀ i ∈ I, ∑ j : κ, T i j = utilde i) ∧ (∀ j ∈ J, ∑ i : ι, T i j = vtilde j)

/-- Feasible set for the selectively relaxed marginal OT problem. -/
def RelaxedMarginalsFeasibleSet (Z : Finset (ι × κ)) (utilde : ι → ℝ) (vtilde : κ → ℝ)
    (I : Finset ι) (J : Finset κ) : Set (Matrix ι κ ℝ) :=
  AllowablePlans Z ∩ {T | SatisfiesRelaxedMarginals utilde vtilde I J T}

@[simp]
theorem mem_relaxedMarginalsFeasibleSet_iff {Z : Finset (ι × κ)} {utilde : ι → ℝ} {vtilde : κ → ℝ}
    {I : Finset ι} {J : Finset κ} {T : Matrix ι κ ℝ} :
    T ∈ RelaxedMarginalsFeasibleSet Z utilde vtilde I J ↔
      T ∈ AllowablePlans Z ∧ SatisfiesRelaxedMarginals utilde vtilde I J T :=
  Iff.rfl

/-- When `I = Finset.univ` and `J = Finset.univ`, `SatisfiesRelaxedMarginals` coincides with
`TauCeti`'s canonical `Matrix.HasMarginals` predicate. -/
theorem satisfiesRelaxedMarginals_univ_iff (utilde : ι → ℝ) (vtilde : κ → ℝ) (T : Matrix ι κ ℝ) :
    SatisfiesRelaxedMarginals utilde vtilde Finset.univ Finset.univ T ↔
      Matrix.HasMarginals T utilde vtilde := by
  simp [SatisfiesRelaxedMarginals, Matrix.hasMarginals_def]

end RelaxedMarginals

/-! ### Martingale constraints, subgroup fairness constraints, and benchmark examples -/

section ConstraintsAndExamples

/-- Equivalence between the martingale conditional-expectation condition
`∑_j t_{ij} y_j = ∑_j t_{ij} x_i` and the homogeneous linear constraint
`∑_j (y_j - x_i) t_{ij} = 0`. -/
theorem martingaleConstraint_iff {κ : Type*} [Fintype κ] (t y : κ → ℝ) (x : ℝ) :
    (∑ j : κ, t j * y j = ∑ j : κ, t j * x) ↔ (∑ j : κ, (y j - x) * t j = 0) := by
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
  refine iff_of_eq (congrArg (· = 0) (Finset.sum_congr rfl fun j _ ↦ by ring))

/-- Equivalence between equalising expected utility across two complementary driver subgroups
`∑_i w_i ∑_j s_j t_{ij} = ∑_i (1 - w_i) ∑_j s_j t_{ij}` and the linear constraint
`∑_i ∑_j (2 w_i - 1) s_j t_{ij} = 0`. -/
theorem equalUtilityConstraint_iff {ι κ : Type*} [Fintype ι] [Fintype κ]
    (w : ι → ℝ) (s : κ → ℝ) (T : Matrix ι κ ℝ) :
    (∑ i : ι, w i * ∑ j : κ, s j * T i j = ∑ i : ι, (1 - w i) * ∑ j : κ, s j * T i j) ↔
      (∑ i : ι, ∑ j : κ, (2 * w i - 1) * s j * T i j = 0) := by
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
  have hterm : ∀ i : ι,
      w i * (∑ j : κ, s j * T i j) - (1 - w i) * (∑ j : κ, s j * T i j) =
        ∑ j : κ, (2 * w i - 1) * s j * T i j := fun i ↦ by
    rw [← sub_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  exact iff_of_eq (congrArg (· = 0) (Finset.sum_congr rfl fun i _ ↦ hterm i))

/-- Paper Example `(5)`: for `m = n = 2`, `Z = {(0, 1), (1, 0)}`, and `ũ = ṽ = (2, 1)`, no
allowable transport plan satisfies both full row and column marginals. -/
theorem exsimple_infeasible :
    let Z : Finset (Fin 2 × Fin 2) := {(0, 1), (1, 0)}
    let u : Fin 2 → ℝ := ![2, 1]
    RelaxedMarginalsFeasibleSet Z u u Finset.univ Finset.univ = ∅ := by
  intro Z u
  ext T
  simp only [mem_empty_iff_false, iff_false, mem_relaxedMarginalsFeasibleSet_iff,
    mem_allowablePlans_iff, SatisfiesRelaxedMarginals, Finset.mem_univ, forall_true_left, not_and]
  intro hallow hrow hcol
  have h00 : T 0 0 = 0 := hallow.2 0 0 (by decide)
  have h11 : T 1 1 = 0 := hallow.2 1 1 (by decide)
  have hr0 := hrow 0
  have hc1 := hcol 1
  simp only [Fin.sum_univ_two, h00, h11, zero_add, add_zero, Matrix.cons_val_zero,
    Matrix.cons_val_one, u] at hr0 hc1
  linarith

/-- Paper Example `(22)`: for `m = n = 2`, `Z = {(0, 0), (0, 1), (1, 0)}`, and `ũ = ṽ = (1, 1)`,
the unique feasible transport plan has `T^* 0 0 = 0` on the boundary of `AllowablePlans Z`, even
though `(0, 0) ∈ Z`. -/
theorem exsimple2_unique_feasible_boundary :
    let Z : Finset (Fin 2 × Fin 2) := {(0, 0), (0, 1), (1, 0)}
    let u : Fin 2 → ℝ := ![1, 1]
    let Tstar : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i ≠ j then 1 else 0
    (0, 0) ∈ Z ∧
      RelaxedMarginalsFeasibleSet Z u u Finset.univ Finset.univ = {Tstar} ∧
      Tstar 0 0 = 0 ∧
      ∀ K : Matrix (Fin 2) (Fin 2) ℝ,
        IsMinOn (fun T ↦ matrixKL Z T K)
          (RelaxedMarginalsFeasibleSet Z u u Finset.univ Finset.univ) Tstar := by
  intro Z u Tstar
  have hmemZ : (0, 0) ∈ Z := by decide
  have hTstar_mem : Tstar ∈ RelaxedMarginalsFeasibleSet Z u u Finset.univ Finset.univ := by
    refine ⟨⟨fun i j ↦ ?_, fun i j hij ↦ ?_⟩, fun i _ ↦ ?_, fun j _ ↦ ?_⟩
    · dsimp [Tstar]; split_ifs <;> norm_num
    · have : i = 1 ∧ j = 1 := by
        fin_cases i <;> fin_cases j <;> simp_all [Z]
      simp [Tstar, this.1, this.2]
    · fin_cases i <;> simp [Tstar, u, Fin.sum_univ_two]
    · fin_cases j <;> simp [Tstar, u, Fin.sum_univ_two]
  have huniq : RelaxedMarginalsFeasibleSet Z u u Finset.univ Finset.univ = {Tstar} := by
    ext T
    simp only [mem_singleton_iff]
    constructor
    · intro hT
      have h11 : T 1 1 = 0 := hT.1.2 1 1 (by decide)
      have hr0 := hT.2.1 0 (Finset.mem_univ _)
      have hr1 := hT.2.1 1 (Finset.mem_univ _)
      have hc0 := hT.2.2 0 (Finset.mem_univ _)
      simp only [Fin.sum_univ_two, h11, add_zero, Matrix.cons_val_zero, Matrix.cons_val_one, u]
        at hr0 hr1 hc0
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Tstar] <;> linarith
    · rintro rfl; exact hTstar_mem
  refine ⟨hmemZ, huniq, by simp [Tstar], fun K T hT ↦ ?_⟩
  rw [huniq] at hT
  rw [mem_singleton_iff.mp hT]
  exact le_rfl

end ConstraintsAndExamples

end Papers.arxiv_2606_26739
