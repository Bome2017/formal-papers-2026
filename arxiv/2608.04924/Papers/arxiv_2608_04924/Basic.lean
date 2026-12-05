module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Draisma, Linda Hoyer, Irem Portakal,
   "On the dimensions of correlated equilibrium polytopes of generic games", arXiv:2608.04924,
   https://arxiv.org/abs/2608.04924. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.GameTheory.NashEquilibrium
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Basic

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import TauCeti.Analysis.Convex.StdSimplex

/-!
# Normal-Form Games, Slices, and Correlated Equilibrium Polytopes

Formalizes the foundational definitions and basic equilibrium results from Sections 2 and 3 of
Jan Draisma, Linda Hoyer, and Irem Portakal, *"On the dimensions of correlated equilibrium
polytopes of generic games"* (`arXiv:2608.04924`, CC BY 4.0), built directly on canonical
`Mathlib`, `TauCeti`, and `PaperLib` carriers under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2608_04924.simplexWeights`, `Papers.arxiv_2608_04924.OtherStrategies`,
  `Papers.arxiv_2608_04924.combineAction`, `Papers.arxiv_2608_04924.actionEquiv`,
  `Papers.arxiv_2608_04924.tensorSlice`, `Papers.arxiv_2608_04924.sliceCond`,
  `Papers.arxiv_2608_04924.productTensor`:
  standard probability simplices, tensor slices $p_{-i,k}$, conditional projections $\pi_{-i,k}$,
  and rank-one product distributions.
- `Papers.arxiv_2608_04924.incentiveForm`, `Papers.arxiv_2608_04924.correlatedPolytope`,
  `Papers.arxiv_2608_04924.mem_correlatedPolytope_iff_isCorrelatedEquilibrium`,
  `Papers.arxiv_2608_04924.isMixedNashEquilibrium_iff_productTensor_mem_correlatedPolytope`,
  `Papers.arxiv_2608_04924.remark_incConsEq`:
  incentive linear forms $H^{X^{(i)}}_{k,\ell}$, the correlated equilibrium polytope $P_G$,
  exact equivalence with `GameTheory.IsCorrelatedEquilibrium` and
  `GameTheory.IsMixedNashEquilibrium`, and equality of incentive constraints on collinear nonzero
  slices (`re:IncConsEq`).

## Source correspondence

In `arXiv_version.tex`:
- Section 2 (`p_{-i,k}` and `H^{X^{(i)}}_{k,\ell}`, lines 141–160): `tensorSlice`,
  `incentiveForm`, `productTensor`.
- Section 2 (`\label{de:CorrEq}`, lines 163–172): `correlatedPolytope`,
  `mem_correlatedPolytope_iff_isCorrelatedEquilibrium`,
  `isMixedNashEquilibrium_iff_productTensor_mem_correlatedPolytope`.
- Section 2 (`\label{re:IncConsEq}`, lines 182–188): `remark_incConsEq`.
- Section 3 (`\pi_{-i,k}`, lines 283–286): `sliceCond`.

## Formalization Notes

- None in this module.
-/

public section

namespace Papers.arxiv_2608_04924

open scoped BigOperators

/-! ### 1. Standard Simplex, Tensor Slices, Conditional Projections, and Product Tensors -/

section SimplicesAndSlices

/-- Weight-vector image of `Convexity.StdSimplex ℝ α` in `α → ℝ`. -/
def simplexWeights (α : Type*) : Set (α → ℝ) :=
  Set.range fun μ : Convexity.StdSimplex ℝ α ↦ (⇑μ.weights : α → ℝ)

theorem simplexWeights_def (α : Type*) :
    simplexWeights α = Set.range fun μ : Convexity.StdSimplex ℝ α ↦ (⇑μ.weights : α → ℝ) := by
  rfl

@[simp]
theorem mem_simplexWeights_iff {α : Type*} [Fintype α] {p : α → ℝ} :
    p ∈ simplexWeights α ↔ (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1 :=
  Convexity.StdSimplex.mem_range_toFun_comp_weights_iff

/-- Convexity of `simplexWeights α`. -/
theorem convex_simplexWeights (α : Type*) [Finite α] : Convex ℝ (simplexWeights α) := by
  have : Fintype α := Fintype.ofFinite α
  exact Convexity.StdSimplex.convex_range_toFun_comp_weights ℝ α

/-- Closedness of `simplexWeights α` in `α → ℝ`. -/
theorem isClosed_simplexWeights (α : Type*) [Finite α] : IsClosed (simplexWeights α) := by
  have : Fintype α := Fintype.ofFinite α
  rw [simplexWeights_def]
  exact (Convexity.StdSimplex.isClosedEmbedding_toFun_comp_weights ℝ α).isClosed_range

/-- Compactness of `simplexWeights α` in `α → ℝ`. -/
theorem isCompact_simplexWeights (α : Type*) [Finite α] : IsCompact (simplexWeights α) := by
  have : Fintype α := Fintype.ofFinite α
  rw [simplexWeights_def]
  exact isCompact_range
    (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ α).continuous

/-- `0` never belongs to `simplexWeights α` for finite `α`. -/
theorem zero_notMem_simplexWeights (α : Type*) [Finite α] :
    (0 : α → ℝ) ∉ simplexWeights α := by
  have : Fintype α := Fintype.ofFinite α
  rw [mem_simplexWeights_iff]
  rintro ⟨_, hsum⟩
  simp at hsum

/-- Strategy profiles of all players other than player `i`. -/
abbrev OtherStrategies {ι : Type*} (S : ι → Type*) (i : ι) : Type _ :=
  ∀ j : {j : ι // j ≠ i}, S j.1

/-- Combines strategy `k : S i` for player `i` with `a : OtherStrategies S i` for the remaining
players. -/
def combineAction {ι : Type*} [DecidableEq ι] {S : ι → Type*} (i : ι) (k : S i)
    (a : OtherStrategies S i) : ∀ j, S j :=
  fun j ↦ if h : j = i then h ▸ k else a ⟨j, h⟩

theorem combineAction_def {ι : Type*} [DecidableEq ι] {S : ι → Type*} (i : ι) (k : S i)
    (a : OtherStrategies S i) :
    combineAction i k a = fun j ↦ if h : j = i then h ▸ k else a ⟨j, h⟩ := by
  rfl

@[simp]
theorem combineAction_self {ι : Type*} [DecidableEq ι] {S : ι → Type*} (i : ι) (k : S i)
    (a : OtherStrategies S i) : combineAction i k a i = k := by
  simp [combineAction]

@[simp]
theorem combineAction_ne {ι : Type*} [DecidableEq ι] {S : ι → Type*} (i : ι) (k : S i)
    (a : OtherStrategies S i) {j : ι} (hji : j ≠ i) :
    combineAction i k a j = a ⟨j, hji⟩ := by
  simp [combineAction, hji]

/-- Equivalence splitting `∀ j, S j` at player `i` into `(k, a_{-i})`. -/
def actionEquiv {ι : Type*} [DecidableEq ι] (S : ι → Type*) (i : ι) :
    S i × OtherStrategies S i ≃ (∀ j, S j) where
  toFun p := combineAction i p.1 p.2
  invFun a := (a i, fun j ↦ a j.1)
  left_inv p := by
    ext
    · exact combineAction_self i p.1 p.2
    · next j => exact combineAction_ne i p.1 p.2 j.2
  right_inv a := by
    ext j
    by_cases hji : j = i
    · rcases hji with rfl; simp
    · simp [hji]

@[simp]
theorem actionEquiv_apply {ι : Type*} [DecidableEq ι] (S : ι → Type*) (i : ι)
    (p : S i × OtherStrategies S i) : actionEquiv S i p = combineAction i p.1 p.2 := by
  rfl

/-- The `k`-th slice $p_{-i,k} \in \mathbb{R}^{\prod_{j \ne i} S_j}$ of tensor `p` in direction
`i`. -/
def tensorSlice {ι : Type*} [DecidableEq ι] {S : ι → Type*} (p : (∀ j, S j) → ℝ) (i : ι)
    (k : S i) : OtherStrategies S i → ℝ :=
  fun a ↦ p (combineAction i k a)

theorem tensorSlice_def {ι : Type*} [DecidableEq ι] {S : ι → Type*} (p : (∀ j, S j) → ℝ)
    (i : ι) (k : S i) :
    tensorSlice p i k = fun a ↦ p (combineAction i k a) := by
  rfl

@[simp]
theorem tensorSlice_apply {ι : Type*} [DecidableEq ι] {S : ι → Type*} (p : (∀ j, S j) → ℝ)
    (i : ι) (k : S i) (a : OtherStrategies S i) :
    tensorSlice p i k a = p (combineAction i k a) := by
  rfl

@[simp]
theorem tensorSlice_zero {ι : Type*} [DecidableEq ι] {S : ι → Type*} (i : ι) (k : S i) :
    tensorSlice (0 : (∀ j, S j) → ℝ) i k = 0 := by
  rfl

@[simp]
theorem tensorSlice_add {ι : Type*} [DecidableEq ι] {S : ι → Type*} (p q : (∀ j, S j) → ℝ)
    (i : ι) (k : S i) : tensorSlice (p + q) i k = tensorSlice p i k + tensorSlice q i k := by
  rfl

@[simp]
theorem tensorSlice_smul {ι : Type*} [DecidableEq ι] {S : ι → Type*} (c : ℝ)
    (p : (∀ j, S j) → ℝ) (i : ι) (k : S i) :
    tensorSlice (c • p) i k = c • tensorSlice p i k := by
  rfl

theorem tensorSlice_nonneg {ι : Type*} [DecidableEq ι] {S : ι → Type*} {p : (∀ j, S j) → ℝ}
    (hp : ∀ a, 0 ≤ p a) (i : ι) (k : S i) (a : OtherStrategies S i) :
    0 ≤ tensorSlice p i k a := hp _

/-- Sum over a tensor slice equals the fiber sum `{a | a i = k}`. -/
theorem sum_tensorSlice_eq_sum_filter {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*}
    [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)] (p : (∀ j, S j) → ℝ) (i : ι) (k : S i) :
    ∑ a : OtherStrategies S i, tensorSlice p i k a =
      ∑ a : (∀ j, S j) with a i = k, p a := by
  refine Finset.sum_nbij (fun a ↦ combineAction i k a) ?_ ?_ ?_ ?_
  · intro a _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, combineAction_self i k a⟩
  · intro a₁ _ a₂ _ h
    ext j
    have hj := congr_fun h j.1
    simpa [combineAction_ne i k _ j.2] using hj
  · intro a ha
    have hai : a i = k := (Finset.mem_filter.mp ha).2
    refine ⟨fun j ↦ a j.1, Finset.mem_univ _, ?_⟩
    ext j
    by_cases hji : j = i
    · rcases hji with rfl; simp [hai]
    · simp [hji]
  · intro a _; rfl

/-- Total mass decomposition across slices in direction `i`. -/
theorem sum_univ_sum_tensorSlice {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*}
    [∀ i, Fintype (S i)] (p : (∀ j, S j) → ℝ) (i : ι) :
    ∑ k : S i, ∑ a : OtherStrategies S i, tensorSlice p i k a = ∑ a : ∀ j, S j, p a := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (actionEquiv S i) _ p fun _ ↦ rfl

/-- For nonnegative `p`, a slice vanishes iff its entry sum is zero. -/
theorem sum_tensorSlice_eq_zero_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*}
    [∀ i, Fintype (S i)] {p : (∀ j, S j) → ℝ} (hp : ∀ a, 0 ≤ p a) (i : ι) (k : S i) :
    ∑ a : OtherStrategies S i, tensorSlice p i k a = 0 ↔ tensorSlice p i k = 0 := by
  rw [Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦ tensorSlice_nonneg hp i k a]
  exact ⟨fun h ↦ funext fun a ↦ h a (Finset.mem_univ a), fun h a _ ↦ by rw [h]; rfl⟩

/-- For nonnegative `p`, a slice is nonzero iff its entry sum is strictly positive. -/
theorem sum_tensorSlice_pos_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*}
    [∀ i, Fintype (S i)] {p : (∀ j, S j) → ℝ} (hp : ∀ a, 0 ≤ p a) (i : ι) (k : S i) :
    0 < ∑ a : OtherStrategies S i, tensorSlice p i k a ↔ tensorSlice p i k ≠ 0 := by
  have hnn : 0 ≤ ∑ a : OtherStrategies S i, tensorSlice p i k a :=
    Finset.sum_nonneg fun a _ ↦ tensorSlice_nonneg hp i k a
  rw [lt_iff_le_and_ne, ne_comm]
  exact (and_iff_right hnn).trans (not_congr (sum_tensorSlice_eq_zero_iff hp i k))

/-- Conditional projection $\pi_{-i,k}(p)$ sending $p$ to $0$ if $p_{-i,k} = 0$ and to
$p_{-i,k} / (\mathbf{1}^\top p_{-i,k})$ otherwise. -/
noncomputable def sliceCond {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*}
    [∀ i, Fintype (S i)] (p : (∀ j, S j) → ℝ) (i : ι) (k : S i) :
    OtherStrategies S i → ℝ :=
  fun a ↦ if (∑ b : OtherStrategies S i, tensorSlice p i k b) = 0 then 0
    else tensorSlice p i k a / ∑ b : OtherStrategies S i, tensorSlice p i k b

theorem sliceCond_def {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*}
    [∀ i, Fintype (S i)] (p : (∀ j, S j) → ℝ) (i : ι) (k : S i) :
    sliceCond p i k = fun a ↦
      if (∑ b : OtherStrategies S i, tensorSlice p i k b) = 0 then 0
      else tensorSlice p i k a / ∑ b : OtherStrategies S i, tensorSlice p i k b := by
  rfl

@[simp]
theorem sliceCond_apply {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*}
    [∀ i, Fintype (S i)] (p : (∀ j, S j) → ℝ) (i : ι) (k : S i) (a : OtherStrategies S i) :
    sliceCond p i k a =
      if (∑ b : OtherStrategies S i, tensorSlice p i k b) = 0 then 0
      else tensorSlice p i k a / ∑ b : OtherStrategies S i, tensorSlice p i k b := by
  rfl

theorem sliceCond_of_slice_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*}
    [∀ i, Fintype (S i)] {p : (∀ j, S j) → ℝ} {i : ι} {k : S i}
    (hk : tensorSlice p i k = 0) : sliceCond p i k = 0 := by
  have hs : ∑ b : OtherStrategies S i, tensorSlice p i k b = 0 := by
    simp_rw [hk]
    simp
  ext a
  rw [sliceCond_apply]
  split_ifs
  rfl

theorem sliceCond_of_slice_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*}
    [∀ i, Fintype (S i)] {p : (∀ j, S j) → ℝ} (hp : ∀ a, 0 ≤ p a) {i : ι} {k : S i}
    (hk : tensorSlice p i k ≠ 0) :
    sliceCond p i k = (∑ b : OtherStrategies S i, tensorSlice p i k b)⁻¹ • tensorSlice p i k := by
  have hs : ∑ b : OtherStrategies S i, tensorSlice p i k b ≠ 0 :=
    mt (sum_tensorSlice_eq_zero_iff hp i k).mp hk
  ext a
  rw [sliceCond_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs with h
  · exact absurd h hs
  · rw [div_eq_inv_mul, mul_comm]

@[simp]
theorem sliceCond_eq_zero_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*}
    [∀ i, Fintype (S i)] {p : (∀ j, S j) → ℝ} (hp : ∀ a, 0 ≤ p a) {i : ι} {k : S i} :
    sliceCond p i k = 0 ↔ tensorSlice p i k = 0 := by
  constructor
  · intro h0
    by_contra hne
    have hs : 0 < ∑ b : OtherStrategies S i, tensorSlice p i k b :=
      (sum_tensorSlice_pos_iff hp i k).mpr hne
    have hsum : ∑ a : OtherStrategies S i, sliceCond p i k a = 1 := by
      simp_rw [sliceCond_of_slice_ne_zero hp hne, Pi.smul_apply, smul_eq_mul,
        ← Finset.mul_sum, inv_mul_cancel₀ hs.ne']
    rw [h0] at hsum
    simp at hsum
  · exact sliceCond_of_slice_eq_zero

theorem sliceCond_mem_simplexWeights {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*}
    [∀ i, Fintype (S i)] {p : (∀ j, S j) → ℝ} (hp : ∀ a, 0 ≤ p a) {i : ι} {k : S i}
    (hk : tensorSlice p i k ≠ 0) :
    sliceCond p i k ∈ simplexWeights (OtherStrategies S i) := by
  have hs : 0 < ∑ b : OtherStrategies S i, tensorSlice p i k b :=
    (sum_tensorSlice_pos_iff hp i k).mpr hk
  rw [mem_simplexWeights_iff]
  simp_rw [sliceCond_of_slice_ne_zero hp hk, Pi.smul_apply, smul_eq_mul]
  exact ⟨fun a ↦ mul_nonneg (inv_nonneg.mpr hs.le) (tensorSlice_nonneg hp i k a),
    by rw [← Finset.mul_sum, inv_mul_cancel₀ hs.ne']⟩

theorem sum_slice_smul_sliceCond {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*}
    [∀ i, Fintype (S i)] {p : (∀ j, S j) → ℝ} (hp : ∀ a, 0 ≤ p a) (i : ι) (k : S i) :
    (∑ b : OtherStrategies S i, tensorSlice p i k b) • sliceCond p i k = tensorSlice p i k := by
  by_cases hk : tensorSlice p i k = 0
  · simp [hk, sliceCond_of_slice_eq_zero hk]
  · have hs : ∑ b : OtherStrategies S i, tensorSlice p i k b ≠ 0 :=
      mt (sum_tensorSlice_eq_zero_iff hp i k).mp hk
    rw [sliceCond_of_slice_ne_zero hp hk, smul_smul, mul_inv_cancel₀ hs, one_smul]

theorem sliceCond_eq_iff_exists_pos_smul {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*}
    [∀ i, Fintype (S i)] {p : (∀ j, S j) → ℝ} (hp : ∀ a, 0 ≤ p a) {i : ι} {k l : S i}
    (hk : tensorSlice p i k ≠ 0) (hl : tensorSlice p i l ≠ 0) :
    sliceCond p i k = sliceCond p i l ↔
      ∃ c : ℝ, 0 < c ∧ tensorSlice p i k = c • tensorSlice p i l := by
  have hsk : 0 < ∑ b, tensorSlice p i k b := (sum_tensorSlice_pos_iff hp i k).mpr hk
  have hsl : 0 < ∑ b, tensorSlice p i l b := (sum_tensorSlice_pos_iff hp i l).mpr hl
  constructor
  · intro heq
    refine ⟨(∑ b, tensorSlice p i k b) / (∑ b, tensorSlice p i l b), div_pos hsk hsl, ?_⟩
    calc tensorSlice p i k
        = (∑ b, tensorSlice p i k b) • sliceCond p i k :=
          (sum_slice_smul_sliceCond hp i k).symm
      _ = (∑ b, tensorSlice p i k b) • sliceCond p i l := by rw [heq]
      _ = ((∑ b, tensorSlice p i k b) / (∑ b, tensorSlice p i l b)) •
            ((∑ b, tensorSlice p i l b) • sliceCond p i l) := by
          rw [smul_smul, div_mul_cancel₀ _ hsl.ne']
      _ = ((∑ b, tensorSlice p i k b) / (∑ b, tensorSlice p i l b)) • tensorSlice p i l := by
          rw [sum_slice_smul_sliceCond hp i l]
  · rintro ⟨c, hc, hsmul⟩
    rw [sliceCond_of_slice_ne_zero hp hk, sliceCond_of_slice_ne_zero hp hl, hsmul]
    have hsum : ∑ b, (c • tensorSlice p i l) b = c * ∑ b, tensorSlice p i l b := by
      simp [Finset.mul_sum]
    rw [hsum, smul_smul, mul_inv_rev, mul_assoc, inv_mul_cancel₀ hc.ne', mul_one]

/-- Rank-one product tensor $\bigotimes_{i \in \iota} x^{(i)}$ in `(∀ j, S j) → ℝ`. -/
def productTensor {ι : Type*} [Fintype ι] {S : ι → Type*} (x : ∀ i, S i → ℝ) :
    (∀ j, S j) → ℝ :=
  fun a ↦ ∏ i, x i (a i)

theorem productTensor_def {ι : Type*} [Fintype ι] {S : ι → Type*} (x : ∀ i, S i → ℝ) :
    productTensor x = fun a ↦ ∏ i, x i (a i) := by
  rfl

@[simp]
theorem productTensor_apply {ι : Type*} [Fintype ι] {S : ι → Type*} (x : ∀ i, S i → ℝ)
    (a : ∀ j, S j) : productTensor x a = ∏ i, x i (a i) := by
  rfl

theorem productTensor_eq_productStdSimplex_weights {ι : Type*} [Fintype ι] {S : ι → Type*}
    [∀ i, Fintype (S i)] (σ : ∀ i, Convexity.StdSimplex ℝ (S i)) :
    productTensor (fun i ↦ (⇑(σ i).weights : S i → ℝ)) =
      ⇑(GameTheory.productStdSimplex σ).weights := by
  ext a
  simp [productTensor_apply]

theorem productTensor_mem_simplexWeights {ι : Type*} [Fintype ι] {S : ι → Type*}
    [∀ i, Finite (S i)] {x : ∀ i, S i → ℝ} (hx : ∀ i, x i ∈ simplexWeights (S i)) :
    productTensor x ∈ simplexWeights (∀ j, S j) := by
  classical
  have : ∀ i, Fintype (S i) := fun i ↦ Fintype.ofFinite (S i)
  choose σ hσ using fun i ↦ (simplexWeights_def (S i) ▸ hx i)
  refine ⟨GameTheory.productStdSimplex σ, ?_⟩
  ext a
  simp [← hσ, productTensor_apply]

theorem tensorSlice_productTensor {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*}
    (x : ∀ i, S i → ℝ) (i : ι) (k : S i) :
    tensorSlice (productTensor x) i k =
      x i k • (fun a : OtherStrategies S i ↦ ∏ j : {j : ι // j ≠ i}, x j.1 (a j)) := by
  ext a
  rw [tensorSlice_apply, productTensor_apply, Pi.smul_apply, smul_eq_mul]
  rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ x j (combineAction i k a j))
    (Finset.mem_univ i)]
  rw [combineAction_self]
  congr 1
  refine Finset.prod_bij (fun j hj ↦ ⟨j, (Finset.mem_erase.mp hj).1⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun j₁ _ j₂ _ h ↦ by simpa using congrArg Subtype.val h)
    (fun j _ ↦ ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩, rfl⟩)
    (fun j hj ↦ by rw [combineAction_ne i k a (Finset.mem_erase.mp hj).1])

/-- Marginal recovery: summing `tensorSlice (productTensor x) i k` recovers `x i k` when all
other players' weights sum to `1`. -/
theorem sum_tensorSlice_productTensor {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*}
    [∀ i, Fintype (S i)] {x : ∀ i, S i → ℝ} (hsum : ∀ i, ∑ k, x i k = 1)
    (i : ι) (k : S i) :
    ∑ a : OtherStrategies S i, tensorSlice (productTensor x) i k a = x i k := by
  simp_rw [tensorSlice_productTensor, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  have hprod :
      ∑ a : OtherStrategies S i, ∏ j : {j : ι // j ≠ i}, x j.1 (a j) = 1 := by
    rw [← Fintype.prod_sum (fun (j : {j : ι // j ≠ i}) (s : S j.1) ↦ x j.1 s)]
    exact Finset.prod_eq_one fun j _ ↦ hsum j.1
  rw [hprod, mul_one]

/-- `productTensor` is injective on products of standard simplices. -/
theorem productTensor_injOn_simplexWeights {ι : Type*} [Fintype ι]
    {S : ι → Type*} [∀ i, Finite (S i)] :
    Set.InjOn productTensor {x : ∀ i, S i → ℝ | ∀ i, x i ∈ simplexWeights (S i)} := by
  classical
  have : ∀ i, Fintype (S i) := fun i ↦ Fintype.ofFinite (S i)
  intro x hx y hy hxy
  ext i k
  have hmx := sum_tensorSlice_productTensor (fun j ↦ (mem_simplexWeights_iff.mp (hx j)).2) i k
  have hmy := sum_tensorSlice_productTensor (fun j ↦ (mem_simplexWeights_iff.mp (hy j)).2) i k
  rw [← hmx, ← hmy, hxy]

end SimplicesAndSlices

/-! ### 2. Incentive Linear Forms, Correlated Equilibria, Nash Equilibria, and `re:IncConsEq` -/

section CorrelatedEquilibria

/-- Linear incentive form $H^{X^{(i)}}_{k,\ell}$ on $\mathbb{R}^{\prod_{j \ne i} S_j}$. -/
def incentiveForm {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*} [∀ i, Fintype (S i)]
    (X : ι → (∀ j, S j) → ℝ) (i : ι) (k l : S i) : (OtherStrategies S i → ℝ) →ₗ[ℝ] ℝ where
  toFun q :=
    ∑ a : OtherStrategies S i,
      (X i (combineAction i k a) - X i (combineAction i l a)) * q a
  map_add' q₁ q₂ := by
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' c q := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    ring

theorem incentiveForm_def {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*}
    [∀ i, Fintype (S i)] (X : ι → (∀ j, S j) → ℝ) (i : ι) (k l : S i) :
    incentiveForm X i k l =
      { toFun := fun q ↦
          ∑ a : OtherStrategies S i,
            (X i (combineAction i k a) - X i (combineAction i l a)) * q a
        map_add' := fun _ _ ↦ by simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun _ _ ↦ by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun _ _ ↦ by ring } := by
  rfl

@[simp]
theorem incentiveForm_apply {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*}
    [∀ i, Fintype (S i)] (X : ι → (∀ j, S j) → ℝ) (i : ι) (k l : S i)
    (q : OtherStrategies S i → ℝ) :
    incentiveForm X i k l q =
      ∑ a : OtherStrategies S i,
        (X i (combineAction i k a) - X i (combineAction i l a)) * q a := by
  rfl

theorem incentiveForm_self {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*}
    [∀ i, Fintype (S i)] (X : ι → (∀ j, S j) → ℝ) (i : ι) (k : S i)
    (q : OtherStrategies S i → ℝ) :
    incentiveForm X i k k q = 0 := by
  simp

theorem incentiveForm_neg {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*}
    [∀ i, Fintype (S i)] (X : ι → (∀ j, S j) → ℝ) (i : ι) (k l : S i)
    (q : OtherStrategies S i → ℝ) :
    incentiveForm X i l k q = -incentiveForm X i k l q := by
  simp only [incentiveForm_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  ring

theorem incentiveForm_add {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*}
    [∀ i, Fintype (S i)] (X : ι → (∀ j, S j) → ℝ) (i : ι) (k l m : S i)
    (q : OtherStrategies S i → ℝ) :
    incentiveForm X i k l q + incentiveForm X i l m q = incentiveForm X i k m q := by
  simp only [incentiveForm_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  ring

/-- The correlated equilibrium polytope $P_G \subseteq \Delta_{D-1}$ of game `(S, X)`. -/
def correlatedPolytope {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*}
    [∀ i, Fintype (S i)] (X : ι → (∀ j, S j) → ℝ) : Set ((∀ j, S j) → ℝ) :=
  {p | p ∈ simplexWeights (∀ j, S j) ∧
    ∀ i (k l : S i), 0 ≤ incentiveForm X i k l (tensorSlice p i k)}

theorem correlatedPolytope_def {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*}
    [∀ i, Fintype (S i)] (X : ι → (∀ j, S j) → ℝ) :
    correlatedPolytope X =
      {p | p ∈ simplexWeights (∀ j, S j) ∧
        ∀ i (k l : S i), 0 ≤ incentiveForm X i k l (tensorSlice p i k)} := by
  rfl

@[simp]
theorem mem_correlatedPolytope_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*}
    [∀ i, Fintype (S i)] {X : ι → (∀ j, S j) → ℝ} {p : (∀ j, S j) → ℝ} :
    p ∈ correlatedPolytope X ↔
      p ∈ simplexWeights (∀ j, S j) ∧
        ∀ i (k l : S i), 0 ≤ incentiveForm X i k l (tensorSlice p i k) := by
  rfl

private lemma incentiveForm_tensorSlice_eq_pairwise_neg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : ι → Type*} [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    (X : ι → (∀ j, S j) → ℝ) (p : (∀ j, S j) → ℝ) (i : ι) (k l : S i) :
    incentiveForm X i k l (tensorSlice p i k) =
      -(∑ a : (∀ j, S j) with a i = k, p a * (X i (Function.update a i l) - X i a)) := by
  rw [incentiveForm_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_nbij (fun a ↦ combineAction i k a) ?_ ?_ ?_ ?_
  · intro a _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, combineAction_self i k a⟩
  · intro a₁ _ a₂ _ h
    ext j
    simpa [combineAction_ne i k _ j.2] using congr_fun h j.1
  · intro a ha
    have hak : a i = k := (Finset.mem_filter.mp ha).2
    refine ⟨fun j ↦ a j.1, Finset.mem_univ _, ?_⟩
    ext j
    by_cases hji : j = i
    · rcases hji with rfl; simp [hak]
    · simp [hji]
  · intro a _
    have hupd : Function.update (combineAction i k a) i l = combineAction i l a := by
      ext j
      by_cases hji : j = i
      · rw [hji, Function.update_self, combineAction_self]
      · rw [Function.update_of_ne hji, combineAction_ne _ _ _ hji, combineAction_ne _ _ _ hji]
    rw [hupd, tensorSlice_apply]
    ring

/-- Bridge between `correlatedPolytope X` and `GameTheory.IsCorrelatedEquilibrium`. -/
theorem mem_correlatedPolytope_iff_isCorrelatedEquilibrium {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : ι → Type*} [∀ i, Fintype (S i)] {X : ι → (∀ j, S j) → ℝ} {p : (∀ j, S j) → ℝ} :
    p ∈ correlatedPolytope X ↔
      ∃ μ : Convexity.StdSimplex ℝ (∀ j, S j),
        (⇑μ.weights : (∀ j, S j) → ℝ) = p ∧ GameTheory.IsCorrelatedEquilibrium X μ := by
  classical
  rw [mem_correlatedPolytope_iff, simplexWeights_def]
  constructor
  · rintro ⟨⟨μ, rfl⟩, hic⟩
    refine ⟨μ, rfl, GameTheory.isCorrelatedEquilibrium_iff_pairwise.mpr fun i k l ↦ ?_⟩
    have h := hic i k l
    rw [incentiveForm_tensorSlice_eq_pairwise_neg] at h
    linarith
  · rintro ⟨μ, rfl, hμ⟩
    refine ⟨⟨μ, rfl⟩, fun i k l ↦ ?_⟩
    rw [incentiveForm_tensorSlice_eq_pairwise_neg]
    have h := (GameTheory.isCorrelatedEquilibrium_iff_pairwise.mp hμ) i k l
    linarith

theorem correlatedPolytope_eq_image_setOf_isCorrelatedEquilibrium {ι : Type*} [Fintype ι]
    [DecidableEq ι] {S : ι → Type*} [∀ i, Fintype (S i)] (X : ι → (∀ j, S j) → ℝ) :
    correlatedPolytope X =
      (fun μ : Convexity.StdSimplex ℝ (∀ j, S j) ↦ (⇑μ.weights : (∀ j, S j) → ℝ)) ''
        {μ | GameTheory.IsCorrelatedEquilibrium X μ} := by
  ext p
  rw [mem_correlatedPolytope_iff_isCorrelatedEquilibrium, Set.mem_image]
  exact exists_congr fun μ ↦ and_comm

theorem convex_correlatedPolytope {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*}
    [∀ i, Fintype (S i)] (X : ι → (∀ j, S j) → ℝ) : Convex ℝ (correlatedPolytope X) := by
  rw [correlatedPolytope_eq_image_setOf_isCorrelatedEquilibrium,
    GameTheory.image_weights_setOf_isCorrelatedEquilibrium]
  exact GameTheory.convex_setOf_correlatedEquilibrium_weights X

theorem isClosed_correlatedPolytope {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*}
    [∀ i, Fintype (S i)] (X : ι → (∀ j, S j) → ℝ) : IsClosed (correlatedPolytope X) := by
  rw [correlatedPolytope_eq_image_setOf_isCorrelatedEquilibrium,
    GameTheory.image_weights_setOf_isCorrelatedEquilibrium]
  exact GameTheory.isClosed_setOf_correlatedEquilibrium_weights X

theorem isCompact_correlatedPolytope {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*}
    [∀ i, Fintype (S i)] (X : ι → (∀ j, S j) → ℝ) : IsCompact (correlatedPolytope X) := by
  rw [correlatedPolytope_eq_image_setOf_isCorrelatedEquilibrium,
    GameTheory.image_weights_setOf_isCorrelatedEquilibrium]
  exact GameTheory.isCompact_setOf_correlatedEquilibrium_weights X

theorem nonempty_correlatedPolytope {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*}
    [∀ i, Fintype (S i)] [∀ i, Nonempty (S i)] (X : ι → (∀ j, S j) → ℝ) :
    (correlatedPolytope X).Nonempty := by
  obtain ⟨μ, hμ⟩ := GameTheory.exists_isCorrelatedEquilibrium X
  exact ⟨⇑μ.weights, mem_correlatedPolytope_iff_isCorrelatedEquilibrium.mpr ⟨μ, rfl, hμ⟩⟩

/-- Exact equivalence between mixed-strategy Nash equilibrium and product-simplex correlated
equilibrium (`productStdSimplex`). -/
theorem isMixedNashEquilibrium_iff_isCorrelatedEquilibrium_productStdSimplex {ι : Type*}
    [Fintype ι] [DecidableEq ι] {S : ι → Type*} [∀ i, Fintype (S i)]
    {X : ι → (∀ j, S j) → ℝ} {σ : ∀ i, Convexity.StdSimplex ℝ (S i)} :
    GameTheory.IsMixedNashEquilibrium X σ ↔
      GameTheory.IsCorrelatedEquilibrium X (GameTheory.productStdSimplex σ) := by
  classical
  constructor
  · exact GameTheory.IsMixedNashEquilibrium.isCorrelatedEquilibrium_productStdSimplex
  · intro h
    rw [GameTheory.isMixedNashEquilibrium_iff_support]
    intro i k l hk
    have hp := (GameTheory.isCorrelatedEquilibrium_iff_pairwise_le.mp h) i k l
    have hmul : ∀ b : S i,
        (∑ a : (∀ j, S j) with a i = k,
          (GameTheory.productStdSimplex σ).weights a * X i (Function.update a i b)) =
          (σ i).weights k *
            GameTheory.mixedPayoff X i (Function.update σ i (.single b)) := by
      intro b
      rw [GameTheory.mixedPayoff_apply]
      have hfilter :
          (∑ a' : (∀ j, S j),
            (∏ j, (Function.update σ i (.single b) j).weights (a' j)) * X i a') =
            ∑ a' : (∀ j, S j) with a' i = b,
              (∏ j, (Function.update σ i (.single b) j).weights (a' j)) * X i a' := by
        refine (Finset.sum_subset (Finset.filter_subset _ Finset.univ) fun a' _ ha' ↦ ?_).symm
        have hne : a' i ≠ b := fun hc ↦ ha' (Finset.mem_filter.mpr ⟨Finset.mem_univ a', hc⟩)
        have h0 : ∏ j, (Function.update σ i (.single b) j).weights (a' j) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i)
            (by simp [Finsupp.single_eq_of_ne' (Ne.symm hne)])
        rw [h0, zero_mul]
      rw [hfilter, Finset.mul_sum]
      refine Finset.sum_nbij (fun a ↦ Function.update a i b) ?_ ?_ ?_ ?_
      · intro a _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Function.update_self i b a⟩
      · intro a₁ ha₁ a₂ ha₂ heq
        dsimp only at heq
        have hb₁ : a₁ i = k := (Finset.mem_filter.mp ha₁).2
        have hb₂ : a₂ i = k := (Finset.mem_filter.mp ha₂).2
        calc a₁ = Function.update (Function.update a₁ i b) i k := by simp [hb₁]
          _ = Function.update (Function.update a₂ i b) i k := by rw [heq]
          _ = a₂ := by simp [hb₂]
      · intro a' ha'
        have hc : a' i = b := (Finset.mem_filter.mp ha').2
        refine ⟨Function.update a' i k,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Function.update_self i k a'⟩, ?_⟩
        simp [hc]
      · intro a ha
        have hb : a i = k := (Finset.mem_filter.mp ha).2
        rw [GameTheory.weights_productStdSimplex_apply, ← mul_assoc]
        congr 1
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
          ← Finset.mul_prod_erase Finset.univ
            (fun j ↦ (Function.update σ i (.single b) j).weights (Function.update a i b j))
            (Finset.mem_univ i)]
        simp only [hb, Function.update_self, Convexity.StdSimplex.weights_single,
          Finsupp.single_eq_same, one_mul]
        congr 1
        exact Finset.prod_congr rfl fun j hj ↦ by simp [Finset.ne_of_mem_erase hj]
    have hrhs :
        (∑ a : (∀ j, S j) with a i = k, (GameTheory.productStdSimplex σ).weights a * X i a) =
          ∑ a : (∀ j, S j) with a i = k,
            (GameTheory.productStdSimplex σ).weights a * X i (Function.update a i k) := by
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      have hupd : Function.update a i k = a := by
        rw [← (Finset.mem_filter.mp ha).2]
        exact Function.update_eq_self i a
      rw [hupd]
    rw [hmul l, hrhs, hmul k] at hp
    exact le_of_mul_le_mul_left hp hk

/-- `σ` is a mixed Nash equilibrium iff `productTensor (fun i ↦ ⇑(σ i).weights) ∈ P_G`. -/
theorem isMixedNashEquilibrium_iff_productTensor_mem_correlatedPolytope {ι : Type*} [Fintype ι]
    [DecidableEq ι] {S : ι → Type*} [∀ i, Fintype (S i)] {X : ι → (∀ j, S j) → ℝ}
    {σ : ∀ i, Convexity.StdSimplex ℝ (S i)} :
    GameTheory.IsMixedNashEquilibrium X σ ↔
      productTensor (fun i ↦ (⇑(σ i).weights : S i → ℝ)) ∈ correlatedPolytope X := by
  rw [isMixedNashEquilibrium_iff_isCorrelatedEquilibrium_productStdSimplex,
    mem_correlatedPolytope_iff_isCorrelatedEquilibrium]
  constructor
  · intro h
    exact ⟨GameTheory.productStdSimplex σ,
      (productTensor_eq_productStdSimplex_weights σ).symm, h⟩
  · rintro ⟨μ, hμw, hμ⟩
    have heq : μ = GameTheory.productStdSimplex σ := by
      ext a
      have := congr_fun hμw a
      simpa [productTensor_eq_productStdSimplex_weights] using this
    rwa [← heq]

/-- **Remark (`re:IncConsEq`)**: if $p \in P_G$ has two nonzero collinear slices $p_{-i,k}$ and
$p_{-i,\ell}$, then both incentive constraints $H^{X^{(i)}}_{k,\ell}(p_{-i,k})$ and
$H^{X^{(i)}}_{\ell,k}(p_{-i,\ell})$ vanish. -/
theorem remark_incConsEq {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*}
    [∀ i, Fintype (S i)] {X : ι → (∀ j, S j) → ℝ} {p : (∀ j, S j) → ℝ}
    (hp : p ∈ correlatedPolytope X) {i : ι} {k l : S i}
    (hk : tensorSlice p i k ≠ 0) (hl : tensorSlice p i l ≠ 0)
    (hcol : ∃ c : ℝ, tensorSlice p i k = c • tensorSlice p i l) :
    incentiveForm X i k l (tensorSlice p i k) = 0 ∧
      incentiveForm X i l k (tensorSlice p i l) = 0 := by
  have hp_nn : ∀ a, 0 ≤ p a := (mem_simplexWeights_iff.mp hp.1).1
  have h1 : 0 ≤ incentiveForm X i k l (tensorSlice p i k) := hp.2 i k l
  have h2 : 0 ≤ incentiveForm X i l k (tensorSlice p i l) := hp.2 i l k
  obtain ⟨c, hc⟩ := hcol
  have hsk : 0 < ∑ b : OtherStrategies S i, tensorSlice p i k b :=
    (sum_tensorSlice_pos_iff hp_nn i k).mpr hk
  have hsl : 0 < ∑ b : OtherStrategies S i, tensorSlice p i l b :=
    (sum_tensorSlice_pos_iff hp_nn i l).mpr hl
  have hc_pos : 0 < c := by
    have hsum : ∑ b : OtherStrategies S i, tensorSlice p i k b =
        c * ∑ b : OtherStrategies S i, tensorSlice p i l b := by
      rw [hc]
      simp [Finset.mul_sum]
    nlinarith
  have hrel : incentiveForm X i k l (tensorSlice p i k) =
      -(c * incentiveForm X i l k (tensorSlice p i l)) := by
    rw [hc, map_smul, smul_eq_mul, incentiveForm_neg]
    ring
  have hzero1 : incentiveForm X i k l (tensorSlice p i k) = 0 := by nlinarith
  have hzero2 : incentiveForm X i l k (tensorSlice p i l) = 0 := by nlinarith
  exact ⟨hzero1, hzero2⟩

/-- Nonzero slices of `p ∈ P_G` normalize into the best-response region. -/
theorem sliceCond_incentive_nonneg_of_mem_correlatedPolytope {ι : Type*} [Fintype ι]
    [DecidableEq ι] {S : ι → Type*} [∀ i, Fintype (S i)] {X : ι → (∀ j, S j) → ℝ}
    {p : (∀ j, S j) → ℝ} (hp : p ∈ correlatedPolytope X) {i : ι} {k : S i}
    (hk : tensorSlice p i k ≠ 0) (l : S i) :
    0 ≤ incentiveForm X i k l (sliceCond p i k) := by
  have hp_nn : ∀ a, 0 ≤ p a := (mem_simplexWeights_iff.mp hp.1).1
  have hs : 0 < ∑ b : OtherStrategies S i, tensorSlice p i k b :=
    (sum_tensorSlice_pos_iff hp_nn i k).mpr hk
  rw [sliceCond_of_slice_ne_zero hp_nn hk, map_smul, smul_eq_mul]
  exact mul_nonneg (inv_nonneg.mpr hs.le) (hp.2 i k l)

end CorrelatedEquilibria

end Papers.arxiv_2608_04924

end
