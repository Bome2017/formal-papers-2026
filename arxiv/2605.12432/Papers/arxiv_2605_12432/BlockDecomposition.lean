module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Trang H. Tran, Luis Nunes Vicente,
   "Stochastic block coordinate and function alternation for multi-objective optimization and
   learning", arXiv:2605.12432 (v1), https://arxiv.org/abs/2605.12432. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.Multiobjective.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Block Coordinate Decomposition, Step-Budget Schedules, and Weighted-Sum Objectives

This module formalizes the geometric and multi-objective infrastructure of Section 1, Section 2,
and Appendix A of Trang H. Tran and Luis Nunes Vicente,
*Stochastic block coordinate and function alternation for multi-objective optimization and learning*
(`arXiv:2605.12432v1`):

- **Orthogonal block coordinate decomposition** (`BlockPartition`, `BlockPartition.blockEmbed`,
  `BlockPartition.blockProj`): partitioning `EuclideanSpace ℝ (Fin n)` into `s` disjoint coordinate
  blocks of dimensions `blockDim b` with `∑ b, blockDim b = n` via an index equivalence
  `(Σ b : Fin s, Fin (blockDim b)) ≃ Fin n`, realizing the block injection matrices
  `(U₁, ..., U_s) = I_n` as linear isometries `U_b` with adjoint projections
  `U_b†`, blockwise orthogonality, completeness `∑ b, U_b (U_b† x) = x`, and permutation-invariant
  Parseval identity `∑ i, ‖U_{σ i}† x‖ ^ 2 = ‖x‖ ^ 2`.
- **Objective frequency schedules** (`HasStepBudget`, `exists_hasStepBudget`,
  `sum_comp_eq_sum_mul_of_hasStepBudget`): formalizing index mappings `π : Fin p → Fin q` whose
  fiber cardinalities match prescribed integer frequencies `m : Fin q → ℕ` with `p = ∑ k, m k`.
- **Frequency-weighted scalarization** (`weightedSumObj`, `weightedSumGrad`): bridging
  `F_m(x) = ∑ k, (m_k / p) f_k(x) = (1 / p) ∑ j, f_{π(j)}(x)` with `Multiobjective.weightedObj`
  and `Multiobjective.IsEfficient` (`PaperLib.Optimization.Multiobjective.Basic`), and proving
  preservation of `TauCeti.HasLipschitzGrad` (`PaperLib.Optimization.FirstOrder.Smoothness`) and
  `ConvexOn`.

## Main declarations

- `Papers.arxiv_2605_12432.BlockPartition`,
  `Papers.arxiv_2605_12432.BlockPartition.blockEmbed`,
  `Papers.arxiv_2605_12432.BlockPartition.blockProj`,
  `Papers.arxiv_2605_12432.BlockPartition.sum_blockEmbed_blockProj`,
  `Papers.arxiv_2605_12432.BlockPartition.sum_norm_sq_blockProj_perm`.
- `Papers.arxiv_2605_12432.HasStepBudget`, `Papers.arxiv_2605_12432.exists_hasStepBudget`,
  `Papers.arxiv_2605_12432.sum_comp_eq_sum_mul_of_hasStepBudget`.
- `Papers.arxiv_2605_12432.weightedSumObj`, `Papers.arxiv_2605_12432.weightedSumGrad`,
  `Papers.arxiv_2605_12432.weightedSumObj_eq_avg_schedule`,
  `Papers.arxiv_2605_12432.hasLipschitzGrad_weightedSumObj`,
  `Papers.arxiv_2605_12432.convexOn_weightedSumObj`.

## Source correspondence

- Section 1, Section 2, and Appendix A: block partition `(U₁, ..., U_s) = I_n`, step-budget schedule
  `|π⁻¹(k)| = m_k`, and weighted-sum objective
  `F_m(x) = ∑_{k=1}^q (m_k / p) f_k(x) = (1 / p) ∑_{j=0}^{p-1} f_{π(j)}(x)`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped InnerProductSpace BigOperators

namespace Papers.arxiv_2605_12432

/-! ### Orthogonal block coordinate decomposition of `EuclideanSpace ℝ (Fin n)` -/

/-- Orthogonal decomposition of `EuclideanSpace ℝ (Fin n)` into `s` disjoint coordinate blocks
indexed by `b : Fin s` of dimensions `blockDim b`, specified by a coordinate bijection
`coordEquiv : (Σ b : Fin s, Fin (blockDim b)) ≃ Fin n` (corresponding to `(U₁, ..., U_s) = I_n`
in `\label{eq:def_Ui}`). -/
@[ext]
structure BlockPartition (n s : ℕ) where
  /-- Dimension `n_b` of each coordinate block `b : Fin s`. -/
  blockDim : Fin s → ℕ
  /-- Bijection identifying block-local coordinates `(b, k)` with global coordinates in `Fin n`. -/
  coordEquiv : (Σ b : Fin s, Fin (blockDim b)) ≃ Fin n

namespace BlockPartition

variable {n s : ℕ} (P : BlockPartition n s)

/-- The sum of block dimensions equals the ambient dimension `n`. -/
theorem sum_blockDim_eq : ∑ b : Fin s, P.blockDim b = n := by
  have hcard := Fintype.card_congr P.coordEquiv
  simpa [Fintype.card_sigma, Fintype.card_fin] using hcard

/-- Construct a `BlockPartition n s` from any family of block dimensions summing to `n`. -/
noncomputable def ofSumEq {n s : ℕ} (blockDim : Fin s → ℕ)
    (hsum : ∑ b : Fin s, blockDim b = n) : BlockPartition n s where
  blockDim := blockDim
  coordEquiv := Fintype.equivOfCardEq (by simp [Fintype.card_sigma, Fintype.card_fin, hsum])

/-- Single-block trivial partition (`s = 1`) identifying `EuclideanSpace ℝ (Fin n)` with
itself. -/
def single (n : ℕ) : BlockPartition n 1 where
  blockDim := fun _ ↦ n
  coordEquiv :=
    { toFun := fun p ↦ p.2
      invFun := fun i ↦ ⟨0, i⟩
      left_inv := fun ⟨b, i⟩ ↦ by fin_cases b; rfl
      right_inv := fun _ ↦ rfl }

/-- Coordinate-wise single-element blocks (`s = n`) where each coordinate forms a 1D block. -/
def singleton (n : ℕ) : BlockPartition n n where
  blockDim := fun _ ↦ 1
  coordEquiv :=
    { toFun := fun p ↦ p.1
      invFun := fun i ↦ ⟨i, 0⟩
      left_inv := fun ⟨b, k⟩ ↦ by fin_cases k; rfl
      right_inv := fun _ ↦ rfl }

/-- Raw coordinate embedding of block `b` into global coordinates `Fin n → ℝ`. -/
noncomputable def embedAux (b : Fin s) (v : EuclideanSpace ℝ (Fin (P.blockDim b))) :
    Fin n → ℝ := fun idx ↦
  match P.coordEquiv.symm idx with
  | ⟨b', k⟩ => if h : b' = b then v.ofLp (h ▸ k) else 0

private lemma embedAux_coordEquiv_self (b : Fin s)
    (v : EuclideanSpace ℝ (Fin (P.blockDim b))) (k : Fin (P.blockDim b)) :
    P.embedAux b v (P.coordEquiv ⟨b, k⟩) = v.ofLp k := by
  dsimp [embedAux]
  have h : P.coordEquiv.symm (P.coordEquiv ⟨b, k⟩) = ⟨b, k⟩ :=
    P.coordEquiv.symm_apply_apply _
  rw [h]
  simp

private lemma embedAux_coordEquiv_of_ne {b b' : Fin s} (hne : b' ≠ b)
    (v : EuclideanSpace ℝ (Fin (P.blockDim b))) (k : Fin (P.blockDim b')) :
    P.embedAux b v (P.coordEquiv ⟨b', k⟩) = 0 := by
  dsimp [embedAux]
  have h : P.coordEquiv.symm (P.coordEquiv ⟨b', k⟩) = ⟨b', k⟩ :=
    P.coordEquiv.symm_apply_apply _
  rw [h]
  simp [hne]

/-- Isometric linear embedding `U_b : ℝ^{n_b} →ₗᵢ[ℝ] ℝ^n` of block `b`. -/
noncomputable def blockEmbed (b : Fin s) :
    EuclideanSpace ℝ (Fin (P.blockDim b)) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun v := WithLp.toLp 2 (P.embedAux b v)
  map_add' u v := by
    ext idx
    dsimp [embedAux]
    rcases P.coordEquiv.symm idx with ⟨b', k⟩
    split_ifs <;> simp
  map_smul' c v := by
    ext idx
    dsimp [embedAux]
    rcases P.coordEquiv.symm idx with ⟨b', k⟩
    split_ifs <;> simp
  norm_map' v := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs,
      LinearMap.coe_mk, AddHom.coe_mk]
    have h1 :
        ∑ idx : Fin n, (P.embedAux b v idx) ^ 2 =
          ∑ p : Σ b' : Fin s, Fin (P.blockDim b'), (P.embedAux b v (P.coordEquiv p)) ^ 2 :=
      (Fintype.sum_equiv P.coordEquiv _ _ fun _ ↦ rfl).symm
    rw [h1, Fintype.sum_sigma, Finset.sum_eq_single b]
    · simp [embedAux_coordEquiv_self]
    · intro b' _ hb'
      exact Finset.sum_eq_zero fun k _ ↦ by
        simp [embedAux_coordEquiv_of_ne P hb']
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ b))

/-- Defining coordinate formula for `blockEmbed`. -/
theorem blockEmbed_apply_coordEquiv_self (b : Fin s)
    (v : EuclideanSpace ℝ (Fin (P.blockDim b))) (k : Fin (P.blockDim b)) :
    (P.blockEmbed b v).ofLp (P.coordEquiv ⟨b, k⟩) = v.ofLp k := by
  simpa [blockEmbed] using embedAux_coordEquiv_self P b v k

/-- Off-block coordinates of `blockEmbed b v` vanish identically. -/
theorem blockEmbed_apply_coordEquiv_of_ne {b b' : Fin s} (hne : b' ≠ b)
    (v : EuclideanSpace ℝ (Fin (P.blockDim b))) (k : Fin (P.blockDim b')) :
    (P.blockEmbed b v).ofLp (P.coordEquiv ⟨b', k⟩) = 0 := by
  simpa [blockEmbed] using embedAux_coordEquiv_of_ne P hne v k

/-- Operator norm of `U_b` is at most `1` (used in Lemma A.1 and Appendix B). -/
theorem opNorm_blockEmbed_le_one (b : Fin s) :
    ‖(P.blockEmbed b).toContinuousLinearMap‖ ≤ 1 :=
  (P.blockEmbed b).norm_toContinuousLinearMap_le

/-- Block coordinate projection `U_b† : ℝ^n →L[ℝ] ℝ^{n_b}` extracting the `b`-th block `x_b`. -/
noncomputable def blockProj (b : Fin s) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (P.blockDim b)) :=
  (P.blockEmbed b).toContinuousLinearMap.adjoint

/-- Explicit coordinate formula for `blockProj b x`: `(U_b† x)_k = x_{coordEquiv ⟨b, k⟩}`. -/
@[simp, grind =]
theorem blockProj_apply_coord (b : Fin s) (x : EuclideanSpace ℝ (Fin n))
    (k : Fin (P.blockDim b)) :
    (P.blockProj b x).ofLp k = x.ofLp (P.coordEquiv ⟨b, k⟩) := by
  have hadj : ⟪P.blockProj b x, EuclideanSpace.single k (1 : ℝ)⟫_ℝ =
      ⟪x, P.blockEmbed b (EuclideanSpace.single k (1 : ℝ))⟫_ℝ :=
    ContinuousLinearMap.adjoint_inner_left (P.blockEmbed b).toContinuousLinearMap
      (EuclideanSpace.single k (1 : ℝ)) x
  have hlhs : ⟪P.blockProj b x, EuclideanSpace.single k (1 : ℝ)⟫_ℝ =
      (P.blockProj b x).ofLp k := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk
      simp [hjk]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ k))
  have hrhs : ⟪x, P.blockEmbed b (EuclideanSpace.single k (1 : ℝ))⟫_ℝ =
      x.ofLp (P.coordEquiv ⟨b, k⟩) := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    rw [← P.coordEquiv.sum_comp, Fintype.sum_sigma]
    rw [Finset.sum_eq_single b]
    · rw [Finset.sum_eq_single k]
      · simp [blockEmbed_apply_coordEquiv_self]
      · intro j _ hjk
        simp [blockEmbed_apply_coordEquiv_self, hjk]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ k))
    · intro b' _ hb'
      exact Finset.sum_eq_zero fun j _ ↦ by
        simp [blockEmbed_apply_coordEquiv_of_ne P hb']
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ b))
  linarith

/-- Adjoint relation `⟪U_b† x, v⟫ = ⟪x, U_b v⟫` (`g_bᵀ v = gᵀ (U_b v)` in Appendix B). -/
theorem inner_blockProj_left (b : Fin s) (x : EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin (P.blockDim b))) :
    ⟪P.blockProj b x, v⟫_ℝ = ⟪x, P.blockEmbed b v⟫_ℝ :=
  ContinuousLinearMap.adjoint_inner_left (P.blockEmbed b).toContinuousLinearMap v x

/-- Symmetry of the block projection inner product `⟪v, U_b† x⟫ = ⟪U_b v, x⟫`. -/
theorem inner_blockProj_right (b : Fin s) (v : EuclideanSpace ℝ (Fin (P.blockDim b)))
    (x : EuclideanSpace ℝ (Fin n)) :
    ⟪v, P.blockProj b x⟫_ℝ = ⟪P.blockEmbed b v, x⟫_ℝ :=
  ContinuousLinearMap.adjoint_inner_right (P.blockEmbed b).toContinuousLinearMap v x

/-- Left inverse identity `U_b† (U_b v) = v`. -/
@[simp, grind =]
theorem blockProj_blockEmbed_self (b : Fin s) (v : EuclideanSpace ℝ (Fin (P.blockDim b))) :
    P.blockProj b (P.blockEmbed b v) = v := by
  ext k
  simp [blockEmbed_apply_coordEquiv_self]

/-- Orthogonality across distinct blocks: `U_b† (U_{b'} v) = 0` for `b ≠ b'`. -/
@[simp]
theorem blockProj_blockEmbed_of_ne {b b' : Fin s} (hne : b ≠ b')
    (v : EuclideanSpace ℝ (Fin (P.blockDim b'))) :
    P.blockProj b (P.blockEmbed b' v) = 0 := by
  ext k
  simp [blockEmbed_apply_coordEquiv_of_ne P hne]

/-- Orthogonality of distinct block embeddings in `EuclideanSpace ℝ (Fin n)`. -/
theorem inner_blockEmbed_of_ne {b b' : Fin s} (hne : b ≠ b')
    (u : EuclideanSpace ℝ (Fin (P.blockDim b)))
    (v : EuclideanSpace ℝ (Fin (P.blockDim b'))) :
    ⟪P.blockEmbed b u, P.blockEmbed b' v⟫_ℝ = 0 := by
  rw [← P.inner_blockProj_right, P.blockProj_blockEmbed_of_ne hne, inner_zero_right]

/-- Completeness of the block decomposition: `∑ b, U_b (U_b† x) = x`. -/
theorem sum_blockEmbed_blockProj (x : EuclideanSpace ℝ (Fin n)) :
    ∑ b : Fin s, P.blockEmbed b (P.blockProj b x) = x := by
  ext idx
  obtain ⟨⟨b₀, k₀⟩, rfl⟩ := P.coordEquiv.surjective idx
  simp only [WithLp.ofLp_sum, Finset.sum_apply]
  rw [Finset.sum_eq_single b₀]
  · simp [blockEmbed_apply_coordEquiv_self]
  · intro b _ hb
    simp [blockEmbed_apply_coordEquiv_of_ne P hb.symm]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ b₀))

/-- Blockwise norm contraction `‖U_b† x‖ ≤ ‖x‖`. -/
theorem norm_blockProj_le (b : Fin s) (x : EuclideanSpace ℝ (Fin n)) :
    ‖P.blockProj b x‖ ≤ ‖x‖ := by
  have h1 : ‖P.blockProj b x‖ = ‖P.blockEmbed b (P.blockProj b x)‖ :=
    ((P.blockEmbed b).norm_map _).symm
  rw [h1]
  have horth : ⟪P.blockEmbed b (P.blockProj b x),
      x - P.blockEmbed b (P.blockProj b x)⟫_ℝ = 0 := by
    rw [inner_sub_right, ← P.inner_blockProj_left, ← P.inner_blockProj_right,
      P.blockProj_blockEmbed_self, sub_self]
  have hpyth : ‖x‖ ^ 2 = ‖P.blockEmbed b (P.blockProj b x)‖ ^ 2 +
      ‖x - P.blockEmbed b (P.blockProj b x)‖ ^ 2 := by
    have hsum : P.blockEmbed b (P.blockProj b x) + (x - P.blockEmbed b (P.blockProj b x)) = x :=
      add_sub_cancel _ _
    calc ‖x‖ ^ 2
        = ‖P.blockEmbed b (P.blockProj b x) + (x - P.blockEmbed b (P.blockProj b x))‖ ^ 2 := by
            rw [hsum]
      _ = ‖P.blockEmbed b (P.blockProj b x)‖ ^ 2 +
            2 * ⟪P.blockEmbed b (P.blockProj b x), x - P.blockEmbed b (P.blockProj b x)⟫_ℝ +
            ‖x - P.blockEmbed b (P.blockProj b x)‖ ^ 2 := norm_add_sq_real _ _
      _ = ‖P.blockEmbed b (P.blockProj b x)‖ ^ 2 +
            ‖x - P.blockEmbed b (P.blockProj b x)‖ ^ 2 := by rw [horth]; ring
  nlinarith [norm_nonneg (P.blockEmbed b (P.blockProj b x)),
    norm_nonneg (x - P.blockEmbed b (P.blockProj b x)), norm_nonneg x]

/-- Blockwise difference norm contraction `‖U_b† x - U_b† y‖ ≤ ‖x - y‖`. -/
theorem norm_blockProj_sub_le (b : Fin s) (x y : EuclideanSpace ℝ (Fin n)) :
    ‖P.blockProj b x - P.blockProj b y‖ ≤ ‖x - y‖ := by
  rw [← map_sub]
  exact P.norm_blockProj_le b (x - y)

/-- Pythagorean decomposition `‖x‖ ^ 2 = ∑ b : Fin s, ‖U_b† x‖ ^ 2`. -/
theorem norm_sq_eq_sum_norm_sq_blockProj (x : EuclideanSpace ℝ (Fin n)) :
    ‖x‖ ^ 2 = ∑ b : Fin s, ‖P.blockProj b x‖ ^ 2 := by
  have hsum : ∀ S : Finset (Fin s),
      ‖∑ b ∈ S, P.blockEmbed b (P.blockProj b x)‖ ^ 2 =
        ∑ b ∈ S, ‖P.blockProj b x‖ ^ 2 := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a S ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, norm_add_sq_real]
      have horth : ⟪P.blockEmbed a (P.blockProj a x),
          ∑ b ∈ S, P.blockEmbed b (P.blockProj b x)⟫_ℝ = 0 := by
        rw [inner_sum]
        refine Finset.sum_eq_zero fun b hb ↦ P.inner_blockEmbed_of_ne ?_ _ _
        rintro rfl
        exact ha hb
      rw [horth, (P.blockEmbed a).norm_map, ih]
      ring
  calc ‖x‖ ^ 2
      = ‖∑ b : Fin s, P.blockEmbed b (P.blockProj b x)‖ ^ 2 := by
          rw [P.sum_blockEmbed_blockProj]
    _ = ∑ b : Fin s, ‖P.blockProj b x‖ ^ 2 := hsum Finset.univ

/-- Permutation-invariant Parseval identity `∑ i : Fin s, ‖U_{σ i}† x‖ ^ 2 = ‖x‖ ^ 2`
used in Appendix B. -/
theorem sum_norm_sq_blockProj_perm (σ : Equiv.Perm (Fin s)) (x : EuclideanSpace ℝ (Fin n)) :
    ∑ i : Fin s, ‖P.blockProj (σ i) x‖ ^ 2 = ‖x‖ ^ 2 := by
  rw [Equiv.sum_comp σ (fun b ↦ ‖P.blockProj b x‖ ^ 2), P.norm_sq_eq_sum_norm_sq_blockProj]

/-- Permutation-invariant completeness `∑ i : Fin s, U_{σ i} (U_{σ i}† x) = x`
used in Appendix C. -/
theorem sum_blockEmbed_blockProj_perm (σ : Equiv.Perm (Fin s)) (x : EuclideanSpace ℝ (Fin n)) :
    ∑ i : Fin s, P.blockEmbed (σ i) (P.blockProj (σ i) x) = x := by
  rw [Equiv.sum_comp σ (fun b ↦ P.blockEmbed b (P.blockProj b x)), P.sum_blockEmbed_blockProj]

end BlockPartition

/-! ### Objective frequency schedules (`|π⁻¹(k)| = m_k`) -/

/-- A schedule `π : Fin p → Fin q` satisfies the prescribed step budget `m : Fin q → ℕ`
when the preimage fiber `{j : Fin p | π j = k}` has cardinality `m k` for every `k : Fin q`
(Section 2, Algorithm 1 line 5). -/
def HasStepBudget {q p : ℕ} (m : Fin q → ℕ) (π : Fin p → Fin q) : Prop :=
  ∀ k : Fin q, (Finset.univ.filter (fun j : Fin p ↦ π j = k)).card = m k

/-- Definitional equality for `HasStepBudget`. -/
theorem hasStepBudget_def {q p : ℕ} (m : Fin q → ℕ) (π : Fin p → Fin q) :
    HasStepBudget m π =
      (∀ k : Fin q, (Finset.univ.filter (fun j : Fin p ↦ π j = k)).card = m k) := rfl

/-- Unfolding characterization of `HasStepBudget`. -/
@[simp, grind =]
theorem hasStepBudget_iff {q p : ℕ} {m : Fin q → ℕ} {π : Fin p → Fin q} :
    HasStepBudget m π ↔
      ∀ k : Fin q, (Finset.univ.filter (fun j : Fin p ↦ π j = k)).card = m k := Iff.rfl

/-- Any schedule `π : Fin p → Fin q` with budget `m` forces `∑ k, m k = p`. -/
theorem HasStepBudget.sum_eq {q p : ℕ} {m : Fin q → ℕ} {π : Fin p → Fin q}
    (hπ : HasStepBudget m π) : ∑ k : Fin q, m k = p := by
  have hpart :
      ∑ k : Fin q, (Finset.univ.filter (fun j : Fin p ↦ π j = k)).card =
        (Finset.univ : Finset (Fin p)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext j
      simp
    · intro k₁ _ k₂ _ hne
      exact Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ hne (h1.symm.trans h2)
  rw [Finset.card_fin] at hpart
  have hcongr :
      ∑ k : Fin q, (Finset.univ.filter (fun j : Fin p ↦ π j = k)).card =
        ∑ k : Fin q, m k :=
    Finset.sum_congr rfl fun k _ ↦ hπ k
  exact hcongr.symm.trans hpart

/-- Fiberwise summation identity for any schedule `π` satisfying `HasStepBudget m π`:
`∑ j : Fin p, φ (π j) = ∑ k : Fin q, m k • φ k`. -/
theorem sum_comp_eq_sum_nsmul_of_hasStepBudget {q p : ℕ} {m : Fin q → ℕ} {π : Fin p → Fin q}
    (hπ : HasStepBudget m π) {M : Type*} [AddCommMonoid M] (φ : Fin q → M) :
    ∑ j : Fin p, φ (π j) = ∑ k : Fin q, m k • φ k := by
  have hfiber :
      ∑ j : Fin p, φ (π j) =
        ∑ k : Fin q, ∑ j ∈ Finset.univ.filter (fun j : Fin p ↦ π j = k), φ (π j) := by
    rw [← Finset.sum_biUnion]
    · congr 1
      ext j
      simp
    · intro k₁ _ k₂ _ hne
      exact Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ hne (h1.symm.trans h2)
  rw [hfiber]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hconst :
      ∑ j ∈ Finset.univ.filter (fun j : Fin p ↦ π j = k), φ (π j) =
        ∑ _j ∈ Finset.univ.filter (fun j : Fin p ↦ π j = k), φ k :=
    Finset.sum_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2]
  rw [hconst, Finset.sum_const, hπ k]

/-- Real scalar form of `sum_comp_eq_sum_nsmul_of_hasStepBudget`. -/
theorem sum_comp_eq_sum_mul_of_hasStepBudget {q p : ℕ} {m : Fin q → ℕ} {π : Fin p → Fin q}
    (hπ : HasStepBudget m π) (φ : Fin q → ℝ) :
    ∑ j : Fin p, φ (π j) = ∑ k : Fin q, (m k : ℝ) * φ k := by
  simpa [nsmul_eq_mul] using sum_comp_eq_sum_nsmul_of_hasStepBudget hπ φ

/-- Vector space form of `sum_comp_eq_sum_nsmul_of_hasStepBudget`. -/
theorem sum_comp_eq_sum_smul_of_hasStepBudget {q p : ℕ} {m : Fin q → ℕ} {π : Fin p → Fin q}
    (hπ : HasStepBudget m π) {E : Type*} [AddCommGroup E] [Module ℝ E] (φ : Fin q → E) :
    ∑ j : Fin p, φ (π j) = ∑ k : Fin q, (m k : ℝ) • φ k := by
  simpa [Nat.cast_smul_eq_nsmul] using sum_comp_eq_sum_nsmul_of_hasStepBudget hπ φ

/-- Existence of a schedule `π : Fin p → Fin q` satisfying `HasStepBudget m π` whenever
`∑ k : Fin q, m k = p` (constructive realization via sigma-type equivalence). -/
theorem exists_hasStepBudget {q p : ℕ} (m : Fin q → ℕ) (hsum : ∑ k : Fin q, m k = p) :
    ∃ π : Fin p → Fin q, HasStepBudget m π := by
  classical
  let e : (Σ k : Fin q, Fin (m k)) ≃ Fin p :=
    Fintype.equivOfCardEq (by simp [Fintype.card_sigma, Fintype.card_fin, hsum])
  refine ⟨fun j ↦ (e.symm j).1, fun k ↦ ?_⟩
  let emb : Fin (m k) → Fin p := fun r ↦ e ⟨k, r⟩
  have hemb_inj : Function.Injective emb := fun r₁ r₂ h ↦ by
    have hsig : (⟨k, r₁⟩ : Σ k' : Fin q, Fin (m k')) = ⟨k, r₂⟩ := e.injective h
    exact eq_of_heq (Sigma.mk.inj_iff.mp hsig).2
  have himg : (Finset.univ : Finset (Fin (m k))).image emb =
      Finset.univ.filter (fun j : Fin p ↦ (e.symm j).1 = k) := by
    ext j
    simp only [emb, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    refine ⟨?_, ?_⟩
    · rintro ⟨r, rfl⟩
      simp
    · intro hk
      obtain ⟨⟨a, r⟩, h1⟩ : ∃ p, e.symm j = p := ⟨e.symm j, rfl⟩
      rw [h1] at hk
      dsimp only at hk
      subst hk
      exact ⟨r, by rw [← h1, e.apply_symm_apply]⟩
  rw [← himg, Finset.card_image_of_injective _ hemb_inj, Finset.card_fin]

/-! ### Frequency-weighted composite objective `F_m` and multi-objective scalarization -/

/-- Frequency-weighted composite objective `F_m(x) = ∑_{k=1}^q (m_k / p) f_k(x)` where
`p = ∑_{k=1}^q m_k` (Section 2, line 305), defined via `Multiobjective.weightedObj`. -/
noncomputable def weightedSumObj {E : Type*} {q : ℕ} (m : Fin q → ℕ) (f : Fin q → E → ℝ)
    (x : E) : ℝ :=
  Multiobjective.weightedObj (fun k : Fin q ↦ (m k : ℝ) / (∑ r : Fin q, (m r : ℝ)))
    (fun y k ↦ f k y) x

/-- Definitional formula for `weightedSumObj`. -/
theorem weightedSumObj_def {E : Type*} {q : ℕ} (m : Fin q → ℕ) (f : Fin q → E → ℝ) (x : E) :
    weightedSumObj m f x =
      ∑ k : Fin q, ((m k : ℝ) / (∑ r : Fin q, (m r : ℝ))) * f k x := rfl

/-- Frequency-weighted composite gradient `∇ F_m(x) = ∑_{k=1}^q (m_k / p) ∇ f_k(x)`. -/
noncomputable def weightedSumGrad {E : Type*} [AddCommMonoid E] [Module ℝ E] {q : ℕ}
    (m : Fin q → ℕ) (gradF : Fin q → E → E) (x : E) : E :=
  ∑ k : Fin q, ((m k : ℝ) / (∑ r : Fin q, (m r : ℝ))) • gradF k x

/-- Definitional formula for `weightedSumGrad`. -/
theorem weightedSumGrad_def {E : Type*} [AddCommMonoid E] [Module ℝ E] {q : ℕ}
    (m : Fin q → ℕ) (gradF : Fin q → E → E) (x : E) :
    weightedSumGrad m gradF x =
      ∑ k : Fin q, ((m k : ℝ) / (∑ r : Fin q, (m r : ℝ))) • gradF k x := rfl

/-- Equivalence `F_m(x) = (1 / p) ∑_{j=0}^{p-1} f_{π(j)}(x)` for any schedule `π` with
`HasStepBudget m π` (Section 2, line 305). -/
theorem weightedSumObj_eq_avg_schedule {E : Type*} {q p : ℕ} {m : Fin q → ℕ} {π : Fin p → Fin q}
    (hπ : HasStepBudget m π) (f : Fin q → E → ℝ) (x : E) :
    weightedSumObj m f x = (1 / (p : ℝ)) * ∑ j : Fin p, f (π j) x := by
  have hp : (∑ r : Fin q, (m r : ℝ)) = (p : ℝ) := by
    exact_mod_cast hπ.sum_eq
  rw [weightedSumObj_def, hp, sum_comp_eq_sum_mul_of_hasStepBudget hπ (fun k ↦ f k x),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Gradient identity `p • ∇ F_m(x) = ∑_{j=0}^{p-1} ∇ f_{π(j)}(x)` for any schedule `π` with
`HasStepBudget m π` (used in Appendix B and Appendix C). -/
theorem nsmul_weightedSumGrad_eq_sum_schedule {E : Type*} [AddCommGroup E] [Module ℝ E]
    {q p : ℕ} {m : Fin q → ℕ} {π : Fin p → Fin q} (hπ : HasStepBudget m π)
    (gradF : Fin q → E → E) (x : E) :
    (p : ℝ) • weightedSumGrad m gradF x = ∑ j : Fin p, gradF (π j) x := by
  by_cases hp0 : p = 0
  · subst hp0
    simp [weightedSumGrad_def]
  · have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp0
    have hp : (∑ r : Fin q, (m r : ℝ)) = (p : ℝ) := by exact_mod_cast hπ.sum_eq
    rw [weightedSumGrad_def, hp, sum_comp_eq_sum_smul_of_hasStepBudget hπ (fun k ↦ gradF k x),
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_smul, mul_div_cancel₀ _ hp_ne]

/-- Any global minimizer of `weightedSumObj m f` with strictly positive frequencies `0 < m k` is
Pareto efficient (`Multiobjective.IsEfficient`) for `(f_1, ..., f_q)` (Section 2, line 314). -/
theorem isEfficient_of_isMinOn_weightedSumObj {E : Type*} {q : ℕ} {m : Fin q → ℕ}
    (hm : ∀ k : Fin q, 0 < m k) {f : Fin q → E → ℝ} {xStar : E}
    (hmin : IsMinOn (weightedSumObj m f) Set.univ xStar) :
    Multiobjective.IsEfficient Set.univ (fun x k ↦ f k x) xStar := by
  by_cases hq : q = 0
  · subst hq
    exact ⟨Set.mem_univ xStar, fun u _ hlt ↦ by
      obtain ⟨hle, k, _⟩ := Pi.lt_def.mp hlt
      exact Fin.elim0 k⟩
  · have : Nonempty (Fin q) := ⟨⟨0, Nat.pos_of_ne_zero hq⟩⟩
    have hsum_pos : 0 < ∑ r : Fin q, (m r : ℝ) :=
      Finset.sum_pos (fun k _ ↦ Nat.cast_pos.mpr (hm k)) Finset.univ_nonempty
    refine Multiobjective.isEfficient_of_isMinOn_weightedObj (Set.mem_univ xStar) (fun k ↦ ?_) hmin
    exact div_pos (Nat.cast_pos.mpr (hm k)) hsum_pos

/-- Any global minimizer of `weightedSumObj m f` with `0 < ∑ k, m k` is weakly Pareto efficient
(`Multiobjective.IsWeaklyEfficient`) for `(f_1, ..., f_q)` (Section 2, line 314). -/
theorem isWeaklyEfficient_of_isMinOn_weightedSumObj {E : Type*} {q : ℕ} {m : Fin q → ℕ}
    (hsum : 0 < ∑ r : Fin q, m r) {f : Fin q → E → ℝ} {xStar : E}
    (hmin : IsMinOn (weightedSumObj m f) Set.univ xStar) :
    Multiobjective.IsWeaklyEfficient Set.univ (fun x k ↦ f k x) xStar := by
  have hsum_pos : 0 < ∑ r : Fin q, (m r : ℝ) := by exact_mod_cast hsum
  have hweight_nonneg : ∀ k : Fin q, 0 ≤ (m k : ℝ) / (∑ r : Fin q, (m r : ℝ)) :=
    fun k ↦ div_nonneg (Nat.cast_nonneg _) hsum_pos.le
  obtain ⟨k₀, _, hk₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum.ne'
  refine Multiobjective.isWeaklyEfficient_of_isMinOn_weightedObj (Set.mem_univ xStar)
    hweight_nonneg ⟨k₀, div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk₀)) hsum_pos⟩ hmin

private lemma hasFDerivAt_finset_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} (S : Finset ι) {f : ι → E → ℝ} {f' : ι → E → StrongDual ℝ E} {x : E}
    (hf : ∀ i ∈ S, HasFDerivAt (f i) (f' i x) x) :
    HasFDerivAt (fun z ↦ ∑ i ∈ S, f i z) (∑ i ∈ S, f' i x) x := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using hasFDerivAt_const (0 : ℝ) x
  | @insert a S ha ih =>
    have hsum_fn : (fun z ↦ ∑ i ∈ insert a S, f i z) = fun z ↦ f a z + ∑ i ∈ S, f i z := by
      ext z
      exact Finset.sum_insert ha
    rw [hsum_fn, Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a S)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma convexOn_finset_sum {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {ι : Type*} (S : Finset ι) {f : ι → E → ℝ}
    (hf : ∀ i ∈ S, ConvexOn ℝ Set.univ (f i)) :
    ConvexOn ℝ Set.univ (fun z ↦ ∑ i ∈ S, f i z) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using convexOn_const (0 : ℝ) convex_univ
  | @insert a S ha ih =>
    have hsum_fn : (fun z ↦ ∑ i ∈ insert a S, f i z) = fun z ↦ f a z + ∑ i ∈ S, f i z := by
      ext z
      exact Finset.sum_insert ha
    rw [hsum_fn]
    exact (hf a (Finset.mem_insert_self a S)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Inheritance of `L`-smoothness (`TauCeti.HasLipschitzGrad L`) by the weighted-sum objective
`weightedSumObj m f` whenever each `f_k` is `L`-smooth (Appendix B, line 801). -/
theorem hasLipschitzGrad_weightedSumObj {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {q : ℕ} (m : Fin q → ℕ) {L : ℝ} (hL : 0 ≤ L) {f : Fin q → E → ℝ} {gradF : Fin q → E → E}
    (hsmooth : ∀ k : Fin q, TauCeti.HasLipschitzGrad L (f k) (gradF k)) :
    TauCeti.HasLipschitzGrad L (weightedSumObj m f) (weightedSumGrad m gradF) := by
  set S : ℝ := ∑ r : Fin q, (m r : ℝ)
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun r _ ↦ Nat.cast_nonneg _
  have hw_nonneg : ∀ k : Fin q, 0 ≤ (m k : ℝ) / S :=
    fun k ↦ div_nonneg (Nat.cast_nonneg _) hS_nonneg
  have hsum_le_one : ∑ k : Fin q, (m k : ℝ) / S ≤ 1 := by
    rw [← Finset.sum_div]
    by_cases hS0 : S = 0
    · simp [hS0]
    · rw [div_self hS0]
  refine ⟨hL, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hder :
        HasFDerivAt (fun z ↦ ∑ k : Fin q, ((m k : ℝ) / S) * f k z)
          (∑ k : Fin q, ((m k : ℝ) / S) • innerSL ℝ (gradF k x)) x :=
      hasFDerivAt_finset_sum
        (f := fun k z ↦ ((m k : ℝ) / S) * f k z)
        (f' := fun k x ↦ ((m k : ℝ) / S) • innerSL ℝ (gradF k x))
        Finset.univ fun k _ ↦ ((hsmooth k).hasFDerivAt x).const_mul ((m k : ℝ) / S)
    have hlin :
        (∑ k : Fin q, ((m k : ℝ) / S) • innerSL ℝ (gradF k x)) =
          innerSL ℝ (weightedSumGrad m gradF x) := by
      ext v
      simp [weightedSumGrad_def, S]
    have hfn : (fun z ↦ ∑ k : Fin q, ((m k : ℝ) / S) * f k z) = weightedSumObj m f := by
      ext z
      simp [weightedSumObj_def, S]
    rw [hfn, hlin] at hder
    exact hder
  · have hdiff :
        weightedSumGrad m gradF x - weightedSumGrad m gradF y =
          ∑ k : Fin q, ((m k : ℝ) / S) • (gradF k x - gradF k y) := by
      simp only [weightedSumGrad_def, S, ← Finset.sum_sub_distrib, smul_sub]
    calc ‖weightedSumGrad m gradF x - weightedSumGrad m gradF y‖
        = ‖∑ k : Fin q, ((m k : ℝ) / S) • (gradF k x - gradF k y)‖ := by rw [hdiff]
      _ ≤ ∑ k : Fin q, ‖((m k : ℝ) / S) • (gradF k x - gradF k y)‖ := norm_sum_le _ _
      _ = ∑ k : Fin q, ((m k : ℝ) / S) * ‖gradF k x - gradF k y‖ := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [norm_smul, Real.norm_of_nonneg (hw_nonneg k)]
      _ ≤ ∑ k : Fin q, ((m k : ℝ) / S) * (L * ‖x - y‖) := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            exact mul_le_mul_of_nonneg_left ((hsmooth k).lipschitz x y) (hw_nonneg k)
      _ = (∑ k : Fin q, (m k : ℝ) / S) * (L * ‖x - y‖) := by rw [← Finset.sum_mul]
      _ ≤ 1 * (L * ‖x - y‖) :=
            mul_le_mul_of_nonneg_right hsum_le_one (mul_nonneg hL (norm_nonneg _))
      _ = L * ‖x - y‖ := one_mul _

/-- Inheritance of convexity (`ConvexOn ℝ Set.univ`) by `weightedSumObj m f` whenever each `f_k`
is convex (Appendix C, line 978). -/
theorem convexOn_weightedSumObj {E : Type*} [AddCommMonoid E] [Module ℝ E] {q : ℕ}
    (m : Fin q → ℕ) {f : Fin q → E → ℝ} (hconv : ∀ k : Fin q, ConvexOn ℝ Set.univ (f k)) :
    ConvexOn ℝ Set.univ (weightedSumObj m f) := by
  set S : ℝ := ∑ r : Fin q, (m r : ℝ)
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun r _ ↦ Nat.cast_nonneg _
  have hfn :
      weightedSumObj m f =
        fun z ↦ ∑ k : Fin q, ((m k : ℝ) / S) * f k z := by
    ext z
    simp [weightedSumObj_def, S]
  rw [hfn]
  exact convexOn_finset_sum Finset.univ fun k _ ↦
    (hconv k).smul (div_nonneg (Nat.cast_nonneg _) hS_nonneg)

end Papers.arxiv_2605_12432
