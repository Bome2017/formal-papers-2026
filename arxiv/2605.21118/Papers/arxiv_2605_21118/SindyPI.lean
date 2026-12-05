module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenyuan Li, Xiao-Yun Wang, Zhigang Zhu,
   Xiaofeng Zhang, Li Zhang, "Image Encryption via Data-Identified Discrete Chaotic Maps",
   arXiv:2605.21118, https://arxiv.org/abs/2605.21118. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Mul
public import Papers.arxiv_2605_21118.ChaoticMaps

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# SINDy-PI Identification Model and Parameter Error Analysis (`arXiv:2605.21118`)

Formalizes the mathematical model of Implicit SINDy and SINDy-PI (Section 2.2, Eqs. 3–5),
STLSQ hard thresholding (Section 2.2 & Section 3.2), the Euclidean parameter-identification error
metric (Section 3.3, Eq. 7), and exact noise-free discrete-time library recovery for the Hénon,
3D logistic, and 2D Lozi maps (Section 3.2 Table 1, Section 5.8 Table 9) in
Wenyuan Li, Xiao-Yun Wang, Zhigang Zhu, Xiaofeng Zhang, and Li Zhang,
*Image Encryption via Data-Identified Discrete Chaotic Maps* (`arXiv:2605.21118`).

## Main definitions

- `Papers.arxiv_2605_21118.IsImplicitRelation` and
  `Papers.arxiv_2605_21118.IsExplicitRelation`: implicit SINDy relation `Θ Ξ = 0` (Eq. 3) and
  explicit SINDy-PI regression relation `θ_j = Θ(· | θ_j) ξ_j` (Eq. 4).
- `Papers.arxiv_2605_21118.l0Norm`, `Papers.arxiv_2605_21118.sindyPIResidualNorm`, and
  `Papers.arxiv_2605_21118.sindyPILoss`: the `ℓ₂ + β ℓ₀` SINDy-PI sparse regression objective
  (Eq. 5, `main.tex:120-124`).
- `Papers.arxiv_2605_21118.hardThreshold`: STLSQ coefficient thresholding operator
  (`main.tex:126, 141`).
- `Papers.arxiv_2605_21118.paramError`: Euclidean parameter identification error
  `√(∑ (u_k - v_k)^2)` (Eq. 7, `main.tex:178-184`).

## Main results

- `Papers.arxiv_2605_21118.exists_explicit_iff_exists_implicit_nonzero`: algebraic equivalence
  between implicit SINDy relations with nonzero `j`-th coefficient (Eq. 3) and explicit SINDy-PI
  relations (Eq. 4).
- `Papers.arxiv_2605_21118.sindyPILoss_le_of_isExplicitRelation_of_l0_le` and
  `Papers.arxiv_2605_21118.unique_explicitRelation_of_injective`: optimality and full-rank
  uniqueness of exact sparse library solutions.
- `Papers.arxiv_2605_21118.paramError_sq_support_split`: exact decomposition of squared
  parameter error into true-parameter error and squared extraneous disturbance coefficients
  (`main.tex:184`).
- `Papers.arxiv_2605_21118.henon_sindyPI_x_exact`,
  `Papers.arxiv_2605_21118.henon_sindyPI_y_exact`,
  `Papers.arxiv_2605_21118.logistic3D_sindyPI_exact`,
  `Papers.arxiv_2605_21118.lozi_sindyPI_x_exact`, and
  `Papers.arxiv_2605_21118.lozi_sindyPI_y_exact`: zero-residual discrete-time library
  identifiability across arbitrary sample sizes `m` for all three chaotic systems in Tables 1 and 9.
- `Papers.arxiv_2605_21118.stdHenon_training_unique_recovery`: unconditional unique
  determination of the classical Hénon `x`-update coefficients `(1, 1, -1.4)` from the first
  three noise-free iterates starting at `(0.1, 0.1)` (Eq. 6, Table 1).
-/

public section

namespace Papers.arxiv_2605_21118

/-! ### Implicit SINDy and SINDy-PI Reformulation (Section 2.2, Eqs. 3–4) -/

/-- Implicit SINDy linear-in-parameters library equation `Θ Ξ = 0` (`main.tex:111`, Eq. 3). -/
def IsImplicitRelation {m K : ℕ} (Θ : Matrix (Fin m) (Fin K) ℝ) (Ξ : Fin K → ℝ) : Prop :=
  Θ.mulVec Ξ = 0

/-- Characterization of `IsImplicitRelation`. -/
theorem isImplicitRelation_iff {m K : ℕ} (Θ : Matrix (Fin m) (Fin K) ℝ) (Ξ : Fin K → ℝ) :
    IsImplicitRelation Θ Ξ ↔ Θ.mulVec Ξ = 0 := by rfl

/-- Target column `θ_j` of the candidate library matrix `Θ` (`main.tex:116`, Eq. 4). -/
def targetCol {m K : ℕ} (Θ : Matrix (Fin m) (Fin K) ℝ) (j : Fin K) : Fin m → ℝ :=
  fun i ↦ Θ i j

/-- Entrywise evaluation of `targetCol`. -/
theorem targetCol_apply {m K : ℕ} (Θ : Matrix (Fin m) (Fin K) ℝ) (j : Fin K) (i : Fin m) :
    targetCol Θ j i = Θ i j := by rfl

/-- Remaining candidate library `Θ(· | θ_j)` obtained by omitting column `j`
(`main.tex:116`, Eq. 4). -/
def subLibrary {m K : ℕ} (Θ : Matrix (Fin m) (Fin K) ℝ) (j : Fin K) :
    Matrix (Fin m) { k : Fin K // k ≠ j } ℝ :=
  fun i k ↦ Θ i k.1

/-- Entrywise evaluation of `subLibrary`. -/
theorem subLibrary_apply {m K : ℕ} (Θ : Matrix (Fin m) (Fin K) ℝ) (j : Fin K)
    (i : Fin m) (k : { k : Fin K // k ≠ j }) :
    subLibrary Θ j i k = Θ i k.1 := by rfl

/-- Explicit SINDy-PI regression relation `θ_j = Θ(· | θ_j) ξ_j` (`main.tex:116`, Eq. 4). -/
def IsExplicitRelation {m K : ℕ} (Θ : Matrix (Fin m) (Fin K) ℝ) (j : Fin K)
    (ξ : { k : Fin K // k ≠ j } → ℝ) : Prop :=
  targetCol Θ j = (subLibrary Θ j).mulVec ξ

/-- Characterization of `IsExplicitRelation`. -/
theorem isExplicitRelation_iff {m K : ℕ} (Θ : Matrix (Fin m) (Fin K) ℝ) (j : Fin K)
    (ξ : { k : Fin K // k ≠ j } → ℝ) :
    IsExplicitRelation Θ j ξ ↔ targetCol Θ j = (subLibrary Θ j).mulVec ξ := by rfl

/-- Rewriting an implicit SINDy relation `Θ Ξ = 0` with `Ξ j ≠ 0` into explicit SINDy-PI form
(`main.tex:114-119`, Eq. 3 → Eq. 4). -/
theorem isExplicitRelation_of_isImplicitRelation {m K : ℕ}
    (Θ : Matrix (Fin m) (Fin K) ℝ) (j : Fin K) (Ξ : Fin K → ℝ)
    (hImp : IsImplicitRelation Θ Ξ) (hΞ : Ξ j ≠ 0) :
    IsExplicitRelation Θ j (fun k ↦ -Ξ k.1 / Ξ j) := by
  funext i
  have hi : ∑ k : Fin K, Θ i k * Ξ k = 0 := by
    have h := congrFun hImp i
    simpa [Matrix.mulVec, dotProduct] using h
  have hsplit :
      Θ i j * Ξ j + ∑ k ∈ Finset.univ.erase j, Θ i k * Ξ k = 0 := by
    rw [Finset.add_sum_erase Finset.univ (fun k ↦ Θ i k * Ξ k) (Finset.mem_univ j)]
    exact hi
  have hsub :
      ((subLibrary Θ j).mulVec (fun k ↦ -Ξ k.1 / Ξ j)) i =
        -(∑ k ∈ Finset.univ.erase j, Θ i k * Ξ k) / Ξ j := by
    simp only [subLibrary, Matrix.mulVec, dotProduct]
    have hsum :
        (∑ k : { k : Fin K // k ≠ j }, Θ i k.1 * (-Ξ k.1 / Ξ j)) =
          ∑ k ∈ Finset.univ.erase j, Θ i k * (-Ξ k / Ξ j) := by
      refine Finset.sum_bij (fun k _ ↦ k.1)
        (fun k _ ↦ Finset.mem_erase.2 ⟨k.2, Finset.mem_univ _⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun k hk ↦ ⟨⟨k, (Finset.mem_erase.1 hk).1⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ ↦ rfl)
    rw [hsum]
    calc
      ∑ k ∈ Finset.univ.erase j, Θ i k * (-Ξ k / Ξ j)
          = ∑ k ∈ Finset.univ.erase j, (-(Θ i k * Ξ k)) / Ξ j := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              ring
      _ = (∑ k ∈ Finset.univ.erase j, -(Θ i k * Ξ k)) / Ξ j := by
              rw [Finset.sum_div]
      _ = -(∑ k ∈ Finset.univ.erase j, Θ i k * Ξ k) / Ξ j := by
              rw [Finset.sum_neg_distrib]
  change Θ i j = ((subLibrary Θ j).mulVec (fun k ↦ -Ξ k.1 / Ξ j)) i
  rw [hsub]
  have hsum_eq : ∑ k ∈ Finset.univ.erase j, Θ i k * Ξ k = -(Θ i j * Ξ j) := by
    linarith
  rw [hsum_eq]
  field_simp [hΞ]

/-- Lifting an explicit SINDy-PI relation back to an implicit relation `Θ Ξ = 0` with `Ξ j = -1`
(`main.tex:111-119`, Eq. 4 → Eq. 3). -/
theorem isImplicitRelation_of_isExplicitRelation {m K : ℕ}
    (Θ : Matrix (Fin m) (Fin K) ℝ) (j : Fin K) (ξ : { k : Fin K // k ≠ j } → ℝ)
    (hExp : IsExplicitRelation Θ j ξ) :
    IsImplicitRelation Θ (fun k ↦ if h : k = j then -1 else ξ ⟨k, h⟩) := by
  funext i
  have hi : Θ i j = ∑ k : { k : Fin K // k ≠ j }, Θ i k.1 * ξ k := by
    have h := congrFun hExp i
    simpa [targetCol, subLibrary, Matrix.mulVec, dotProduct] using h
  change (∑ k : Fin K, Θ i k * (if h : k = j then -1 else ξ ⟨k, h⟩)) = 0
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
  simp only [↓reduceDIte, mul_neg, mul_one]
  have herase :
      (∑ k ∈ Finset.univ.erase j, Θ i k * (if h : k = j then -1 else ξ ⟨k, h⟩)) =
        ∑ k : { k : Fin K // k ≠ j }, Θ i k.1 * ξ k := by
    symm
    refine Finset.sum_bij (fun k _ ↦ k.1)
      (fun k _ ↦ Finset.mem_erase.2 ⟨k.2, Finset.mem_univ _⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun k hk ↦ ⟨⟨k, (Finset.mem_erase.1 hk).1⟩, Finset.mem_univ _, rfl⟩)
      (fun k _ ↦ by simp [k.2])
  rw [herase, ← hi]
  ring

/-- Equivalence between explicit SINDy-PI solubility for column `j` (Eq. 4) and implicit SINDy
solubility with nonzero `j`-th coefficient (Eq. 3). -/
theorem exists_explicit_iff_exists_implicit_nonzero {m K : ℕ}
    (Θ : Matrix (Fin m) (Fin K) ℝ) (j : Fin K) :
    (∃ ξ, IsExplicitRelation Θ j ξ) ↔ ∃ Ξ, IsImplicitRelation Θ Ξ ∧ Ξ j ≠ 0 := by
  constructor
  · rintro ⟨ξ, hExp⟩
    refine ⟨fun k ↦ if h : k = j then -1 else ξ ⟨k, h⟩,
      isImplicitRelation_of_isExplicitRelation Θ j ξ hExp, ?_⟩
    simp
  · rintro ⟨Ξ, hImp, hΞ⟩
    exact ⟨fun k ↦ -Ξ k.1 / Ξ j, isExplicitRelation_of_isImplicitRelation Θ j Ξ hImp hΞ⟩

/-! ### SINDy-PI Sparse Loss Objective and STLSQ Hard Thresholding (Eq. 5) -/

/-- The `ℓ₀` sparsity count `‖ξ‖₀ = #{k | ξ k ≠ 0}` appearing in the SINDy-PI loss function
(`main.tex:121`, Eq. 5). -/
noncomputable def l0Norm {ι : Type*} [Fintype ι] (ξ : ι → ℝ) : ℕ := by
  classical exact (Finset.univ.filter fun k ↦ ξ k ≠ 0).card

/-- The `ℓ₀` norm of the zero vector is `0`. -/
@[simp]
theorem l0Norm_zero {ι : Type*} [Fintype ι] :
    l0Norm (0 : ι → ℝ) = 0 := by
  classical
  simp [l0Norm]

/-- The `ℓ₀` norm vanishes if and only if the coefficient vector is identically zero. -/
theorem l0Norm_eq_zero_iff {ι : Type*} [Fintype ι] (ξ : ι → ℝ) :
    l0Norm ξ = 0 ↔ ξ = 0 := by
  classical
  simp only [l0Norm, Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_univ,
    forall_const, not_not]
  exact ⟨fun h ↦ funext h, fun h k ↦ congrFun h k⟩

/-- The `ℓ₀` norm is bounded above by the ambient library dimension. -/
theorem l0Norm_le_card {ι : Type*} [Fintype ι] (ξ : ι → ℝ) :
    l0Norm ξ ≤ Fintype.card ι := by
  classical
  simpa [l0Norm] using Finset.card_filter_le (Finset.univ : Finset ι) (fun k ↦ ξ k ≠ 0)

/-- Residual vector `θ_j - Θ(· | θ_j) ξ` in `EuclideanSpace ℝ (Fin m)` (`main.tex:121`). -/
noncomputable def sindyPIResidualVec {m K : ℕ} (Θ : Matrix (Fin m) (Fin K) ℝ) (j : Fin K)
    (ξ : { k : Fin K // k ≠ j } → ℝ) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (targetCol Θ j - (subLibrary Θ j).mulVec ξ)

/-- Euclidean `ℓ₂` residual norm `‖θ_j - Θ(· | θ_j) ξ‖₂` (`main.tex:121`, Eq. 5). -/
noncomputable def sindyPIResidualNorm {m K : ℕ} (Θ : Matrix (Fin m) (Fin K) ℝ) (j : Fin K)
    (ξ : { k : Fin K // k ≠ j } → ℝ) : ℝ :=
  ‖sindyPIResidualVec Θ j ξ‖

/-- Explicit sum-of-squares formula for `sindyPIResidualNorm`. -/
theorem sindyPIResidualNorm_eq_sqrt_sum {m K : ℕ} (Θ : Matrix (Fin m) (Fin K) ℝ) (j : Fin K)
    (ξ : { k : Fin K // k ≠ j } → ℝ) :
    sindyPIResidualNorm Θ j ξ =
      Real.sqrt (∑ i : Fin m, (Θ i j - ((subLibrary Θ j).mulVec ξ) i) ^ 2) := by
  rw [sindyPIResidualNorm, EuclideanSpace.norm_eq]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [sindyPIResidualVec, targetCol]

/-- The SINDy-PI residual norm is nonnegative. -/
theorem sindyPIResidualNorm_nonneg {m K : ℕ} (Θ : Matrix (Fin m) (Fin K) ℝ) (j : Fin K)
    (ξ : { k : Fin K // k ≠ j } → ℝ) :
    0 ≤ sindyPIResidualNorm Θ j ξ :=
  norm_nonneg _

/-- The SINDy-PI residual norm vanishes if and only if `ξ` satisfies the exact explicit
relation `θ_j = Θ(· | θ_j) ξ` (Eq. 4). -/
theorem sindyPIResidualNorm_eq_zero_iff {m K : ℕ} (Θ : Matrix (Fin m) (Fin K) ℝ) (j : Fin K)
    (ξ : { k : Fin K // k ≠ j } → ℝ) :
    sindyPIResidualNorm Θ j ξ = 0 ↔ IsExplicitRelation Θ j ξ := by
  rw [sindyPIResidualNorm, norm_eq_zero]
  constructor
  · intro h
    funext i
    have hi : (sindyPIResidualVec Θ j ξ) i = 0 := by
      rw [h]
      rfl
    have hsub : targetCol Θ j i - ((subLibrary Θ j).mulVec ξ) i = 0 := hi
    linarith
  · intro h
    ext i
    change targetCol Θ j i - ((subLibrary Θ j).mulVec ξ) i = 0
    rw [congrFun h i, sub_self]

/-- SINDy-PI sparse regression loss `‖θ_j - Θ(· | θ_j) ξ‖₂ + β ‖ξ‖₀` (`main.tex:121`, Eq. 5). -/
noncomputable def sindyPILoss {m K : ℕ} (Θ : Matrix (Fin m) (Fin K) ℝ) (j : Fin K)
    (β : ℝ) (ξ : { k : Fin K // k ≠ j } → ℝ) : ℝ :=
  sindyPIResidualNorm Θ j ξ + β * (l0Norm ξ : ℝ)

/-- The SINDy-PI loss is nonnegative whenever the sparsity penalty `β ≥ 0`. -/
theorem sindyPILoss_nonneg {m K : ℕ} (Θ : Matrix (Fin m) (Fin K) ℝ) (j : Fin K)
    {β : ℝ} (hβ : 0 ≤ β) (ξ : { k : Fin K // k ≠ j } → ℝ) :
    0 ≤ sindyPILoss Θ j β ξ := by
  unfold sindyPILoss
  have h1 : 0 ≤ sindyPIResidualNorm Θ j ξ := sindyPIResidualNorm_nonneg Θ j ξ
  positivity

/-- On any exact solution of Eq. (4), the SINDy-PI loss reduces to the pure sparsity penalty
`β ‖ξ‖₀`. -/
theorem sindyPILoss_eq_of_isExplicitRelation {m K : ℕ} (Θ : Matrix (Fin m) (Fin K) ℝ) (j : Fin K)
    (β : ℝ) (ξ : { k : Fin K // k ≠ j } → ℝ) (hExp : IsExplicitRelation Θ j ξ) :
    sindyPILoss Θ j β ξ = β * (l0Norm ξ : ℝ) := by
  unfold sindyPILoss
  rw [(sindyPIResidualNorm_eq_zero_iff Θ j ξ).2 hExp, zero_add]

/-- An exact sparse solution `ξStar` minimizes the SINDy-PI loss over all coefficient vectors
having at least as many nonzero entries. -/
theorem sindyPILoss_le_of_isExplicitRelation_of_l0_le {m K : ℕ}
    (Θ : Matrix (Fin m) (Fin K) ℝ) (j : Fin K) {β : ℝ} (hβ : 0 ≤ β)
    (ξStar ξ : { k : Fin K // k ≠ j } → ℝ)
    (hExp : IsExplicitRelation Θ j ξStar) (hl0 : l0Norm ξStar ≤ l0Norm ξ) :
    sindyPILoss Θ j β ξStar ≤ sindyPILoss Θ j β ξ := by
  rw [sindyPILoss_eq_of_isExplicitRelation Θ j β ξStar hExp]
  unfold sindyPILoss
  have hres : 0 ≤ sindyPIResidualNorm Θ j ξ := sindyPIResidualNorm_nonneg Θ j ξ
  have hcast : (l0Norm ξStar : ℝ) ≤ (l0Norm ξ : ℝ) := Nat.cast_le.2 hl0
  nlinarith

/-- Full-column-rank uniqueness: if `(subLibrary Θ j).mulVec` is injective, then at most one
coefficient vector satisfies Eq. (4). -/
theorem unique_explicitRelation_of_injective {m K : ℕ} (Θ : Matrix (Fin m) (Fin K) ℝ) (j : Fin K)
    (hinj : Function.Injective (subLibrary Θ j).mulVec)
    {ξ₁ ξ₂ : { k : Fin K // k ≠ j } → ℝ}
    (h₁ : IsExplicitRelation Θ j ξ₁) (h₂ : IsExplicitRelation Θ j ξ₂) :
    ξ₁ = ξ₂ := by
  apply hinj
  exact h₁.symm.trans h₂

/-- STLSQ hard-thresholding operator that discards coefficients strictly smaller than `lam` in
magnitude (`main.tex:126, 141`). -/
noncomputable def hardThreshold {ι : Type*} (lam : ℝ) (ξ : ι → ℝ) (k : ι) : ℝ := by
  classical exact if |ξ k| < lam then 0 else ξ k

/-- Coefficients strictly below `lam` are zeroed out by hard thresholding. -/
theorem hardThreshold_zero_of_lt {ι : Type*} {lam : ℝ} {ξ : ι → ℝ} {k : ι}
    (h : |ξ k| < lam) : hardThreshold lam ξ k = 0 := by
  classical
  simp [hardThreshold, h]

/-- Coefficients at or above `lam` are preserved by hard thresholding. -/
theorem hardThreshold_eq_self_of_ge {ι : Type*} {lam : ℝ} {ξ : ι → ℝ} {k : ι}
    (h : lam ≤ |ξ k|) : hardThreshold lam ξ k = ξ k := by
  classical
  simp [hardThreshold, not_lt.2 h]

/-- If every nonzero coefficient exceeds the significance threshold `lam`, hard thresholding
leaves `ξ` unchanged (`main.tex:141`). -/
theorem hardThreshold_eq_self_of_min_nonzero {ι : Type*} {lam : ℝ} {ξ : ι → ℝ}
    (h : ∀ k, ξ k ≠ 0 → lam ≤ |ξ k|) : hardThreshold lam ξ = ξ := by
  funext k
  by_cases hk : ξ k = 0
  · classical
    simp [hardThreshold, hk]
  · exact hardThreshold_eq_self_of_ge (h k hk)

/-- Hard thresholding never increases the `ℓ₀` sparsity count. -/
theorem l0Norm_hardThreshold_le {ι : Type*} [Fintype ι] (lam : ℝ) (ξ : ι → ℝ) :
    l0Norm (hardThreshold lam ξ) ≤ l0Norm ξ := by
  classical
  refine Finset.card_le_card ?_
  intro k hk
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
  intro hzero
  apply hk
  simp [hardThreshold, hzero]

/-! ### Parameter Identification Error Function (Section 3.3, Eq. 7) -/

/-- Parameter identification error `error(u, v) = √(∑ (u_k - v_k)^2)` between true parameters `u`
and learned parameters `v` (`main.tex:179`, Eq. 7). -/
noncomputable def paramError {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  dist u v

/-- Explicit square-root sum-of-squares formula matching Eq. (7) (`main.tex:179`). -/
theorem paramError_eq_sqrt_sum {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    paramError u v = Real.sqrt (∑ k : Fin d, (u k - v k) ^ 2) := by
  rw [paramError, EuclideanSpace.dist_eq]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Real.dist_eq, sq_abs]

/-- The parameter identification error is nonnegative. -/
theorem paramError_nonneg {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    0 ≤ paramError u v :=
  dist_nonneg

/-- Parameter error vanishes if and only if the learned parameters match the true parameters
exactly. -/
theorem paramError_eq_zero_iff {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    paramError u v = 0 ↔ u = v :=
  dist_eq_zero

/-- Symmetry of the parameter identification error. -/
theorem paramError_symm {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    paramError u v = paramError v u :=
  dist_comm u v

/-- Triangle inequality for the parameter identification error. -/
theorem paramError_triangle {d : ℕ} (u v w : EuclideanSpace ℝ (Fin d)) :
    paramError u w ≤ paramError u v + paramError v w :=
  dist_triangle u v w

/-- Decomposition of the squared parameter error into discrepancies on the true support `S`
plus squared coefficients of extraneous disturbance terms off `S` (`main.tex:184`). -/
theorem paramError_sq_support_split {d : ℕ} (u v : EuclideanSpace ℝ (Fin d))
    (S : Finset (Fin d)) (hsupp : ∀ k, k ∉ S → u k = 0) :
    paramError u v ^ 2 =
      (∑ k ∈ S, (u k - v k) ^ 2) + ∑ k ∈ Sᶜ, (v k) ^ 2 := by
  rw [paramError_eq_sqrt_sum]
  have hnonneg : 0 ≤ ∑ k : Fin d, (u k - v k) ^ 2 :=
    Finset.sum_nonneg fun k _ ↦ sq_nonneg _
  rw [Real.sq_sqrt hnonneg, ← Finset.sum_add_sum_compl S (fun k ↦ (u k - v k) ^ 2)]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk' : k ∉ S := Finset.mem_compl.1 hk
  rw [hsupp k hk']
  ring

/-! ### Exact Noise-Free Discrete-Time Library Recovery (Tables 1 & 9) -/

/-- Degree-2 polynomial candidate basis `[1, x, y, x^2, x y, y^2]` for 2D discrete maps
(Table 1, `main.tex:152-172`). -/
noncomputable def poly2DBasis (p : ℝ × ℝ) : Fin 6 → ℝ :=
  ![1, p.1, p.2, p.1 ^ 2, p.1 * p.2, p.2 ^ 2]

/-- Augmented SINDy-PI library matrix for the `x_{n+1}` equation of the Hénon map over `m`
noise-free trajectory samples (`column 0 = x_{n+1}`, `columns 1..6 = poly2DBasis (x_n, y_n)`). -/
noncomputable def henonLibraryX (a b : ℝ) (init : ℝ × ℝ) (m : ℕ) :
    Matrix (Fin m) (Fin 7) ℝ :=
  fun i k ↦
    Fin.cases
      (discreteOrbit (henonMap a b) init (i.val + 1)).1
      (fun r ↦ poly2DBasis (discreteOrbit (henonMap a b) init i.val) r)
      k

/-- Augmented SINDy-PI library matrix for the `y_{n+1}` equation of the Hénon map over `m`
noise-free trajectory samples (`column 0 = y_{n+1}`, `columns 1..6 = poly2DBasis (x_n, y_n)`). -/
noncomputable def henonLibraryY (a b : ℝ) (init : ℝ × ℝ) (m : ℕ) :
    Matrix (Fin m) (Fin 7) ℝ :=
  fun i k ↦
    Fin.cases
      (discreteOrbit (henonMap a b) init (i.val + 1)).2
      (fun r ↦ poly2DBasis (discreteOrbit (henonMap a b) init i.val) r)
      k

/-- True SINDy-PI coefficient vector for the Hénon `x_{n+1} = 1 + y_n - a x_n^2` equation on the
6-term degree-2 basis `[1, x, y, x^2, x y, y^2]`. -/
noncomputable def henonTrueCoeffX (a : ℝ) : { k : Fin 7 // k ≠ 0 } → ℝ :=
  fun k ↦ (![1, 0, 1, -a, 0, 0] : Fin 6 → ℝ) (k.1.pred k.2)

/-- True SINDy-PI coefficient vector for the Hénon `y_{n+1} = b x_n` equation on the
6-term degree-2 basis `[1, x, y, x^2, x y, y^2]`. -/
noncomputable def henonTrueCoeffY (b : ℝ) : { k : Fin 7 // k ≠ 0 } → ℝ :=
  fun k ↦ (![0, b, 0, 0, 0, 0] : Fin 6 → ℝ) (k.1.pred k.2)

private theorem sum_subLibrary_finSucc {n : ℕ} (val0 : ℝ) (f c : Fin n → ℝ) :
    (∑ k : { k : Fin (n + 1) // k ≠ 0 },
        Fin.cases val0 f k.1 * c (k.1.pred k.2)) =
      ∑ r : Fin n, f r * c r := by
  let e : Fin n ≃ { k : Fin (n + 1) // k ≠ 0 } :=
    { toFun := fun r ↦ ⟨r.succ, Fin.succ_ne_zero r⟩
      invFun := fun k ↦ k.1.pred k.2
      left_inv := fun r ↦ Fin.pred_succ r
      right_inv := fun k ↦ Subtype.ext (Fin.succ_pred k.1 k.2) }
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp [e]

/-- Exact noise-free SINDy-PI identification for the Hénon `x`-equation holds with zero residual
for every sample size `m` and every initial state `init` (Section 3.2–3.3, Table 1). -/
theorem henon_sindyPI_x_exact (a b : ℝ) (init : ℝ × ℝ) (m : ℕ) :
    IsExplicitRelation (henonLibraryX a b init m) 0 (henonTrueCoeffX a) ∧
      sindyPIResidualNorm (henonLibraryX a b init m) 0 (henonTrueCoeffX a) = 0 := by
  have hExp : IsExplicitRelation (henonLibraryX a b init m) 0 (henonTrueCoeffX a) := by
    funext i
    simp only [targetCol, subLibrary, Matrix.mulVec, dotProduct, henonLibraryX, henonTrueCoeffX,
      Fin.cases_zero]
    rw [sum_subLibrary_finSucc, Fin.sum_univ_six]
    simp only [discreteOrbit_succ, henonMap_fst, poly2DBasis, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    ring
  exact ⟨hExp, (sindyPIResidualNorm_eq_zero_iff _ _ _).2 hExp⟩

/-- Exact noise-free SINDy-PI identification for the Hénon `y`-equation holds with zero residual
for every sample size `m` and every initial state `init` (Section 3.2–3.3, Table 1). -/
theorem henon_sindyPI_y_exact (a b : ℝ) (init : ℝ × ℝ) (m : ℕ) :
    IsExplicitRelation (henonLibraryY a b init m) 0 (henonTrueCoeffY b) ∧
      sindyPIResidualNorm (henonLibraryY a b init m) 0 (henonTrueCoeffY b) = 0 := by
  have hExp : IsExplicitRelation (henonLibraryY a b init m) 0 (henonTrueCoeffY b) := by
    funext i
    simp only [targetCol, subLibrary, Matrix.mulVec, dotProduct, henonLibraryY, henonTrueCoeffY,
      Fin.cases_zero]
    rw [sum_subLibrary_finSucc, Fin.sum_univ_six]
    simp only [discreteOrbit_succ, henonMap_snd, poly2DBasis, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    ring
  exact ⟨hExp, (sindyPIResidualNorm_eq_zero_iff _ _ _).2 hExp⟩

/-- Hard thresholding at the paper's significance threshold `λ = 0.0001` (`main.tex:141`) leaves
both true classical Hénon coefficient vectors invariant. -/
theorem stdHenon_hardThreshold_stable :
    hardThreshold (1 / 10000) (henonTrueCoeffX (7 / 5)) = henonTrueCoeffX (7 / 5) ∧
      hardThreshold (1 / 10000) (henonTrueCoeffY (3 / 10)) = henonTrueCoeffY (3 / 10) := by
  constructor
  · refine hardThreshold_eq_self_of_min_nonzero fun k hk ↦ ?_
    rcases k with ⟨k, hk0⟩
    fin_cases k
    · exact absurd rfl hk0
    · simp only [henonTrueCoeffX]
      norm_num
    · exfalso
      apply hk
      simp [henonTrueCoeffX]
    · simp only [henonTrueCoeffX]
      norm_num
    · simp only [henonTrueCoeffX]
      norm_num
    · exfalso
      apply hk
      simp [henonTrueCoeffX]
    · exfalso
      apply hk
      simp [henonTrueCoeffX]
  · refine hardThreshold_eq_self_of_min_nonzero fun k hk ↦ ?_
    rcases k with ⟨k, hk0⟩
    fin_cases k
    · exact absurd rfl hk0
    · exfalso
      apply hk
      simp [henonTrueCoeffY]
    · simp only [henonTrueCoeffY]
      norm_num
    · exfalso
      apply hk
      simp [henonTrueCoeffY]
    · exfalso
      apply hk
      simp [henonTrueCoeffY]
    · exfalso
      apply hk
      simp [henonTrueCoeffY]
    · exfalso
      apply hk
      simp [henonTrueCoeffY]

/-- Non-degenerate uniqueness witness on the paper's training trajectory starting at `(0.1, 0.1)`
(Eq. 6, Table 1): the first three noise-free iterates of `stdHenonMap` uniquely determine the
coefficients `(c_0, c_y, c_{x^2}) = (1, 1, -1.4)` of `x_{n+1} = c_0 + c_y y_n + c_{x^2} x_n^2`. -/
theorem stdHenon_training_unique_recovery (c0 cy cx2 : ℝ)
    (h : ∀ i : Fin 3,
      let p := discreteOrbit stdHenonMap (1 / 10, 1 / 10) i.val
      (discreteOrbit stdHenonMap (1 / 10, 1 / 10) (i.val + 1)).1 =
        c0 + cy * p.2 + cx2 * p.1 ^ 2) :
    c0 = 1 ∧ cy = 1 ∧ cx2 = -(7 / 5 : ℝ) := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.zero_add,
    discreteOrbit_succ, discreteOrbit_zero, stdHenonMap_fst, stdHenonMap_snd] at h0 h1 h2
  constructor
  · linarith
  · constructor <;> linarith

/-- Candidate piecewise-linear basis `[1, x, y, |x|]` for the 2D Lozi map
(Section 5.8, Table 9, `main.tex:642-648`). -/
noncomputable def loziBasis (p : ℝ × ℝ) : Fin 4 → ℝ :=
  ![1, p.1, p.2, |p.1|]

/-- Augmented SINDy-PI library matrix for the Lozi `x`-update over `m` noise-free samples. -/
noncomputable def loziLibraryX (a b : ℝ) (init : ℝ × ℝ) (m : ℕ) :
    Matrix (Fin m) (Fin 5) ℝ :=
  fun i k ↦
    Fin.cases
      (discreteOrbit (loziMap a b) init (i.val + 1)).1
      (fun r ↦ loziBasis (discreteOrbit (loziMap a b) init i.val) r)
      k

/-- Augmented SINDy-PI library matrix for the Lozi `y`-update over `m` noise-free samples. -/
noncomputable def loziLibraryY (a b : ℝ) (init : ℝ × ℝ) (m : ℕ) :
    Matrix (Fin m) (Fin 5) ℝ :=
  fun i k ↦
    Fin.cases
      (discreteOrbit (loziMap a b) init (i.val + 1)).2
      (fun r ↦ loziBasis (discreteOrbit (loziMap a b) init i.val) r)
      k

/-- True SINDy-PI coefficient vector for the Lozi `x_{n+1} = 1 - a |x_n| + y_n` equation. -/
noncomputable def loziTrueCoeffX (a : ℝ) : { k : Fin 5 // k ≠ 0 } → ℝ :=
  fun k ↦ (![1, 0, 1, -a] : Fin 4 → ℝ) (k.1.pred k.2)

/-- True SINDy-PI coefficient vector for the Lozi `y_{n+1} = b x_n` equation. -/
noncomputable def loziTrueCoeffY (b : ℝ) : { k : Fin 5 // k ≠ 0 } → ℝ :=
  fun k ↦ (![0, b, 0, 0] : Fin 4 → ℝ) (k.1.pred k.2)

/-- Exact noise-free SINDy-PI identification for the 2D Lozi `x`-equation across arbitrary
sample sizes `m` (Table 9, `main.tex:642-648`). -/
theorem lozi_sindyPI_x_exact (a b : ℝ) (init : ℝ × ℝ) (m : ℕ) :
    IsExplicitRelation (loziLibraryX a b init m) 0 (loziTrueCoeffX a) ∧
      sindyPIResidualNorm (loziLibraryX a b init m) 0 (loziTrueCoeffX a) = 0 := by
  have hExp : IsExplicitRelation (loziLibraryX a b init m) 0 (loziTrueCoeffX a) := by
    funext i
    simp only [targetCol, subLibrary, Matrix.mulVec, dotProduct, loziLibraryX, loziTrueCoeffX,
      Fin.cases_zero]
    rw [sum_subLibrary_finSucc, Fin.sum_univ_four]
    simp only [discreteOrbit_succ, loziMap_fst, loziBasis, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    ring
  exact ⟨hExp, (sindyPIResidualNorm_eq_zero_iff _ _ _).2 hExp⟩

/-- Exact noise-free SINDy-PI identification for the 2D Lozi `y`-equation across arbitrary
sample sizes `m` (Table 9, `main.tex:642-648`). -/
theorem lozi_sindyPI_y_exact (a b : ℝ) (init : ℝ × ℝ) (m : ℕ) :
    IsExplicitRelation (loziLibraryY a b init m) 0 (loziTrueCoeffY b) ∧
      sindyPIResidualNorm (loziLibraryY a b init m) 0 (loziTrueCoeffY b) = 0 := by
  have hExp : IsExplicitRelation (loziLibraryY a b init m) 0 (loziTrueCoeffY b) := by
    funext i
    simp only [targetCol, subLibrary, Matrix.mulVec, dotProduct, loziLibraryY, loziTrueCoeffY,
      Fin.cases_zero]
    rw [sum_subLibrary_finSucc, Fin.sum_univ_four]
    simp only [discreteOrbit_succ, loziMap_snd, loziBasis, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    ring
  exact ⟨hExp, (sindyPIResidualNorm_eq_zero_iff _ _ _).2 hExp⟩

/-- Candidate degree-3 basis for the 3D coupled logistic map of Table 9 (`main.tex:634-640`):
`[x, y, z, x^2, x y, z^2, x^3, y^3, z^3, y^2 x, z^2 y, x^2 z]`. -/
noncomputable def logistic3DBasis (p : ℝ × ℝ × ℝ) : Fin 12 → ℝ :=
  let x := p.1
  let y := p.2.1
  let z := p.2.2
  ![x, y, z, x ^ 2, x * y, z ^ 2, x ^ 3, y ^ 3, z ^ 3, y ^ 2 * x, z ^ 2 * y, x ^ 2 * z]

/-- Augmented SINDy-PI library matrix for a chosen coordinate observable `coord` of the 3D
coupled logistic map over `m` noise-free trajectory samples. -/
noncomputable def logistic3DLibrary (coord : ℝ × ℝ × ℝ → ℝ) (init : ℝ × ℝ × ℝ) (m : ℕ) :
    Matrix (Fin m) (Fin 13) ℝ :=
  fun i k ↦
    Fin.cases
      (coord (discreteOrbit logistic3DMap init (i.val + 1)))
      (fun r ↦ logistic3DBasis (discreteOrbit logistic3DMap init i.val) r)
      k

/-- True SINDy-PI coefficients for the three coordinates of `logistic3DMap` on `logistic3DBasis`
(Table 9, `main.tex:636-638`). -/
noncomputable def logistic3DTrueCoeffX : { k : Fin 13 // k ≠ 0 } → ℝ :=
  fun k ↦
    (![19 / 5, 0, 0, -(19 / 5), 0, 0, 0, 0, 1 / 100, 1 / 100, 0, 0] : Fin 12 → ℝ) (k.1.pred k.2)

/-- True SINDy-PI coefficients for the `y`-coordinate of `logistic3DMap` (Table 9). -/
noncomputable def logistic3DTrueCoeffY : { k : Fin 13 // k ≠ 0 } → ℝ :=
  fun k ↦
    (![0, 19 / 5, 0, 0, -(19 / 5), 0, 1 / 100, 0, 0, 0, 1 / 100, 0] : Fin 12 → ℝ) (k.1.pred k.2)

/-- True SINDy-PI coefficients for the `z`-coordinate of `logistic3DMap` (Table 9). -/
noncomputable def logistic3DTrueCoeffZ : { k : Fin 13 // k ≠ 0 } → ℝ :=
  fun k ↦
    (![0, 0, 19 / 5, 0, 0, -(19 / 5), 0, 1 / 100, 0, 0, 0, 1 / 100] : Fin 12 → ℝ) (k.1.pred k.2)

/-- Exact noise-free SINDy-PI identification for all three equations of the 3D coupled logistic
map across arbitrary sample sizes `m` (Table 9, `main.tex:634-640`). -/
theorem logistic3D_sindyPI_exact (init : ℝ × ℝ × ℝ) (m : ℕ) :
    IsExplicitRelation (logistic3DLibrary Prod.fst init m) 0 logistic3DTrueCoeffX ∧
      IsExplicitRelation (logistic3DLibrary (fun p ↦ p.2.1) init m) 0 logistic3DTrueCoeffY ∧
      IsExplicitRelation (logistic3DLibrary (fun p ↦ p.2.2) init m) 0 logistic3DTrueCoeffZ := by
  refine ⟨?_, ?_, ?_⟩
  · funext i
    simp only [targetCol, subLibrary, Matrix.mulVec, dotProduct, logistic3DLibrary,
      logistic3DTrueCoeffX, Fin.cases_zero]
    rw [sum_subLibrary_finSucc, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_one]
    simp only [discreteOrbit_succ, logistic3DMap_fst, logistic3DBasis, Matrix.cons_val_zero,
      Matrix.cons_val_succ]
    ring
  · funext i
    simp only [targetCol, subLibrary, Matrix.mulVec, dotProduct, logistic3DLibrary,
      logistic3DTrueCoeffY, Fin.cases_zero]
    rw [sum_subLibrary_finSucc, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_one]
    simp only [discreteOrbit_succ, logistic3DMap_snd_fst, logistic3DBasis, Matrix.cons_val_zero,
      Matrix.cons_val_succ]
    ring
  · funext i
    simp only [targetCol, subLibrary, Matrix.mulVec, dotProduct, logistic3DLibrary,
      logistic3DTrueCoeffZ, Fin.cases_zero]
    rw [sum_subLibrary_finSucc, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_one]
    simp only [discreteOrbit_succ, logistic3DMap_snd_snd, logistic3DBasis, Matrix.cons_val_zero,
      Matrix.cons_val_succ]
    ring

end Papers.arxiv_2605_21118
