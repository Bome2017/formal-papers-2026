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

public import PaperLib.Analysis.Matrix.NuclearNorm
public import PaperLib.Analysis.Variational.MoreauDecomposition
public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Group-Sparse Nonnegative Regularizer, Proximal Operator, and Inexact Comparison Lemma

Formalizes Section 2 (Notations and Preliminaries) of
*An Alternating Minimization Algorithm for Federated Sparse Orthogonal Nonnegative Matrix
Factorization* (`arXiv:2610.21455v1`), including the row $\ell_{2,1}$ regularizer on
nonnegative matrices, the closed-form row-wise proximal operator, nonexpansiveness, the scalar
non-commutativity counterexample with averaging, the general Hilbert-space inexact proximal
comparison inequality, and the row-wise proximal subgradient bounds used in the convergence
analysis.

## Main declarations

- `Papers.«arxiv-2610.21455».rowL21Norm`: row-wise $\ell_{2,1}$-norm `∑ i, ‖toLp 2 (V i)‖` on
  `Matrix ι κ ℝ`.
- `Papers.«arxiv-2610.21455».nonnegMatrices`: cone of entrywise nonnegative real matrices.
- `Papers.«arxiv-2610.21455».sparseNonnegReg`: extended-real regularizer
  `μ * ‖V‖_{2,1} + δ_{ℝ_+^{ι × κ}}(V)`.
- `Papers.«arxiv-2610.21455».sparseNonnegProx`: Hilbert proximal map `TauCeti.proximalMap` of
  `sparseNonnegReg μ`.
- `Papers.«arxiv-2610.21455».posPartMatrix`, `Papers.«arxiv-2610.21455».rowSoftThresh`: entrywise
  nonnegative part `[Z]_+` and closed-form row soft-thresholding map.
- `Papers.«arxiv-2610.21455».sparseNonnegProx_eq_rowSoftThresh_posPart`: closed-form formula for
  `sparseNonnegProx`.
- `Papers.«arxiv-2610.21455».norm_sparseNonnegProx_sub_le`: nonexpansiveness of `sparseNonnegProx`.
- `Papers.«arxiv-2610.21455».scalar_prox_eq_max_sub_one` and
  `Papers.«arxiv-2610.21455».scalar_prox_not_commute_avg`: scalar specialization and
  non-commutativity example.
- `Papers.«arxiv-2610.21455».inexactProximal_comparison` and
  `Papers.«arxiv-2610.21455».inexactProximal_comparison_sparseNonnegReg`: general Hilbert-space
  and matrix-regularizer inexact proximal gradient comparison inequalities.
- `Papers.«arxiv-2610.21455».proxRowSubgrad` and row-wise subgradient bounds.

## Source correspondence

Read against `JOTA.tex` (`arXiv:2610.21455v1`, Section 2):

- `eq:regularizer`, `proxdefinition`: `sparseNonnegReg`, `sparseNonnegProx`.
- `eq:pre-prox-formula`, `eq:prox-nonexpansiveness`: `sparseNonnegProx_eq_rowSoftThresh_posPart`,
  `norm_sparseNonnegProx_sub_le`.
- `Example` (`JOTA.tex` L250–253): `scalar_prox_eq_max_sub_one`, `scalar_prox_not_commute_avg`.
- `Lemma 1` (`\label{lemma0}`, `JOTA.tex` L258–280): `inexactProximal_comparison`.
-/

public section

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal InnerProductSpace Matrix.Norms.Frobenius

namespace Papers.arxiv_2610_21455

section NonnegCone

variable {ι κ : Type*}

/-- The set of entrywise nonnegative real matrices. -/
def nonnegMatrices (ι κ : Type*) : Set (Matrix ι κ ℝ) :=
  {V | ∀ i j, 0 ≤ V i j}

/-- Definitional formula for `nonnegMatrices`. -/
theorem nonnegMatrices_def (ι κ : Type*) :
    nonnegMatrices ι κ = {V : Matrix ι κ ℝ | ∀ i j, 0 ≤ V i j} := (rfl)

/-- Membership characterization for `nonnegMatrices`. -/
@[simp]
theorem mem_nonnegMatrices_iff {V : Matrix ι κ ℝ} :
    V ∈ nonnegMatrices ι κ ↔ ∀ i j, 0 ≤ V i j := Iff.rfl

/-- `0 ∈ nonnegMatrices ι κ`. -/
theorem zero_mem_nonnegMatrices : (0 : Matrix ι κ ℝ) ∈ nonnegMatrices ι κ :=
  fun _ _ ↦ le_rfl

/-- `nonnegMatrices ι κ` is closed in `Matrix ι κ ℝ`. -/
theorem isClosed_nonnegMatrices : IsClosed (nonnegMatrices ι κ) := by
  have heq : nonnegMatrices ι κ = ⋂ i : ι, ⋂ j : κ, {V : Matrix ι κ ℝ | 0 ≤ V i j} := by
    ext V; simp
  rw [heq]
  exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
    isClosed_le continuous_const ((continuous_apply j).comp (continuous_apply i))

/-- `nonnegMatrices ι κ` is convex. -/
theorem convex_nonnegMatrices : Convex ℝ (nonnegMatrices ι κ) := by
  intro V hV W hW a b ha hb _ i j
  exact add_nonneg (mul_nonneg ha (hV i j)) (mul_nonneg hb (hW i j))

/-- Entrywise nonnegative part `[Z]_+` of a real matrix. -/
def posPartMatrix (Z : Matrix ι κ ℝ) : Matrix ι κ ℝ :=
  Matrix.of fun i j ↦ max (Z i j) 0

/-- Definitional formula for `posPartMatrix`. -/
theorem posPartMatrix_def (Z : Matrix ι κ ℝ) :
    posPartMatrix Z = Matrix.of fun i j ↦ max (Z i j) 0 := (rfl)

/-- Entrywise evaluation of `posPartMatrix`. -/
@[simp]
theorem posPartMatrix_apply (Z : Matrix ι κ ℝ) (i : ι) (j : κ) :
    posPartMatrix Z i j = max (Z i j) 0 := by
  simp only [posPartMatrix_def, Matrix.of_apply]

/-- `posPartMatrix Z` is entrywise nonnegative. -/
theorem posPartMatrix_mem_nonnegMatrices (Z : Matrix ι κ ℝ) :
    posPartMatrix Z ∈ nonnegMatrices ι κ :=
  fun _ _ ↦ by simp

end NonnegCone

section RowL21AndRegularizer

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Row-wise $\ell_{2,1}$-norm `∑ i, ‖WithLp.toLp 2 (V i)‖` of a real matrix `V`. -/
def rowL21Norm (V : Matrix ι κ ℝ) : ℝ :=
  ∑ i : ι, ‖(WithLp.toLp 2 (V i) : EuclideanSpace ℝ κ)‖

/-- Definitional formula for `rowL21Norm`. -/
theorem rowL21Norm_def (V : Matrix ι κ ℝ) :
    rowL21Norm V = ∑ i : ι, ‖(WithLp.toLp 2 (V i) : EuclideanSpace ℝ κ)‖ := (rfl)

/-- `rowL21Norm 0 = 0`. -/
@[simp]
theorem rowL21Norm_zero : rowL21Norm (0 : Matrix ι κ ℝ) = 0 := by
  rw [rowL21Norm_def]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hz : (WithLp.toLp 2 ((0 : Matrix ι κ ℝ) i) : EuclideanSpace ℝ κ) = 0 := by
    ext j; rfl
  rw [hz, norm_zero]

/-- `rowL21Norm V` is nonnegative. -/
theorem rowL21Norm_nonneg (V : Matrix ι κ ℝ) : 0 ≤ rowL21Norm V := by
  rw [rowL21Norm_def]
  exact Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

/-- Triangle inequality for `rowL21Norm`. -/
theorem rowL21Norm_add_le (V W : Matrix ι κ ℝ) :
    rowL21Norm (V + W) ≤ rowL21Norm V + rowL21Norm W := by
  rw [rowL21Norm_def, rowL21Norm_def, rowL21Norm_def, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hadd : (WithLp.toLp 2 ((V + W) i) : EuclideanSpace ℝ κ) =
      WithLp.toLp 2 (V i) + WithLp.toLp 2 (W i) := by
    ext j; simp
  rw [hadd]
  exact norm_add_le _ _

/-- Positive homogeneity of `rowL21Norm`. -/
theorem rowL21Norm_smul {c : ℝ} (hc : 0 ≤ c) (V : Matrix ι κ ℝ) :
    rowL21Norm (c • V) = c * rowL21Norm V := by
  rw [rowL21Norm_def, rowL21Norm_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsmul : (WithLp.toLp 2 ((c • V) i) : EuclideanSpace ℝ κ) =
      c • WithLp.toLp 2 (V i) := by
    ext j; simp
  rw [hsmul, norm_smul, Real.norm_of_nonneg hc]

/-- `rowL21Norm` is convex on `Set.univ`. -/
theorem convexOn_rowL21Norm :
    ConvexOn ℝ (Set.univ : Set (Matrix ι κ ℝ)) rowL21Norm := by
  refine ⟨convex_univ, fun V _ W _ a b ha hb _ ↦ ?_⟩
  simpa only [smul_eq_mul] using (rowL21Norm_add_le (a • V) (b • W)).trans
    (add_le_add (rowL21Norm_smul ha V).le (rowL21Norm_smul hb W).le)

private lemma continuous_sum_univ {α γ : Type*} [TopologicalSpace α] [Fintype γ]
    (f : γ → α → ℝ) (hf : ∀ i : γ, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i : γ, f i x) := by
  classical
  have hfin : ∀ s : Finset γ, Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
    intro s
    refine Finset.induction_on s continuous_const fun a s ha ih ↦ ?_
    simp_rw [Finset.sum_insert ha]
    exact continuous_add.comp ((hf a).prodMk ih)
  exact hfin Finset.univ

/-- `rowL21Norm` is continuous on `Matrix ι κ ℝ`. -/
@[continuity, fun_prop]
theorem continuous_rowL21Norm : Continuous (rowL21Norm : Matrix ι κ ℝ → ℝ) := by
  rw [show (rowL21Norm : Matrix ι κ ℝ → ℝ) =
      fun V ↦ ∑ i : ι, ‖(WithLp.toLp 2 (V i) : EuclideanSpace ℝ κ)‖ from
    funext rowL21Norm_def]
  refine continuous_sum_univ _ fun i ↦ ?_
  have hrow : Continuous (fun V : Matrix ι κ ℝ ↦ (WithLp.toLp 2 (V i) : EuclideanSpace ℝ κ)) :=
    (PiLp.continuous_toLp 2 (fun _ : κ ↦ ℝ)).comp
      (continuous_pi fun j ↦ (continuous_apply j).comp ((continuous_apply i).comp continuous_id))
  exact hrow.norm

/-- Extended-real composite regularizer `h(V) = μ ‖V‖_{2,1} + δ_{ℝ_+^{ι × κ}}(V)`. -/
def sparseNonnegReg (μ : ℝ) (V : Matrix ι κ ℝ) : EReal :=
  ((μ * rowL21Norm V : ℝ) : EReal) + Optimization.erealIndicator (nonnegMatrices ι κ) V

/-- Definitional formula for `sparseNonnegReg`. -/
theorem sparseNonnegReg_def (μ : ℝ) (V : Matrix ι κ ℝ) :
    sparseNonnegReg μ V =
      ((μ * rowL21Norm V : ℝ) : EReal) + Optimization.erealIndicator (nonnegMatrices ι κ) V :=
  (rfl)

/-- Evaluation of `sparseNonnegReg μ` on a nonnegative matrix. -/
@[simp]
theorem sparseNonnegReg_of_mem {μ : ℝ} {V : Matrix ι κ ℝ} (hV : V ∈ nonnegMatrices ι κ) :
    sparseNonnegReg μ V = ((μ * rowL21Norm V : ℝ) : EReal) := by
  rw [sparseNonnegReg_def, Optimization.erealIndicator_of_mem hV, add_zero]

/-- Evaluation of `sparseNonnegReg μ` outside `nonnegMatrices`. -/
@[simp]
theorem sparseNonnegReg_of_notMem {μ : ℝ} {V : Matrix ι κ ℝ} (hV : V ∉ nonnegMatrices ι κ) :
    sparseNonnegReg μ V = ⊤ := by
  rw [sparseNonnegReg_def, Optimization.erealIndicator_of_notMem hV, EReal.coe_add_top]

/-- `sparseNonnegReg μ V ≠ ⊥` for all `V`. -/
theorem sparseNonnegReg_ne_bot (μ : ℝ) (V : Matrix ι κ ℝ) :
    sparseNonnegReg μ V ≠ ⊥ := by
  by_cases hV : V ∈ nonnegMatrices ι κ
  · rw [sparseNonnegReg_of_mem hV]; exact EReal.coe_ne_bot _
  · rw [sparseNonnegReg_of_notMem hV]; simp

/-- `sparseNonnegReg μ V ≠ ⊤ ↔ V ∈ nonnegMatrices ι κ`. -/
@[simp]
theorem sparseNonnegReg_ne_top_iff {μ : ℝ} {V : Matrix ι κ ℝ} :
    sparseNonnegReg μ V ≠ ⊤ ↔ V ∈ nonnegMatrices ι κ := by
  by_cases hV : V ∈ nonnegMatrices ι κ
  · rw [sparseNonnegReg_of_mem hV]
    exact ⟨fun _ ↦ hV, fun _ ↦ EReal.coe_ne_top _⟩
  · rw [sparseNonnegReg_of_notMem hV]
    simp [hV]

/-- `sparseNonnegReg μ` is proper in the sense of `TauCeti.IsProper`. -/
theorem isProper_sparseNonnegReg (μ : ℝ) :
    TauCeti.IsProper (sparseNonnegReg μ : Matrix ι κ ℝ → EReal) :=
  TauCeti.isProper_iff.2
    ⟨sparseNonnegReg_ne_bot μ, 0, sparseNonnegReg_ne_top_iff.2 zero_mem_nonnegMatrices⟩

/-- `sparseNonnegReg μ` is lower semicontinuous. -/
theorem lowerSemicontinuous_sparseNonnegReg (μ : ℝ) :
    LowerSemicontinuous (sparseNonnegReg μ : Matrix ι κ ℝ → EReal) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro a
  induction a with
  | bot =>
    have heq : (sparseNonnegReg μ ⁻¹' Iic ⊥ : Set (Matrix ι κ ℝ)) = ∅ := by
      ext V; simp [sparseNonnegReg_ne_bot μ V]
    rw [heq]; exact isClosed_empty
  | top =>
    have heq : (sparseNonnegReg μ ⁻¹' Iic ⊤ : Set (Matrix ι κ ℝ)) = Set.univ := by
      ext V; simp
    rw [heq]; exact isClosed_univ
  | coe r =>
    have heq : (sparseNonnegReg μ ⁻¹' Iic (r : EReal) : Set (Matrix ι κ ℝ)) =
        nonnegMatrices ι κ ∩ {V : Matrix ι κ ℝ | μ * rowL21Norm V ≤ r} := by
      ext V
      by_cases hV : V ∈ nonnegMatrices ι κ
      · simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_inter_iff, hV, true_and,
          Set.mem_ofPred_eq, sparseNonnegReg_of_mem hV, EReal.coe_le_coe_iff]
      · simp [hV]
    rw [heq]
    exact isClosed_nonnegMatrices.inter
      (isClosed_le (continuous_const.mul continuous_rowL21Norm) continuous_const)

/-- For `0 ≤ μ`, the real epigraph of `sparseNonnegReg μ` is convex. -/
theorem convex_epigraph_sparseNonnegReg {μ : ℝ} (hμ : 0 ≤ μ) :
    Convex ℝ {p : Matrix ι κ ℝ × ℝ | sparseNonnegReg μ p.1 ≤ (p.2 : EReal)} := by
  intro ⟨V₁, r₁⟩ h₁ ⟨V₂, r₂⟩ h₂ a b ha hb hab
  have hV₁ : V₁ ∈ nonnegMatrices ι κ := by
    by_contra hnot
    simp only [Set.mem_ofPred_eq, sparseNonnegReg_of_notMem hnot, top_le_iff] at h₁
    exact EReal.coe_ne_top r₁ h₁
  have hV₂ : V₂ ∈ nonnegMatrices ι κ := by
    by_contra hnot
    simp only [Set.mem_ofPred_eq, sparseNonnegReg_of_notMem hnot, top_le_iff] at h₂
    exact EReal.coe_ne_top r₂ h₂
  have hV : a • V₁ + b • V₂ ∈ nonnegMatrices ι κ := convex_nonnegMatrices hV₁ hV₂ ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.fst_add, Prod.smul_snd, Prod.snd_add,
    smul_eq_mul] at h₁ h₂ ⊢
  rw [sparseNonnegReg_of_mem hV₁, EReal.coe_le_coe_iff] at h₁
  rw [sparseNonnegReg_of_mem hV₂, EReal.coe_le_coe_iff] at h₂
  rw [sparseNonnegReg_of_mem hV, EReal.coe_le_coe_iff]
  have hconv := (convexOn_rowL21Norm (ι := ι) (κ := κ)).2 (Set.mem_univ V₁) (Set.mem_univ V₂)
    ha hb hab
  simp only [smul_eq_mul] at hconv
  have hm := mul_le_mul_of_nonneg_left hconv hμ
  calc μ * rowL21Norm (a • V₁ + b • V₂)
      ≤ μ * (a * rowL21Norm V₁ + b * rowL21Norm V₂) := hm
    _ = a * (μ * rowL21Norm V₁) + b * (μ * rowL21Norm V₂) := by ring
    _ ≤ a * r₁ + b * r₂ :=
        add_le_add (mul_le_mul_of_nonneg_left h₁ ha) (mul_le_mul_of_nonneg_left h₂ hb)

end RowL21AndRegularizer

section RowSoftThresh

variable {ι κ : Type*} [Fintype κ]

/-- Row-wise soft-thresholding operator with threshold `θ` on `Matrix ι κ ℝ`. -/
def rowSoftThresh (θ : ℝ) (A : Matrix ι κ ℝ) : Matrix ι κ ℝ :=
  Matrix.of fun i j ↦
    max (1 - θ / ‖(WithLp.toLp 2 (A i) : EuclideanSpace ℝ κ)‖) 0 * A i j

/-- Definitional formula for `rowSoftThresh`. -/
theorem rowSoftThresh_def (θ : ℝ) (A : Matrix ι κ ℝ) :
    rowSoftThresh θ A = Matrix.of fun i j ↦
      max (1 - θ / ‖(WithLp.toLp 2 (A i) : EuclideanSpace ℝ κ)‖) 0 * A i j := (rfl)

/-- Entrywise evaluation of `rowSoftThresh`. -/
@[simp]
theorem rowSoftThresh_apply (θ : ℝ) (A : Matrix ι κ ℝ) (i : ι) (j : κ) :
    rowSoftThresh θ A i j =
      max (1 - θ / ‖(WithLp.toLp 2 (A i) : EuclideanSpace ℝ κ)‖) 0 * A i j := by
  simp only [rowSoftThresh_def, Matrix.of_apply]

/-- Row-wise evaluation of `rowSoftThresh` in the inactive case `‖A_{i·}‖ ≤ θ`. -/
theorem rowSoftThresh_row_of_norm_le {θ : ℝ} {A : Matrix ι κ ℝ} {i : ι}
    (hi : ‖(WithLp.toLp 2 (A i) : EuclideanSpace ℝ κ)‖ ≤ θ) (j : κ) :
    rowSoftThresh θ A i j = 0 := by
  rw [rowSoftThresh_apply]
  by_cases hzero : (WithLp.toLp 2 (A i) : EuclideanSpace ℝ κ) = 0
  · have hij : A i j = 0 := by simpa using congrArg (fun v : EuclideanSpace ℝ κ ↦ v j) hzero
    simp [hij]
  · have hpos : 0 < ‖(WithLp.toLp 2 (A i) : EuclideanSpace ℝ κ)‖ := norm_pos_iff.2 hzero
    have hdiv : 1 ≤ θ / ‖(WithLp.toLp 2 (A i) : EuclideanSpace ℝ κ)‖ := (one_le_div hpos).2 hi
    rw [max_eq_right (by linarith), zero_mul]

/-- Row-wise evaluation of `rowSoftThresh` in the active case `θ < ‖A_{i·}‖`. -/
theorem rowSoftThresh_row_of_lt_norm {θ : ℝ} {A : Matrix ι κ ℝ} {i : ι}
    (hi : θ < ‖(WithLp.toLp 2 (A i) : EuclideanSpace ℝ κ)‖)
    (hpos : 0 < ‖(WithLp.toLp 2 (A i) : EuclideanSpace ℝ κ)‖) (j : κ) :
    rowSoftThresh θ A i j =
      (1 - θ / ‖(WithLp.toLp 2 (A i) : EuclideanSpace ℝ κ)‖) * A i j := by
  rw [rowSoftThresh_apply, max_eq_left]
  linarith [(div_lt_one hpos).2 hi]

/-- `rowSoftThresh θ (posPartMatrix Z)` is entrywise nonnegative. -/
theorem rowSoftThresh_posPart_mem_nonnegMatrices (θ : ℝ) (Z : Matrix ι κ ℝ) :
    rowSoftThresh θ (posPartMatrix Z) ∈ nonnegMatrices ι κ := fun i j ↦
  mul_nonneg (le_max_right _ _) (by simp)

private lemma row_sub_rowSoftThresh_ineq {θ : ℝ} (hθ : 0 ≤ θ) (Z : Matrix ι κ ℝ)
    {W : Matrix ι κ ℝ} (hW : W ∈ nonnegMatrices ι κ) (i : ι) :
    θ * ‖(WithLp.toLp 2 (rowSoftThresh θ (posPartMatrix Z) i) : EuclideanSpace ℝ κ)‖ +
        ∑ j : κ, (Z i j - rowSoftThresh θ (posPartMatrix Z) i j) *
          (W i j - rowSoftThresh θ (posPartMatrix Z) i j) ≤
      θ * ‖(WithLp.toLp 2 (W i) : EuclideanSpace ℝ κ)‖ := by
  set A := posPartMatrix Z
  set Y := rowSoftThresh θ A
  set a : EuclideanSpace ℝ κ := WithLp.toLp 2 (A i)
  set y : EuclideanSpace ℝ κ := WithLp.toLp 2 (Y i)
  set w : EuclideanSpace ℝ κ := WithLp.toLp 2 (W i)
  have hneg_part : ∀ j : κ, (Z i j - A i j) * (W i j - Y i j) ≤ 0 := by
    intro j
    by_cases hzij : 0 ≤ Z i j
    · simp [A, max_eq_left hzij]
    · have hle : Z i j < 0 := not_le.1 hzij
      have hA0 : A i j = 0 := by simp [A, max_eq_right hle.le]
      have hY0 : Y i j = 0 := by simp [Y, hA0]
      rw [hA0, hY0, sub_zero, sub_zero]
      exact mul_nonpos_of_nonpos_of_nonneg hle.le (hW i j)
  have hstep1 : ∑ j : κ, (Z i j - Y i j) * (W i j - Y i j) ≤
      ∑ j : κ, (A i j - Y i j) * (W i j - Y i j) := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hsplit : (Z i j - Y i j) * (W i j - Y i j) =
        (Z i j - A i j) * (W i j - Y i j) + (A i j - Y i j) * (W i j - Y i j) := by ring
    linarith [hneg_part j]
  have hinner : ∑ j : κ, (A i j - Y i j) * (W i j - Y i j) = ⟪a - y, w - y⟫_ℝ := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [a, y, w, mul_comm]
  rw [hinner] at hstep1
  rcases le_or_gt ‖a‖ θ with ha_le | ha_gt
  · have hy0 : y = 0 := by
      ext j; exact rowSoftThresh_row_of_norm_le ha_le j
    change θ * ‖y‖ + ∑ j : κ, (Z i j - Y i j) * (W i j - Y i j) ≤ θ * ‖w‖
    rw [hy0, norm_zero, mul_zero, zero_add]
    rw [hy0, sub_zero, sub_zero] at hstep1
    have hcs : ⟪a, w⟫_ℝ ≤ θ * ‖w‖ :=
      (real_inner_le_norm a w).trans (mul_le_mul_of_nonneg_right ha_le (norm_nonneg w))
    linarith
  · have ha_pos : 0 < ‖a‖ := hθ.trans_lt ha_gt
    have hy_eq : y = (1 - θ / ‖a‖) • a := by
      ext j; exact rowSoftThresh_row_of_lt_norm ha_gt ha_pos j
    have hay : a - y = (θ / ‖a‖) • a := by
      rw [hy_eq, sub_smul, one_smul]; abel
    have hnorm_ay : ‖a - y‖ = θ := by
      rw [hay, norm_smul, Real.norm_of_nonneg (div_nonneg hθ ha_pos.le),
        div_mul_cancel₀ _ ha_pos.ne']
    have hscale : 0 ≤ 1 - θ / ‖a‖ := sub_nonneg.2 ((div_le_one ha_pos).2 ha_gt.le)
    have hnorm_y : ‖y‖ = (1 - θ / ‖a‖) * ‖a‖ := by
      rw [hy_eq, norm_smul, Real.norm_of_nonneg hscale]
    have hinner_ay_y : ⟪a - y, y⟫_ℝ = θ * ‖y‖ := by
      rw [hnorm_y, hay, hy_eq, real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq]
      field_simp [ha_pos.ne']
    have hinner_ay_w : ⟪a - y, w⟫_ℝ ≤ θ * ‖w‖ := by
      simpa only [hnorm_ay] using real_inner_le_norm (a - y) w
    have hdiff : ⟪a - y, w - y⟫_ℝ = ⟪a - y, w⟫_ℝ - ⟪a - y, y⟫_ℝ := inner_sub_right _ _ _
    change θ * ‖y‖ + ∑ j : κ, (Z i j - Y i j) * (W i j - Y i j) ≤ θ * ‖w‖
    linarith

end RowSoftThresh

section ProximalOperator

variable {ι κ : Type*}

private def matToEuc (A : Matrix ι κ ℝ) : EuclideanSpace ℝ (ι × κ) :=
  WithLp.toLp 2 (fun p : ι × κ ↦ A p.1 p.2)

private def eucToMat (x : EuclideanSpace ℝ (ι × κ)) : Matrix ι κ ℝ :=
  Matrix.of fun i j ↦ x (i, j)

private lemma eucToMat_matToEuc (A : Matrix ι κ ℝ) : eucToMat (matToEuc A) = A := by
  ext i j; simp [eucToMat, matToEuc]

private lemma matToEuc_eucToMat (x : EuclideanSpace ℝ (ι × κ)) : matToEuc (eucToMat x) = x := by
  ext ⟨i, j⟩; simp [eucToMat, matToEuc]

private lemma matToEuc_add (A B : Matrix ι κ ℝ) : matToEuc (A + B) = matToEuc A + matToEuc B := by
  ext ⟨i, j⟩; simp [matToEuc]

private lemma matToEuc_sub (A B : Matrix ι κ ℝ) : matToEuc (A - B) = matToEuc A - matToEuc B := by
  ext ⟨i, j⟩; simp [matToEuc]

private lemma matToEuc_smul (c : ℝ) (A : Matrix ι κ ℝ) : matToEuc (c • A) = c • matToEuc A := by
  ext ⟨i, j⟩; simp [matToEuc]

private lemma eucToMat_add (x y : EuclideanSpace ℝ (ι × κ)) :
    eucToMat (x + y) = eucToMat x + eucToMat y := by
  ext i j; simp [eucToMat]

private lemma eucToMat_smul (c : ℝ) (x : EuclideanSpace ℝ (ι × κ)) :
    eucToMat (c • x) = c • eucToMat x := by
  ext i j; simp [eucToMat]

private lemma continuous_eucToMat :
    Continuous (eucToMat : EuclideanSpace ℝ (ι × κ) → Matrix ι κ ℝ) :=
  continuous_pi fun i ↦ continuous_pi fun j ↦ PiLp.continuous_apply 2 (fun _ : ι × κ ↦ ℝ) (i, j)

variable [Fintype ι] [Fintype κ]

/-- Proximal mapping `P_{η μ}(Z)` of `sparseNonnegReg μ` with parameter `η > 0`.
Implemented via `TauCeti.proximalMap` on the Frobenius Hilbert space `Matrix ι κ ℝ`. -/
def sparseNonnegProx (μ η : ℝ) (Z : Matrix ι κ ℝ) : Matrix ι κ ℝ :=
  TauCeti.proximalMap (sparseNonnegReg μ) η.toNNReal Z

/-- Definitional unfolding of `sparseNonnegProx`. -/
theorem sparseNonnegProx_def (μ η : ℝ) (Z : Matrix ι κ ℝ) :
    sparseNonnegProx μ η Z = TauCeti.proximalMap (sparseNonnegReg μ) η.toNNReal Z := (rfl)

private lemma inner_matToEuc (A B : Matrix ι κ ℝ) :
    ⟪matToEuc A, matToEuc B⟫_ℝ = ⟪A, B⟫_ℝ := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type, Matrix.frobenius_real_inner_eq_sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp [matToEuc, mul_comm]

private lemma norm_matToEuc (A : Matrix ι κ ℝ) : ‖matToEuc A‖ = ‖A‖ := by
  have hsq : ‖matToEuc A‖ ^ 2 = ‖A‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_matToEuc]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma dist_matToEuc (A B : Matrix ι κ ℝ) : dist (matToEuc A) (matToEuc B) = dist A B := by
  rw [dist_eq_norm, dist_eq_norm, ← matToEuc_sub, norm_matToEuc]

private lemma edist_matToEuc (A B : Matrix ι κ ℝ) :
    edist (matToEuc A) (matToEuc B) = edist A B := by
  rw [edist_dist, edist_dist, dist_matToEuc]

private lemma isProper_sparseNonnegReg_euc (μ : ℝ) :
    TauCeti.IsProper (fun x : EuclideanSpace ℝ (ι × κ) ↦ sparseNonnegReg μ (eucToMat x)) :=
  TauCeti.isProper_iff.2
    ⟨fun x ↦ sparseNonnegReg_ne_bot μ (eucToMat x), 0,
      sparseNonnegReg_ne_top_iff.2 fun _ _ ↦ le_rfl⟩

private lemma lowerSemicontinuous_sparseNonnegReg_euc (μ : ℝ) :
    LowerSemicontinuous (fun x : EuclideanSpace ℝ (ι × κ) ↦ sparseNonnegReg μ (eucToMat x)) :=
  (lowerSemicontinuous_sparseNonnegReg μ).comp continuous_eucToMat

private lemma convex_epigraph_sparseNonnegReg_euc {μ : ℝ} (hμ : 0 ≤ μ) :
    Convex ℝ {p : EuclideanSpace ℝ (ι × κ) × ℝ |
      sparseNonnegReg μ (eucToMat p.1) ≤ (p.2 : EReal)} := by
  intro ⟨x₁, r₁⟩ h₁ ⟨x₂, r₂⟩ h₂ a b ha hb hab
  have hm := convex_epigraph_sparseNonnegReg hμ (x := (eucToMat x₁, r₁)) h₁
    (y := (eucToMat x₂, r₂)) h₂ ha hb hab
  simpa only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.fst_add, Prod.smul_snd, Prod.snd_add,
    smul_eq_mul, eucToMat_add, eucToMat_smul] using hm

private lemma mem_moreauYosidaResolvent_mat_iff {μ : ℝ} {τ : ℝ≥0} {Z Y : Matrix ι κ ℝ} :
    Y ∈ TauCeti.moreauYosidaResolvent (sparseNonnegReg μ) τ Z ↔
      matToEuc Y ∈ TauCeti.moreauYosidaResolvent
        (fun x : EuclideanSpace ℝ (ι × κ) ↦ sparseNonnegReg μ (eucToMat x)) τ (matToEuc Z) := by
  rw [TauCeti.mem_moreauYosidaResolvent_iff, TauCeti.mem_moreauYosidaResolvent_iff,
    edist_matToEuc, eucToMat_matToEuc]
  refine and_congr Iff.rfl ⟨fun h z hz ↦ ?_, fun h W hW ↦ ?_⟩
  · have hz' : edist Z (eucToMat z) ≠ ⊤ := by rwa [← edist_matToEuc, matToEuc_eucToMat]
    have hW := h (eucToMat z) hz'
    rwa [← edist_matToEuc (A := Z) (B := eucToMat z), matToEuc_eucToMat] at hW
  · have hW' : edist (matToEuc Z) (matToEuc W) ≠ ⊤ := by rwa [edist_matToEuc]
    have hres := h (matToEuc W) hW'
    simpa only [edist_matToEuc, eucToMat_matToEuc] using hres

private lemma matToEuc_sparseNonnegProx {μ η : ℝ} (hμ : 0 ≤ μ) (hη : 0 < η) (Z : Matrix ι κ ℝ) :
    matToEuc (sparseNonnegProx μ η Z) =
      TauCeti.proximalMap (fun x : EuclideanSpace ℝ (ι × κ) ↦ sparseNonnegReg μ (eucToMat x))
        η.toNNReal (matToEuc Z) := by
  have hη_nn : 0 < η.toNNReal := Real.toNNReal_pos.2 hη
  obtain ⟨p, hp, _⟩ := TauCeti.existsUnique_mem_moreauYosidaResolvent
    (H := EuclideanSpace ℝ (ι × κ))
    (isProper_sparseNonnegReg_euc μ) (convex_epigraph_sparseNonnegReg_euc hμ)
    (lowerSemicontinuous_sparseNonnegReg_euc μ) hη_nn (matToEuc Z)
  have hp' : matToEuc (eucToMat p) ∈ TauCeti.moreauYosidaResolvent
      (fun x : EuclideanSpace ℝ (ι × κ) ↦ sparseNonnegReg μ (eucToMat x))
      η.toNNReal (matToEuc Z) := by
    rwa [matToEuc_eucToMat]
  have hne : (TauCeti.moreauYosidaResolvent (sparseNonnegReg μ) η.toNNReal Z).Nonempty :=
    ⟨eucToMat p, mem_moreauYosidaResolvent_mat_iff.2 hp'⟩
  have hmem : sparseNonnegProx μ η Z ∈
      TauCeti.moreauYosidaResolvent (sparseNonnegReg μ) η.toNNReal Z :=
    @TauCeti.proximalMap_mem_of_nonempty (Matrix ι κ ℝ) Matrix.frobeniusNormedAddCommGroup
      (sparseNonnegReg μ) η.toNNReal Z hne
  have hmem_euc := mem_moreauYosidaResolvent_mat_iff.1 hmem
  have hprox_euc : TauCeti.proximalMap
      (fun x : EuclideanSpace ℝ (ι × κ) ↦ sparseNonnegReg μ (eucToMat x)) η.toNNReal (matToEuc Z) ∈
      TauCeti.moreauYosidaResolvent
        (fun x : EuclideanSpace ℝ (ι × κ) ↦ sparseNonnegReg μ (eucToMat x))
        η.toNNReal (matToEuc Z) :=
    TauCeti.proximalMap_mem_of_nonempty (H := EuclideanSpace ℝ (ι × κ)) ⟨p, hp⟩
  have hsub := @TauCeti.subsingleton_moreauYosidaResolvent (EuclideanSpace ℝ (ι × κ)) _ _
    (fun x ↦ sparseNonnegReg μ (eucToMat x)) η.toNNReal
    (isProper_sparseNonnegReg_euc μ) (convex_epigraph_sparseNonnegReg_euc hμ) hη_nn (matToEuc Z)
  exact hsub hmem_euc hprox_euc

/-- Closed-form expression for `sparseNonnegProx` (`0 ≤ μ`, `0 < η`):
`sparseNonnegProx μ η Z = rowSoftThresh (η * μ) (posPartMatrix Z)`. -/
theorem sparseNonnegProx_eq_rowSoftThresh_posPart {μ η : ℝ} (hμ : 0 ≤ μ) (hη : 0 < η)
    (Z : Matrix ι κ ℝ) :
    sparseNonnegProx μ η Z = rowSoftThresh (η * μ) (posPartMatrix Z) := by
  have hη_nn : 0 < η.toNNReal := Real.toNNReal_pos.2 hη
  have hη_coe : (η.toNNReal : ℝ) = η := Real.coe_toNNReal η hη.le
  set Y := rowSoftThresh (η * μ) (posPartMatrix Z)
  have hY_mem : Y ∈ nonnegMatrices ι κ := rowSoftThresh_posPart_mem_nonnegMatrices _ Z
  have hsub : ((η.toNNReal : ℝ)⁻¹ • (matToEuc Z - matToEuc Y)) ∈
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (ι × κ)))
        (fun x ↦ sparseNonnegReg μ (eucToMat x)) (matToEuc Y) := by
    rw [TauCeti.mem_subdifferential_iff]
    refine ⟨sparseNonnegReg_ne_bot μ _, ?_, fun w ↦ ?_⟩
    · rw [eucToMat_matToEuc]; exact sparseNonnegReg_ne_top_iff.2 hY_mem
    · rw [eucToMat_matToEuc]
      set W := eucToMat w
      by_cases hW : W ∈ nonnegMatrices ι κ
      · rw [sparseNonnegReg_of_mem hY_mem, sparseNonnegReg_of_mem hW, innerₗ_apply_apply,
          ← EReal.coe_add, EReal.coe_le_coe_iff, hη_coe, real_inner_smul_right,
          ← matToEuc_eucToMat w, ← matToEuc_sub, ← matToEuc_sub, inner_matToEuc,
          Matrix.frobenius_real_inner_eq_sum_mul]
        have hsum : η * μ * rowL21Norm Y +
            ∑ i : ι, ∑ j : κ, (W i j - Y i j) * (Z i j - Y i j) ≤
            η * μ * rowL21Norm W := by
          rw [rowL21Norm_def, rowL21Norm_def, Finset.mul_sum, Finset.mul_sum,
            ← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hrow := row_sub_rowSoftThresh_ineq (mul_nonneg hη.le hμ) Z hW i
          have hcomm : ∑ j : κ, (W i j - Y i j) * (Z i j - Y i j) =
              ∑ j : κ, (Z i j - Y i j) * (W i j - Y i j) :=
            Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
          have hmul : (η * μ) * ‖(WithLp.toLp 2 (Y i) : EuclideanSpace ℝ κ)‖ =
              η * (μ * ‖(WithLp.toLp 2 (Y i) : EuclideanSpace ℝ κ)‖) := by ring
          have hmulW : (η * μ) * ‖(WithLp.toLp 2 (W i) : EuclideanSpace ℝ κ)‖ =
              η * (μ * ‖(WithLp.toLp 2 (W i) : EuclideanSpace ℝ κ)‖) := by ring
          linarith [hrow, hcomm, hmul, hmulW]
        have hdiv := mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hη.le)
        have h1 : η⁻¹ * (η * μ * rowL21Norm Y +
            ∑ i : ι, ∑ j : κ, (W i j - Y i j) * (Z i j - Y i j)) =
            μ * rowL21Norm Y + η⁻¹ * ∑ i : ι, ∑ j : κ, (W i j - Y i j) * (Z i j - Y i j) := by
          field_simp [hη.ne']
        have h2 : η⁻¹ * (η * μ * rowL21Norm W) = μ * rowL21Norm W := by
          field_simp [hη.ne']
        have hsub' : ∑ i : ι, ∑ j : κ, (W - Y) i j * (Z - Y) i j =
            ∑ i : ι, ∑ j : κ, (W i j - Y i j) * (Z i j - Y i j) := rfl
        rw [hsub']
        linarith [hdiv, h1, h2]
      · rw [sparseNonnegReg_of_notMem hW]; exact le_top
  have hres := (@TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential
    (EuclideanSpace ℝ (ι × κ)) _ _ (fun x ↦ sparseNonnegReg μ (eucToMat x)) η.toNNReal
    (isProper_sparseNonnegReg_euc μ) (convex_epigraph_sparseNonnegReg_euc hμ) hη_nn
    (matToEuc Z) (matToEuc Y)).2 hsub
  have hsub_sing := @TauCeti.subsingleton_moreauYosidaResolvent (EuclideanSpace ℝ (ι × κ)) _ _
    (fun x ↦ sparseNonnegReg μ (eucToMat x)) η.toNNReal
    (isProper_sparseNonnegReg_euc μ) (convex_epigraph_sparseNonnegReg_euc hμ) hη_nn (matToEuc Z)
  have hprox_res := TauCeti.proximalMap_mem_of_nonempty ⟨matToEuc Y, hres⟩
  have heq_euc := hsub_sing hprox_res hres
  rw [← matToEuc_sparseNonnegProx hμ hη Z] at heq_euc
  have hmat := congrArg eucToMat heq_euc
  simpa only [eucToMat_matToEuc] using hmat

/-- `sparseNonnegProx μ η Z` belongs to `nonnegMatrices ι κ` (`0 ≤ μ`, `0 < η`). -/
theorem sparseNonnegProx_mem_nonnegMatrices {μ η : ℝ} (hμ : 0 ≤ μ) (hη : 0 < η)
    (Z : Matrix ι κ ℝ) : sparseNonnegProx μ η Z ∈ nonnegMatrices ι κ := by
  rw [sparseNonnegProx_eq_rowSoftThresh_posPart hμ hη Z]
  exact rowSoftThresh_posPart_mem_nonnegMatrices _ Z

/-- `sparseNonnegProx μ η Z` has finite `sparseNonnegReg μ` value (`0 ≤ μ`, `0 < η`). -/
theorem sparseNonnegReg_prox_ne_top {μ η : ℝ} (hμ : 0 ≤ μ) (hη : 0 < η)
    (Z : Matrix ι κ ℝ) : sparseNonnegReg μ (sparseNonnegProx μ η Z) ≠ ⊤ :=
  sparseNonnegReg_ne_top_iff.2 (sparseNonnegProx_mem_nonnegMatrices hμ hη Z)

/-- The proximal step `η⁻¹ • (Z - sparseNonnegProx μ η Z)` belongs to
`TauCeti.subdifferential (Matrix.frobeniusBilin ι κ) (sparseNonnegReg μ)
(sparseNonnegProx μ η Z)`. -/
theorem inv_smul_sub_sparseNonnegProx_mem_subdifferential {μ η : ℝ} (hμ : 0 ≤ μ)
    (hη : 0 < η) (Z : Matrix ι κ ℝ) :
    (η⁻¹ • (Z - sparseNonnegProx μ η Z)) ∈
      TauCeti.subdifferential (Matrix.frobeniusBilin ι κ) (sparseNonnegReg μ)
        (sparseNonnegProx μ η Z) := by
  have hη_nn : 0 < η.toNNReal := Real.toNNReal_pos.2 hη
  have hη_coe : (η.toNNReal : ℝ) = η := Real.coe_toNNReal η hη.le
  have hsub_euc := TauCeti.smul_sub_proximalMap_mem_subdifferential
    (H := EuclideanSpace ℝ (ι × κ))
    (isProper_sparseNonnegReg_euc μ) (convex_epigraph_sparseNonnegReg_euc hμ)
    (lowerSemicontinuous_sparseNonnegReg_euc μ) hη_nn (matToEuc Z)
  rw [← matToEuc_sparseNonnegProx hμ hη Z, hη_coe, TauCeti.mem_subdifferential_iff] at hsub_euc
  rw [TauCeti.mem_subdifferential_iff]
  refine ⟨sparseNonnegReg_ne_bot μ _, sparseNonnegReg_prox_ne_top hμ hη Z, fun W ↦ ?_⟩
  have hW := hsub_euc.2.2 (matToEuc W)
  simp only [eucToMat_matToEuc, innerₗ_apply_apply, real_inner_smul_right] at hW
  rw [Matrix.frobeniusBilin_apply]
  have hsmul : ∑ i : ι, ∑ j : κ, (W - sparseNonnegProx μ η Z) i j *
      (η⁻¹ • (Z - sparseNonnegProx μ η Z)) i j =
      η⁻¹ * ⟪matToEuc W - matToEuc (sparseNonnegProx μ η Z),
        matToEuc Z - matToEuc (sparseNonnegProx μ η Z)⟫_ℝ := by
    rw [← matToEuc_sub, ← matToEuc_sub, inner_matToEuc, Matrix.frobenius_real_inner_eq_sum_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hsmul]
  exact hW

/-- Nonexpansiveness of `sparseNonnegProx` in the Frobenius norm (`0 ≤ μ`, `0 < η`). -/
theorem norm_sparseNonnegProx_sub_le {μ η : ℝ} (hμ : 0 ≤ μ) (hη : 0 < η)
    (Z W : Matrix ι κ ℝ) :
    ‖sparseNonnegProx μ η Z - sparseNonnegProx μ η W‖ ≤ ‖Z - W‖ := by
  have hη_nn : 0 < η.toNNReal := Real.toNNReal_pos.2 hη
  have hlip := TauCeti.lipschitzWith_proximalMap (H := EuclideanSpace ℝ (ι × κ))
    (isProper_sparseNonnegReg_euc μ) (convex_epigraph_sparseNonnegReg_euc hμ)
    (lowerSemicontinuous_sparseNonnegReg_euc μ) hη_nn
  have hdist := hlip.dist_le_mul (matToEuc Z) (matToEuc W)
  simp only [NNReal.coe_one, one_mul, dist_eq_norm] at hdist
  rw [← matToEuc_sparseNonnegProx hμ hη Z, ← matToEuc_sparseNonnegProx hμ hη W,
    ← matToEuc_sub, ← matToEuc_sub, norm_matToEuc, norm_matToEuc] at hdist
  exact hdist

end ProximalOperator

section ScalarExample

/-- Scalar specialization (`1 × 1` matrices, `η μ = 1`): `(P_1(Z))_{0,0} = max (Z_{0,0} - 1) 0`. -/
theorem scalar_prox_eq_max_sub_one (z : ℝ) :
    sparseNonnegProx (1 : ℝ) (1 : ℝ) (Matrix.of fun _ _ : Fin 1 ↦ z) 0 0 = max (z - 1) 0 := by
  rw [sparseNonnegProx_eq_rowSoftThresh_posPart zero_le_one zero_lt_one, rowSoftThresh_apply,
    posPartMatrix_apply]
  have hnorm : ‖(WithLp.toLp 2 (posPartMatrix (Matrix.of fun _ _ : Fin 1 ↦ z) 0) :
      EuclideanSpace ℝ (Fin 1))‖ = max z 0 := by
    rw [EuclideanSpace.norm_eq]
    simp only [Fin.sum_univ_one, posPartMatrix_apply, Matrix.of_apply, Real.norm_eq_abs,
      abs_of_nonneg (le_max_right z 0)]
    exact Real.sqrt_sq (le_max_right z 0)
  rw [hnorm, one_mul, Matrix.of_apply]
  rcases le_or_gt z 1 with hz1 | hz1
  · rcases le_total z 0 with hz0 | hz0
    · simp [max_eq_right hz0, max_eq_right (by linarith : z - 1 ≤ 0)]
    · rw [max_eq_left hz0, max_eq_right (by linarith : z - 1 ≤ 0)]
      rcases eq_or_lt_of_le hz0 with rfl | hpos
      · simp
      · rw [max_eq_right (by linarith [(one_le_div hpos).2 hz1]), zero_mul]
  · have hpos : 0 < z := by linarith
    rw [max_eq_left hpos.le, max_eq_left (by linarith : 0 ≤ z - 1),
      max_eq_left (by linarith [(div_lt_one hpos).2 hz1])]
    field_simp [hpos.ne']

/-- Non-commutativity of the proximal mapping with averaging: for `z₁ = 0` and `z₂ = 2`,
`Q((z₁ + z₂) / 2) = 0 ≠ 1 / 2 = (Q(z₁) + Q(z₂)) / 2`. -/
theorem scalar_prox_not_commute_avg :
    let z₁ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 0
    let z₂ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 2
    sparseNonnegProx 1 1 ((2⁻¹ : ℝ) • (z₁ + z₂)) 0 0 = 0 ∧
      (2⁻¹ : ℝ) * (sparseNonnegProx 1 1 z₁ 0 0 + sparseNonnegProx 1 1 z₂ 0 0) = 1 / 2 ∧
      sparseNonnegProx 1 1 ((2⁻¹ : ℝ) • (z₁ + z₂)) ≠
        (2⁻¹ : ℝ) • (sparseNonnegProx 1 1 z₁ + sparseNonnegProx 1 1 z₂) := by
  dsimp only
  have havg : (2⁻¹ : ℝ) • ((Matrix.of fun _ _ : Fin 1 ↦ (0 : ℝ)) +
      (Matrix.of fun _ _ : Fin 1 ↦ (2 : ℝ))) = Matrix.of fun _ _ : Fin 1 ↦ (1 : ℝ) := by
    ext i j; norm_num
  have h1 : sparseNonnegProx 1 1 (Matrix.of fun _ _ : Fin 1 ↦ (1 : ℝ)) 0 0 = 0 := by
    rw [scalar_prox_eq_max_sub_one]; norm_num
  have h0 : sparseNonnegProx 1 1 (Matrix.of fun _ _ : Fin 1 ↦ (0 : ℝ)) 0 0 = 0 := by
    rw [scalar_prox_eq_max_sub_one]; norm_num
  have h2 : sparseNonnegProx 1 1 (Matrix.of fun _ _ : Fin 1 ↦ (2 : ℝ)) 0 0 = 1 := by
    rw [scalar_prox_eq_max_sub_one]; norm_num
  refine ⟨by rw [havg, h1], by rw [h0, h2]; norm_num, fun heq ↦ ?_⟩
  have he := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℝ ↦ M 0 0) heq
  simp only [havg, h1, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, h0, h2] at he
  norm_num at he

end ScalarExample

section InexactProximalComparison

private lemma apply_sub_le_inner_add_half_norm_sq_on {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {φ : H → ℝ} {gradPhi : H → H} {S : Set H} {L : ℝ}
    (hS : Convex ℝ S) (hdiff : ∀ x ∈ S, HasFDerivAt φ (innerSL ℝ (gradPhi x)) x)
    (hlip : ∀ x ∈ S, ∀ y ∈ S, ‖gradPhi x - gradPhi y‖ ≤ L * ‖x - y‖)
    {x y : H} (hx : x ∈ S) (hy : y ∈ S) :
    φ y - φ x ≤ ⟪gradPhi x, y - x⟫_ℝ + (L / 2) * ‖y - x‖ ^ 2 := by
  let γ : ℝ → H := fun t ↦ x + t • (y - x)
  let ψ : ℝ → ℝ := φ ∘ γ
  let B : ℝ → ℝ := fun t ↦ φ x + t * ⟪gradPhi x, y - x⟫_ℝ + L * ‖y - x‖ ^ 2 * (t * t / 2)
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ S := by
    intro t ht
    have hlin : γ t = (1 - t) • x + t • y := by
      dsimp [γ]; rw [sub_smul, one_smul, smul_sub]; abel
    rw [hlin]
    exact hS hx hy (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)
  have hγ : ∀ t : ℝ, HasDerivAt γ (y - x) t := fun t ↦ by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const (y - x)).const_add x
  have hψ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt ψ ⟪gradPhi (γ t), y - x⟫_ℝ t := fun t ht ↦ by
    have hcomp := (hdiff (γ t) (hseg t ht)).comp_hasDerivAt t (hγ t)
    simpa [ψ, innerSL_apply_apply] using hcomp
  have hB : ∀ t : ℝ, HasDerivAt B (⟪gradPhi x, y - x⟫_ℝ + L * ‖y - x‖ ^ 2 * t) t := fun t ↦ by
    have hid := (hasDerivAt_id' t).mul_const ⟪gradPhi x, y - x⟫_ℝ; rw [one_mul] at hid
    have hss : HasDerivAt ((fun s : ℝ ↦ s) * (fun s : ℝ ↦ s)) (1 * t + t * 1) t :=
      HasDerivAt.mul (hasDerivAt_id' t) (hasDerivAt_id' t)
    change HasDerivAt (fun s : ℝ ↦ s * s) (1 * t + t * 1) t at hss
    have hcm := (hss.div_const (2 : ℝ)).const_mul (L * ‖y - x‖ ^ 2)
    rw [show L * ‖y - x‖ ^ 2 * ((1 * t + t * 1) / 2) = L * ‖y - x‖ ^ 2 * t by ring] at hcm
    exact (hid.const_add (φ x)).add hcm
  have hbound : ∀ t ∈ Ico (0 : ℝ) 1,
      ⟪gradPhi (γ t), y - x⟫_ℝ ≤ ⟪gradPhi x, y - x⟫_ℝ + L * ‖y - x‖ ^ 2 * t := by
    intro t ht
    have hcs := real_inner_le_norm (gradPhi (γ t) - gradPhi x) (y - x)
    rw [inner_sub_left] at hcs
    have hl := hlip _ (hseg t ⟨ht.1, ht.2.le⟩) x hx
    have hsub : γ t - x = t • (y - x) := by dsimp [γ]; rw [add_sub_cancel_left]
    have hmul : ‖gradPhi (γ t) - gradPhi x‖ * ‖y - x‖ ≤ L * ‖y - x‖ ^ 2 * t := by
      rw [hsub, norm_smul, Real.norm_of_nonneg ht.1] at hl
      nlinarith [mul_le_mul_of_nonneg_right hl (norm_nonneg (y - x))]
    linarith
  have hle := image_le_of_deriv_right_le_deriv_boundary
    (fun t ht ↦ (hψ t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hψ t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt) (by simp [ψ, γ, B])
    (fun t _ ↦ (hB t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hB t).hasDerivWithinAt) hbound (right_mem_Icc.2 zero_le_one)
  have hψ1 : ψ 1 = φ y := by simp [ψ, γ]
  have hB1 : B 1 = φ x + ⟪gradPhi x, y - x⟫_ℝ + (L / 2) * ‖y - x‖ ^ 2 := by simp [B]; ring
  rw [hψ1, hB1] at hle
  linarith

/-- **Inexact proximal gradient comparison inequality**:
For `φ` continuously differentiable with `L`-Lipschitz gradient on a convex region `S` containing
`Z, Y, W`, proper lower semicontinuous convex-epigraph `h`, `η > 0`, `Y = prox_{η h}(Z - η D)`, and
`W ∈ dom(h)`, we have
`φ Y + (h Y).toReal ≤ φ W + (h W).toReal + ⟪gradPhi Z - D, Y - W⟫ - (1/η)⟪Y - Z, Y - W⟫ + ...`. -/
theorem inexactProximal_comparison {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    {φ : H → ℝ} {gradPhi : H → H} {h : H → EReal} {S : Set H} {L η : ℝ}
    (hS : Convex ℝ S) (hdiff : ∀ x ∈ S, HasFDerivAt φ (innerSL ℝ (gradPhi x)) x)
    (hlip : ∀ x ∈ S, ∀ y ∈ S, ‖gradPhi x - gradPhi y‖ ≤ L * ‖x - y‖)
    (h_prop : TauCeti.IsProper h) (h_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2})
    (h_lsc : LowerSemicontinuous h) (hη : 0 < η)
    {Z Y W D : H} (hZ : Z ∈ S) (hY : Y ∈ S) (hW : W ∈ S) (hW_dom : h W ≠ ⊤)
    (hprox : Y = TauCeti.proximalMap h η.toNNReal (Z - η • D)) :
    φ Y + (h Y).toReal ≤ φ W + (h W).toReal + ⟪gradPhi Z - D, Y - W⟫_ℝ -
      η⁻¹ * ⟪Y - Z, Y - W⟫_ℝ + (L / 2) * ‖Y - Z‖ ^ 2 + (L / 2) * ‖W - Z‖ ^ 2 := by
  have hη_nn : 0 < η.toNNReal := Real.toNNReal_pos.2 hη
  have hη_coe : (η.toNNReal : ℝ) = η := Real.coe_toNNReal η hη.le
  have hsub_mem : ((η.toNNReal : ℝ)⁻¹ • ((Z - η • D) - Y)) ∈
      TauCeti.subdifferential (innerₗ H) h Y := by
    rw [hprox]
    exact TauCeti.smul_sub_proximalMap_mem_subdifferential h_prop h_conv h_lsc hη_nn (Z - η • D)
  have hh_ineq := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hsub_mem hW_dom
  rw [innerₗ_apply_apply, hη_coe] at hh_ineq
  have hinner_rewrite : ⟪W - Y, η⁻¹ • ((Z - η • D) - Y)⟫_ℝ =
      ⟪D, Y - W⟫_ℝ + η⁻¹ * ⟪Y - Z, Y - W⟫_ℝ := by
    rw [real_inner_smul_right,
      show Z - η • D - Y = -(Y - Z) - η • D by abel,
      inner_sub_right, inner_neg_right, inner_smul_right,
      show W - Y = -(Y - W) by abel, inner_neg_left, inner_neg_left]
    have hη_ne : η ≠ 0 := hη.ne'
    rw [real_inner_comm (Y - W) D, real_inner_comm (Y - W) (Y - Z)]
    field_simp [hη_ne]
    ring
  rw [hinner_rewrite] at hh_ineq
  have hφ_YZ := apply_sub_le_inner_add_half_norm_sq_on hS hdiff hlip hZ hY
  have hφ_neg : φ Z - φ W ≤ -⟪gradPhi Z, W - Z⟫_ℝ + (L / 2) * ‖W - Z‖ ^ 2 := by
    have h_opp : ∀ x ∈ S, HasFDerivAt (-φ) (innerSL ℝ (-gradPhi x)) x := fun x hx ↦ by
      simpa only [Pi.neg_apply, map_neg] using (hdiff x hx).neg
    have h_lip_opp : ∀ x ∈ S, ∀ y ∈ S, ‖-gradPhi x - -gradPhi y‖ ≤ L * ‖x - y‖ := fun x hx y hy ↦ by
      rw [neg_sub_neg, norm_sub_rev x y]; exact hlip y hy x hx
    have hneg := apply_sub_le_inner_add_half_norm_sq_on hS h_opp h_lip_opp hZ hW
    simp only [Pi.neg_apply, inner_neg_left] at hneg
    linarith
  have hinner_YZ_ZW : ⟪gradPhi Z, Y - Z⟫_ℝ - ⟪gradPhi Z, W - Z⟫_ℝ = ⟪gradPhi Z, Y - W⟫_ℝ := by
    rw [← inner_sub_right, show (Y - Z) - (W - Z) = Y - W by abel]
  have hinner_diff : ⟪gradPhi Z - D, Y - W⟫_ℝ = ⟪gradPhi Z, Y - W⟫_ℝ - ⟪D, Y - W⟫_ℝ :=
    inner_sub_left _ _ _
  linarith

/-- Matrix specialization of `inexactProximal_comparison` for `sparseNonnegReg μ`
and globally gradient-Lipschitz `φ : Matrix ι κ ℝ → ℝ`. -/
theorem inexactProximal_comparison_sparseNonnegReg {ι κ : Type*} [Fintype ι] [Fintype κ]
    {φ : Matrix ι κ ℝ → ℝ} {gradPhi : Matrix ι κ ℝ → Matrix ι κ ℝ} {μ L η : ℝ}
    (hdiff : ∀ V : Matrix ι κ ℝ, HasGradientAt φ (gradPhi V) V)
    (hlip : ∀ V W : Matrix ι κ ℝ, ‖gradPhi V - gradPhi W‖ ≤ L * ‖V - W‖)
    (hμ : 0 ≤ μ) (hη : 0 < η) {Z Y W D : Matrix ι κ ℝ} (hW : W ∈ nonnegMatrices ι κ)
    (hprox : Y = sparseNonnegProx μ η (Z - η • D)) :
    φ Y + (sparseNonnegReg μ Y).toReal ≤
      φ W + (sparseNonnegReg μ W).toReal + ⟪gradPhi Z - D, Y - W⟫_ℝ -
        η⁻¹ * ⟪Y - Z, Y - W⟫_ℝ + (L / 2) * ‖Y - Z‖ ^ 2 + (L / 2) * ‖W - Z‖ ^ 2 := by
  have hdiff_euc : ∀ x : EuclideanSpace ℝ (ι × κ), x ∈ Set.univ →
      HasFDerivAt (fun z ↦ φ (eucToMat z)) (innerSL ℝ (matToEuc (gradPhi (eucToMat x)))) x := by
    intro x _
    rw [hasFDerivAt_iff_isLittleO]
    have ho := (hasGradientAt_iff_isLittleO.1 (hdiff (eucToMat x)))
    rw [Asymptotics.isLittleO_iff] at ho ⊢
    intro c hc
    filter_upwards [(continuous_eucToMat.continuousAt.tendsto).eventually (ho hc)] with z hz
    have hsub : eucToMat z - eucToMat x = eucToMat (z - x) := by ext i j; simp [eucToMat]
    rw [hsub] at hz
    have heq1 : matToEuc (eucToMat (z - x)) = z - x := matToEuc_eucToMat (z - x)
    have hinn : ⟪matToEuc (gradPhi (eucToMat x)), z - x⟫_ℝ =
        ⟪gradPhi (eucToMat x), eucToMat (z - x)⟫_ℝ := by
      rw [← heq1, inner_matToEuc, eucToMat_matToEuc]
    have hnorm : ‖eucToMat (z - x)‖ = ‖z - x‖ := by
      rw [← norm_matToEuc, heq1]
    simpa only [innerSL_apply_apply, hinn, hnorm] using hz
  have hlip_euc : ∀ x ∈ (Set.univ : Set (EuclideanSpace ℝ (ι × κ))),
      ∀ y ∈ (Set.univ : Set (EuclideanSpace ℝ (ι × κ))),
        ‖matToEuc (gradPhi (eucToMat x)) - matToEuc (gradPhi (eucToMat y))‖ ≤ L * ‖x - y‖ := by
    intro x _ y _
    rw [← matToEuc_sub, norm_matToEuc]
    calc ‖gradPhi (eucToMat x) - gradPhi (eucToMat y)‖
        ≤ L * ‖eucToMat x - eucToMat y‖ := hlip _ _
      _ = L * ‖x - y‖ := by
          congr 1
          rw [← norm_matToEuc, matToEuc_sub, matToEuc_eucToMat, matToEuc_eucToMat]
  have hprox_euc : matToEuc Y =
      TauCeti.proximalMap (fun x : EuclideanSpace ℝ (ι × κ) ↦ sparseNonnegReg μ (eucToMat x))
        η.toNNReal (matToEuc Z - η • matToEuc D) := by
    rw [← matToEuc_smul, ← matToEuc_sub, ← matToEuc_sparseNonnegProx hμ hη (Z - η • D), ← hprox]
  have hineq := inexactProximal_comparison convex_univ hdiff_euc hlip_euc
    (isProper_sparseNonnegReg_euc μ) (convex_epigraph_sparseNonnegReg_euc hμ)
    (lowerSemicontinuous_sparseNonnegReg_euc μ) hη (Set.mem_univ (matToEuc Z))
    (Set.mem_univ (matToEuc Y)) (Set.mem_univ (matToEuc W))
    (by rw [eucToMat_matToEuc]; exact sparseNonnegReg_ne_top_iff.2 hW) hprox_euc
  simp only [eucToMat_matToEuc] at hineq
  rw [← matToEuc_sub, ← matToEuc_sub, ← matToEuc_sub, ← matToEuc_sub, inner_matToEuc,
    inner_matToEuc, norm_matToEuc, norm_matToEuc] at hineq
  exact hineq

end InexactProximalComparison

section RowSubgradientBounds

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Row-wise proximal subgradient vector `(Z_{i·} - (P_{η μ}(Z))_{i·}) / η` on `Matrix ι κ ℝ`. -/
def proxRowSubgrad (μ η : ℝ) (Z : Matrix ι κ ℝ) (i : ι) (j : κ) : ℝ :=
  η⁻¹ * (Z i j - sparseNonnegProx μ η Z i j)

/-- Definitional formula for `proxRowSubgrad`. -/
theorem proxRowSubgrad_def (μ η : ℝ) (Z : Matrix ι κ ℝ) (i : ι) (j : κ) :
    proxRowSubgrad μ η Z i j = η⁻¹ * (Z i j - sparseNonnegProx μ η Z i j) := (rfl)

/-- `proxRowSubgrad μ η Z` belongs to
`TauCeti.subdifferential (Matrix.frobeniusBilin ι κ) (sparseNonnegReg μ)
(sparseNonnegProx μ η Z)`. -/
theorem proxRowSubgrad_mem_subdifferential {μ η : ℝ} (hμ : 0 ≤ μ) (hη : 0 < η)
    (Z : Matrix ι κ ℝ) :
    proxRowSubgrad μ η Z ∈
      TauCeti.subdifferential (Matrix.frobeniusBilin ι κ) (sparseNonnegReg μ)
        (sparseNonnegProx μ η Z) := by
  have heq : proxRowSubgrad μ η Z = η⁻¹ • (Z - sparseNonnegProx μ η Z) := by
    ext i j; simp [proxRowSubgrad_def]
  rw [heq]
  exact inv_smul_sub_sparseNonnegProx_mem_subdifferential hμ hη Z

/-- When `V_{i·} = 0`, the proximal subgradient row `(V - η H - P_{η μ}(V - η H))_{i·} / η`
is independent of `η > 0` (`0 ≤ μ`). -/
theorem proxRowSubgrad_eq_of_row_zero {μ η₁ η₂ : ℝ} (hμ : 0 ≤ μ) (hη₁ : 0 < η₁)
    (hη₂ : 0 < η₂) (V H : Matrix ι κ ℝ) {i : ι} (hVi : ∀ j : κ, V i j = 0) :
    proxRowSubgrad μ η₁ (V - η₁ • H) i = proxRowSubgrad μ η₂ (V - η₂ • H) i := by
  ext j
  rw [proxRowSubgrad_def, proxRowSubgrad_def,
    sparseNonnegProx_eq_rowSoftThresh_posPart hμ hη₁,
    sparseNonnegProx_eq_rowSoftThresh_posPart hμ hη₂,
    rowSoftThresh_apply, rowSoftThresh_apply]
  let a : κ → ℝ := fun k ↦ max (-H i k) 0
  have posPart_scale : ∀ (η : ℝ), 0 < η → ∀ k : κ,
      posPartMatrix (V - η • H) i k = η * a k := fun η hη k ↦ by
    simp only [posPartMatrix_apply, Matrix.sub_apply, Matrix.smul_apply, hVi k, zero_sub,
      smul_eq_mul, a]
    rw [← mul_neg, mul_max_of_nonneg _ _ hη.le, mul_zero]
  have hnorm_scale : ∀ (η : ℝ), 0 < η →
      ‖(WithLp.toLp 2 (posPartMatrix (V - η • H) i) : EuclideanSpace ℝ κ)‖ =
        η * ‖(WithLp.toLp 2 a : EuclideanSpace ℝ κ)‖ := fun η hη ↦ by
    have heq : (WithLp.toLp 2 (posPartMatrix (V - η • H) i) : EuclideanSpace ℝ κ) =
        η • WithLp.toLp 2 a := by
      ext k
      have hk := posPart_scale η hη k
      exact hk
    rw [heq, norm_smul, Real.norm_of_nonneg hη.le]
  have hrow_eval : ∀ (η : ℝ), 0 < η →
      η⁻¹ * ((V - η • H) i j -
        max (1 - η * μ / ‖(WithLp.toLp 2 (posPartMatrix (V - η • H) i) : EuclideanSpace ℝ κ)‖) 0 *
          posPartMatrix (V - η • H) i j) =
        (-H i j - max (1 - μ / ‖(WithLp.toLp 2 a : EuclideanSpace ℝ κ)‖) 0 * a j) := by
    intro η hη
    rw [Matrix.sub_apply, Matrix.smul_apply, hVi j, zero_sub, smul_eq_mul,
      posPart_scale η hη j, hnorm_scale η hη]
    have hdiv : η * μ / (η * ‖(WithLp.toLp 2 a : EuclideanSpace ℝ κ)‖) =
        μ / ‖(WithLp.toLp 2 a : EuclideanSpace ℝ κ)‖ := by
      by_cases hn : ‖(WithLp.toLp 2 a : EuclideanSpace ℝ κ)‖ = 0
      · simp [hn]
      · field_simp [hη.ne', hn]
    rw [hdiv]
    field_simp [hη.ne']
  rw [hrow_eval η₁ hη₁, hrow_eval η₂ hη₂]

/-- When `Z` is entrywise nonnegative, every row of `(Z - P_{η μ}(Z)) / η` has Euclidean norm
at most `μ` (`0 ≤ μ`, `0 < η`). -/
theorem norm_proxRowSubgrad_le_of_nonneg {μ η : ℝ} (hμ : 0 ≤ μ) (hη : 0 < η)
    {Z : Matrix ι κ ℝ} (hZ : Z ∈ nonnegMatrices ι κ) (i : ι) :
    ‖(WithLp.toLp 2 (proxRowSubgrad μ η Z i) : EuclideanSpace ℝ κ)‖ ≤ μ := by
  have hpos : posPartMatrix Z = Z := by
    ext r c; simp [max_eq_left (hZ r c)]
  have hprox := sparseNonnegProx_eq_rowSoftThresh_posPart hμ hη Z
  rw [hpos] at hprox
  set z : EuclideanSpace ℝ κ := WithLp.toLp 2 (Z i)
  have hrow : (WithLp.toLp 2 (proxRowSubgrad μ η Z i) : EuclideanSpace ℝ κ) =
      η⁻¹ • (z - max (1 - (η * μ) / ‖z‖) 0 • z) := by
    ext j
    change proxRowSubgrad μ η Z i j = η⁻¹ * (Z i j - max (1 - (η * μ) / ‖z‖) 0 * Z i j)
    rw [proxRowSubgrad_def, hprox, rowSoftThresh_apply]
  rw [hrow, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hη.le),
    show z - max (1 - (η * μ) / ‖z‖) 0 • z = (1 - max (1 - (η * μ) / ‖z‖) 0) • z by
      rw [sub_smul, one_smul],
    norm_smul, Real.norm_of_nonneg (sub_nonneg.2 (max_le (sub_le_self 1 (by positivity))
      zero_le_one))]
  rcases le_or_gt ‖z‖ (η * μ) with hle | hgt
  · by_cases hz0 : ‖z‖ = 0
    · simp [hz0, hμ]
    · have hz_pos : 0 < ‖z‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz0)
      have hdiv : 1 ≤ η * μ / ‖z‖ := (one_le_div hz_pos).2 hle
      rw [max_eq_right (by linarith), sub_zero, one_mul]
      calc η⁻¹ * ‖z‖ ≤ η⁻¹ * (η * μ) := mul_le_mul_of_nonneg_left hle (inv_nonneg.2 hη.le)
        _ = μ := by field_simp [hη.ne']
  · have hz_pos : 0 < ‖z‖ := (mul_nonneg hη.le hμ).trans_lt hgt
    have hdiv : η * μ / ‖z‖ < 1 := (div_lt_one hz_pos).2 hgt
    rw [max_eq_left (by linarith)]
    have heq : η⁻¹ * ((1 - (1 - η * μ / ‖z‖)) * ‖z‖) = μ := by
      field_simp [hη.ne', hz_pos.ne']; ring
    exact heq.le

/-- When `V = P_{η̄ μ}(Vbar)` and row `i` of `V` is nonzero, `μ ≤ ‖(Vbar_{i·} - V_{i·}) / η̄‖`
(`0 ≤ μ`, `0 < η̄`). -/
theorem mu_le_norm_proxRowSubgrad_of_row_ne_zero {μ ηbar : ℝ} (hμ : 0 ≤ μ) (hη : 0 < ηbar)
    (Vbar : Matrix ι κ ℝ) {i : ι}
    (hVi : (WithLp.toLp 2 (sparseNonnegProx μ ηbar Vbar i) : EuclideanSpace ℝ κ) ≠ 0) :
    μ ≤ ‖(WithLp.toLp 2 (proxRowSubgrad μ ηbar Vbar i) : EuclideanSpace ℝ κ)‖ := by
  have hprox := sparseNonnegProx_eq_rowSoftThresh_posPart hμ hη Vbar
  set A := posPartMatrix Vbar
  set a : EuclideanSpace ℝ κ := WithLp.toLp 2 (A i)
  set v : EuclideanSpace ℝ κ := WithLp.toLp 2 (sparseNonnegProx μ ηbar Vbar i)
  have ha_gt : ηbar * μ < ‖a‖ := by
    by_contra! hle
    apply hVi
    ext j
    simp only [v, hprox]
    exact rowSoftThresh_row_of_norm_le hle j
  have ha_pos : 0 < ‖a‖ := (mul_nonneg hη.le hμ).trans_lt ha_gt
  have hv_eq : v = (1 - (ηbar * μ) / ‖a‖) • a := by
    ext j
    simp only [v, hprox]
    exact rowSoftThresh_row_of_lt_norm ha_gt ha_pos j
  have hvbar_sub : ∀ j : κ,
      (Vbar i j - sparseNonnegProx μ ηbar Vbar i j) ^ 2 =
        (Vbar i j - A i j) ^ 2 + (A i j - sparseNonnegProx μ ηbar Vbar i j) ^ 2 := by
    intro j
    have horth : (Vbar i j - A i j) * (A i j - sparseNonnegProx μ ηbar Vbar i j) = 0 := by
      by_cases hij : 0 ≤ Vbar i j
      · simp [A, max_eq_left hij]
      · have hle : Vbar i j ≤ 0 := le_of_not_ge hij
        have hA0 : A i j = 0 := by simp [A, max_eq_right hle]
        have hv0 : sparseNonnegProx μ ηbar Vbar i j = 0 := by
          rw [hprox, rowSoftThresh_apply, hA0, mul_zero]
        simp [hA0, hv0]
    linear_combination 2 * horth
  have hsq_ge : (ηbar * μ) ^ 2 ≤
      ‖(WithLp.toLp 2 (fun j ↦ Vbar i j - sparseNonnegProx μ ηbar Vbar i j) :
        EuclideanSpace ℝ κ)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hsum : ∑ j : κ, ‖Vbar i j - sparseNonnegProx μ ηbar Vbar i j‖ ^ 2 ≥
        ∑ j : κ, (A i j - sparseNonnegProx μ ηbar Vbar i j) ^ 2 := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs, hvbar_sub j]
      linarith [sq_nonneg (Vbar i j - A i j)]
    have hav : ∑ j : κ, (A i j - sparseNonnegProx μ ηbar Vbar i j) ^ 2 = (ηbar * μ) ^ 2 := by
      have hav_norm : ‖a - v‖ ^ 2 = (ηbar * μ) ^ 2 := by
        rw [show a - v = ((ηbar * μ) / ‖a‖) • a by rw [hv_eq, sub_smul, one_smul]; abel,
          norm_smul, Real.norm_of_nonneg (div_nonneg (mul_nonneg hη.le hμ) ha_pos.le),
          div_mul_cancel₀ _ ha_pos.ne']
      rw [EuclideanSpace.norm_sq_eq] at hav_norm
      simpa only [WithLp.ofLp_sub, Pi.sub_apply, Real.norm_eq_abs, sq_abs, a, v] using hav_norm
    linarith
  have hrow_eq : (WithLp.toLp 2 (proxRowSubgrad μ ηbar Vbar i) : EuclideanSpace ℝ κ) =
      ηbar⁻¹ • WithLp.toLp 2 (fun j ↦ Vbar i j - sparseNonnegProx μ ηbar Vbar i j) := by
    ext j; rfl
  rw [hrow_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hη.le)]
  have hnorm_ge : ηbar * μ ≤
      ‖(WithLp.toLp 2 (fun j ↦ Vbar i j - sparseNonnegProx μ ηbar Vbar i j) :
        EuclideanSpace ℝ κ)‖ := by
    rw [← sq_le_sq₀ (mul_nonneg hη.le hμ) (norm_nonneg _)]
    exact hsq_ge
  have hmul := mul_le_mul_of_nonneg_left hnorm_ge (inv_nonneg.2 hη.le)
  simpa only [← mul_assoc, inv_mul_cancel₀ hη.ne', one_mul] using hmul

end RowSubgradientBounds

end Papers.arxiv_2610_21455
