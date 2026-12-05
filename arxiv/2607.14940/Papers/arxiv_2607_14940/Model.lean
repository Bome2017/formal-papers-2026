module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Phevos Paschalidis, Constantinos
   Daskalakis, Devavrat Shah, "Causal Inference for Sequential Settings under Interference and
   Latent Confounding", arXiv:2607.14940 (v1), https://arxiv.org/abs/2607.14940. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StatisticalMechanics.DobrushinComparison
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2607_14940.MartingalePeeling

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Sequential Ising Trajectory Model, MPLE, and Core Analytical Lemmas

Model specification, structural assumptions, sequential MPLE objective, parameter distances,
Taylor curvature, Lipschitz continuity, and an explicit interacting `3 × 3` non-vacuity witness
for Paschalidis, Daskalakis, and Shah (`arXiv:2607.14940v1`).

## Source correspondence (`arXiv:2607.14940v1`, `main_revised.tex`)

- Section 2 (`\label{sec:model}`): `\label{eq:model}` (`ModelParam`, `extField`, `stepProb`,
  `trajProb`), `\label{ass:low_rank}` (`HasLowRankLatent`,
  `hasLowRankLatent_iff_exists_factorization`), `\label{ass:bounded_width}` (`matrixInfNorm`,
  `HasBoundedInteraction`, `paramSpace`), `\label{def:dobrushins}` (`dobrushinCoeff`,
  `SatisfiesDobrushinUniqueness`, `satisfiesDobrushinUniqueness_stepProb`), `\label{ass:exc_interv}`
  (`intervMatrix`, `HasExcitableInterventions`), `\label{eq:agg_treat_effect}` (`meanOutcome`,
  `gte`).
- Section 3: `\label{eq:mple.seq}` (`siteLocalField`, `seqMpleStep`,
  `seqMpleStep_eq_sum_log_cosh`, `seqMpleObj`, `IsSeqMPLE`), `\label{eq:starred_norm}`
  (`starredNormSq`).
- Appendix B: `\label{eq:h_def}` (`extField`), `\label{eq:d_dist_def}` (`detDist`, `detDistH`,
  `detDistXi`), `\label{eq:r_dist_def}` / `\label{eq:q_t_def}` (`condRadiusSq`, `randDist`),
  `\label{eq:taylor}` / `\label{eq:score}` / `\label{eq:hessian}` (`scoreTerm`, `hessianLower`,
  `seqMpleStep_sub_ge_score_add_hessian`, `seqMpleObj_sub_ge_sum_score_add_hessian`),
  `\label{lem:lipschitz}` (`lipschitz_seqMpleObj`), `\label{eq:dist_det_gen_new}` (`detDistPair`,
  `sqrt_detDistPair_triangle`).
-/

@[expose] public section

open Finset Matrix ProbabilityTheory
open scoped BigOperators Matrix

namespace Papers.arxiv_2607_14940

/-! ### 1. Parameter space, matrix norms, and model assumptions -/
section ParametersAndNorms

/-- Parameter vector `θ = (A, β, ξ, η)` of the sequential Ising trajectory model (`N` units,
`T` time steps). -/
@[ext]
structure ModelParam (N T : ℕ) where
  /-- Matrix `A = [α_i^{(t)}]` of unit-by-time latent confounders. -/
  latents : Matrix (Fin N) (Fin T) ℝ
  /-- Direct intervention effect `β`. -/
  beta : ℝ
  /-- Spatial interference strength `ξ`. -/
  xi : ℝ
  /-- Temporal dependence strength `η`. -/
  eta : ℝ

section ModelParamOps
variable {N T : ℕ}
/-- Componentwise difference `θ - θ'` of two model parameters. -/
def ModelParam.sub (θ θ' : ModelParam N T) : ModelParam N T :=
  ⟨θ.latents - θ'.latents, θ.beta - θ'.beta, θ.xi - θ'.xi, θ.eta - θ'.eta⟩
/-- Componentwise sum `θ + θ'` of two model parameters. -/
def ModelParam.add (θ θ' : ModelParam N T) : ModelParam N T :=
  ⟨θ.latents + θ'.latents, θ.beta + θ'.beta, θ.xi + θ'.xi, θ.eta + θ'.eta⟩
/-- Componentwise scalar multiplication `c • θ` of a model parameter. -/
def ModelParam.smul (c : ℝ) (θ : ModelParam N T) : ModelParam N T :=
  ⟨c • θ.latents, c * θ.beta, c * θ.xi, c * θ.eta⟩
/-- Componentwise convex combination `(1 - w) θ₀ + w θ₁` of two model parameters. -/
def ModelParam.convexComb (w : ℝ) (θ₀ θ₁ : ModelParam N T) : ModelParam N T :=
  ⟨(1 - w) • θ₀.latents + w • θ₁.latents, (1 - w) * θ₀.beta + w * θ₁.beta,
    (1 - w) * θ₀.xi + w * θ₁.xi, (1 - w) * θ₀.eta + w * θ₁.eta⟩
/-- `Sub` instance on `ModelParam N T` given by `ModelParam.sub`. -/
instance instSubModelParam : Sub (ModelParam N T) := ⟨ModelParam.sub⟩
/-- `Add` instance on `ModelParam N T` given by `ModelParam.add`. -/
instance instAddModelParam : Add (ModelParam N T) := ⟨ModelParam.add⟩
/-- `SMul ℝ` instance on `ModelParam N T` given by `ModelParam.smul`. -/
instance instSMulRealModelParam : SMul ℝ (ModelParam N T) := ⟨ModelParam.smul⟩
variable (c w : ℝ) (θ θ' θ₀ θ₁ : ModelParam N T)
@[simp] lemma ModelParam.sub_latents : (θ.sub θ').latents = θ.latents - θ'.latents := rfl
@[simp] lemma ModelParam.sub_beta : (θ.sub θ').beta = θ.beta - θ'.beta := rfl
@[simp] lemma ModelParam.sub_xi : (θ.sub θ').xi = θ.xi - θ'.xi := rfl
@[simp] lemma ModelParam.sub_eta : (θ.sub θ').eta = θ.eta - θ'.eta := rfl
@[simp] lemma ModelParam.add_latents : (θ.add θ').latents = θ.latents + θ'.latents := rfl
@[simp] lemma ModelParam.add_beta : (θ.add θ').beta = θ.beta + θ'.beta := rfl
@[simp] lemma ModelParam.add_xi : (θ.add θ').xi = θ.xi + θ'.xi := rfl
@[simp] lemma ModelParam.add_eta : (θ.add θ').eta = θ.eta + θ'.eta := rfl
@[simp] lemma ModelParam.smul_latents : (ModelParam.smul c θ).latents = c • θ.latents := rfl
@[simp] lemma ModelParam.smul_beta : (ModelParam.smul c θ).beta = c * θ.beta := rfl
@[simp] lemma ModelParam.smul_xi : (ModelParam.smul c θ).xi = c * θ.xi := rfl
@[simp] lemma ModelParam.smul_eta : (ModelParam.smul c θ).eta = c * θ.eta := rfl
@[simp] lemma ModelParam.convexComb_latents :
    (ModelParam.convexComb w θ₀ θ₁).latents = (1 - w) • θ₀.latents + w • θ₁.latents := rfl
@[simp] lemma ModelParam.convexComb_beta :
    (ModelParam.convexComb w θ₀ θ₁).beta = (1 - w) * θ₀.beta + w * θ₁.beta := rfl
@[simp] lemma ModelParam.convexComb_xi :
    (ModelParam.convexComb w θ₀ θ₁).xi = (1 - w) * θ₀.xi + w * θ₁.xi := rfl
@[simp] lemma ModelParam.convexComb_eta :
    (ModelParam.convexComb w θ₀ θ₁).eta = (1 - w) * θ₀.eta + w * θ₁.eta := rfl
@[simp] lemma ModelParam.convexComb_zero : ModelParam.convexComb 0 θ₀ θ₁ = θ₀ := by ext <;> simp
@[simp] lemma ModelParam.convexComb_one : ModelParam.convexComb 1 θ₀ θ₁ = θ₁ := by ext <;> simp
end ModelParamOps

/-- Squared Frobenius norm `‖A‖_F^2 = ∑_{i, j} A_{i, j}^2` of a real `m × n` matrix. -/
def matrixFrobSq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ := ∑ i, ∑ j, (A i j) ^ 2
/-- Definitional unfolding of `matrixFrobSq`. -/
lemma matrixFrobSq_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    matrixFrobSq A = ∑ i, ∑ j, (A i j) ^ 2 := rfl
/-- Nonnegativity of `matrixFrobSq`. -/
lemma matrixFrobSq_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : 0 ≤ matrixFrobSq A :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
@[simp] lemma matrixFrobSq_zero {m n : ℕ} : matrixFrobSq (0 : Matrix (Fin m) (Fin n) ℝ) = 0 := by
  simp [matrixFrobSq]
/-- Symmetry of `matrixFrobSq (A - B)`. -/
lemma matrixFrobSq_sub_comm {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    matrixFrobSq (A - B) = matrixFrobSq (B - A) :=
  Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by simp; ring
/-- Entrywise `ℓ¹` norm `‖A‖₁ = ∑_{i, j} |A_{i, j}|` of a real `m × n` matrix. -/
noncomputable def matrixL1Norm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ := ∑ i, ∑ j, |A i j|
/-- Definitional unfolding of `matrixL1Norm`. -/
lemma matrixL1Norm_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    matrixL1Norm A = ∑ i, ∑ j, |A i j| := rfl
/-- Maximum absolute row-sum norm `‖Γ‖_∞ = max_i ∑_j |Γ_{i, j}|` (`0` when `N = 0`). -/
noncomputable def matrixInfNorm {N : ℕ} (Γ : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  if h : 0 < N then Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩ (fun i ↦ ∑ j, |Γ i j|) else 0
/-- Definitional unfolding of `matrixInfNorm`. -/
lemma matrixInfNorm_def {N : ℕ} (Γ : Matrix (Fin N) (Fin N) ℝ) :
    matrixInfNorm Γ = if h : 0 < N then
      Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩ (fun i ↦ ∑ j, |Γ i j|) else 0 := rfl
/-- Nonnegativity of `matrixInfNorm`. -/
lemma matrixInfNorm_nonneg {N : ℕ} (Γ : Matrix (Fin N) (Fin N) ℝ) : 0 ≤ matrixInfNorm Γ := by
  rw [matrixInfNorm]; split_ifs with h
  · exact (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _).trans
      (Finset.le_sup' (fun i : Fin N ↦ ∑ j, |Γ i j|) (Finset.mem_univ ⟨0, h⟩))
  · exact le_rfl
/-- Every row `ℓ¹` sum is bounded above by `matrixInfNorm`. -/
lemma row_abs_sum_le_matrixInfNorm {N : ℕ} (Γ : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) :
    ∑ j : Fin N, |Γ i j| ≤ matrixInfNorm Γ := by
  have hN : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; exact i.elim0)
  simp only [matrixInfNorm, hN, ↓reduceDIte]
  exact Finset.le_sup' (fun r : Fin N ↦ ∑ j, |Γ r j|) (Finset.mem_univ i)
private lemma pos_of_infNorm_eq_one {N : ℕ} {Γ : Matrix (Fin N) (Fin N) ℝ}
    (hΓ : matrixInfNorm Γ = 1) : 0 < N := by
  by_contra h0; simp only [matrixInfNorm, h0, ↓reduceDIte] at hΓ; norm_num at hΓ
/-- Every matrix with `‖Γ‖_∞ = 1` satisfies `‖Γ‖_F^2 ≤ N`. -/
theorem frobSq_le_card_of_infNorm_eq_one {N : ℕ} {Γ : Matrix (Fin N) (Fin N) ℝ}
    (hΓ : matrixInfNorm Γ = 1) : matrixFrobSq Γ ≤ (N : ℝ) := by
  calc matrixFrobSq Γ
      = ∑ i : Fin N, ∑ j : Fin N, |Γ i j| ^ 2 :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun j _ ↦ (sq_abs (Γ _ j)).symm
    _ ≤ ∑ i : Fin N, (∑ j : Fin N, |Γ i j|) ^ 2 :=
        Finset.sum_le_sum fun _ _ ↦ Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ abs_nonneg _
    _ ≤ ∑ _i : Fin N, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
        nlinarith [hΓ ▸ row_abs_sum_le_matrixInfNorm Γ i,
          Finset.sum_nonneg fun (j : Fin N) (_ : j ∈ Finset.univ) ↦ abs_nonneg (Γ i j)]
    _ = (N : ℝ) := by simp
/-- Every matrix with `‖Γ‖_∞ = 1` has `‖Γ‖_F^2 ≥ N⁻¹`. -/
theorem inv_card_le_frobSq_of_infNorm_eq_one {N : ℕ} {Γ : Matrix (Fin N) (Fin N) ℝ}
    (hΓ : matrixInfNorm Γ = 1) : (N : ℝ)⁻¹ ≤ matrixFrobSq Γ := by
  have hN : 0 < N := pos_of_infNorm_eq_one hΓ; simp only [matrixInfNorm, hN, ↓reduceDIte] at hΓ
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup'
    (⟨⟨0, hN⟩, Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin N)).Nonempty) (fun i ↦ ∑ j, |Γ i j|)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ ↦ (1 : ℝ)) (fun j ↦ |Γ i₀ j|)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, sq_abs, hi₀.symm.trans hΓ] at hcs
  have hle : ∑ j : Fin N, (Γ i₀ j) ^ 2 ≤ matrixFrobSq Γ :=
    Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i₀)
  exact (inv_le_iff_one_le_mul₀' (Nat.cast_pos.mpr hN)).mpr
    (hcs.trans (mul_le_mul_of_nonneg_left hle (Nat.cast_pos.mpr hN).le))
/-- Every matrix with `‖Γ‖_∞ = 1` has strictly positive squared Frobenius norm. -/
theorem frobSq_pos_of_infNorm_eq_one {N : ℕ} {Γ : Matrix (Fin N) (Fin N) ℝ}
    (hΓ : matrixInfNorm Γ = 1) : 0 < matrixFrobSq Γ :=
  lt_of_lt_of_le (inv_pos.mpr (Nat.cast_pos.mpr (pos_of_infNorm_eq_one hΓ)))
    (inv_card_le_frobSq_of_infNorm_eq_one hΓ)
/-- Any zero-diagonal matrix with `‖Γ‖_∞ = 1` must have dimension `N ≥ 2`. -/
theorem two_le_of_diag_zero_of_infNorm_eq_one {N : ℕ} {Γ : Matrix (Fin N) (Fin N) ℝ}
    (hΓ_diag : ∀ i, Γ i i = 0) (hΓ : matrixInfNorm Γ = 1) : 2 ≤ N := by
  have hN : 0 < N := pos_of_infNorm_eq_one hΓ
  by_contra hlt; push Not at hlt; have hN1 : N = 1 := by omega
  subst hN1; simp only [matrixInfNorm, Nat.one_pos, ↓reduceDIte] at hΓ
  have hzero : Finset.univ.sup' ⟨⟨0, Nat.one_pos⟩, Finset.mem_univ _⟩
      (fun i : Fin 1 ↦ ∑ j : Fin 1, |Γ i j|) = 0 :=
    le_antisymm (Finset.sup'_le _ _ fun i _ ↦ by simp [Fin.eq_zero i, hΓ_diag 0])
      ((Finset.sum_nonneg fun _ _ ↦ abs_nonneg _).trans
        (Finset.le_sup' (fun i : Fin 1 ↦ ∑ j : Fin 1, |Γ i j|) (Finset.mem_univ 0)))
  linarith
/-- Constrained parameter space
`Θ = {(A, β, ξ, η) : ∀ i t, |A_{i, t}| ≤ B, |β|, |ξ|, |η| ≤ B, rank(A) ≤ k}`. -/
def paramSpace (N T k : ℕ) (B : ℝ) : Set (ModelParam N T) :=
  {θ | (∀ i t, |θ.latents i t| ≤ B) ∧ |θ.beta| ≤ B ∧ |θ.xi| ≤ B ∧ |θ.eta| ≤ B ∧
    θ.latents.rank ≤ k}
@[simp] lemma mem_paramSpace_iff {N T k : ℕ} {B : ℝ} {θ : ModelParam N T} :
    θ ∈ paramSpace N T k B ↔ (∀ i t, |θ.latents i t| ≤ B) ∧ |θ.beta| ≤ B ∧ |θ.xi| ≤ B ∧
      |θ.eta| ≤ B ∧ θ.latents.rank ≤ k := Iff.rfl
/-- Assumption 1 (Low-Rank Latent Structure): the latent confounder matrix `A` has rank `≤ k`. -/
def HasLowRankLatent {N T : ℕ} (k : ℕ) (θ : ModelParam N T) : Prop := θ.latents.rank ≤ k
@[simp] lemma hasLowRankLatent_iff {N T : ℕ} (k : ℕ) (θ : ModelParam N T) :
    HasLowRankLatent k θ ↔ θ.latents.rank ≤ k := Iff.rfl
/-- Low-rank factorization equivalence: `HasLowRankLatent k θ` holds iff `θ.latents = U * Vᵀ`
for some `U ∈ ℝ^{N × k}` and `V ∈ ℝ^{T × k}`. -/
theorem hasLowRankLatent_iff_exists_factorization {N T k : ℕ} (θ : ModelParam N T) :
    HasLowRankLatent k θ ↔
      ∃ (U : Matrix (Fin N) (Fin k) ℝ) (V : Matrix (Fin T) (Fin k) ℝ), θ.latents = U * Vᵀ := by
  refine ⟨fun hrank ↦ ?_, fun ⟨U, V, hUV⟩ ↦ by
    rw [HasLowRankLatent, hUV]; exact (Matrix.rank_mul_le_left U Vᵀ).trans (Matrix.rank_le_width U)⟩
  let R := LinearMap.range θ.latents.mulVecLin; set r := θ.latents.rank
  let b : Module.Basis (Fin r) ℝ R := Module.finBasis ℝ R
  have hcol (t : Fin T) : θ.latents.col t ∈ R :=
    ⟨Pi.single t 1, by ext i; simp [Matrix.mulVec, dotProduct, Matrix.col_apply, Pi.single_apply]⟩
  let U : Matrix (Fin N) (Fin k) ℝ :=
    Matrix.of fun i l ↦ if hl : l.val < r then (b ⟨l.val, hl⟩ : Fin N → ℝ) i else 0
  let V : Matrix (Fin T) (Fin k) ℝ :=
    Matrix.of fun t l ↦ if hl : l.val < r then b.repr ⟨θ.latents.col t, hcol t⟩ ⟨l.val, hl⟩ else 0
  refine ⟨U, V, ?_⟩; ext i t; rw [Matrix.mul_apply]
  have hcard : Finset.univ.filter (fun l : Fin k ↦ l.val < r) =
      Finset.univ.image (fun m : Fin r ↦ (⟨m.val, lt_of_lt_of_le m.isLt hrank⟩ : Fin k)) := by
    ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun hl ↦ ⟨⟨l.val, hl⟩, rfl⟩, fun ⟨m, hm⟩ ↦ hm ▸ m.isLt⟩
  have hsplit : ∑ l : Fin k, U i l * Vᵀ l t =
      ∑ l : Fin r, (b l : Fin N → ℝ) i * b.repr ⟨θ.latents.col t, hcol t⟩ l := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun l : Fin k ↦ l.val < r)]
    have hrest : ∑ l ∈ Finset.univ.filter (fun l : Fin k ↦ ¬ l.val < r), U i l * Vᵀ l t = 0 :=
      Finset.sum_eq_zero fun l hl ↦ by simp [U, (Finset.mem_filter.mp hl).2]
    rw [hrest, add_zero, hcard, Finset.sum_image (fun a _ b _ hab ↦ Fin.ext (by simpa using hab))]
    exact Finset.sum_congr rfl fun m _ ↦ by simp [U, V, m.isLt]
  rw [hsplit]; simpa only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul_of_tower,
    Pi.smul_apply, smul_eq_mul, mul_comm, Matrix.col_apply] using
    (congrFun (congrArg Subtype.val (b.sum_repr ⟨θ.latents.col t, hcol t⟩)) i).symm
/-- Assumption 2 (Bounded Interaction): `Γ` is symmetric with zero diagonal and unit `ℓ^∞`
operator norm, `B ≥ 1`, `|ξ| < 1`, and all entries of `A`, `β`, `η` are bounded by `B`. -/
def HasBoundedInteraction {N T : ℕ} (Γ : Matrix (Fin N) (Fin N) ℝ) (θ : ModelParam N T)
    (B : ℝ) : Prop :=
  Γ.IsSymm ∧ (∀ i, Γ i i = 0) ∧ matrixInfNorm Γ = 1 ∧ 1 ≤ B ∧ |θ.xi| < 1 ∧
    (∀ i t, |θ.latents i t| ≤ B) ∧ |θ.beta| ≤ B ∧ |θ.eta| ≤ B
/-- Unfolding equivalence for `HasBoundedInteraction`. -/
lemma hasBoundedInteraction_iff {N T : ℕ} (Γ : Matrix (Fin N) (Fin N) ℝ) (θ : ModelParam N T)
    (B : ℝ) : HasBoundedInteraction Γ θ B ↔
      Γ.IsSymm ∧ (∀ i, Γ i i = 0) ∧ matrixInfNorm Γ = 1 ∧ 1 ≤ B ∧ |θ.xi| < 1 ∧
        (∀ i t, |θ.latents i t| ≤ B) ∧ |θ.beta| ≤ B ∧ |θ.eta| ≤ B := Iff.rfl
/-- Every parameter satisfying Assumptions 1 and 2 lies in `paramSpace N T k B`. -/
lemma HasBoundedInteraction.mem_paramSpace {N T k : ℕ} {Γ : Matrix (Fin N) (Fin N) ℝ}
    {θ : ModelParam N T} {B : ℝ} (hB : HasBoundedInteraction Γ θ B)
    (hR : HasLowRankLatent k θ) : θ ∈ paramSpace N T k B :=
  ⟨hB.2.2.2.2.2.1, hB.2.2.2.2.2.2.1, (le_of_lt hB.2.2.2.2.1).trans hB.2.2.2.1, hB.2.2.2.2.2.2.2, hR⟩
/-- Dobrushin's interdependence coefficient `c(μ) = max_i ∑_k C^μ_{i, k}` (`0` when `N = 0`). -/
noncomputable def dobrushinCoeff {N : ℕ} (μ : (Fin N → Bool) → ℝ) : ℝ :=
  if h : 0 < N then
    Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩ (fun i ↦ ∑ k, dobrushinMatrix μ i k)
  else 0
/-- Definitional unfolding of `dobrushinCoeff`. -/
lemma dobrushinCoeff_def {N : ℕ} (μ : (Fin N → Bool) → ℝ) :
    dobrushinCoeff μ = if h : 0 < N then
      Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩ (fun i ↦ ∑ k, dobrushinMatrix μ i k)
    else 0 := rfl
/-- Definition 1 (Dobrushin's Uniqueness Condition): `c(μ) < 1`. -/
def SatisfiesDobrushinUniqueness {N : ℕ} (μ : (Fin N → Bool) → ℝ) : Prop := dobrushinCoeff μ < 1
@[simp] lemma satisfiesDobrushinUniqueness_iff {N : ℕ} (μ : (Fin N → Bool) → ℝ) :
    SatisfiesDobrushinUniqueness μ ↔ dobrushinCoeff μ < 1 := Iff.rfl
/-- Matrix representation `Z ∈ {-1, 1}^{N × T}` of a binary intervention trajectory `z`. -/
def intervMatrix {N T : ℕ} (z : Fin T → Fin N → Bool) : Matrix (Fin N) (Fin T) ℝ :=
  Matrix.of fun i t ↦ isingSpin (z t i)
@[simp] lemma intervMatrix_apply {N T : ℕ} (z : Fin T → Fin N → Bool) (i : Fin N) (t : Fin T) :
    intervMatrix z i t = isingSpin (z t i) := rfl
/-- Assumption 3 (Excitability of Interventions): for every `θ ∈ paramSpace N T k B`,
`exp (-c_exc * B) * (‖A - A*‖_F^2 + N * T * (β - β*)^2) ≤ ‖(A - A*) + (β - β*) Z‖_F^2`. -/
def HasExcitableInterventions {N T : ℕ} (k : ℕ) (B c_exc : ℝ) (θStar : ModelParam N T)
    (z : Fin T → Fin N → Bool) : Prop :=
  ∀ θ ∈ paramSpace N T k B,
    Real.exp (-c_exc * B) *
        (matrixFrobSq (θ.latents - θStar.latents) + (N : ℝ) * (T : ℝ) * (θ.beta - θStar.beta) ^ 2) ≤
      matrixFrobSq ((θ.latents - θStar.latents) + (θ.beta - θStar.beta) • intervMatrix z)
/-- Unfolding equivalence for `HasExcitableInterventions`. -/
lemma hasExcitableInterventions_iff {N T : ℕ} (k : ℕ) (B c_exc : ℝ) (θStar : ModelParam N T)
    (z : Fin T → Fin N → Bool) : HasExcitableInterventions k B c_exc θStar z ↔
      ∀ θ ∈ paramSpace N T k B, Real.exp (-c_exc * B) *
          (matrixFrobSq (θ.latents - θStar.latents) +
            (N : ℝ) * (T : ℝ) * (θ.beta - θStar.beta) ^ 2) ≤
        matrixFrobSq ((θ.latents - θStar.latents) + (θ.beta - θStar.beta) • intervMatrix z) :=
  Iff.rfl
end ParametersAndNorms

/-! ### 2. Sequential Ising trajectory model, MPLE, distances, and causal estimands -/
section SequentialModel
section StepAndTraj
variable {N T : ℕ}
/-- Effective external field `h_i^{(t)} = α_i^{(t)} + β z_i^{(t)} + η x_i^{(t-1)}`. -/
def extField (θ : ModelParam N T) (z : Fin T → Fin N → Bool) (t : Fin T)
    (xPrev : Fin N → Bool) (i : Fin N) : ℝ :=
  θ.latents i t + θ.beta * isingSpin (z t i) + θ.eta * isingSpin (xPrev i)
/-- Definitional unfolding of `extField`. -/
lemma extField_def (θ : ModelParam N T) (z : Fin T → Fin N → Bool) (t : Fin T)
    (xPrev : Fin N → Bool) (i : Fin N) : extField θ z t xPrev i =
      θ.latents i t + θ.beta * isingSpin (z t i) + θ.eta * isingSpin (xPrev i) := rfl
/-- Linearity of `extField` in parameter subtraction `θ.sub θ'`. -/
lemma extField_sub (θ θ' : ModelParam N T) (z : Fin T → Fin N → Bool) (t : Fin T)
    (xPrev : Fin N → Bool) (i : Fin N) :
    extField (θ.sub θ') z t xPrev i = extField θ z t xPrev i - extField θ' z t xPrev i := by
  simp only [extField, ModelParam.sub_latents, ModelParam.sub_beta, ModelParam.sub_eta,
    Matrix.sub_apply]; ring
/-- One-step Ising transition probability `p_θ(x^{(t)} | z^{(t)}, x^{(t-1)})`. -/
noncomputable def stepProb (Γ : Matrix (Fin N) (Fin N) ℝ) (θ : ModelParam N T)
    (z : Fin T → Fin N → Bool) (t : Fin T) (xPrev : Fin N → Bool) : (Fin N → Bool) → ℝ :=
  isingGibbsVec 1 (θ.xi • Γ) (extField θ z t xPrev)
/-- Definitional unfolding of `stepProb`. -/
lemma stepProb_def (Γ : Matrix (Fin N) (Fin N) ℝ) (θ : ModelParam N T)
    (z : Fin T → Fin N → Bool) (t : Fin T) (xPrev : Fin N → Bool) :
    stepProb Γ θ z t xPrev = isingGibbsVec 1 (θ.xi • Γ) (extField θ z t xPrev) := rfl
/-- Strict positivity of `stepProb`. -/
lemma stepProb_pos (Γ : Matrix (Fin N) (Fin N) ℝ) (θ : ModelParam N T) (z : Fin T → Fin N → Bool)
    (t : Fin T) (xPrev xCurr : Fin N → Bool) : 0 < stepProb Γ θ z t xPrev xCurr :=
  isingGibbsVec_pos 1 (θ.xi • Γ) (extField θ z t xPrev) xCurr
/-- Nonnegativity of `stepProb`. -/
lemma stepProb_nonneg (Γ : Matrix (Fin N) (Fin N) ℝ) (θ : ModelParam N T)
    (z : Fin T → Fin N → Bool) (t : Fin T) (xPrev xCurr : Fin N → Bool) :
    0 ≤ stepProb Γ θ z t xPrev xCurr := (stepProb_pos Γ θ z t xPrev xCurr).le
/-- Normalization `∑ xCurr, stepProb Γ θ z t xPrev xCurr = 1`. -/
lemma stepProb_sum_eq_one (Γ : Matrix (Fin N) (Fin N) ℝ) (θ : ModelParam N T)
    (z : Fin T → Fin N → Bool) (t : Fin T) (xPrev : Fin N → Bool) :
    ∑ xCurr : Fin N → Bool, stepProb Γ θ z t xPrev xCurr = 1 :=
  sum_isingGibbsVec_eq_one 1 (θ.xi • Γ) (extField θ z t xPrev)
/-- Each one-step transition distribution `stepProb` is a probability distribution. -/
lemma stepProb_isProbDist (Γ : Matrix (Fin N) (Fin N) ℝ) (θ : ModelParam N T)
    (z : Fin T → Fin N → Bool) (t : Fin T) (xPrev : Fin N → Bool) :
    IsProbDist (stepProb Γ θ z t xPrev) :=
  isProbDist_isingGibbsVec 1 (θ.xi • Γ) (extField θ z t xPrev)
/-- Joint probability `p_θ(x | z, x^{(0)}) = ∏_t p_θ(x^{(t)} | z^{(t)}, x^{(t-1)})`. -/
noncomputable def trajProb (Γ : Matrix (Fin N) (Fin N) ℝ) (θ : ModelParam N T)
    (z : Fin T → Fin N → Bool) (x0 : Fin N → Bool) : (Fin T → Fin N → Bool) → ℝ :=
  markovTrajProb x0 (stepProb Γ θ z)
/-- Definitional unfolding of `trajProb`. -/
lemma trajProb_def (Γ : Matrix (Fin N) (Fin N) ℝ) (θ : ModelParam N T)
    (z : Fin T → Fin N → Bool) (x0 : Fin N → Bool) :
    trajProb Γ θ z x0 = markovTrajProb x0 (stepProb Γ θ z) := rfl
/-- Strict positivity of `trajProb`. -/
lemma trajProb_pos (Γ : Matrix (Fin N) (Fin N) ℝ) (θ : ModelParam N T) (z : Fin T → Fin N → Bool)
    (x0 : Fin N → Bool) (x : Fin T → Fin N → Bool) : 0 < trajProb Γ θ z x0 x := by
  rw [trajProb, markovTrajProb_def]
  exact Finset.prod_pos fun t _ ↦ stepProb_pos Γ θ z t (prevState x0 x t) (x t)
/-- Nonnegativity of `trajProb`. -/
lemma trajProb_nonneg (Γ : Matrix (Fin N) (Fin N) ℝ) (θ : ModelParam N T)
    (z : Fin T → Fin N → Bool) (x0 : Fin N → Bool) (x : Fin T → Fin N → Bool) :
    0 ≤ trajProb Γ θ z x0 x := (trajProb_pos Γ θ z x0 x).le
/-- Normalization `∑ x, trajProb Γ θ z x0 x = 1`. -/
theorem trajProb_sum_eq_one (Γ : Matrix (Fin N) (Fin N) ℝ) (θ : ModelParam N T)
    (z : Fin T → Fin N → Bool) (x0 : Fin N → Bool) :
    ∑ x : Fin T → Fin N → Bool, trajProb Γ θ z x0 x = 1 :=
  markovTrajProb_sum x0 (stepProb Γ θ z) (fun t xPrev ↦ stepProb_sum_eq_one Γ θ z t xPrev)
end StepAndTraj

/-- Row-sum Dobrushin bound for `stepProb`: `∑_k C_{i, k} ≤ |ξ| * ‖Γ‖_∞`. -/
theorem dobrushinMatrix_stepProb_row_sum_le {N T : ℕ} {Γ : Matrix (Fin N) (Fin N) ℝ}
    (hΓ_symm : Γ.IsSymm) (hΓ_diag : ∀ i, Γ i i = 0) (θ : ModelParam N T)
    (z : Fin T → Fin N → Bool) (t : Fin T) (xPrev : Fin N → Bool) (i : Fin N) :
    ∑ k : Fin N, dobrushinMatrix (stepProb Γ θ z t xPrev) i k ≤ |θ.xi| * matrixInfNorm Γ := by
  have hsymm : (θ.xi • Γ).IsSymm := by ext a b; simp [hΓ_symm.apply a b]
  have hdiag : (θ.xi • Γ) i i = 0 := by simp [hΓ_diag i]
  calc ∑ k : Fin N, dobrushinMatrix (stepProb Γ θ z t xPrev) i k
      ≤ ∑ k : Fin N, |(θ.xi • Γ) i k| := Finset.sum_le_sum fun k _ ↦
        dobrushinMatrix_isingGibbsVec_le hsymm hdiag (extField θ z t xPrev) k
    _ = |θ.xi| * ∑ k : Fin N, |Γ i k| := by
        simp only [Matrix.smul_apply, smul_eq_mul, abs_mul, Finset.mul_sum]
    _ ≤ |θ.xi| * matrixInfNorm Γ :=
        mul_le_mul_of_nonneg_left (row_abs_sum_le_matrixInfNorm Γ i) (abs_nonneg _)
/-- Upper bound `dobrushinCoeff (stepProb Γ θ z t xPrev) ≤ |ξ| * ‖Γ‖_∞`. -/
theorem dobrushinCoeff_stepProb_le {N T : ℕ} {Γ : Matrix (Fin N) (Fin N) ℝ}
    (hΓ_symm : Γ.IsSymm) (hΓ_diag : ∀ i, Γ i i = 0) (θ : ModelParam N T)
    (z : Fin T → Fin N → Bool) (t : Fin T) (xPrev : Fin N → Bool) :
    dobrushinCoeff (stepProb Γ θ z t xPrev) ≤ |θ.xi| * matrixInfNorm Γ := by
  rw [dobrushinCoeff]; split_ifs with hN
  · exact Finset.sup'_le _ _ fun i _ ↦
      dobrushinMatrix_stepProb_row_sum_le hΓ_symm hΓ_diag θ z t xPrev i
  · exact mul_nonneg (abs_nonneg _) (matrixInfNorm_nonneg Γ)
/-- Under Assumption 2 (`HasBoundedInteraction`), `stepProb` satisfies Dobrushin uniqueness. -/
theorem satisfiesDobrushinUniqueness_stepProb {N T : ℕ} {Γ : Matrix (Fin N) (Fin N) ℝ}
    {θ : ModelParam N T} {B : ℝ} (hBound : HasBoundedInteraction Γ θ B)
    (z : Fin T → Fin N → Bool) (t : Fin T) (xPrev : Fin N → Bool) :
    SatisfiesDobrushinUniqueness (stepProb Γ θ z t xPrev) := by
  rw [SatisfiesDobrushinUniqueness]
  calc dobrushinCoeff (stepProb Γ θ z t xPrev)
      ≤ |θ.xi| * matrixInfNorm Γ := dobrushinCoeff_stepProb_le hBound.1 hBound.2.1 θ z t xPrev
    _ = |θ.xi| := by rw [hBound.2.2.1, mul_one]
    _ < 1 := hBound.2.2.2.2.1
/-- Local effective field `m_i^{(t)}(θ) = ξ ∑_j Γ_{i, j} x_j^{(t)} + h_i^{(t)}(θ)`. -/
noncomputable def siteLocalField {N T : ℕ} (Γ : Matrix (Fin N) (Fin N) ℝ) (θ : ModelParam N T)
    (z : Fin T → Fin N → Bool) (t : Fin T) (xPrev xCurr : Fin N → Bool) (i : Fin N) : ℝ :=
  isingLocalField (θ.xi • Γ) (extField θ z t xPrev) i xCurr
/-- Definitional unfolding of `siteLocalField`. -/
lemma siteLocalField_def {N T : ℕ} (Γ : Matrix (Fin N) (Fin N) ℝ) (θ : ModelParam N T)
    (z : Fin T → Fin N → Bool) (t : Fin T) (xPrev xCurr : Fin N → Bool) (i : Fin N) :
    siteLocalField Γ θ z t xPrev xCurr i =
      isingLocalField (θ.xi • Γ) (extField θ z t xPrev) i xCurr := rfl
/-- Linearity of `siteLocalField` in parameter subtraction `θ.sub θ'`. -/
lemma siteLocalField_sub {N T : ℕ} (Γ : Matrix (Fin N) (Fin N) ℝ) (θ θ' : ModelParam N T)
    (z : Fin T → Fin N → Bool) (t : Fin T) (xPrev xCurr : Fin N → Bool) (i : Fin N) :
    siteLocalField Γ (θ.sub θ') z t xPrev xCurr i =
      siteLocalField Γ θ z t xPrev xCurr i - siteLocalField Γ θ' z t xPrev xCurr i := by
  simp only [siteLocalField, isingLocalField_def, extField_sub, ModelParam.sub_xi,
    Matrix.smul_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib]; ring
/-- Pointwise bound on `|siteLocalField|` when `matrixInfNorm Γ = 1`. -/
lemma abs_siteLocalField_le_sum_abs {N T : ℕ} {Γ : Matrix (Fin N) (Fin N) ℝ}
    (hΓ_inf : matrixInfNorm Γ = 1) (θ : ModelParam N T) (z : Fin T → Fin N → Bool) (t : Fin T)
    (xPrev xCurr : Fin N → Bool) (i : Fin N) :
    |siteLocalField Γ θ z t xPrev xCurr i| ≤ |θ.latents i t| + |θ.beta| + |θ.xi| + |θ.eta| := by
  simp only [siteLocalField, isingLocalField_def, extField, Matrix.smul_apply, smul_eq_mul]
  have hquad : |∑ j : Fin N, θ.xi * Γ i j * isingSpin (xCurr j)| ≤ |θ.xi| := by
    calc |∑ j : Fin N, θ.xi * Γ i j * isingSpin (xCurr j)|
        ≤ ∑ j : Fin N, |θ.xi * Γ i j * isingSpin (xCurr j)| := Finset.abs_sum_le_sum_abs _ _
      _ = |θ.xi| * ∑ j : Fin N, |Γ i j| := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [abs_mul, abs_mul, abs_isingSpin, mul_one]
      _ ≤ |θ.xi| * 1 := mul_le_mul_of_nonneg_left
          (hΓ_inf ▸ row_abs_sum_le_matrixInfNorm Γ i) (abs_nonneg _)
      _ = |θ.xi| := mul_one _
  have h1 := abs_add_le (∑ j : Fin N, θ.xi * Γ i j * isingSpin (xCurr j))
    (θ.latents i t + θ.beta * isingSpin (z t i) + θ.eta * isingSpin (xPrev i))
  have h2 := abs_add_le (θ.latents i t + θ.beta * isingSpin (z t i)) (θ.eta * isingSpin (xPrev i))
  have h3 := abs_add_le (θ.latents i t) (θ.beta * isingSpin (z t i))
  rw [abs_mul, abs_isingSpin, mul_one] at h2 h3; linarith
/-- Uniform bound `|siteLocalField| ≤ 4 * B` on `paramSpace N T k B` when `matrixInfNorm Γ = 1`. -/
lemma abs_siteLocalField_le {N T k : ℕ} {Γ : Matrix (Fin N) (Fin N) ℝ}
    {θ : ModelParam N T} {B : ℝ} (hΓ_inf : matrixInfNorm Γ = 1) (hθ : θ ∈ paramSpace N T k B)
    (z : Fin T → Fin N → Bool) (t : Fin T) (xPrev xCurr : Fin N → Bool) (i : Fin N) :
    |siteLocalField Γ θ z t xPrev xCurr i| ≤ 4 * B := by
  linarith [abs_siteLocalField_le_sum_abs hΓ_inf θ z t xPrev xCurr i,
    hθ.1 i t, hθ.2.1, hθ.2.2.1, hθ.2.2.2.1]
/-- Single-step negative pseudo-log-likelihood
`φ_t(θ) = - ∑_i log p_θ(x_i^{(t)} | x_{-i}^{(t)}, z^{(t)}, x^{(t-1)})`. -/
noncomputable def seqMpleStep {N T : ℕ} (Γ : Matrix (Fin N) (Fin N) ℝ) (θ : ModelParam N T)
    (z : Fin T → Fin N → Bool) (t : Fin T) (xPrev xCurr : Fin N → Bool) : ℝ :=
  -∑ i : Fin N, Real.log (siteCondDist (stepProb Γ θ z t xPrev) i xCurr (xCurr i))
/-- Definitional unfolding of `seqMpleStep`. -/
lemma seqMpleStep_def {N T : ℕ} (Γ : Matrix (Fin N) (Fin N) ℝ) (θ : ModelParam N T)
    (z : Fin T → Fin N → Bool) (t : Fin T) (xPrev xCurr : Fin N → Bool) :
    seqMpleStep Γ θ z t xPrev xCurr =
      -∑ i : Fin N, Real.log (siteCondDist (stepProb Γ θ z t xPrev) i xCurr (xCurr i)) := rfl
/-- Exact log-cosh formula for `seqMpleStep` when `Γ` is symmetric with zero diagonal. -/
theorem seqMpleStep_eq_sum_log_cosh {N T : ℕ} {Γ : Matrix (Fin N) (Fin N) ℝ}
    (hΓ_symm : Γ.IsSymm) (hΓ_diag : ∀ i, Γ i i = 0) (θ : ModelParam N T)
    (z : Fin T → Fin N → Bool) (t : Fin T) (xPrev xCurr : Fin N → Bool) :
    seqMpleStep Γ θ z t xPrev xCurr =
      ∑ i : Fin N, (Real.log (2 * Real.cosh (siteLocalField Γ θ z t xPrev xCurr i)) -
        isingSpin (xCurr i) * siteLocalField Γ θ z t xPrev xCurr i) := by
  have hsymm : (θ.xi • Γ).IsSymm := by ext a b; simp [hΓ_symm.apply a b]
  rw [seqMpleStep, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hdiag : (θ.xi • Γ) i i = 0 := by simp [hΓ_diag i]
  set u := siteLocalField Γ θ z t xPrev xCurr i
  have h2c : 2 * Real.cosh u = Real.exp u + Real.exp (-u) := by rw [Real.cosh_eq]; ring
  have hden : Real.exp u + Real.exp (-u) ≠ 0 := (add_pos (Real.exp_pos u) (Real.exp_pos (-u))).ne'
  cases hx : xCurr i
  · have hcond : siteCondDist (stepProb Γ θ z t xPrev) i xCurr false =
        Real.exp (-u) / (2 * Real.cosh u) := by
      rw [stepProb, siteCondDist_isingGibbsVec_false hsymm hdiag, ← siteLocalField,
        Real.tanh_eq, h2c]; field_simp [hden]; ring
    rw [hcond, Real.log_div (Real.exp_pos _).ne' (by positivity), Real.log_exp, isingSpin_false]
    ring
  · have hcond : siteCondDist (stepProb Γ θ z t xPrev) i xCurr true =
        Real.exp u / (2 * Real.cosh u) := by
      rw [stepProb, siteCondDist_isingGibbsVec_true hsymm hdiag, ← siteLocalField,
        Real.tanh_eq, h2c]; field_simp [hden]; ring
    rw [hcond, Real.log_div (Real.exp_pos _).ne' (by positivity), Real.log_exp, isingSpin_true]
    ring
/-- Sequential MPLE objective `φ(θ; x, z) = ∑_t φ_t(θ)` over the trajectory `x`. -/
noncomputable def seqMpleObj {N T : ℕ} (Γ : Matrix (Fin N) (Fin N) ℝ) (θ : ModelParam N T)
    (z : Fin T → Fin N → Bool) (x0 : Fin N → Bool) (x : Fin T → Fin N → Bool) : ℝ :=
  ∑ t : Fin T, seqMpleStep Γ θ z t (prevState x0 x t) (x t)
/-- Definitional unfolding of `seqMpleObj`. -/
lemma seqMpleObj_def {N T : ℕ} (Γ : Matrix (Fin N) (Fin N) ℝ) (θ : ModelParam N T)
    (z : Fin T → Fin N → Bool) (x0 : Fin N → Bool) (x : Fin T → Fin N → Bool) :
    seqMpleObj Γ θ z x0 x = ∑ t : Fin T, seqMpleStep Γ θ z t (prevState x0 x t) (x t) := rfl
/-- Sequential maximum pseudo-likelihood estimator predicate. -/
def IsSeqMPLE {N T : ℕ} (Γ : Matrix (Fin N) (Fin N) ℝ) (k : ℕ) (B : ℝ)
    (z : Fin T → Fin N → Bool) (x0 : Fin N → Bool) (x : Fin T → Fin N → Bool)
    (θHat : ModelParam N T) : Prop :=
  θHat ∈ paramSpace N T k B ∧
    ∀ θ ∈ paramSpace N T k B, seqMpleObj Γ θHat z x0 x ≤ seqMpleObj Γ θ z x0 x
/-- Unfolding equivalence for `IsSeqMPLE`. -/
lemma isSeqMPLE_iff {N T : ℕ} (Γ : Matrix (Fin N) (Fin N) ℝ) (k : ℕ) (B : ℝ)
    (z : Fin T → Fin N → Bool) (x0 : Fin N → Bool) (x : Fin T → Fin N → Bool)
    (θHat : ModelParam N T) : IsSeqMPLE Γ k B z x0 x θHat ↔ θHat ∈ paramSpace N T k B ∧
      ∀ θ ∈ paramSpace N T k B, seqMpleObj Γ θHat z x0 x ≤ seqMpleObj Γ θ z x0 x := Iff.rfl

section DistancesAndCausal
variable {N T : ℕ}
/-- Parameter distance
`‖θ - θ'‖_⋆ = ‖A - A'‖_F^2 / (N T) + (β - β')^2 + (ξ - ξ')^2 + (η - η')^2`. -/
noncomputable def starredNormSq (θ θ' : ModelParam N T) : ℝ :=
  matrixFrobSq (θ.latents - θ'.latents) / ((N : ℝ) * (T : ℝ)) +
    (θ.beta - θ'.beta) ^ 2 + (θ.xi - θ'.xi) ^ 2 + (θ.eta - θ'.eta) ^ 2
/-- Definitional unfolding of `starredNormSq`. -/
lemma starredNormSq_def (θ θ' : ModelParam N T) :
    starredNormSq θ θ' = matrixFrobSq (θ.latents - θ'.latents) / ((N : ℝ) * (T : ℝ)) +
      (θ.beta - θ'.beta) ^ 2 + (θ.xi - θ'.xi) ^ 2 + (θ.eta - θ'.eta) ^ 2 := rfl
/-- Nonnegativity of `starredNormSq`. -/
lemma starredNormSq_nonneg (θ θ' : ModelParam N T) : 0 ≤ starredNormSq θ θ' := by
  have h1 : 0 ≤ matrixFrobSq (θ.latents - θ'.latents) / ((N : ℝ) * (T : ℝ)) :=
    div_nonneg (matrixFrobSq_nonneg _) (by positivity)
  rw [starredNormSq]
  linarith [sq_nonneg (θ.beta - θ'.beta), sq_nonneg (θ.xi - θ'.xi), sq_nonneg (θ.eta - θ'.eta)]
@[simp] lemma starredNormSq_self (θ : ModelParam N T) : starredNormSq θ θ = 0 := by
  simp [starredNormSq]
/-- Symmetry of `starredNormSq`. -/
lemma starredNormSq_comm (θ θ' : ModelParam N T) : starredNormSq θ θ' = starredNormSq θ' θ := by
  simp only [starredNormSq, matrixFrobSq_sub_comm θ.latents θ'.latents]; ring
/-- Deterministic parameter distance `d(θ, θ') = T ‖Γ‖_F^2 ‖θ - θ'‖_⋆`. -/
noncomputable def detDistPair (Γ : Matrix (Fin N) (Fin N) ℝ) (θ θ' : ModelParam N T) : ℝ :=
  (T : ℝ) * matrixFrobSq Γ * starredNormSq θ θ'
/-- Definitional unfolding of `detDistPair`. -/
lemma detDistPair_def (Γ : Matrix (Fin N) (Fin N) ℝ) (θ θ' : ModelParam N T) :
    detDistPair Γ θ θ' = (T : ℝ) * matrixFrobSq Γ * starredNormSq θ θ' := rfl
/-- Deterministic distance `d(θ) = d(θ, θ*)` from the true parameter `θ*`. -/
noncomputable def detDist (Γ : Matrix (Fin N) (Fin N) ℝ) (θStar θ : ModelParam N T) : ℝ :=
  detDistPair Γ θ θStar
/-- Definitional unfolding of `detDist`. -/
lemma detDist_def (Γ : Matrix (Fin N) (Fin N) ℝ) (θStar θ : ModelParam N T) :
    detDist Γ θStar θ = detDistPair Γ θ θStar := rfl
/-- Non-spatial component of deterministic distance `d(θ)` (excluding `(ξ - ξ*)^2`). -/
noncomputable def detDistH (Γ : Matrix (Fin N) (Fin N) ℝ) (θStar θ : ModelParam N T) : ℝ :=
  (T : ℝ) * matrixFrobSq Γ * (matrixFrobSq (θ.latents - θStar.latents) / ((N : ℝ) * (T : ℝ)) +
    (θ.beta - θStar.beta) ^ 2 + (θ.eta - θStar.eta) ^ 2)
/-- Definitional unfolding of `detDistH`. -/
lemma detDistH_def (Γ : Matrix (Fin N) (Fin N) ℝ) (θStar θ : ModelParam N T) :
    detDistH Γ θStar θ = (T : ℝ) * matrixFrobSq Γ *
      (matrixFrobSq (θ.latents - θStar.latents) / ((N : ℝ) * (T : ℝ)) +
        (θ.beta - θStar.beta) ^ 2 + (θ.eta - θStar.eta) ^ 2) := rfl
/-- Spatial-coupling component `T ‖Γ‖_F^2 (ξ - ξ*)^2` of deterministic distance `d(θ)`. -/
noncomputable def detDistXi (Γ : Matrix (Fin N) (Fin N) ℝ) (θStar θ : ModelParam N T) : ℝ :=
  (T : ℝ) * matrixFrobSq Γ * (θ.xi - θStar.xi) ^ 2
/-- Definitional unfolding of `detDistXi`. -/
lemma detDistXi_def (Γ : Matrix (Fin N) (Fin N) ℝ) (θStar θ : ModelParam N T) :
    detDistXi Γ θStar θ = (T : ℝ) * matrixFrobSq Γ * (θ.xi - θStar.xi) ^ 2 := rfl
/-- Orthogonal decomposition `detDist = detDistH + detDistXi`. -/
lemma detDist_eq_detDistH_add_detDistXi (Γ : Matrix (Fin N) (Fin N) ℝ) (θStar θ : ModelParam N T) :
    detDist Γ θStar θ = detDistH Γ θStar θ + detDistXi Γ θStar θ := by
  simp only [detDist, detDistPair, starredNormSq, detDistH, detDistXi]; ring
/-- Conditional concentration radius squared `Q_t^2`. -/
noncomputable def condRadiusSq (Γ : Matrix (Fin N) (Fin N) ℝ) (θStar θ : ModelParam N T)
    (z : Fin T → Fin N → Bool) (t : Fin T) (xPrev : Fin N → Bool) : ℝ :=
  (∑ i : Fin N, (∑ xCurr : Fin N → Bool,
      stepProb Γ θStar z t xPrev xCurr * siteLocalField Γ (θ.sub θStar) z t xPrev xCurr i) ^ 2) +
    (θ.xi - θStar.xi) ^ 2 * matrixFrobSq Γ
/-- Definitional unfolding of `condRadiusSq`. -/
lemma condRadiusSq_def (Γ : Matrix (Fin N) (Fin N) ℝ) (θStar θ : ModelParam N T)
    (z : Fin T → Fin N → Bool) (t : Fin T) (xPrev : Fin N → Bool) :
    condRadiusSq Γ θStar θ z t xPrev =
      (∑ i : Fin N, (∑ xCurr : Fin N → Bool, stepProb Γ θStar z t xPrev xCurr *
        siteLocalField Γ (θ.sub θStar) z t xPrev xCurr i) ^ 2) +
      (θ.xi - θStar.xi) ^ 2 * matrixFrobSq Γ := rfl
/-- Data-dependent random distance `r(θ) = ∑_t Q_t^2`. -/
noncomputable def randDist (Γ : Matrix (Fin N) (Fin N) ℝ) (θStar θ : ModelParam N T)
    (z : Fin T → Fin N → Bool) (x0 : Fin N → Bool) (x : Fin T → Fin N → Bool) : ℝ :=
  ∑ t : Fin T, condRadiusSq Γ θStar θ z t (prevState x0 x t)
/-- Definitional unfolding of `randDist`. -/
lemma randDist_def (Γ : Matrix (Fin N) (Fin N) ℝ) (θStar θ : ModelParam N T)
    (z : Fin T → Fin N → Bool) (x0 : Fin N → Bool) (x : Fin T → Fin N → Bool) :
    randDist Γ θStar θ z x0 x = ∑ t : Fin T, condRadiusSq Γ θStar θ z t (prevState x0 x t) := rfl
/-- Pointwise lower bound `detDistXi Γ θStar θ ≤ randDist Γ θStar θ z x0 x`. -/
lemma detDistXi_le_randDist (Γ : Matrix (Fin N) (Fin N) ℝ) (θStar θ : ModelParam N T)
    (z : Fin T → Fin N → Bool) (x0 : Fin N → Bool) (x : Fin T → Fin N → Bool) :
    detDistXi Γ θStar θ ≤ randDist Γ θStar θ z x0 x := by
  have h0 : detDistXi Γ θStar θ = ∑ _t : Fin T, (θ.xi - θStar.xi) ^ 2 * matrixFrobSq Γ := by
    simp only [detDistXi, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  rw [h0, randDist]
  exact Finset.sum_le_sum fun t _ ↦ by
    simp only [condRadiusSq]
    linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦
      sq_nonneg (∑ xCurr : Fin N → Bool, stepProb Γ θStar z t (prevState x0 x t) xCurr *
        siteLocalField Γ (θ.sub θStar) z t (prevState x0 x t) xCurr i)]
/-- First-order Taylor score term
`S_t = ∑_i (tanh(m_i^{(t)}(θ*)) - x_i^{(t)}) * m_i^{(t)}(θ - θ*)`. -/
noncomputable def scoreTerm (Γ : Matrix (Fin N) (Fin N) ℝ) (θStar θ : ModelParam N T)
    (z : Fin T → Fin N → Bool) (t : Fin T) (xPrev xCurr : Fin N → Bool) : ℝ :=
  ∑ i : Fin N, (Real.tanh (siteLocalField Γ θStar z t xPrev xCurr i) - isingSpin (xCurr i)) *
    siteLocalField Γ (θ.sub θStar) z t xPrev xCurr i
/-- Definitional unfolding of `scoreTerm`. -/
lemma scoreTerm_def (Γ : Matrix (Fin N) (Fin N) ℝ) (θStar θ : ModelParam N T)
    (z : Fin T → Fin N → Bool) (t : Fin T) (xPrev xCurr : Fin N → Bool) :
    scoreTerm Γ θStar θ z t xPrev xCurr = ∑ i : Fin N,
      (Real.tanh (siteLocalField Γ θStar z t xPrev xCurr i) - isingSpin (xCurr i)) *
        siteLocalField Γ (θ.sub θStar) z t xPrev xCurr i := rfl
/-- Second-order Taylor Hessian lower bound
`H_t = (1 / 2) * cosh(4 B)^{-2} * ∑_i (m_i^{(t)}(θ - θ*))^2`. -/
noncomputable def hessianLower (Γ : Matrix (Fin N) (Fin N) ℝ) (θStar θ : ModelParam N T)
    (B : ℝ) (z : Fin T → Fin N → Bool) (t : Fin T) (xPrev xCurr : Fin N → Bool) : ℝ :=
  (1 / 2 : ℝ) * (Real.cosh (4 * B))⁻¹ ^ 2 *
    ∑ i : Fin N, (siteLocalField Γ (θ.sub θStar) z t xPrev xCurr i) ^ 2
/-- Definitional unfolding of `hessianLower`. -/
lemma hessianLower_def (Γ : Matrix (Fin N) (Fin N) ℝ) (θStar θ : ModelParam N T)
    (B : ℝ) (z : Fin T → Fin N → Bool) (t : Fin T) (xPrev xCurr : Fin N → Bool) :
    hessianLower Γ θStar θ B z t xPrev xCurr = (1 / 2 : ℝ) * (Real.cosh (4 * B))⁻¹ ^ 2 *
      ∑ i : Fin N, (siteLocalField Γ (θ.sub θStar) z t xPrev xCurr i) ^ 2 := rfl
/-- Nonnegativity of `hessianLower`. -/
lemma hessianLower_nonneg (Γ : Matrix (Fin N) (Fin N) ℝ) (θStar θ : ModelParam N T)
    (B : ℝ) (z : Fin T → Fin N → Bool) (t : Fin T) (xPrev xCurr : Fin N → Bool) :
    0 ≤ hessianLower Γ θStar θ B z t xPrev xCurr :=
  mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
/-- Expected time-and-unit averaged outcome under intervention trajectory `z`. -/
noncomputable def meanOutcome (Γ : Matrix (Fin N) (Fin N) ℝ) (θ : ModelParam N T)
    (x0 : Fin N → Bool) (z : Fin T → Fin N → Bool) : ℝ :=
  ∑ x : Fin T → Fin N → Bool, trajProb Γ θ z x0 x *
    ((∑ t : Fin T, ∑ i : Fin N, isingSpin (x t i)) / ((N : ℝ) * (T : ℝ)))
/-- Definitional unfolding of `meanOutcome`. -/
lemma meanOutcome_def (Γ : Matrix (Fin N) (Fin N) ℝ) (θ : ModelParam N T)
    (x0 : Fin N → Bool) (z : Fin T → Fin N → Bool) :
    meanOutcome Γ θ x0 z = ∑ x : Fin T → Fin N → Bool, trajProb Γ θ z x0 x *
      ((∑ t : Fin T, ∑ i : Fin N, isingSpin (x t i)) / ((N : ℝ) * (T : ℝ))) := rfl
/-- Generalized Treatment Effect `GTE_θ(z1, z0) = E_θ[meanOutcome | z1] - E_θ[meanOutcome | z0]`. -/
noncomputable def gte (Γ : Matrix (Fin N) (Fin N) ℝ) (θ : ModelParam N T)
    (x0 : Fin N → Bool) (z1 z0 : Fin T → Fin N → Bool) : ℝ :=
  meanOutcome Γ θ x0 z1 - meanOutcome Γ θ x0 z0
/-- Definitional unfolding of `gte`. -/
lemma gte_def (Γ : Matrix (Fin N) (Fin N) ℝ) (θ : ModelParam N T)
    (x0 : Fin N → Bool) (z1 z0 : Fin T → Fin N → Bool) :
    gte Γ θ x0 z1 z0 = meanOutcome Γ θ x0 z1 - meanOutcome Γ θ x0 z0 := rfl
end DistancesAndCausal
end SequentialModel

/-! ### 3. Taylor curvature, Lipschitz continuity, and metric triangle inequality -/
section CoreLemmas

private noncomputable def logTwoCosh (u : ℝ) : ℝ := Real.log (2 * Real.cosh u)

private lemma hasDerivAt_logTwoCosh (u : ℝ) : HasDerivAt logTwoCosh (Real.tanh u) u := by
  refine ((Real.hasDerivAt_cosh u).const_mul 2 |>.log
    (mul_pos (by norm_num) (Real.cosh_pos u)).ne').congr_deriv ?_
  rw [Real.tanh_eq_sinh_div_cosh]; field_simp [(Real.cosh_pos u).ne']

private lemma hasDerivAt_tanh_local (u : ℝ) : HasDerivAt Real.tanh ((Real.cosh u)⁻¹ ^ 2) u := by
  have hdiv := (Real.hasDerivAt_sinh u).div (Real.hasDerivAt_cosh u) (Real.cosh_pos u).ne'
  rw [show Real.sinh / Real.cosh = Real.tanh from
    funext fun x ↦ (Real.tanh_eq_sinh_div_cosh x).symm] at hdiv
  refine hdiv.congr_deriv ?_; field_simp [(Real.cosh_pos u).ne']
  linarith [Real.cosh_sq_sub_sinh_sq u]

private lemma logTwoCosh_taylor_lower {M u₀ u₁ : ℝ} (hu₀ : |u₀| ≤ M) (hu₁ : |u₁| ≤ M) :
    Real.tanh u₀ * (u₁ - u₀) + (1 / 2 : ℝ) * (Real.cosh M)⁻¹ ^ 2 * (u₁ - u₀) ^ 2 ≤
      logTwoCosh u₁ - logTwoCosh u₀ := by
  set d := u₁ - u₀; set c := (Real.cosh M)⁻¹ ^ 2; let φ : ℝ → ℝ := fun x ↦ Real.tanh x - c * x
  have hφ_deriv (x : ℝ) : HasDerivAt φ ((Real.cosh x)⁻¹ ^ 2 - c) x :=
    (hasDerivAt_tanh_local x).sub (by simpa using (hasDerivAt_id x).const_mul c)
  have hφ_mono : MonotoneOn φ (Set.Icc (-M) M) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (-M) M)
      (fun x _ ↦ (hφ_deriv x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hφ_deriv x).hasDerivWithinAt) fun x hx ↦ by
        have hxM : |x| ≤ M := abs_le.mpr (interior_subset hx)
        have hcle : (Real.cosh M)⁻¹ ≤ (Real.cosh x)⁻¹ := inv_anti₀ (Real.cosh_pos x)
          (Real.cosh_le_cosh.mpr (by simpa [abs_of_nonneg ((abs_nonneg u₀).trans hu₀)]))
        dsimp only [c]; nlinarith [inv_nonneg.mpr (Real.cosh_pos M).le]
  let h : ℝ → ℝ := fun w ↦
    logTwoCosh (u₀ + w * d) - logTwoCosh u₀ - Real.tanh u₀ * (w * d) - (1 / 2 : ℝ) * c * (w * d) ^ 2
  have hh_deriv (w : ℝ) : HasDerivAt h (d * (φ (u₀ + w * d) - φ u₀)) w := by
    have hlin : HasDerivAt (fun t : ℝ ↦ u₀ + t * d) d w := by
      simpa using ((hasDerivAt_id' w).mul_const d).const_add u₀
    have h0 : HasDerivAt (fun t : ℝ ↦ (t * d) ^ 2) (2 * (w * d) * d) w := by
      refine (((hasDerivAt_id' w).mul_const d).fun_pow 2).congr_deriv ?_
      simp only [Nat.cast_ofNat]; ring
    have h3 := h0.const_mul ((1 / 2 : ℝ) * c)
    have h1 : HasDerivAt (fun t : ℝ ↦ Real.tanh u₀ * (t * d)) (Real.tanh u₀ * d) w := by
      simpa using ((hasDerivAt_id' w).mul_const d).const_mul (Real.tanh u₀)
    exact ((((HasDerivAt.comp (h₂ := logTwoCosh) w (hasDerivAt_logTwoCosh (u₀ + w * d))
      hlin).sub_const _).sub h1).sub h3).congr_deriv (by dsimp only [φ]; ring)
  have hh_mono : MonotoneOn h (Set.Icc 0 1) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
      (fun w _ ↦ (hh_deriv w).continuousAt.continuousWithinAt)
      (fun w _ ↦ (hh_deriv w).hasDerivWithinAt) fun w hw ↦ by
        have hcomb : u₀ + w * d ∈ Set.Icc (-M) M := by
          rw [show u₀ + w * d = (1 - w) * u₀ + w * u₁ by dsimp only [d]; ring]
          exact convex_Icc (-M) M (abs_le.mp hu₀) (abs_le.mp hu₁)
            (by linarith [(interior_subset hw).2]) (interior_subset hw).1 (by ring)
        have hw0 : 0 ≤ w := (interior_subset hw).1
        rcases le_total 0 d with hd | hd
        · exact mul_nonneg hd (sub_nonneg.mpr (hφ_mono (abs_le.mp hu₀) hcomb (by nlinarith)))
        · exact mul_nonneg_of_nonpos_of_nonpos hd
            (sub_nonpos.mpr (hφ_mono hcomb (abs_le.mp hu₀) (by nlinarith)))
  have h01 := hh_mono ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  simp only [h, zero_mul, add_zero, mul_zero, zero_pow (by norm_num : 2 ≠ 0), sub_self,
    one_mul, d, add_sub_cancel] at h01; linarith

private lemma abs_logTwoCosh_sub_le (u₁ u₂ : ℝ) : |logTwoCosh u₁ - logTwoCosh u₂| ≤ |u₁ - u₂| := by
  wlog h12 : u₂ ≤ u₁ generalizing u₁ u₂
  · rw [abs_sub_comm, abs_sub_comm u₁ u₂]; exact this u₂ u₁ (le_of_not_ge h12)
  rcases eq_or_lt_of_le h12 with rfl | hlt
  · simp
  · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope logTwoCosh Real.tanh hlt
      (fun x _ ↦ (hasDerivAt_logTwoCosh x).continuousAt.continuousWithinAt)
      (fun x _ ↦ hasDerivAt_logTwoCosh x)
    rw [eq_div_iff (sub_pos.mpr hlt).ne'] at hc
    rw [show logTwoCosh u₁ - logTwoCosh u₂ = Real.tanh c * (u₁ - u₂) by linarith, abs_mul]
    have htanh : |Real.tanh c| ≤ 1 := by
      rw [Real.tanh_eq, abs_div, abs_of_pos (add_pos (Real.exp_pos c) (Real.exp_pos (-c))),
        div_le_one (add_pos (Real.exp_pos c) (Real.exp_pos (-c)))]
      exact abs_le.mpr ⟨by linarith [Real.exp_pos c], by linarith [Real.exp_pos (-c)]⟩
    exact mul_le_of_le_one_left (abs_nonneg _) htanh

/-- Second-order Taylor lower bound on the single-step sequential MPLE loss:
`S_t + H_t ≤ φ_t(θ) - φ_t(θ*)` for all `θStar, θ ∈ paramSpace N T k B`. -/
theorem seqMpleStep_sub_ge_score_add_hessian {N T k : ℕ} {Γ : Matrix (Fin N) (Fin N) ℝ}
    {θStar θ : ModelParam N T} {B : ℝ} (hΓ_symm : Γ.IsSymm) (hΓ_diag : ∀ i, Γ i i = 0)
    (hΓ_inf : matrixInfNorm Γ = 1) (hθStar : θStar ∈ paramSpace N T k B)
    (hθ : θ ∈ paramSpace N T k B) (z : Fin T → Fin N → Bool) (t : Fin T)
    (xPrev xCurr : Fin N → Bool) :
    scoreTerm Γ θStar θ z t xPrev xCurr + hessianLower Γ θStar θ B z t xPrev xCurr ≤
      seqMpleStep Γ θ z t xPrev xCurr - seqMpleStep Γ θStar z t xPrev xCurr := by
  rw [seqMpleStep_eq_sum_log_cosh hΓ_symm hΓ_diag θ,
    seqMpleStep_eq_sum_log_cosh hΓ_symm hΓ_diag θStar, scoreTerm, hessianLower, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have htay := logTwoCosh_taylor_lower (abs_siteLocalField_le hΓ_inf hθStar z t xPrev xCurr i)
    (abs_siteLocalField_le hΓ_inf hθ z t xPrev xCurr i)
  rw [siteLocalField_sub Γ θ θStar z t xPrev xCurr i]; dsimp only [logTwoCosh] at htay; linarith

/-- Second-order Taylor lower bound summed over the full trajectory:
`∑_t S_t + ∑_t H_t ≤ φ(θ) - φ(θ*)` for all `θStar, θ ∈ paramSpace N T k B`. -/
theorem seqMpleObj_sub_ge_sum_score_add_hessian {N T k : ℕ} {Γ : Matrix (Fin N) (Fin N) ℝ}
    {θStar θ : ModelParam N T} {B : ℝ} (hΓ_symm : Γ.IsSymm) (hΓ_diag : ∀ i, Γ i i = 0)
    (hΓ_inf : matrixInfNorm Γ = 1) (hθStar : θStar ∈ paramSpace N T k B)
    (hθ : θ ∈ paramSpace N T k B) (z : Fin T → Fin N → Bool) (x0 : Fin N → Bool)
    (x : Fin T → Fin N → Bool) :
    (∑ t : Fin T, scoreTerm Γ θStar θ z t (prevState x0 x t) (x t)) +
        (∑ t : Fin T, hessianLower Γ θStar θ B z t (prevState x0 x t) (x t)) ≤
      seqMpleObj Γ θ z x0 x - seqMpleObj Γ θStar z x0 x := by
  rw [seqMpleObj, seqMpleObj, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun t _ ↦
    seqMpleStep_sub_ge_score_add_hessian hΓ_symm hΓ_diag hΓ_inf hθStar hθ z t
      (prevState x0 x t) (x t)

/-- Global Lipschitz bound for the sequential MPLE objective `seqMpleObj`:
`|φ(θ₁) - φ(θ₂)| ≤ 2 (‖A₁ - A₂‖₁ + N T (|β₁ - β₂| + |ξ₁ - ξ₂| + |η₁ - η₂|))`. -/
theorem lipschitz_seqMpleObj {N T : ℕ} {Γ : Matrix (Fin N) (Fin N) ℝ} (hΓ_symm : Γ.IsSymm)
    (hΓ_diag : ∀ i, Γ i i = 0) (hΓ_inf : matrixInfNorm Γ = 1) (θ₁ θ₂ : ModelParam N T)
    (z : Fin T → Fin N → Bool) (x0 : Fin N → Bool) (x : Fin T → Fin N → Bool) :
    |seqMpleObj Γ θ₁ z x0 x - seqMpleObj Γ θ₂ z x0 x| ≤
      2 * (matrixL1Norm (θ₁.latents - θ₂.latents) +
        (N : ℝ) * (T : ℝ) * (|θ₁.beta - θ₂.beta| + |θ₁.xi - θ₂.xi| + |θ₁.eta - θ₂.eta|)) := by
  rw [seqMpleObj, seqMpleObj, ← Finset.sum_sub_distrib]
  calc |∑ t : Fin T, (seqMpleStep Γ θ₁ z t (prevState x0 x t) (x t) -
          seqMpleStep Γ θ₂ z t (prevState x0 x t) (x t))|
      ≤ ∑ t : Fin T, ∑ i : Fin N, (2 * (|θ₁.latents i t - θ₂.latents i t| +
          |θ₁.beta - θ₂.beta| + |θ₁.xi - θ₂.xi| + |θ₁.eta - θ₂.eta|)) :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ ↦ by
          rw [seqMpleStep_eq_sum_log_cosh hΓ_symm hΓ_diag θ₁,
            seqMpleStep_eq_sum_log_cosh hΓ_symm hΓ_diag θ₂, ← Finset.sum_sub_distrib]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
          set u₁ := siteLocalField Γ θ₁ z t (prevState x0 x t) (x t) i
          set u₂ := siteLocalField Γ θ₂ z t (prevState x0 x t) (x t) i
          set s := isingSpin (x t i)
          have hstep : |(logTwoCosh u₁ - s * u₁) - (logTwoCosh u₂ - s * u₂)| ≤ 2 * |u₁ - u₂| := by
            rw [show (logTwoCosh u₁ - s * u₁) - (logTwoCosh u₂ - s * u₂) =
              (logTwoCosh u₁ - logTwoCosh u₂) - s * (u₁ - u₂) by ring]
            have h1 := abs_sub (logTwoCosh u₁ - logTwoCosh u₂) (s * (u₁ - u₂))
            rw [abs_mul, abs_isingSpin, one_mul] at h1; linarith [abs_logTwoCosh_sub_le u₁ u₂]
          have hfield : |u₁ - u₂| ≤ |θ₁.latents i t - θ₂.latents i t| + |θ₁.beta - θ₂.beta| +
              |θ₁.xi - θ₂.xi| + |θ₁.eta - θ₂.eta| := by
            rw [← siteLocalField_sub Γ θ₁ θ₂ z t (prevState x0 x t) (x t) i]
            simpa only [ModelParam.sub_latents, ModelParam.sub_beta, ModelParam.sub_xi,
              ModelParam.sub_eta, Matrix.sub_apply] using
              abs_siteLocalField_le_sum_abs hΓ_inf (θ₁.sub θ₂) z t (prevState x0 x t) (x t) i
          dsimp only [logTwoCosh] at hstep; linarith)
    _ = 2 * (matrixL1Norm (θ₁.latents - θ₂.latents) +
          (N : ℝ) * (T : ℝ) * (|θ₁.beta - θ₂.beta| + |θ₁.xi - θ₂.xi| + |θ₁.eta - θ₂.eta|)) := by
        simp_rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        rw [Finset.sum_comm]; simp only [matrixL1Norm, Matrix.sub_apply]; ring

/-- Triangle inequality for the weighted Euclidean parameter metric `√(starredNormSq θ₁ θ₂)`. -/
theorem sqrt_starredNormSq_triangle {N T : ℕ} (θ₁ θ₂ θ₃ : ModelParam N T) :
    Real.sqrt (starredNormSq θ₁ θ₃) ≤
      Real.sqrt (starredNormSq θ₁ θ₂) + Real.sqrt (starredNormSq θ₂ θ₃) := by
  let u := θ₁.sub θ₂; let v := θ₂.sub θ₃
  let a := starredNormSq θ₁ θ₂; let c := starredNormSq θ₂ θ₃
  let b := (∑ i : Fin N, ∑ t : Fin T, u.latents i t * v.latents i t) / ((N : ℝ) * (T : ℝ)) +
    u.beta * v.beta + u.xi * v.xi + u.eta * v.eta
  have ha := starredNormSq_nonneg θ₁ θ₂; have hc := starredNormSq_nonneg θ₂ θ₃
  have hquad (lam : ℝ) : 0 ≤ a + 2 * lam * b + lam ^ 2 * c := by
    have hnn : 0 ≤ (∑ i : Fin N, ∑ t : Fin T, (u.latents i t + lam * v.latents i t) ^ 2) /
          ((N : ℝ) * (T : ℝ)) + (u.beta + lam * v.beta) ^ 2 + (u.xi + lam * v.xi) ^ 2 +
        (u.eta + lam * v.eta) ^ 2 := by positivity
    have hexp : ∑ i : Fin N, ∑ t : Fin T, (u.latents i t + lam * v.latents i t) ^ 2 =
        matrixFrobSq u.latents + 2 * lam * (∑ i : Fin N, ∑ t : Fin T, u.latents i t * v.latents i t)
          + lam ^ 2 * matrixFrobSq v.latents := by
      simp only [matrixFrobSq, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have hrew : (matrixFrobSq u.latents +
          2 * lam * (∑ i : Fin N, ∑ t : Fin T, u.latents i t * v.latents i t) +
          lam ^ 2 * matrixFrobSq v.latents) / ((N : ℝ) * (T : ℝ)) + (u.beta + lam * v.beta) ^ 2 +
        (u.xi + lam * v.xi) ^ 2 + (u.eta + lam * v.eta) ^ 2 = a + 2 * lam * b + lam ^ 2 * c := by
      simp only [a, b, c, starredNormSq, u, v, ModelParam.sub_latents, ModelParam.sub_beta,
        ModelParam.sub_xi, ModelParam.sub_eta]; ring
    linarith [hexp ▸ hnn]
  have hcs : b ≤ Real.sqrt (a * c) := by
    have hsq : b ^ 2 ≤ a * c := by
      rcases hc.eq_or_lt with hc0 | hc_pos
      · have hc0' : c = 0 := hc0.symm
        rw [hc0', mul_zero]; by_contra hpos; push Not at hpos
        have hbne : b ≠ 0 := fun hb0 ↦ by rw [hb0] at hpos; norm_num at hpos
        have hbad := hquad (-(a + 1) / (2 * b))
        rw [hc0', mul_zero, add_zero,
          show 2 * (-(a + 1) / (2 * b)) * b = -(a + 1) by field_simp [hbne]] at hbad; linarith
      · have hmin := hquad (-b / c)
        rw [show a + 2 * (-b / c) * b + (-b / c) ^ 2 * c = a - b ^ 2 / c by
          field_simp [hc_pos.ne']; ring, sub_nonneg, div_le_iff₀ hc_pos] at hmin; linarith
    exact (le_abs_self b).trans (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq)
  have hsum : starredNormSq θ₁ θ₃ = a + 2 * b + c := by
    have hmat : matrixFrobSq (θ₁.latents - θ₃.latents) = matrixFrobSq u.latents +
        2 * (∑ i : Fin N, ∑ t : Fin T, u.latents i t * v.latents i t) + matrixFrobSq v.latents := by
      simp only [matrixFrobSq, Finset.mul_sum, ← Finset.sum_add_distrib, u, v,
        ModelParam.sub_latents, Matrix.sub_apply]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    simp only [starredNormSq, hmat, a, b, c, u, v, ModelParam.sub_latents, ModelParam.sub_beta,
      ModelParam.sub_xi, ModelParam.sub_eta]; ring
  rw [← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg c))]
  refine Real.sqrt_le_sqrt ?_
  rw [hsum, add_sq, Real.sq_sqrt ha, Real.sq_sqrt hc, mul_assoc (2 : ℝ), ← Real.sqrt_mul ha c]
  linarith

/-- Triangle inequality for the deterministic parameter metric `√(detDistPair Γ θ₁ θ₂)`. -/
theorem sqrt_detDistPair_triangle {N T : ℕ} (Γ : Matrix (Fin N) (Fin N) ℝ)
    (θ₁ θ₂ θ₃ : ModelParam N T) :
    Real.sqrt (detDistPair Γ θ₁ θ₃) ≤
      Real.sqrt (detDistPair Γ θ₁ θ₂) + Real.sqrt (detDistPair Γ θ₂ θ₃) := by
  have hfac : 0 ≤ (T : ℝ) * matrixFrobSq Γ := mul_nonneg (Nat.cast_nonneg T) (matrixFrobSq_nonneg Γ)
  simp only [detDistPair, Real.sqrt_mul hfac, ← mul_add]
  exact mul_le_mul_of_nonneg_left (sqrt_starredNormSq_triangle θ₁ θ₂ θ₃) (Real.sqrt_nonneg _)
end CoreLemmas

/-! ### 4. Concrete intended-domain non-vacuity witness -/
section NonVacuityWitness

/-- Concrete non-vacuity witness on a genuinely interacting `N = 3, T = 3` sequential Ising model
(`k = 1, B = 1, c_exc = 4`, nonzero symmetric coupling `Γ`, nonzero rank-1 latents `A*`,
`β* = 1/2`, `ξ* = 1/2`, `η* = 1/4`, and full-rank `±1` intervention matrix
`Z = [[-1, 1, 1], [1, -1, 1], [1, 1, -1]]`) simultaneously satisfying Assumptions 1–3, Dobrushin
uniqueness at every step, and `|η*| + |ξ*| < 1`. -/
theorem exists_nontrivial_model_witness :
    ∃ (Γ : Matrix (Fin 3) (Fin 3) ℝ) (θStar : ModelParam 3 3) (z : Fin 3 → Fin 3 → Bool),
      θStar.latents ≠ 0 ∧ θStar.beta ≠ 0 ∧ θStar.xi ≠ 0 ∧ θStar.eta ≠ 0 ∧
      0 < matrixFrobSq Γ ∧ HasLowRankLatent 1 θStar ∧ HasBoundedInteraction Γ θStar 1 ∧
      HasExcitableInterventions 1 1 4 θStar z ∧
      (∀ (t : Fin 3) (xPrev : Fin 3 → Bool),
        SatisfiesDobrushinUniqueness (stepProb Γ θStar z t xPrev)) ∧
      |θStar.eta| + |θStar.xi| < 1 := by
  let Γ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦ if i = j then 0 else (1 / 2 : ℝ)
  let θStar : ModelParam 3 3 :=
    ⟨Matrix.of fun i _ ↦ if i = (0 : Fin 3) then (1 / 2 : ℝ) else 0, 1 / 2, 1 / 2, 1 / 4⟩
  let z : Fin 3 → Fin 3 → Bool := fun t i ↦ decide (i ≠ t)
  have hΓ_symm : Γ.IsSymm := by
    ext i j; simp only [Matrix.transpose_apply, Γ, Matrix.of_apply, eq_comm]
  have hΓ_diag : ∀ i : Fin 3, Γ i i = 0 := fun i ↦ by simp [Γ]
  have hΓ_row (i : Fin 3) : ∑ j : Fin 3, |Γ i j| = 1 := by
    fin_cases i <;> simp [Fin.sum_univ_three, Γ] <;> norm_num
  have hΓ_inf : matrixInfNorm Γ = 1 := by
    simp only [matrixInfNorm, Nat.zero_lt_succ, ↓reduceDIte]
    exact le_antisymm (Finset.sup'_le _ _ fun i _ ↦ (hΓ_row i).le)
      ((hΓ_row 0).symm.le.trans (Finset.le_sup' (fun i : Fin 3 ↦ ∑ j, |Γ i j|) (Finset.mem_univ 0)))
  have hA_ne : θStar.latents ≠ 0 := fun h ↦ by
    have h0 := congrFun (congrFun h 0) 0; simp [θStar] at h0
  have hLow : HasLowRankLatent 1 θStar := (hasLowRankLatent_iff_exists_factorization θStar).mpr
    ⟨Matrix.of fun i _ ↦ if i = (0 : Fin 3) then (1 / 2 : ℝ) else 0,
      Matrix.of fun _ _ ↦ (1 : ℝ), by ext i t; simp [θStar, Matrix.mul_apply]⟩
  have hBound : HasBoundedInteraction Γ θStar 1 :=
    ⟨hΓ_symm, hΓ_diag, hΓ_inf, le_rfl, by simp [θStar]; norm_num,
      fun i t ↦ by fin_cases i <;> simp [θStar]; norm_num,
      by simp [θStar]; norm_num, by simp [θStar]; norm_num⟩
  have hExc : HasExcitableInterventions 1 1 4 θStar z := by
    intro θ hθ
    set Δ := θ.latents - θStar.latents; set γ := θ.beta - θStar.beta
    set Z := intervMatrix z; set M := Δ + γ • Z
    have hrank_le : Δ.rank ≤ 2 := by
      have hsub_rng : LinearMap.range Δ.mulVecLin ≤
          LinearMap.range θ.latents.mulVecLin ⊔ LinearMap.range θStar.latents.mulVecLin := by
        rintro y ⟨w, rfl⟩
        rw [show Δ.mulVecLin = θ.latents.mulVecLin - θStar.latents.mulVecLin by ext v i; simp [Δ],
          LinearMap.sub_apply]
        exact Submodule.sub_mem _ (Submodule.mem_sup_left ⟨w, rfl⟩)
          (Submodule.mem_sup_right ⟨w, rfl⟩)
      rw [Matrix.rank]
      exact ((Submodule.finrank_mono hsub_rng).trans
        (Submodule.finrank_add_le_finrank_add_finrank _ _)).trans (Nat.add_le_add hθ.2.2.2.2 hLow)
    have hker_ne : LinearMap.ker Δ.mulVecLin ≠ ⊥ := fun hbot ↦ by
      have hrn := LinearMap.finrank_range_add_finrank_ker Δ.mulVecLin
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, hbot, finrank_bot,
        ← Matrix.rank] at hrn; omega
    obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
    have hΔv : Δ *ᵥ v = 0 := by simpa [LinearMap.mem_ker, Matrix.mulVecLin_apply] using hv_mem
    set s := (v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2
    have hs_pos : 0 < s := by
      have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 ∨ v 2 ≠ 0 := by
        by_contra hall; push Not at hall
        exact hv_ne (funext fun j ↦ by fin_cases j <;> simp [hall])
      rcases hne with h0 | h1 | h2 <;> nlinarith
        [sq_pos_of_ne_zero (by assumption), sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
    have hMv_le : ∑ i : Fin 3, ((M *ᵥ v) i) ^ 2 ≤ matrixFrobSq M * s := by
      rw [matrixFrobSq, Finset.sum_mul]; refine Finset.sum_le_sum fun i _ ↦ ?_
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, s]
      nlinarith [sq_nonneg (M i 0 * v 1 - M i 1 * v 0), sq_nonneg (M i 0 * v 2 - M i 2 * v 0),
        sq_nonneg (M i 1 * v 2 - M i 2 * v 1)]
    have hMv_ge : γ ^ 2 * s ≤ ∑ i : Fin 3, ((M *ᵥ v) i) ^ 2 := by
      rw [show M *ᵥ v = γ • (Z *ᵥ v) by simp [M, Matrix.add_mulVec, hΔv, Matrix.smul_mulVec],
        Fin.sum_univ_three]
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Z,
        intervMatrix_apply, z]
      norm_num [isingSpin_true, isingSpin_false]
      nlinarith [sq_nonneg γ, sq_nonneg (v 0 - v 1), sq_nonneg (v 0 - v 2), sq_nonneg (v 1 - v 2),
        show (γ * (-v 0 + v 1 + v 2)) ^ 2 + (γ * (v 0 + -v 1 + v 2)) ^ 2 +
            (γ * (v 0 + v 1 + -v 2)) ^ 2 = γ ^ 2 * (s + (v 0 - v 1) ^ 2 + (v 0 - v 2) ^ 2 +
              (v 1 - v 2) ^ 2) by dsimp only [s]; ring]
    have hγ_le : γ ^ 2 ≤ matrixFrobSq M := le_of_mul_le_mul_right (hMv_ge.trans hMv_le) hs_pos
    have hΔ_le : matrixFrobSq Δ ≤ 2 * matrixFrobSq M + 18 * γ ^ 2 := by
      have hpt (i t : Fin 3) : (Δ i t) ^ 2 ≤ 2 * (M i t) ^ 2 + 2 * γ ^ 2 := by
        have hM_eq : M i t = Δ i t + γ * Z i t := by simp [M]
        have hZsq : (Z i t) ^ 2 = 1 := by simp [Z, intervMatrix_apply]
        nlinarith [sq_nonneg (M i t + γ * Z i t),
          show 2 * (M i t) ^ 2 + 2 * (γ * Z i t) ^ 2 - (Δ i t) ^ 2 = (M i t + γ * Z i t) ^ 2 by
            rw [hM_eq]; ring, show (γ * Z i t) ^ 2 = γ ^ 2 by rw [mul_pow, hZsq, mul_one]]
      calc matrixFrobSq Δ
          ≤ ∑ i : Fin 3, ∑ t : Fin 3, (2 * (M i t) ^ 2 + 2 * γ ^ 2) :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun t _ ↦ hpt i t
        _ = 2 * matrixFrobSq M + 18 * γ ^ 2 := by
            simp only [matrixFrobSq, Finset.sum_add_distrib, ← Finset.mul_sum,
              Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hexp4 : (29 : ℝ) ≤ Real.exp 4 := by
      have h2 : (4 / 3 : ℝ) ^ 12 ≤ (Real.exp (1 / 3)) ^ 12 := by
        gcongr; linarith [Real.add_one_le_exp (1 / 3 : ℝ)]
      rw [← Real.exp_nat_mul] at h2
      linarith [show (29 : ℝ) ≤ (4 / 3 : ℝ) ^ 12 by norm_num,
        show (12 : ℕ) * (1 / 3 : ℝ) = 4 by norm_num]
    have hsum_le : matrixFrobSq Δ + (3 : ℝ) * (3 : ℝ) * γ ^ 2 ≤ 29 * matrixFrobSq M := by linarith
    have h29 : matrixFrobSq Δ + (3 : ℝ) * (3 : ℝ) * γ ^ 2 ≤ Real.exp 4 * matrixFrobSq M :=
      hsum_le.trans (mul_le_mul_of_nonneg_right hexp4 (matrixFrobSq_nonneg M))
    rw [show (-4 * 1 : ℝ) = -4 by ring, Real.exp_neg]
    exact (inv_mul_le_iff₀ (Real.exp_pos 4)).mpr h29
  exact ⟨Γ, θStar, z, hA_ne, by simp [θStar], by simp [θStar], by simp [θStar],
    frobSq_pos_of_infNorm_eq_one hΓ_inf, hLow, hBound, hExc,
    fun t xPrev ↦ satisfiesDobrushinUniqueness_stepProb hBound z t xPrev, by simp [θStar]; norm_num⟩
end NonVacuityWitness

end Papers.arxiv_2607_14940
