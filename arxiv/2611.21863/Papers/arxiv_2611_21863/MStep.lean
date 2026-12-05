module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sie Hendrata Dharmawan (Hendrata Dharmawan) and Peter Chin, "When Is Membership Graded?
Identifiability and Resolution Limits of a Graded Gaussian Mixture Model", arXiv:2611.21863 (v1),
https://arxiv.org/abs/2611.21863. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Matrix.PosDef

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# M-step of the Graded Gaussian Mixture EM Initializer

Formalizes Subsection F.2 (`\label{app:mstep}`, arXiv:2611.21863v1) on the two-type graded
Gaussian mixture EM M-step objective over finite node grids `p : Fin M → ℝ` and observations
`x : Fin N → ℝ` with posterior weights `γ : Fin N → Fin M → ℝ`.

## Main declarations

* `Papers.arxiv_2611_21863.mstepQ`: Expected complete-data log-likelihood `Q(μ, σ²)`.
* `Papers.arxiv_2611_21863.mstepQ_eq_nodeSums`: Reduction of `Q` to sufficient node sums.
* `Papers.arxiv_2611_21863.mstepA_posDef`, `Papers.arxiv_2611_21863.mstepQ_lt_mstepMuStar`:
  Mean-block concavity, positive definiteness, and unique global maximization (`prop:mstep-mu`).
* `Papers.arxiv_2611_21863.hasFDerivAt_mstepQ_sigma`, `Papers.arxiv_2611_21863.wls_weights_forced`:
  Variance-block score and uniqueness of `ψ(V) ∝ V⁻²` weights (`prop:mstep-sigma`).
* `concaveVarianceSet`, `strictConcaveOn_mstepQ_sigma`:
  Exact Hessian and local concavity set `{σ² | 0 < σ² ∧ V_m < 2 ē_m}` (`prop:mstep-concave`).
* `Papers.arxiv_2611_21863.fisherInfo`, `Papers.arxiv_2611_21863.fisherUpdate`,
  `Papers.arxiv_2611_21863.fisherUpdate_local_linear_convergence`: Fisher scoring equivalence,
  ascent direction, Jacobian `I⁻¹ R`, and local linear convergence (`prop:mstep-fisher`).

## Source correspondence

* `sections/appendix.tex`, Subsection F.2 (`\label{app:mstep}`),
  `prop:mstep-mu`, `prop:mstep-sigma`, `prop:mstep-concave`, and `prop:mstep-fisher`.
-/

@[expose] public section

open scoped ENNReal NNReal Matrix

namespace Papers.arxiv_2611_21863

noncomputable section

section Basics

variable {N M : ℕ}

/-- Membership basis vector `u^(m) = (p_m, 1 - p_m)` at node `m`. -/
def uVec (p : Fin M → ℝ) (m : Fin M) : Fin 2 → ℝ := ![p m, 1 - p m]

/-- Variance basis vector `q^(m) = (p_m^2, (1 - p_m)^2)` at node `m`. -/
def qVec (p : Fin M → ℝ) (m : Fin M) : Fin 2 → ℝ := ![(p m) ^ 2, (1 - p m) ^ 2]

/-- Node variance `V_m = q^(m)ᵀ σ²` at node `m` and component variance vector `σ2`. -/
def nodeVar (p : Fin M → ℝ) (m : Fin M) (σ2 : Fin 2 → ℝ) : ℝ :=
  dotProduct (qVec p m) σ2

/-- Total posterior weight `g_m = ∑ i, γ i m` at node `m`. -/
def nodeG (γ : Fin N → Fin M → ℝ) (m : Fin M) : ℝ := ∑ i, γ i m

/-- First-moment weighted observation sum `h_m = ∑ i, γ i m * x i` at node `m`. -/
def nodeH (γ : Fin N → Fin M → ℝ) (x : Fin N → ℝ) (m : Fin M) : ℝ :=
  ∑ i, γ i m * x i

/-- Second-moment weighted observation sum `ρ_m = ∑ i, γ i m * (x i)^2` at node `m`. -/
def nodeRho (γ : Fin N → Fin M → ℝ) (x : Fin N → ℝ) (m : Fin M) : ℝ :=
  ∑ i, γ i m * (x i) ^ 2

/-- Posterior-weighted sum of squared residuals `d_m(μ) = ∑ i, γ i m * (x i - u^(m)ᵀ μ)^2`. -/
def nodeResSum (γ : Fin N → Fin M → ℝ) (x : Fin N → ℝ) (p : Fin M → ℝ) (m : Fin M)
    (μ : Fin 2 → ℝ) : ℝ :=
  ∑ i, γ i m * (x i - dotProduct (uVec p m) μ) ^ 2

/-- Posterior-weighted mean squared residual `ē_m = d_m(μ) / g_m` at node `m`. -/
def nodeMeanSqRes (γ : Fin N → Fin M → ℝ) (x : Fin N → ℝ) (p : Fin M → ℝ) (m : Fin M)
    (μ : Fin 2 → ℝ) : ℝ :=
  nodeResSum γ x p m μ / nodeG γ m

/-- Expected complete-data log-likelihood objective `Q(μ, σ²)` up to additive constants. -/
def mstepQ (γ : Fin N → Fin M → ℝ) (x : Fin N → ℝ) (p : Fin M → ℝ)
    (μ σ2 : Fin 2 → ℝ) : ℝ :=
  -(1 / 2 : ℝ) * ∑ i, ∑ m, γ i m *
    (Real.log (nodeVar p m σ2) + (x i - dotProduct (uVec p m) μ) ^ 2 / nodeVar p m σ2)

/-- Continuous linear functional `w ↦ dotProduct v w` on `Fin 2 → ℝ`. -/
def dotProductCLM (v : Fin 2 → ℝ) : (Fin 2 → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => dotProduct v w
      map_add' := fun w₁ w₂ => dotProduct_add v w₁ w₂
      map_smul' := fun c w => by simp [dotProduct_smul] }

@[simp] lemma dotProductCLM_apply (v w : Fin 2 → ℝ) : dotProductCLM v w = dotProduct v w := rfl
@[simp] lemma uVec_zero (p : Fin M → ℝ) (m : Fin M) : uVec p m 0 = p m := rfl
@[simp] lemma uVec_one (p : Fin M → ℝ) (m : Fin M) : uVec p m 1 = 1 - p m := rfl
@[simp] lemma qVec_zero (p : Fin M → ℝ) (m : Fin M) : qVec p m 0 = (p m) ^ 2 := rfl
@[simp] lemma qVec_one (p : Fin M → ℝ) (m : Fin M) : qVec p m 1 = (1 - p m) ^ 2 := rfl

lemma nodeVar_eq (p : Fin M → ℝ) (m : Fin M) (σ2 : Fin 2 → ℝ) :
    nodeVar p m σ2 = (p m) ^ 2 * σ2 0 + (1 - p m) ^ 2 * σ2 1 := by
  simp [nodeVar, dotProduct, Fin.sum_univ_two]

lemma nodeVar_pos {p : Fin M → ℝ} {σ2 : Fin 2 → ℝ} (hσ : ∀ k, 0 < σ2 k) (m : Fin M) :
    0 < nodeVar p m σ2 := by
  rw [nodeVar_eq]
  by_cases hp : p m = 0
  · rw [hp]; norm_num; exact hσ 1
  · have h0 : 0 < (p m) ^ 2 * σ2 0 := mul_pos (sq_pos_of_ne_zero hp) (hσ 0)
    have h1 : 0 ≤ (1 - p m) ^ 2 * σ2 1 := mul_nonneg (sq_nonneg _) (hσ 1).le
    linarith

lemma nodeG_pos {γ : Fin N → Fin M → ℝ} (hN : 0 < N) (hγ : ∀ i m, 0 < γ i m) (m : Fin M) :
    0 < nodeG γ m := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  exact Finset.sum_pos (fun i _ => hγ i m) Finset.univ_nonempty

lemma nodeG_nonneg {γ : Fin N → Fin M → ℝ} (hγ : ∀ i m, 0 ≤ γ i m) (m : Fin M) :
    0 ≤ nodeG γ m :=
  Finset.sum_nonneg fun i _ => hγ i m

lemma nodeResSum_nonneg {γ : Fin N → Fin M → ℝ} (hγ : ∀ i m, 0 ≤ γ i m)
    (x : Fin N → ℝ) (p : Fin M → ℝ) (m : Fin M) (μ : Fin 2 → ℝ) :
    0 ≤ nodeResSum γ x p m μ :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hγ i m) (sq_nonneg _)

lemma nodeMeanSqRes_nonneg {γ : Fin N → Fin M → ℝ} (hγ : ∀ i m, 0 ≤ γ i m)
    (x : Fin N → ℝ) (p : Fin M → ℝ) (m : Fin M) (μ : Fin 2 → ℝ) :
    0 ≤ nodeMeanSqRes γ x p m μ :=
  div_nonneg (nodeResSum_nonneg hγ x p m μ) (nodeG_nonneg hγ m)

/-- Expansion of the residual sum `d_m(μ)` in terms of `nodeRho`, `nodeH`, and `nodeG`. -/
lemma nodeResSum_eq_nodeSums (γ : Fin N → Fin M → ℝ) (x : Fin N → ℝ) (p : Fin M → ℝ)
    (m : Fin M) (μ : Fin 2 → ℝ) :
    nodeResSum γ x p m μ = nodeRho γ x m - 2 * dotProduct (uVec p m) μ * nodeH γ x m +
      nodeG γ m * (dotProduct (uVec p m) μ) ^ 2 := by
  simp only [nodeResSum, nodeRho, nodeH, nodeG]
  have hexp : ∀ i : Fin N, γ i m * (x i - dotProduct (uVec p m) μ) ^ 2 =
      γ i m * (x i) ^ 2 - 2 * dotProduct (uVec p m) μ * (γ i m * x i) +
        γ i m * (dotProduct (uVec p m) μ) ^ 2 := fun i => by ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]

/-- Reduction of `mstepQ` to node sums `nodeG` and `nodeResSum`. -/
lemma mstepQ_eq_sum_nodeResSum (γ : Fin N → Fin M → ℝ) (x : Fin N → ℝ) (p : Fin M → ℝ)
    (μ σ2 : Fin 2 → ℝ) :
    mstepQ γ x p μ σ2 = -(1 / 2 : ℝ) * ∑ m, (nodeG γ m * Real.log (nodeVar p m σ2) +
      nodeResSum γ x p m μ / nodeVar p m σ2) := by
  rw [mstepQ, Finset.sum_comm]; congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  have hterm : ∀ i : Fin N, γ i m * (Real.log (nodeVar p m σ2) +
      (x i - dotProduct (uVec p m) μ) ^ 2 / nodeVar p m σ2) =
      γ i m * Real.log (nodeVar p m σ2) +
        (γ i m * (x i - dotProduct (uVec p m) μ) ^ 2) / nodeVar p m σ2 := fun i => by ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div]; rfl

/-- Reduction of `mstepQ` to the sufficient node sums `nodeG`, `nodeH`, and `nodeRho`. -/
theorem mstepQ_eq_nodeSums (γ : Fin N → Fin M → ℝ) (x : Fin N → ℝ) (p : Fin M → ℝ)
    (μ σ2 : Fin 2 → ℝ) :
    mstepQ γ x p μ σ2 = -(1 / 2 : ℝ) * ∑ m, (nodeG γ m * Real.log (nodeVar p m σ2) +
      (nodeRho γ x m - 2 * dotProduct (uVec p m) μ * nodeH γ x m +
        nodeG γ m * (dotProduct (uVec p m) μ) ^ 2) / nodeVar p m σ2) := by
  rw [mstepQ_eq_sum_nodeResSum]; congr 1
  exact Finset.sum_congr rfl fun m _ => by rw [nodeResSum_eq_nodeSums]

end Basics

section Helpers

private lemma mulVec_vecMulVec {n : Type*} [Fintype n] (u v z : n → ℝ) :
    Matrix.vecMulVec u v *ᵥ z = (dotProduct v z) • u := by
  ext i; simp [Matrix.mulVec, Matrix.vecMulVec, dotProduct, Finset.mul_sum, mul_left_comm, mul_comm]

private lemma sum_smul_vecMulVec_isHermitian {M : ℕ} (c : Fin M → ℝ) (v : Fin M → Fin 2 → ℝ) :
    (∑ m, c m • Matrix.vecMulVec (v m) (v m)).IsHermitian := by
  ext i j; simp [Matrix.sum_apply, Matrix.vecMulVec, mul_comm]

private lemma dotProduct_sum_smul_vecMulVec {M : ℕ} (c : Fin M → ℝ) (v : Fin M → Fin 2 → ℝ)
    (z : Fin 2 → ℝ) :
    dotProduct z ((∑ m, c m • Matrix.vecMulVec (v m) (v m)) *ᵥ z) =
      ∑ m, c m * (dotProduct (v m) z) ^ 2 := by
  simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, mulVec_vecMulVec, dotProduct_sum,
    dotProduct_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun m _ => by rw [dotProduct_comm z (v m), sq]

private lemma sum_smul_vecMulVec_posSemidef {M : ℕ} {c : Fin M → ℝ} (hc : ∀ m, 0 ≤ c m)
    (v : Fin M → Fin 2 → ℝ) :
    (∑ m, c m • Matrix.vecMulVec (v m) (v m)).PosSemidef := by
  refine ⟨sum_smul_vecMulVec_isHermitian c v, fun z => ?_⟩
  have hz : (z.sum fun i xi => z.sum fun j xj =>
      star xi * (∑ m, c m • Matrix.vecMulVec (v m) (v m)) i j * xj) =
      dotProduct (⇑z) ((∑ m, c m • Matrix.vecMulVec (v m) (v m)) *ᵥ (⇑z)) := by
    rw [Finsupp.sum_fintype _ _ (fun _ => by simp),
      Finset.sum_congr rfl fun i _ => Finsupp.sum_fintype _ _ (fun _ => by simp)]
    simp [dotProduct, Matrix.mulVec]; ring
  rw [hz, dotProduct_sum_smul_vecMulVec]
  exact Finset.sum_nonneg fun m _ => mul_nonneg (hc m) (sq_nonneg _)

private lemma dotProduct_eq_zero_of_span_eq_top {M : ℕ} {v : Fin M → Fin 2 → ℝ}
    (hspan : Submodule.span ℝ (Set.range v) = ⊤) {z : Fin 2 → ℝ}
    (hz : ∀ m, dotProduct (v m) z = 0) : z = 0 := by
  let L : (Fin 2 → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun w => dotProduct w z
      map_add' := fun w₁ w₂ => add_dotProduct w₁ w₂ z
      map_smul' := fun c w => by simp [smul_dotProduct] }
  have hker : Submodule.span ℝ (Set.range v) ≤ LinearMap.ker L := by
    rw [Submodule.span_le]; rintro w ⟨m, rfl⟩; exact hz m
  rw [hspan, top_le_iff] at hker
  have hzz : dotProduct z z = 0 := LinearMap.mem_ker.mp (hker.symm ▸ Submodule.mem_top)
  ext k
  have hsum : (z 0) ^ 2 + (z 1) ^ 2 = 0 := by simpa [dotProduct, Fin.sum_univ_two, sq] using hzz
  have hk0 : 0 ≤ (z 0) ^ 2 := sq_nonneg _
  have hk1 : 0 ≤ (z 1) ^ 2 := sq_nonneg _
  fin_cases k <;> dsimp <;> nlinarith

private lemma sum_smul_vecMulVec_posDef {M : ℕ} {c : Fin M → ℝ} (hc : ∀ m, 0 < c m)
    {v : Fin M → Fin 2 → ℝ} (hspan : Submodule.span ℝ (Set.range v) = ⊤) :
    (∑ m, c m • Matrix.vecMulVec (v m) (v m)).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (sum_smul_vecMulVec_isHermitian c v) fun z hz => ?_
  rw [star_trivial, dotProduct_sum_smul_vecMulVec]
  have hnonneg : ∀ m ∈ (Finset.univ : Finset (Fin M)), 0 ≤ c m * (dotProduct (v m) z) ^ 2 :=
    fun m _ => mul_nonneg (hc m).le (sq_nonneg _)
  by_contra hle; push Not at hle
  have hzero : ∑ m : Fin M, c m * (dotProduct (v m) z) ^ 2 = 0 :=
    le_antisymm hle (Finset.sum_nonneg hnonneg)
  rw [Finset.sum_eq_zero_iff_of_nonneg hnonneg] at hzero
  exact hz (dotProduct_eq_zero_of_span_eq_top hspan fun m =>
    sq_eq_zero_iff.mp ((mul_eq_zero.mp (hzero m (Finset.mem_univ m))).resolve_left (hc m).ne'))

private lemma dotProduct_hermitian_symm {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.IsHermitian)
    (u v : Fin 2 → ℝ) :
    dotProduct u (A *ᵥ v) = dotProduct v (A *ᵥ u) := by
  rw [Matrix.dotProduct_mulVec]
  conv_lhs => rw [← hA.eq, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.vecMul_transpose]
  exact dotProduct_comm _ _

end Helpers

section MeanBlock

variable {N M : ℕ}

/-- Mean-block Hessian matrix `-A` negated: `A = ∑ m, (g_m / V_m) u^(m) u^(m)ᵀ`. -/
def mstepA (γ : Fin N → Fin M → ℝ) (p : Fin M → ℝ) (σ2 : Fin 2 → ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  ∑ m, (nodeG γ m / nodeVar p m σ2) • Matrix.vecMulVec (uVec p m) (uVec p m)

/-- Mean-block linear term `b = ∑ m, (h_m / V_m) u^(m)`. -/
def mstepB (γ : Fin N → Fin M → ℝ) (x : Fin N → ℝ) (p : Fin M → ℝ) (σ2 : Fin 2 → ℝ) :
    Fin 2 → ℝ :=
  ∑ m, (nodeH γ x m / nodeVar p m σ2) • uVec p m

/-- Exact mean-block update `μ⋆ = A⁻¹ b`. -/
def mstepMuStar (γ : Fin N → Fin M → ℝ) (x : Fin N → ℝ) (p : Fin M → ℝ) (σ2 : Fin 2 → ℝ) :
    Fin 2 → ℝ :=
  (mstepA γ p σ2)⁻¹ *ᵥ mstepB γ x p σ2

lemma mstepA_isHermitian (γ : Fin N → Fin M → ℝ) (p : Fin M → ℝ) (σ2 : Fin 2 → ℝ) :
    (mstepA γ p σ2).IsHermitian :=
  sum_smul_vecMulVec_isHermitian _ _

lemma dotProduct_mstepA_mulVec (γ : Fin N → Fin M → ℝ) (p : Fin M → ℝ) (σ2 z : Fin 2 → ℝ) :
    dotProduct z (mstepA γ p σ2 *ᵥ z) =
      ∑ m, (nodeG γ m / nodeVar p m σ2) * (dotProduct (uVec p m) z) ^ 2 :=
  dotProduct_sum_smul_vecMulVec _ _ z

lemma mstepA_posSemidef {γ : Fin N → Fin M → ℝ} (hγ : ∀ i m, 0 ≤ γ i m)
    (p : Fin M → ℝ) {σ2 : Fin 2 → ℝ} (hσ : ∀ k, 0 < σ2 k) :
    (mstepA γ p σ2).PosSemidef :=
  sum_smul_vecMulVec_posSemidef
    (fun m => div_nonneg (nodeG_nonneg hγ m) (nodeVar_pos hσ m).le) (uVec p)

/-- Positive definiteness of `mstepA` when weights are positive and two nodes are distinct
(`prop:mstep-mu`). -/
theorem mstepA_posDef {γ : Fin N → Fin M → ℝ} (hN : 0 < N) (hγ : ∀ i m, 0 < γ i m)
    {p : Fin M → ℝ} {σ2 : Fin 2 → ℝ} (hσ : ∀ k, 0 < σ2 k)
    (hp : ∃ m₁ m₂, p m₁ ≠ p m₂) :
    (mstepA γ p σ2).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (mstepA_isHermitian γ p σ2) fun z hz => ?_
  rw [star_trivial, dotProduct_mstepA_mulVec]
  have hnonneg : ∀ m ∈ (Finset.univ : Finset (Fin M)),
      0 ≤ (nodeG γ m / nodeVar p m σ2) * (dotProduct (uVec p m) z) ^ 2 := fun m _ =>
    mul_nonneg (div_nonneg (nodeG_pos hN hγ m).le (nodeVar_pos hσ m).le) (sq_nonneg _)
  have hpos_coeff : ∀ m : Fin M, 0 < nodeG γ m / nodeVar p m σ2 := fun m =>
    div_pos (nodeG_pos hN hγ m) (nodeVar_pos hσ m)
  obtain ⟨m₁, m₂, hm⟩ := hp
  by_cases h1 : dotProduct (uVec p m₁) z = 0
  · by_cases h2 : dotProduct (uVec p m₂) z = 0
    · exfalso
      simp only [dotProduct, Fin.sum_univ_two, uVec_zero, uVec_one] at h1 h2
      have hdiff : (p m₁ - p m₂) * (z 0 - z 1) = 0 := by linear_combination h1 - h2
      rcases mul_eq_zero.mp hdiff with hpm | hz01
      · exact hm (sub_eq_zero.mp hpm)
      · have hz0 : z 0 = 0 := by linear_combination h1 + (1 - p m₁) * hz01
        have hz1 : z 1 = 0 := by linarith
        exact hz (funext fun k => by fin_cases k <;> assumption)
    · exact Finset.sum_pos' hnonneg ⟨m₂, Finset.mem_univ m₂,
        mul_pos (hpos_coeff m₂) (sq_pos_of_ne_zero h2)⟩
  · exact Finset.sum_pos' hnonneg ⟨m₁, Finset.mem_univ m₁,
      mul_pos (hpos_coeff m₁) (sq_pos_of_ne_zero h1)⟩

lemma isUnit_mstepA_det {γ : Fin N → Fin M → ℝ} (hN : 0 < N) (hγ : ∀ i m, 0 < γ i m)
    {p : Fin M → ℝ} {σ2 : Fin 2 → ℝ} (hσ : ∀ k, 0 < σ2 k)
    (hp : ∃ m₁ m₂, p m₁ ≠ p m₂) :
    IsUnit (mstepA γ p σ2).det :=
  isUnit_iff_ne_zero.mpr (mstepA_posDef hN hγ hσ hp).det_pos.ne'

/-- Exact quadratic expansion of `μ ↦ mstepQ γ x p μ σ2` (`prop:mstep-mu`). -/
theorem mstepQ_eq_quadratic_mu (γ : Fin N → Fin M → ℝ) (x : Fin N → ℝ) (p : Fin M → ℝ)
    (μ σ2 : Fin 2 → ℝ) :
    mstepQ γ x p μ σ2 = mstepQ γ x p 0 σ2 + dotProduct (mstepB γ x p σ2) μ -
      (1 / 2 : ℝ) * dotProduct μ (mstepA γ p σ2 *ᵥ μ) := by
  rw [mstepQ_eq_nodeSums, mstepQ_eq_nodeSums, dotProduct_mstepA_mulVec]
  have hB : dotProduct (mstepB γ x p σ2) μ =
      ∑ m, (nodeH γ x m / nodeVar p m σ2) * dotProduct (uVec p m) μ := by
    simp [mstepB, sum_dotProduct, smul_dotProduct]
  rw [hB]
  simp only [dotProduct_zero, mul_zero, zero_mul, sub_zero,
    zero_pow (by decide : 2 ≠ 0), add_zero]
  simp_rw [add_div, sub_div]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_add_distrib]
  have hlin : ∑ m : Fin M, 2 * dotProduct (uVec p m) μ * nodeH γ x m / nodeVar p m σ2 =
      2 * ∑ m : Fin M, nodeH γ x m / nodeVar p m σ2 * dotProduct (uVec p m) μ := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ => by ring
  have hquad : ∑ m : Fin M, nodeG γ m * (dotProduct (uVec p m) μ) ^ 2 / nodeVar p m σ2 =
      ∑ m : Fin M, nodeG γ m / nodeVar p m σ2 * (dotProduct (uVec p m) μ) ^ 2 :=
    Finset.sum_congr rfl fun m _ => by ring
  rw [hlin, hquad]; ring

/-- Fréchet derivative of `μ ↦ mstepQ γ x p μ σ2`, equal to `b - A μ` (`prop:mstep-mu`). -/
theorem hasFDerivAt_mstepQ_mu (γ : Fin N → Fin M → ℝ) (x : Fin N → ℝ) (p : Fin M → ℝ)
    (μ σ2 : Fin 2 → ℝ) :
    HasFDerivAt (fun μ' => mstepQ γ x p μ' σ2)
      (dotProductCLM (mstepB γ x p σ2 - mstepA γ p σ2 *ᵥ μ)) μ := by
  have hfun : (fun μ' => mstepQ γ x p μ' σ2) =
      fun μ' => mstepQ γ x p 0 σ2 + dotProduct (mstepB γ x p σ2) μ' -
        (1 / 2 : ℝ) * dotProduct μ' (mstepA γ p σ2 *ᵥ μ') :=
    funext fun μ' => mstepQ_eq_quadratic_mu γ x p μ' σ2
  rw [hfun]
  let Aclm : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) := (mstepA γ p σ2).toLin'.toContinuousLinearMap
  have hquad : HasFDerivAt (fun μ' => dotProduct μ' (mstepA γ p σ2 *ᵥ μ'))
      (dotProductCLM ((2 : ℝ) • (mstepA γ p σ2 *ᵥ μ))) μ := by
    have hfn : (fun μ' : Fin 2 → ℝ => dotProduct μ' (mstepA γ p σ2 *ᵥ μ')) =
        fun μ' => ∑ k : Fin 2, μ' k * (Aclm μ') k := by ext μ'; simp [Aclm, dotProduct]
    rw [hfn]
    have hcoord : ∀ k : Fin 2, HasFDerivAt (fun μ' : Fin 2 → ℝ => μ' k * (Aclm μ') k)
        ((Aclm μ) k • ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ => ℝ) k +
          μ k • (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ => ℝ) k ∘L Aclm))
        μ := fun k => by
      have hk1 : HasFDerivAt (fun μ' : Fin 2 → ℝ => μ' k)
          (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ => ℝ) k) μ :=
        (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ => ℝ) k).hasFDerivAt
      have hk2 : HasFDerivAt (fun μ' : Fin 2 → ℝ => (Aclm μ') k)
          (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ => ℝ) k ∘L Aclm) μ :=
        ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ => ℝ) k).comp
          Aclm).hasFDerivAt
      simpa [mul_comm, add_comm] using hk1.fun_mul hk2
    refine (HasFDerivAt.fun_sum fun k (_ : k ∈ (Finset.univ : Finset (Fin 2))) =>
      hcoord k).congr_fderiv ?_
    ext v
    simp only [FunLike.coe_sum, Finset.sum_apply, add_apply, smul_apply,
      ContinuousLinearMap.proj_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
      smul_eq_mul, dotProductCLM_apply, Aclm, LinearMap.coe_toContinuousLinearMap',
      Matrix.toLin'_apply]
    have hsym := dotProduct_hermitian_symm (mstepA_isHermitian γ p σ2) μ v
    simp only [dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul] at hsym ⊢
    linarith
  have htot := ((hasFDerivAt_const (mstepQ γ x p 0 σ2) μ).add
    (dotProductCLM (mstepB γ x p σ2)).hasFDerivAt).sub (hquad.const_mul (1 / 2 : ℝ))
  refine htot.congr_fderiv ?_
  ext v
  simp only [sub_apply, add_apply, zero_apply, smul_apply, smul_eq_mul, dotProductCLM_apply,
    sub_dotProduct, smul_dotProduct]
  ring

/-- The derivative of `μ ↦ b - A μ` is the constant Hessian `-A` (`prop:mstep-mu`). -/
theorem hasFDerivAt_gradMu (γ : Fin N → Fin M → ℝ) (x : Fin N → ℝ) (p : Fin M → ℝ)
    (μ σ2 : Fin 2 → ℝ) :
    HasFDerivAt (fun μ' => mstepB γ x p σ2 - mstepA γ p σ2 *ᵥ μ')
      (-(mstepA γ p σ2).toLin'.toContinuousLinearMap) μ := by
  let Aclm : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) := (mstepA γ p σ2).toLin'.toContinuousLinearMap
  simpa [Aclm] using (hasFDerivAt_const (mstepB γ x p σ2) μ).sub Aclm.hasFDerivAt

private lemma mstepQ_jensen_diff (γ : Fin N → Fin M → ℝ) (x : Fin N → ℝ) (p : Fin M → ℝ)
    (σ2 μ₁ μ₂ : Fin 2 → ℝ) {a b : ℝ} (hab : a + b = 1) :
    mstepQ γ x p (a • μ₁ + b • μ₂) σ2 - (a * mstepQ γ x p μ₁ σ2 + b * mstepQ γ x p μ₂ σ2) =
      (1 / 2 : ℝ) * a * b * dotProduct (μ₁ - μ₂) (mstepA γ p σ2 *ᵥ (μ₁ - μ₂)) := by
  rw [mstepQ_eq_quadratic_mu γ x p (a • μ₁ + b • μ₂) σ2,
    mstepQ_eq_quadratic_mu γ x p μ₁ σ2, mstepQ_eq_quadratic_mu γ x p μ₂ σ2]
  have hsym := dotProduct_hermitian_symm (mstepA_isHermitian γ p σ2) μ₁ μ₂
  have hdot : dotProduct (mstepB γ x p σ2) (a • μ₁ + b • μ₂) =
      a * dotProduct (mstepB γ x p σ2) μ₁ + b * dotProduct (mstepB γ x p σ2) μ₂ := by
    simp [dotProduct_add, dotProduct_smul]
  have hA1 : dotProduct (a • μ₁ + b • μ₂) (mstepA γ p σ2 *ᵥ (a • μ₁ + b • μ₂)) =
      a ^ 2 * dotProduct μ₁ (mstepA γ p σ2 *ᵥ μ₁) +
        2 * a * b * dotProduct μ₁ (mstepA γ p σ2 *ᵥ μ₂) +
        b ^ 2 * dotProduct μ₂ (mstepA γ p σ2 *ᵥ μ₂) := by
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, smul_dotProduct,
      dotProduct_add, dotProduct_smul, smul_eq_mul, hsym]; ring
  have hA2 : dotProduct (μ₁ - μ₂) (mstepA γ p σ2 *ᵥ (μ₁ - μ₂)) =
      dotProduct μ₁ (mstepA γ p σ2 *ᵥ μ₁) - 2 * dotProduct μ₁ (mstepA γ p σ2 *ᵥ μ₂) +
        dotProduct μ₂ (mstepA γ p σ2 *ᵥ μ₂) := by
    simp only [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, hsym]; ring
  rw [hdot, hA1, hA2]
  linear_combination (-(mstepQ γ x p 0 σ2) - (1 / 2 : ℝ) * a * dotProduct μ₁ (mstepA γ p σ2 *ᵥ μ₁) -
    (1 / 2 : ℝ) * b * dotProduct μ₂ (mstepA γ p σ2 *ᵥ μ₂)) * hab

/-- Concavity of `μ ↦ mstepQ γ x p μ σ2` on `ℝ²` (`prop:mstep-mu`). -/
theorem concaveOn_mstepQ_mu {γ : Fin N → Fin M → ℝ} (hγ : ∀ i m, 0 ≤ γ i m)
    (x : Fin N → ℝ) (p : Fin M → ℝ) {σ2 : Fin 2 → ℝ} (hσ : ∀ k, 0 < σ2 k) :
    ConcaveOn ℝ Set.univ (fun μ => mstepQ γ x p μ σ2) := by
  refine ⟨convex_univ, fun μ₁ _ μ₂ _ a b ha hb hab => ?_⟩
  have hpos := (mstepA_posSemidef hγ p hσ).dotProduct_mulVec_nonneg (μ₁ - μ₂)
  rw [star_trivial] at hpos
  have hdiff := mstepQ_jensen_diff γ x p σ2 μ₁ μ₂ hab
  have hnonneg : 0 ≤ (1 / 2 : ℝ) * a * b * dotProduct (μ₁ - μ₂) (mstepA γ p σ2 *ᵥ (μ₁ - μ₂)) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by positivity) ha) hb) hpos
  dsimp only; rw [smul_eq_mul, smul_eq_mul]; linarith

/-- Strict concavity of `μ ↦ mstepQ γ x p μ σ2` when weights are positive and two nodes are
distinct (`prop:mstep-mu`). -/
theorem strictConcaveOn_mstepQ_mu {γ : Fin N → Fin M → ℝ} (hN : 0 < N)
    (hγ : ∀ i m, 0 < γ i m) (x : Fin N → ℝ) (p : Fin M → ℝ) {σ2 : Fin 2 → ℝ}
    (hσ : ∀ k, 0 < σ2 k) (hp : ∃ m₁ m₂, p m₁ ≠ p m₂) :
    StrictConcaveOn ℝ Set.univ (fun μ => mstepQ γ x p μ σ2) := by
  refine ⟨convex_univ, fun μ₁ _ μ₂ _ hne a b ha hb hab => ?_⟩
  have hpos := (mstepA_posDef hN hγ hσ hp).dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
  rw [star_trivial] at hpos
  have hdiff := mstepQ_jensen_diff γ x p σ2 μ₁ μ₂ hab
  have hstrict : 0 < (1 / 2 : ℝ) * a * b * dotProduct (μ₁ - μ₂) (mstepA γ p σ2 *ᵥ (μ₁ - μ₂)) :=
    mul_pos (mul_pos (mul_pos (by positivity) ha) hb) hpos
  dsimp only; rw [smul_eq_mul, smul_eq_mul]; linarith

lemma mstepA_mulVec_mstepMuStar {γ : Fin N → Fin M → ℝ} (hN : 0 < N) (hγ : ∀ i m, 0 < γ i m)
    (x : Fin N → ℝ) {p : Fin M → ℝ} {σ2 : Fin 2 → ℝ} (hσ : ∀ k, 0 < σ2 k)
    (hp : ∃ m₁ m₂, p m₁ ≠ p m₂) :
    mstepA γ p σ2 *ᵥ mstepMuStar γ x p σ2 = mstepB γ x p σ2 := by
  rw [mstepMuStar, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (isUnit_mstepA_det hN hγ hσ hp), Matrix.one_mulVec]

/-- Strict global maximality of `mstepMuStar = A⁻¹ b` for `μ ↦ mstepQ γ x p μ σ2`
(`prop:mstep-mu`). -/
theorem mstepQ_lt_mstepMuStar {γ : Fin N → Fin M → ℝ} (hN : 0 < N) (hγ : ∀ i m, 0 < γ i m)
    (x : Fin N → ℝ) {p : Fin M → ℝ} {σ2 : Fin 2 → ℝ} (hσ : ∀ k, 0 < σ2 k)
    (hp : ∃ m₁ m₂, p m₁ ≠ p m₂) {μ : Fin 2 → ℝ} (hμ : μ ≠ mstepMuStar γ x p σ2) :
    mstepQ γ x p μ σ2 < mstepQ γ x p (mstepMuStar γ x p σ2) σ2 := by
  let μstar := mstepMuStar γ x p σ2
  have hAμ : mstepA γ p σ2 *ᵥ μstar = mstepB γ x p σ2 := mstepA_mulVec_mstepMuStar hN hγ x hσ hp
  have hsym := dotProduct_hermitian_symm (mstepA_isHermitian γ p σ2) μ μstar
  have hdiff : mstepQ γ x p μstar σ2 - mstepQ γ x p μ σ2 =
      (1 / 2 : ℝ) * dotProduct (μ - μstar) (mstepA γ p σ2 *ᵥ (μ - μstar)) := by
    rw [mstepQ_eq_quadratic_mu γ x p μstar σ2, mstepQ_eq_quadratic_mu γ x p μ σ2, ← hAμ]
    simp only [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub]
    rw [dotProduct_comm (mstepA γ p σ2 *ᵥ μstar) μstar, dotProduct_comm (mstepA γ p σ2 *ᵥ μstar) μ,
      hsym]
    ring
  have hpos := (mstepA_posDef hN hγ hσ hp).dotProduct_mulVec_pos (sub_ne_zero.mpr hμ)
  rw [star_trivial] at hpos; linarith

/-- Existence and uniqueness of the global maximizer of `μ ↦ mstepQ γ x p μ σ2`
(`prop:mstep-mu`). -/
theorem existsUnique_globalMax_mstepQ_mu {γ : Fin N → Fin M → ℝ} (hN : 0 < N)
    (hγ : ∀ i m, 0 < γ i m) (x : Fin N → ℝ) {p : Fin M → ℝ} {σ2 : Fin 2 → ℝ}
    (hσ : ∀ k, 0 < σ2 k) (hp : ∃ m₁ m₂, p m₁ ≠ p m₂) :
    ∃! μstar : Fin 2 → ℝ, ∀ μ : Fin 2 → ℝ, mstepQ γ x p μ σ2 ≤ mstepQ γ x p μstar σ2 := by
  refine ⟨mstepMuStar γ x p σ2, fun μ => ?_, fun μstar hmax => ?_⟩
  · by_cases hμ : μ = mstepMuStar γ x p σ2
    · rw [hμ]
    · exact (mstepQ_lt_mstepMuStar hN hγ x hσ hp hμ).le
  · by_contra hne
    have h1 := mstepQ_lt_mstepMuStar hN hγ x hσ hp hne
    have h2 := hmax (mstepMuStar γ x p σ2)
    linarith

end MeanBlock

section VarianceBlock

variable {N M : ℕ}

/-- Score (gradient) of `σ² ↦ mstepQ γ x p μ σ²` (`prop:mstep-sigma`). -/
def gradQSigma (γ : Fin N → Fin M → ℝ) (x : Fin N → ℝ) (p : Fin M → ℝ)
    (μ σ2 : Fin 2 → ℝ) : Fin 2 → ℝ :=
  fun k => (1 / 2 : ℝ) * ∑ m, qVec p m k *
    (nodeG γ m * (nodeMeanSqRes γ x p m μ - nodeVar p m σ2) / (nodeVar p m σ2) ^ 2)

/-- Weighted least-squares criterion in variance parameters `τ` with node weights `ω`. -/
def wlsCriterion (γ : Fin N → Fin M → ℝ) (x : Fin N → ℝ) (p : Fin M → ℝ) (μ : Fin 2 → ℝ)
    (ω : Fin M → ℝ) (τ : Fin 2 → ℝ) : ℝ :=
  ∑ m, ω m * (nodeMeanSqRes γ x p m μ - dotProduct (qVec p m) τ) ^ 2

private lemma hasFDerivAt_nodeVar (p : Fin M → ℝ) (m : Fin M) (σ2 : Fin 2 → ℝ) :
    HasFDerivAt (nodeVar p m) (dotProductCLM (qVec p m)) σ2 :=
  (dotProductCLM (qVec p m)).hasFDerivAt

/-- Fréchet derivative of `σ² ↦ mstepQ γ x p μ σ²` (`prop:mstep-sigma`). -/
theorem hasFDerivAt_mstepQ_sigma {γ : Fin N → Fin M → ℝ} (hg : ∀ m, 0 < nodeG γ m)
    (x : Fin N → ℝ) (p : Fin M → ℝ) (μ : Fin 2 → ℝ) {σ2 : Fin 2 → ℝ}
    (hσ : ∀ k, 0 < σ2 k) :
    HasFDerivAt (fun σ => mstepQ γ x p μ σ) (dotProductCLM (gradQSigma γ x p μ σ2)) σ2 := by
  have hfun : (fun σ => mstepQ γ x p μ σ) = fun σ => -(1 / 2 : ℝ) *
      ∑ m, (nodeG γ m * Real.log (nodeVar p m σ) + nodeResSum γ x p m μ * (nodeVar p m σ)⁻¹) := by
    ext σ; rw [mstepQ_eq_sum_nodeResSum]; simp [div_eq_mul_inv]
  rw [hfun]
  have hterm : ∀ m : Fin M, HasFDerivAt
      (fun σ => nodeG γ m * Real.log (nodeVar p m σ) + nodeResSum γ x p m μ * (nodeVar p m σ)⁻¹)
      ((nodeG γ m * (nodeVar p m σ2 - nodeMeanSqRes γ x p m μ) / (nodeVar p m σ2) ^ 2) •
        dotProductCLM (qVec p m)) σ2 := fun m => by
    have hV := hasFDerivAt_nodeVar p m σ2
    have hVpos : nodeVar p m σ2 ≠ 0 := (nodeVar_pos hσ m).ne'
    have hlog := (Real.hasDerivAt_log hVpos).comp_hasFDerivAt σ2 hV
    have hinv := (hasDerivAt_inv hVpos).comp_hasFDerivAt σ2 hV
    refine ((hlog.const_mul (nodeG γ m)).add
      (hinv.const_mul (nodeResSum γ x p m μ))).congr_fderiv ?_
    rw [smul_smul, smul_smul, ← add_smul]
    congr 1
    have hd : nodeResSum γ x p m μ = nodeG γ m * nodeMeanSqRes γ x p m μ := by
      rw [nodeMeanSqRes, mul_div_cancel₀ _ (hg m).ne']
    rw [hd]; field_simp [hVpos]; ring
  have hsum := (HasFDerivAt.fun_sum fun m (_ : m ∈ (Finset.univ : Finset (Fin M))) =>
    hterm m).const_mul (-(1 / 2 : ℝ))
  refine hsum.congr_fderiv ?_
  ext v
  simp only [dotProductCLM_apply, smul_apply, FunLike.coe_sum, Finset.sum_apply, smul_eq_mul,
    gradQSigma, dotProduct, Fin.sum_univ_two]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun m _ => by ring

/-- Coordinate partial derivative `∂Q/∂σ_k²` (`prop:mstep-sigma`). -/
theorem hasDerivAt_mstepQ_sigma_coord {γ : Fin N → Fin M → ℝ} (hg : ∀ m, 0 < nodeG γ m)
    (x : Fin N → ℝ) (p : Fin M → ℝ) (μ : Fin 2 → ℝ) {σ2 : Fin 2 → ℝ}
    (hσ : ∀ k, 0 < σ2 k) (k : Fin 2) :
    HasDerivAt (fun t => mstepQ γ x p μ (Function.update σ2 k t))
      (gradQSigma γ x p μ σ2 k) (σ2 k) := by
  have hupd : (fun t : ℝ => Function.update σ2 k t) =
      fun t => σ2 + (t - σ2 k) • (Pi.single k 1 : Fin 2 → ℝ) := by
    ext t j; by_cases hj : j = k <;> simp [hj]
  have h1 := ((hasDerivAt_id (σ2 k)).sub_const (σ2 k)).smul_const (Pi.single k 1 : Fin 2 → ℝ)
  have h2 := (hasDerivAt_const (σ2 k) σ2).fun_add h1
  have hlin : HasDerivAt (fun t : ℝ => Function.update σ2 k t) (Pi.single k 1) (σ2 k) := by
    rw [hupd]; exact h2.congr_deriv (by simp)
  have hF := hasFDerivAt_mstepQ_sigma hg x p μ hσ
  rw [← Function.update_eq_self k σ2] at hF
  exact (hF.comp_hasDerivAt (σ2 k) hlin).congr_deriv (by simp [dotProduct, Pi.single_apply])

/-- Fréchet derivative of the weighted least-squares criterion `wlsCriterion`
(`prop:mstep-sigma`). -/
theorem hasFDerivAt_wlsCriterion (γ : Fin N → Fin M → ℝ) (x : Fin N → ℝ) (p : Fin M → ℝ)
    (μ : Fin 2 → ℝ) (ω : Fin M → ℝ) (τ : Fin 2 → ℝ) :
    HasFDerivAt (wlsCriterion γ x p μ ω)
      (dotProductCLM (fun k => -2 * ∑ m, ω m * (nodeMeanSqRes γ x p m μ -
        dotProduct (qVec p m) τ) * qVec p m k)) τ := by
  unfold wlsCriterion
  have hterm : ∀ m : Fin M, HasFDerivAt
      (fun τ' => ω m * (nodeMeanSqRes γ x p m μ - dotProduct (qVec p m) τ') ^ 2)
      ((-2 * ω m * (nodeMeanSqRes γ x p m μ - dotProduct (qVec p m) τ)) •
        dotProductCLM (qVec p m)) τ := fun m => by
    have hlin : HasFDerivAt (fun τ' => nodeMeanSqRes γ x p m μ - dotProduct (qVec p m) τ')
        (-dotProductCLM (qVec p m)) τ :=
      ((hasFDerivAt_const (nodeMeanSqRes γ x p m μ) τ).fun_sub
        (dotProductCLM (qVec p m)).hasFDerivAt).congr_fderiv (by ext v; simp)
    have hsq := ((hasDerivAt_pow 2 (nodeMeanSqRes γ x p m μ -
      dotProduct (qVec p m) τ)).comp_hasFDerivAt τ hlin).const_mul (ω m)
    refine hsq.congr_fderiv ?_
    ext v; simp only [smul_apply, neg_apply, smul_eq_mul, dotProductCLM_apply, Nat.cast_ofNat]; ring
  refine (HasFDerivAt.fun_sum fun m (_ : m ∈ (Finset.univ : Finset (Fin M))) =>
    hterm m).congr_fderiv ?_
  ext v
  simp only [dotProductCLM_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul,
    dotProduct, Fin.sum_univ_two]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun m _ => by ring

/-- Equivalence of `Q`-stationarity and frozen-weight WLS normal equations with weights
`ω_m = g_m / V_m²` (`prop:mstep-sigma`). -/
theorem gradQSigma_eq_zero_iff_wls (γ : Fin N → Fin M → ℝ) (x : Fin N → ℝ) (p : Fin M → ℝ)
    (μ σ2 : Fin 2 → ℝ) :
    gradQSigma γ x p μ σ2 = 0 ↔
      (fun k => -2 * ∑ m, (nodeG γ m / (nodeVar p m σ2) ^ 2) *
        (nodeMeanSqRes γ x p m μ - nodeVar p m σ2) * qVec p m k) = 0 := by
  simp only [funext_iff, Pi.zero_apply, gradQSigma, mul_eq_zero, one_div, inv_eq_zero,
    OfNat.ofNat_ne_zero, false_or, neg_eq_zero]
  refine forall_congr' fun k => ?_
  have hsum : ∑ m : Fin M, qVec p m k *
      (nodeG γ m * (nodeMeanSqRes γ x p m μ - nodeVar p m σ2) / (nodeVar p m σ2) ^ 2) =
      ∑ m : Fin M, (nodeG γ m / (nodeVar p m σ2) ^ 2) *
        (nodeMeanSqRes γ x p m μ - nodeVar p m σ2) * qVec p m k :=
    Finset.sum_congr rfl fun m _ => by ring
  rw [hsum]

/-- Uniqueness of the variance WLS weight function `ψ(V) ∝ V⁻²` (`prop:mstep-sigma`). -/
theorem wls_weights_forced (ψ : ℝ → ℝ) (hψ : ∀ V > 0, 0 < ψ V)
    (hiff : ∀ (N M : ℕ) (_ : 0 < N) (p : Fin M → ℝ) (_ : ∀ m, p m ∈ Set.Icc (0 : ℝ) 1)
      (x : Fin N → ℝ) (γ : Fin N → Fin M → ℝ) (_ : ∀ i m, 0 < γ i m)
      (μ σ2 : Fin 2 → ℝ) (_ : ∀ k, 0 < σ2 k),
      (∑ m, (nodeG γ m * ψ (nodeVar p m σ2) *
        (nodeMeanSqRes γ x p m μ - nodeVar p m σ2)) • qVec p m = 0) ↔
        gradQSigma γ x p μ σ2 = 0) :
    ∃ C > 0, ∀ V > 0, ψ V = C * V ^ (-2 : ℝ) := by
  refine ⟨ψ 1, hψ 1 zero_lt_one, fun V hV => ?_⟩
  have hpair : ∀ V₁ V₂ : ℝ, 0 < V₁ → 0 < V₂ → ψ V₁ * V₁ ^ 2 = ψ V₂ * V₂ ^ 2 := by
    intro V₁ V₂ hV₁ hV₂
    let p : Fin 3 → ℝ := ![1, 0, 1 / 2]
    have hp : ∀ m : Fin 3, p m ∈ Set.Icc (0 : ℝ) 1 := fun m => by fin_cases m <;> norm_num [p]
    let σ2 : Fin 2 → ℝ := ![V₁, V₂]
    have hσ : ∀ k : Fin 2, 0 < σ2 k := fun k => by fin_cases k <;> assumption
    let L : ℝ := 10 * (V₁ + V₂ + 1)
    have hLpos : 0 < L := by dsimp [L]; linarith
    have hL2 : V₁ + V₂ + 1 < L ^ 2 := by
      have : V₁ + V₂ + 1 ≤ (V₁ + V₂ + 1) ^ 2 := by nlinarith
      dsimp [L]; nlinarith
    let Vm : Fin 3 → ℝ := ![V₁, V₂, (V₁ + V₂) / 4]
    have hVm : ∀ m : Fin 3, nodeVar p m σ2 = Vm m := fun m => by
      fin_cases m <;> simp [nodeVar_eq, p, σ2, Vm]; ring
    let eBar : Fin 3 → ℝ :=
      ![V₁ + V₁ ^ 2 / L ^ 2, V₂ + V₂ ^ 2 / L ^ 2,
        (V₁ + V₂) / 4 - 4 * ((V₁ + V₂) / 4) ^ 2 / L ^ 2]
    have heBar_pos : ∀ m : Fin 3, 0 < eBar m := fun m => by
      fin_cases m <;> dsimp [eBar]
      · positivity
      · positivity
      · have : 4 * ((V₁ + V₂) / 4) ^ 2 / L ^ 2 < (V₁ + V₂) / 4 := by
          rw [div_lt_iff₀ (sq_pos_of_pos hLpos)]; nlinarith
        linarith
    have heBar_lt : ∀ m : Fin 3, eBar m < L ^ 2 := fun m => by
      fin_cases m <;> dsimp [eBar]
      · have : V₁ ^ 2 / L ^ 2 < 1 := by rw [div_lt_one (sq_pos_of_pos hLpos)]; dsimp [L]; nlinarith
        linarith
      · have : V₂ ^ 2 / L ^ 2 < 1 := by rw [div_lt_one (sq_pos_of_pos hLpos)]; dsimp [L]; nlinarith
        linarith
      · have : 0 ≤ 4 * ((V₁ + V₂) / 4) ^ 2 / L ^ 2 := by positivity
        linarith
    let x : Fin 2 → ℝ := ![0, L]
    let γ : Fin 2 → Fin 3 → ℝ := fun i m => if i = 0 then L ^ 2 - eBar m else eBar m
    have hγ : ∀ (i : Fin 2) (m : Fin 3), 0 < γ i m := fun i m => by
      fin_cases i
      · simpa [γ] using heBar_lt m
      · simpa [γ] using heBar_pos m
    have hg : ∀ m : Fin 3, nodeG γ m = L ^ 2 := fun m => by simp [nodeG, Fin.sum_univ_two, γ]
    have he : ∀ m : Fin 3, nodeMeanSqRes γ x p m 0 = eBar m := fun m => by
      simp only [nodeMeanSqRes, nodeResSum, dotProduct_zero, sub_zero, Fin.sum_univ_two,
        hg m, x, Matrix.cons_val_zero, Matrix.cons_val_one, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, mul_zero, zero_add, γ, Fin.isValue, Fin.reduceEq, ↓reduceIte]
      field_simp [hLpos.ne']
    have hd0 : L ^ 2 * (eBar 0 - Vm 0) = V₁ ^ 2 := by
      simp only [eBar, Vm, Matrix.cons_val_zero]; field_simp [hLpos.ne']; ring
    have hd1 : L ^ 2 * (eBar 1 - Vm 1) = V₂ ^ 2 := by
      simp only [eBar, Vm, Matrix.cons_val_one, Matrix.cons_val_zero]; field_simp [hLpos.ne']; ring
    have hd2 : L ^ 2 * (eBar 2 - Vm 2) = -4 * ((V₁ + V₂) / 4) ^ 2 := by
      simp only [eBar, Vm, Matrix.cons_val]; field_simp [hLpos.ne']; ring
    have hgrad : gradQSigma γ x p 0 σ2 = 0 := by
      ext k
      simp only [gradQSigma, Pi.zero_apply, mul_eq_zero, one_div, inv_eq_zero,
        OfNat.ofNat_ne_zero, false_or, Fin.sum_univ_three]
      rw [hg 0, hg 1, hg 2, he 0, he 1, he 2, hVm 0, hVm 1, hVm 2, hd0, hd1, hd2]
      have hne : (V₁ + V₂) / 4 ≠ 0 := by positivity
      simp only [Vm, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [div_self (sq_pos_of_pos hV₁).ne', div_self (sq_pos_of_pos hV₂).ne',
        show -4 * ((V₁ + V₂) / 4) ^ 2 / ((V₁ + V₂) / 4) ^ 2 = -4 by field_simp [hne]]
      fin_cases k <;> simp [qVec, p] <;> norm_num
    have hwls := (hiff 2 3 (by decide) p hp x γ hγ 0 σ2 hσ).mpr hgrad
    have h0 := congrFun hwls 0
    have h1 := congrFun hwls 1
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Fin.sum_univ_three,
      hg 0, hg 1, hg 2, he 0, he 1, he 2, hVm 0, hVm 1, hVm 2, qVec_zero, qVec_one, p,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1
    have hmul0 : ∀ a b c d : ℝ, a * b * c * d = b * (a * c) * d := fun _ _ _ _ => by ring
    rw [hmul0 _ (ψ (Vm 0)), hd0, hmul0 _ (ψ (Vm 1)), hd1, hmul0 _ (ψ (Vm 2)), hd2] at h0 h1
    simp only [Vm, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1
    linarith
  have hrel := hpair V 1 hV zero_lt_one
  rw [one_pow, mul_one] at hrel
  have hrpow : V ^ (-2 : ℝ) = (V ^ 2)⁻¹ := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hV.le, Real.rpow_natCast]
  rw [hrpow, ← hrel]; field_simp [hV.ne']

end VarianceBlock

section ConcaveRegion

variable {N M : ℕ}

/-- Variance-block Hessian `H = (1/2) ∑ m, (g_m (V_m - 2 ē_m) / V_m³) q^(m) q^(m)ᵀ`
(`prop:mstep-concave`). -/
def mstepHessSigma (γ : Fin N → Fin M → ℝ) (x : Fin N → ℝ) (p : Fin M → ℝ)
    (μ σ2 : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / 2 : ℝ) • ∑ m, (nodeG γ m * (nodeVar p m σ2 - 2 * nodeMeanSqRes γ x p m μ) /
    (nodeVar p m σ2) ^ 3) • Matrix.vecMulVec (qVec p m) (qVec p m)

lemma mstepHessSigma_isHermitian (γ : Fin N → Fin M → ℝ) (x : Fin N → ℝ) (p : Fin M → ℝ)
    (μ σ2 : Fin 2 → ℝ) :
    (mstepHessSigma γ x p μ σ2).IsHermitian := by
  ext i j; simp [mstepHessSigma, Matrix.sum_apply, Matrix.vecMulVec, mul_comm]

/-- Fréchet derivative of `σ² ↦ gradQSigma γ x p μ σ²` is `mstepHessSigma`
(`prop:mstep-concave`). -/
theorem hasFDerivAt_gradQSigma (γ : Fin N → Fin M → ℝ) (x : Fin N → ℝ) (p : Fin M → ℝ)
    (μ : Fin 2 → ℝ) {σ2 : Fin 2 → ℝ} (hσ : ∀ k, 0 < σ2 k) :
    HasFDerivAt (gradQSigma γ x p μ)
      (mstepHessSigma γ x p μ σ2).toLin'.toContinuousLinearMap σ2 := by
  have hpi : ∀ k : Fin 2, HasFDerivAt (fun σ => gradQSigma γ x p μ σ k)
      (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ => ℝ) k ∘L
        (mstepHessSigma γ x p μ σ2).toLin'.toContinuousLinearMap) σ2 := fun k => by
    have hcoord : (fun σ => gradQSigma γ x p μ σ k) = fun σ =>
        (1 / 2 : ℝ) * ∑ m, (qVec p m k * nodeG γ m) *
          (nodeMeanSqRes γ x p m μ * (nodeVar p m σ) ^ (-2 : ℤ) -
            (nodeVar p m σ) ^ (-1 : ℤ)) := by
      ext σ; simp only [gradQSigma]; congr 1
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [zpow_neg, zpow_neg, zpow_two, zpow_one]
      by_cases h0 : nodeVar p m σ = 0
      · simp [h0]
      · field_simp [h0]
    rw [hcoord]
    have hterm : ∀ m : Fin M, HasFDerivAt
        (fun σ => (qVec p m k * nodeG γ m) *
          (nodeMeanSqRes γ x p m μ * (nodeVar p m σ) ^ (-2 : ℤ) -
            (nodeVar p m σ) ^ (-1 : ℤ)))
        ((qVec p m k * (nodeG γ m * (nodeVar p m σ2 - 2 * nodeMeanSqRes γ x p m μ) /
          (nodeVar p m σ2) ^ 3)) • dotProductCLM (qVec p m)) σ2 := fun m => by
      have hV := hasFDerivAt_nodeVar p m σ2
      have hVne : nodeVar p m σ2 ≠ 0 := (nodeVar_pos hσ m).ne'
      have hpow2 := (hasDerivAt_zpow (-2) (nodeVar p m σ2) (Or.inl hVne)).comp_hasFDerivAt σ2 hV
      have hpow1 := (hasDerivAt_zpow (-1) (nodeVar p m σ2) (Or.inl hVne)).comp_hasFDerivAt σ2 hV
      refine (((hpow2.const_mul (nodeMeanSqRes γ x p m μ)).sub hpow1).const_mul
        (qVec p m k * nodeG γ m)).congr_fderiv ?_
      refine ContinuousLinearMap.ext fun v => ?_
      simp only [smul_apply, sub_apply, smul_eq_mul, dotProductCLM_apply]
      rw [show (-2 - 1 : ℤ) = -3 by rfl, show (-1 - 1 : ℤ) = -2 by rfl,
        zpow_neg, zpow_neg, show (3 : ℤ) = (3 : ℕ) from rfl, zpow_natCast,
        show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast]
      field_simp [hVne]; ring
    have hsum := (HasFDerivAt.fun_sum fun m (_ : m ∈ (Finset.univ : Finset (Fin M))) =>
      hterm m).const_mul (1 / 2 : ℝ)
    refine hsum.congr_fderiv ?_
    ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply, mstepHessSigma,
      Matrix.smul_mulVec, Matrix.sum_mulVec, mulVec_vecMulVec, Pi.smul_apply, Finset.sum_apply,
      smul_eq_mul, smul_apply, FunLike.coe_sum, dotProductCLM_apply]
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => by ring
  refine (hasFDerivAt_pi.mpr hpi).congr_fderiv ?_
  ext v k; simp

/-- Local variance concavity domain `{σ² | (∀ k, 0 < σ²_k) ∧ ∀ m, V_m < 2 ē_m}`
(`prop:mstep-concave`). -/
def concaveVarianceSet (γ : Fin N → Fin M → ℝ) (x : Fin N → ℝ) (p : Fin M → ℝ)
    (μ : Fin 2 → ℝ) : Set (Fin 2 → ℝ) :=
  {σ2 | (∀ k, 0 < σ2 k) ∧ ∀ m, nodeVar p m σ2 < 2 * nodeMeanSqRes γ x p m μ}

/-- The local variance concavity set `concaveVarianceSet` is convex (`prop:mstep-concave`). -/
theorem convex_concaveVarianceSet (γ : Fin N → Fin M → ℝ) (x : Fin N → ℝ) (p : Fin M → ℝ)
    (μ : Fin 2 → ℝ) :
    Convex ℝ (concaveVarianceSet γ x p μ) := by
  intro σ₁ h₁ σ₂ h₂ a b ha hb hab
  refine ⟨fun k => ?_, fun m => ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases (lt_or_eq_of_le ha) with ha' | rfl
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' (h₁.1 k)) (mul_nonneg hb (h₂.1 k).le)
    · have hb1 : b = 1 := by linarith
      simpa [hb1] using h₂.1 k
  · have hlin : nodeVar p m (a • σ₁ + b • σ₂) = a * nodeVar p m σ₁ + b * nodeVar p m σ₂ := by
      simp [nodeVar, dotProduct_add, dotProduct_smul]
    rw [hlin]
    rcases (lt_or_eq_of_le ha) with ha' | rfl
    · have h1 := mul_lt_mul_of_pos_left (h₁.2 m) ha'
      have h2 := mul_le_mul_of_nonneg_left (h₂.2 m).le hb
      have heq : a * (2 * nodeMeanSqRes γ x p m μ) + b * (2 * nodeMeanSqRes γ x p m μ) =
          2 * nodeMeanSqRes γ x p m μ := by linear_combination (2 * nodeMeanSqRes γ x p m μ) * hab
      linarith
    · have hb1 : b = 1 := by linarith
      simpa [hb1] using h₂.2 m

lemma isOpen_concaveVarianceSet (γ : Fin N → Fin M → ℝ) (x : Fin N → ℝ) (p : Fin M → ℝ)
    (μ : Fin 2 → ℝ) :
    IsOpen (concaveVarianceSet γ x p μ) := by
  have heq : concaveVarianceSet γ x p μ =
      (⋂ k : Fin 2, {σ2 : Fin 2 → ℝ | 0 < σ2 k}) ∩
        ⋂ m : Fin M, {σ2 : Fin 2 → ℝ | nodeVar p m σ2 < 2 * nodeMeanSqRes γ x p m μ} := by
    ext σ; simp [concaveVarianceSet]
  rw [heq]
  exact (isOpen_iInter_of_finite fun k => isOpen_lt continuous_const (continuous_apply k)).inter
    (isOpen_iInter_of_finite fun m =>
      isOpen_lt (dotProductCLM (qVec p m)).continuous continuous_const)

private lemma nodeG_pos_of_mem_concaveVarianceSet {γ : Fin N → Fin M → ℝ} (hγ : ∀ i m, 0 ≤ γ i m)
    {x : Fin N → ℝ} {p : Fin M → ℝ} {μ σ2 : Fin 2 → ℝ}
    (hσ : σ2 ∈ concaveVarianceSet γ x p μ) (m : Fin M) :
    0 < nodeG γ m := by
  have hVpos : 0 < nodeVar p m σ2 := nodeVar_pos hσ.1 m
  have hlt : 0 < nodeMeanSqRes γ x p m μ := by linarith [hσ.2 m]
  by_contra hle
  have h0 : nodeG γ m = 0 := le_antisymm (not_lt.mp hle) (nodeG_nonneg hγ m)
  simp [nodeMeanSqRes, h0] at hlt

private lemma neg_mstepHessSigma_eq_sum (γ : Fin N → Fin M → ℝ) (x : Fin N → ℝ) (p : Fin M → ℝ)
    (μ σ2 : Fin 2 → ℝ) :
    -mstepHessSigma γ x p μ σ2 = ∑ m, ((1 / 2 : ℝ) * nodeG γ m *
      (2 * nodeMeanSqRes γ x p m μ - nodeVar p m σ2) / (nodeVar p m σ2) ^ 3) •
      Matrix.vecMulVec (qVec p m) (qVec p m) := by
  simp only [mstepHessSigma, Finset.smul_sum, smul_smul, ← Finset.sum_neg_distrib, ← neg_smul]
  exact Finset.sum_congr rfl fun m _ => by congr 1; ring

lemma neg_mstepHessSigma_posSemidef {γ : Fin N → Fin M → ℝ} (hγ : ∀ i m, 0 ≤ γ i m)
    {x : Fin N → ℝ} {p : Fin M → ℝ} {μ σ2 : Fin 2 → ℝ}
    (hσ : σ2 ∈ concaveVarianceSet γ x p μ) :
    (-mstepHessSigma γ x p μ σ2).PosSemidef := by
  rw [neg_mstepHessSigma_eq_sum]
  refine sum_smul_vecMulVec_posSemidef (fun m => ?_) (qVec p)
  have hVpos : 0 < nodeVar p m σ2 := nodeVar_pos hσ.1 m
  have hgpos : 0 ≤ nodeG γ m := nodeG_nonneg hγ m
  have hnonneg : 0 ≤ 2 * nodeMeanSqRes γ x p m μ - nodeVar p m σ2 := by linarith [hσ.2 m]
  positivity

lemma neg_mstepHessSigma_posDef {γ : Fin N → Fin M → ℝ} (hγ : ∀ i m, 0 ≤ γ i m)
    {x : Fin N → ℝ} {p : Fin M → ℝ} (hspan : Submodule.span ℝ (Set.range (qVec p)) = ⊤)
    {μ σ2 : Fin 2 → ℝ} (hσ : σ2 ∈ concaveVarianceSet γ x p μ) :
    (-mstepHessSigma γ x p μ σ2).PosDef := by
  rw [neg_mstepHessSigma_eq_sum]
  refine sum_smul_vecMulVec_posDef (fun m => ?_) hspan
  have hVpos : 0 < nodeVar p m σ2 := nodeVar_pos hσ.1 m
  have hgpos : 0 < nodeG γ m := nodeG_pos_of_mem_concaveVarianceSet hγ hσ m
  have hpos : 0 < 2 * nodeMeanSqRes γ x p m μ - nodeVar p m σ2 := by linarith [hσ.2 m]
  positivity

private lemma strictConcaveOn_gammaTerm (g d : ℝ) (hg : 0 < g) :
    StrictConcaveOn ℝ (Set.Ioo 0 (2 * (d / g)))
      (fun V => -(1 / 2 : ℝ) * (g * Real.log V + d / V)) := by
  let f : ℝ → ℝ := fun V => -(1 / 2 : ℝ) * (g * Real.log V + d / V)
  let f' : ℝ → ℝ := fun V => (1 / 2 : ℝ) * (d - g * V) / V ^ 2
  have hf_deriv : ∀ V ∈ Set.Ioo (0 : ℝ) (2 * (d / g)), HasDerivAt f (f' V) V := fun V hV => by
    have hVne : V ≠ 0 := hV.1.ne'
    have h3 := ((Real.hasDerivAt_log hVne).const_mul g).add ((hasDerivAt_inv hVne).const_mul d)
    convert h3.const_mul (-(1 / 2 : ℝ)) using 1
    · ext w; simp [f, div_eq_mul_inv]
    · simp only [f']; field_simp [hVne]; ring
  have hcont : ContinuousOn f (Set.Ioo 0 (2 * (d / g))) := fun V hV =>
    (hf_deriv V hV).continuousAt.continuousWithinAt
  have hanti : StrictAntiOn (deriv f) (interior (Set.Ioo 0 (2 * (d / g)))) := by
    rw [isOpen_Ioo.interior_eq]
    intro V₁ hV₁ V₂ hV₂ hlt
    rw [(hf_deriv V₁ hV₁).deriv, (hf_deriv V₂ hV₂).deriv]
    simp only [f']
    have hV₁pos : 0 < V₁ := hV₁.1
    have hV₂pos : 0 < V₂ := hV₂.1
    have h1 : g * V₁ < 2 * d := by
      have := hV₁.2; rwa [mul_div_assoc', lt_div_iff₀ hg, mul_comm] at this
    have h2 : g * V₂ < 2 * d := by
      have := hV₂.2; rwa [mul_div_assoc', lt_div_iff₀ hg, mul_comm] at this
    have hnum : 0 < d * (V₁ + V₂) - g * V₁ * V₂ := by nlinarith
    have hdiff : (1 / 2 : ℝ) * (d - g * V₁) / V₁ ^ 2 - (1 / 2 : ℝ) * (d - g * V₂) / V₂ ^ 2 =
        (1 / 2 : ℝ) * (V₂ - V₁) * (d * (V₁ + V₂) - g * V₁ * V₂) / (V₁ ^ 2 * V₂ ^ 2) := by
      field_simp [hV₁pos.ne', hV₂pos.ne']; ring
    have hpos : 0 < (1 / 2 : ℝ) * (d - g * V₁) / V₁ ^ 2 - (1 / 2 : ℝ) * (d - g * V₂) / V₂ ^ 2 := by
      rw [hdiff]; have hsub : 0 < V₂ - V₁ := sub_pos.mpr hlt; positivity
    linarith
  exact hanti.strictConcaveOn_of_deriv (convex_Ioo 0 (2 * (d / g))) hcont

private lemma mstepQ_term_concave_le {γ : Fin N → Fin M → ℝ} (hγ : ∀ i m, 0 ≤ γ i m)
    {x : Fin N → ℝ} {p : Fin M → ℝ} {μ σ₁ σ₂ : Fin 2 → ℝ}
    (h₁ : σ₁ ∈ concaveVarianceSet γ x p μ) (h₂ : σ₂ ∈ concaveVarianceSet γ x p μ)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (m : Fin M) :
    a * (-(1 / 2 : ℝ) * (nodeG γ m * Real.log (nodeVar p m σ₁) +
      nodeResSum γ x p m μ / nodeVar p m σ₁)) +
    b * (-(1 / 2 : ℝ) * (nodeG γ m * Real.log (nodeVar p m σ₂) +
      nodeResSum γ x p m μ / nodeVar p m σ₂)) ≤
    -(1 / 2 : ℝ) * (nodeG γ m * Real.log (nodeVar p m (a • σ₁ + b • σ₂)) +
      nodeResSum γ x p m μ / nodeVar p m (a • σ₁ + b • σ₂)) := by
  have hg := nodeG_pos_of_mem_concaveVarianceSet hγ h₁ m
  have hsc := (strictConcaveOn_gammaTerm (nodeG γ m) (nodeResSum γ x p m μ) hg).concaveOn
  have hm₁ : nodeVar p m σ₁ ∈ Set.Ioo 0 (2 * (nodeResSum γ x p m μ / nodeG γ m)) :=
    ⟨nodeVar_pos h₁.1 m, h₁.2 m⟩
  have hm₂ : nodeVar p m σ₂ ∈ Set.Ioo 0 (2 * (nodeResSum γ x p m μ / nodeG γ m)) :=
    ⟨nodeVar_pos h₂.1 m, h₂.2 m⟩
  have hlin : nodeVar p m (a • σ₁ + b • σ₂) = a * nodeVar p m σ₁ + b * nodeVar p m σ₂ := by
    simp [nodeVar, dotProduct_add, dotProduct_smul]
  rw [hlin]
  simpa [smul_eq_mul] using hsc.2 hm₁ hm₂ ha hb hab

/-- Concavity of `σ² ↦ mstepQ γ x p μ σ²` on `concaveVarianceSet` (`prop:mstep-concave`). -/
theorem concaveOn_mstepQ_sigma {γ : Fin N → Fin M → ℝ} (hγ : ∀ i m, 0 ≤ γ i m)
    (x : Fin N → ℝ) (p : Fin M → ℝ) (μ : Fin 2 → ℝ) :
    ConcaveOn ℝ (concaveVarianceSet γ x p μ) (fun σ2 => mstepQ γ x p μ σ2) := by
  refine ⟨convex_concaveVarianceSet γ x p μ, fun σ₁ h₁ σ₂ h₂ a b ha hb hab => ?_⟩
  have hQ : ∀ σ, mstepQ γ x p μ σ = ∑ m, -(1 / 2 : ℝ) * (nodeG γ m * Real.log (nodeVar p m σ) +
      nodeResSum γ x p m μ / nodeVar p m σ) := fun σ => by
    rw [mstepQ_eq_sum_nodeResSum, Finset.mul_sum]
  dsimp only
  rw [hQ σ₁, hQ σ₂, hQ (a • σ₁ + b • σ₂), smul_eq_mul, smul_eq_mul, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => mstepQ_term_concave_le hγ h₁ h₂ ha hb hab m

/-- Strict concavity of `σ² ↦ mstepQ γ x p μ σ²` on `concaveVarianceSet` when `q^(m)` spans
`ℝ²` (`prop:mstep-concave`). -/
theorem strictConcaveOn_mstepQ_sigma {γ : Fin N → Fin M → ℝ} (hγ : ∀ i m, 0 ≤ γ i m)
    (x : Fin N → ℝ) {p : Fin M → ℝ} (hspan : Submodule.span ℝ (Set.range (qVec p)) = ⊤)
    (μ : Fin 2 → ℝ) :
    StrictConcaveOn ℝ (concaveVarianceSet γ x p μ) (fun σ2 => mstepQ γ x p μ σ2) := by
  refine ⟨convex_concaveVarianceSet γ x p μ, fun σ₁ h₁ σ₂ h₂ hne a b ha hb hab => ?_⟩
  have hQ : ∀ σ, mstepQ γ x p μ σ = ∑ m, -(1 / 2 : ℝ) * (nodeG γ m * Real.log (nodeVar p m σ) +
      nodeResSum γ x p m μ / nodeVar p m σ) := fun σ => by
    rw [mstepQ_eq_sum_nodeResSum, Finset.mul_sum]
  dsimp only
  rw [hQ σ₁, hQ σ₂, hQ (a • σ₁ + b • σ₂), smul_eq_mul, smul_eq_mul, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  have hex : ∃ m₀ : Fin M, nodeVar p m₀ σ₁ ≠ nodeVar p m₀ σ₂ := by
    by_contra hall; push Not at hall
    exact hne (sub_eq_zero.mp (dotProduct_eq_zero_of_span_eq_top hspan fun m => by
      rw [dotProduct_sub]; exact sub_eq_zero.mpr (hall m)))
  obtain ⟨m₀, hm₀⟩ := hex
  refine Finset.sum_lt_sum (fun m _ => mstepQ_term_concave_le hγ h₁ h₂ ha.le hb.le hab m)
    ⟨m₀, Finset.mem_univ m₀, ?_⟩
  have hg := nodeG_pos_of_mem_concaveVarianceSet hγ h₁ m₀
  have hsc := strictConcaveOn_gammaTerm (nodeG γ m₀) (nodeResSum γ x p m₀ μ) hg
  have hm₁ : nodeVar p m₀ σ₁ ∈ Set.Ioo 0 (2 * (nodeResSum γ x p m₀ μ / nodeG γ m₀)) :=
    ⟨nodeVar_pos h₁.1 m₀, h₁.2 m₀⟩
  have hm₂ : nodeVar p m₀ σ₂ ∈ Set.Ioo 0 (2 * (nodeResSum γ x p m₀ μ / nodeG γ m₀)) :=
    ⟨nodeVar_pos h₂.1 m₀, h₂.2 m₀⟩
  have hlin : nodeVar p m₀ (a • σ₁ + b • σ₂) = a * nodeVar p m₀ σ₁ + b * nodeVar p m₀ σ₂ := by
    simp [nodeVar, dotProduct_add, dotProduct_smul]
  rw [hlin]
  simpa [smul_eq_mul] using hsc.2 hm₁ hm₂ hm₀ ha hb hab

/-- Any stationary point of `σ² ↦ mstepQ γ x p μ σ²` in `concaveVarianceSet` is the unique
maximizer on `concaveVarianceSet` when `q^(m)` spans `ℝ²` (`prop:mstep-concave`). -/
theorem mstepQ_sigma_uniqueMax_on_concaveVarianceSet {γ : Fin N → Fin M → ℝ}
    (hγ : ∀ i m, 0 ≤ γ i m) (x : Fin N → ℝ) {p : Fin M → ℝ}
    (hspan : Submodule.span ℝ (Set.range (qVec p)) = ⊤) (μ : Fin 2 → ℝ)
    {σstar : Fin 2 → ℝ} (hσstar : σstar ∈ concaveVarianceSet γ x p μ)
    (hgrad : gradQSigma γ x p μ σstar = 0) {σ2 : Fin 2 → ℝ}
    (hσ2 : σ2 ∈ concaveVarianceSet γ x p μ) (hne : σ2 ≠ σstar) :
    mstepQ γ x p μ σ2 < mstepQ γ x p μ σstar := by
  have hg : ∀ m, 0 < nodeG γ m := nodeG_pos_of_mem_concaveVarianceSet hγ hσstar
  have hsc := strictConcaveOn_mstepQ_sigma hγ x hspan μ
  let g : ℝ → ℝ := fun t => mstepQ γ x p μ (σstar + t • (σ2 - σstar))
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, σstar + t • (σ2 - σstar) ∈ concaveVarianceSet γ x p μ :=
    fun t ht => by
      have hconv := (convex_concaveVarianceSet γ x p μ) hσstar hσ2 (sub_nonneg.mpr ht.2) ht.1
        (sub_add_cancel 1 t)
      convert hconv using 1
      ext k; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]; ring
  have hg0 : HasDerivAt g 0 (0 : ℝ) := by
    have hpath0 := ((hasDerivAt_id (0 : ℝ)).smul_const (σ2 - σstar))
    have hpath1 := (hasDerivAt_const (0 : ℝ) σstar).fun_add hpath0
    have hpath : HasDerivAt (fun t : ℝ => σstar + t • (σ2 - σstar)) (σ2 - σstar) (0 : ℝ) := by
      rw [zero_add, one_smul] at hpath1; exact hpath1
    have hF := hasFDerivAt_mstepQ_sigma hg x p μ hσstar.1
    rw [show σstar = σstar + (0 : ℝ) • (σ2 - σstar) from by simp] at hF
    have hg0_raw := hF.comp_hasDerivAt (0 : ℝ) hpath
    exact hg0_raw.congr_deriv (by simp [hgrad])
  have hg_mid : g (1 / 2) ≤ g 0 := by
    have hslope : ∀ t ∈ Set.Ioo (0 : ℝ) 1, (g (1 / 2) - g 0) / (1 / 2) ≤
        (g (t * (1 / 2)) - g 0) / (t * (1 / 2)) := fun t ht => by
      have hconc := hsc.concaveOn.2 hσstar (hseg (1 / 2) ⟨by norm_num, by norm_num⟩)
        (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
      have hpt : (1 - t) • σstar + t • (σstar + (1 / 2 : ℝ) • (σ2 - σstar)) =
          σstar + (t * (1 / 2)) • (σ2 - σstar) := by
        ext k; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]; ring
      rw [hpt] at hconc; dsimp only at hconc; rw [smul_eq_mul, smul_eq_mul] at hconc
      have hbound : t * (g (1 / 2) - g 0) ≤ g (t * (1 / 2)) - g 0 := by
        dsimp [g]; simp only [zero_smul, add_zero]; linarith
      rw [div_le_div_iff₀ (by norm_num) (mul_pos ht.1 (by norm_num))]
      nlinarith [ht.1]
    have hmul : Filter.Tendsto (fun t : ℝ => t * (1 / 2 : ℝ))
        (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (((Filter.tendsto_id.mul_const (1 / 2 : ℝ)).mono_left nhdsWithin_le_nhds).trans_eq
          (by simp))
        (eventually_nhdsWithin_of_forall fun t ht => mul_pos ht (by norm_num))
    have htend : Filter.Tendsto (fun t : ℝ => (g (t * (1 / 2)) - g 0) / (t * (1 / 2)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      simpa [Function.comp_def, add_zero, div_eq_inv_mul] using
        hg0.tendsto_slope_zero_right.comp hmul
    have hev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        (g (1 / 2) - g 0) / (1 / 2) ≤ (g (t * (1 / 2)) - g 0) / (t * (1 / 2)) := by
      filter_upwards [Filter.inter_mem self_mem_nhdsWithin
        (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one))] with t ht
      exact hslope t ⟨ht.1, ht.2⟩
    have hle0 := ge_of_tendsto htend hev
    linarith
  have hstrict := hsc.2 hσstar hσ2 hne.symm (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hpt : (1 / 2 : ℝ) • σstar + (1 / 2 : ℝ) • σ2 = σstar + (1 / 2 : ℝ) • (σ2 - σstar) := by
    ext k; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]; ring
  dsimp only at hstrict; rw [hpt, smul_eq_mul, smul_eq_mul] at hstrict
  have hg0_eq : g 0 = mstepQ γ x p μ σstar := by simp [g]
  linarith

end ConcaveRegion

section FisherScoring

variable {N M : ℕ}

/-- Variance-block Fisher information matrix
`I = (1/2) ∑ m, (g_m / V_m²) q^(m) q^(m)ᵀ` (`prop:mstep-fisher`). -/
def fisherInfo (γ : Fin N → Fin M → ℝ) (p : Fin M → ℝ) (σ2 : Fin 2 → ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / 2 : ℝ) • ∑ m, (nodeG γ m / (nodeVar p m σ2) ^ 2) •
    Matrix.vecMulVec (qVec p m) (qVec p m)

/-- Fisher scoring / IRLS variance update `T(σ²)` (`prop:mstep-fisher`). -/
def fisherUpdate (γ : Fin N → Fin M → ℝ) (x : Fin N → ℝ) (p : Fin M → ℝ)
    (μ σ2 : Fin 2 → ℝ) : Fin 2 → ℝ :=
  (∑ m, (nodeG γ m / (nodeVar p m σ2) ^ 2) • Matrix.vecMulVec (qVec p m) (qVec p m))⁻¹ *ᵥ
    (∑ m, (nodeG γ m / (nodeVar p m σ2) ^ 2 * nodeMeanSqRes γ x p m μ) • qVec p m)

/-- Remainder matrix `R = ∑ m, (g_m (V_m - ē_m) / V_m³) q^(m) q^(m)ᵀ` (`prop:mstep-fisher`). -/
def fisherRemainder (γ : Fin N → Fin M → ℝ) (x : Fin N → ℝ) (p : Fin M → ℝ)
    (μ σ2 : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ∑ m, (nodeG γ m * (nodeVar p m σ2 - nodeMeanSqRes γ x p m μ) / (nodeVar p m σ2) ^ 3) •
    Matrix.vecMulVec (qVec p m) (qVec p m)

lemma fisherInfo_isHermitian (γ : Fin N → Fin M → ℝ) (p : Fin M → ℝ) (σ2 : Fin 2 → ℝ) :
    (fisherInfo γ p σ2).IsHermitian := by
  ext i j; simp [fisherInfo, Matrix.sum_apply, Matrix.vecMulVec, mul_comm]

lemma fisherRemainder_isHermitian (γ : Fin N → Fin M → ℝ) (x : Fin N → ℝ) (p : Fin M → ℝ)
    (μ σ2 : Fin 2 → ℝ) :
    (fisherRemainder γ x p μ σ2).IsHermitian :=
  sum_smul_vecMulVec_isHermitian _ _

/-- Positive definiteness of the variance-block Fisher information `I` (`prop:mstep-fisher`). -/
theorem fisherInfo_posDef {γ : Fin N → Fin M → ℝ} (hg : ∀ m, 0 < nodeG γ m)
    {p : Fin M → ℝ} (hspan : Submodule.span ℝ (Set.range (qVec p)) = ⊤)
    {σ2 : Fin 2 → ℝ} (hσ : ∀ k, 0 < σ2 k) :
    (fisherInfo γ p σ2).PosDef := by
  have heq : fisherInfo γ p σ2 = ∑ m, ((1 / 2 : ℝ) * (nodeG γ m / (nodeVar p m σ2) ^ 2)) •
      Matrix.vecMulVec (qVec p m) (qVec p m) := by simp [fisherInfo, Finset.smul_sum, smul_smul]
  rw [heq]
  refine sum_smul_vecMulVec_posDef (fun m => ?_) hspan
  have hVpos : 0 < nodeVar p m σ2 := nodeVar_pos hσ m
  have hgm := hg m
  positivity

lemma isUnit_fisherInfo_det {γ : Fin N → Fin M → ℝ} (hg : ∀ m, 0 < nodeG γ m)
    {p : Fin M → ℝ} (hspan : Submodule.span ℝ (Set.range (qVec p)) = ⊤)
    {σ2 : Fin 2 → ℝ} (hσ : ∀ k, 0 < σ2 k) :
    IsUnit (fisherInfo γ p σ2).det :=
  isUnit_iff_ne_zero.mpr (fisherInfo_posDef hg hspan hσ).det_pos.ne'

/-- Equivalence of the IRLS variance update with Fisher scoring `T(σ²) = σ² + I⁻¹ U`
(`prop:mstep-fisher`). -/
theorem fisherUpdate_eq_add_inv_mulVec_grad {γ : Fin N → Fin M → ℝ} (hg : ∀ m, 0 < nodeG γ m)
    (x : Fin N → ℝ) {p : Fin M → ℝ} (hspan : Submodule.span ℝ (Set.range (qVec p)) = ⊤)
    (μ : Fin 2 → ℝ) {σ2 : Fin 2 → ℝ} (hσ : ∀ k, 0 < σ2 k) :
    fisherUpdate γ x p μ σ2 = σ2 + (fisherInfo γ p σ2)⁻¹ *ᵥ gradQSigma γ x p μ σ2 := by
  let I := fisherInfo γ p σ2
  have hIunit : IsUnit I.det := isUnit_fisherInfo_det hg hspan hσ
  have hW : (∑ m, (nodeG γ m / (nodeVar p m σ2) ^ 2) •
      Matrix.vecMulVec (qVec p m) (qVec p m)) = (2 : ℝ) • I := by simp [I, fisherInfo, smul_smul]
  have hWinv : ((2 : ℝ) • I)⁻¹ = (1 / 2 : ℝ) • I⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_nonsing_inv _ hIunit]; norm_num
  have hIU : I *ᵥ σ2 + gradQSigma γ x p μ σ2 = (1 / 2 : ℝ) •
      ∑ m, (nodeG γ m / (nodeVar p m σ2) ^ 2 * nodeMeanSqRes γ x p m μ) • qVec p m := by
    ext k
    simp only [I, fisherInfo, Matrix.smul_mulVec, Matrix.sum_mulVec, mulVec_vecMulVec,
      gradQSigma, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ => by dsimp only [nodeVar]; ring
  unfold fisherUpdate
  rw [hW, hWinv, Matrix.smul_mulVec]
  have hrhs : (∑ m, (nodeG γ m / (nodeVar p m σ2) ^ 2 * nodeMeanSqRes γ x p m μ) • qVec p m) =
      (2 : ℝ) • (I *ᵥ σ2 + gradQSigma γ x p μ σ2) := by rw [hIU, smul_smul]; norm_num
  rw [hrhs, Matrix.mulVec_smul, smul_smul]
  norm_num
  rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hIunit, Matrix.one_mulVec]

/-- Fixed points of `fisherUpdate` coincide with stationary points of `Q` in `σ²`
(`prop:mstep-fisher`). -/
theorem fisherUpdate_fixed_iff_grad_eq_zero {γ : Fin N → Fin M → ℝ} (hg : ∀ m, 0 < nodeG γ m)
    (x : Fin N → ℝ) {p : Fin M → ℝ} (hspan : Submodule.span ℝ (Set.range (qVec p)) = ⊤)
    (μ : Fin 2 → ℝ) {σ2 : Fin 2 → ℝ} (hσ : ∀ k, 0 < σ2 k) :
    fisherUpdate γ x p μ σ2 = σ2 ↔ gradQSigma γ x p μ σ2 = 0 := by
  rw [fisherUpdate_eq_add_inv_mulVec_grad hg x hspan μ hσ]
  have hIunit : IsUnit (fisherInfo γ p σ2).det := isUnit_fisherInfo_det hg hspan hσ
  constructor
  · intro h
    have hinv : (fisherInfo γ p σ2)⁻¹ *ᵥ gradQSigma γ x p μ σ2 = 0 := by
      simpa using congrArg (fun v => v - σ2) h
    have hmul := congrArg (fun v => fisherInfo γ p σ2 *ᵥ v) hinv
    simpa [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hIunit, Matrix.one_mulVec] using hmul
  · intro h; simp [h]

/-- Whenever `gradQSigma ≠ 0`, `fisherUpdate σ² - σ²` is a strict ascent direction for `Q`
(`prop:mstep-fisher`). -/
theorem dotProduct_gradQSigma_fisherStep_pos {γ : Fin N → Fin M → ℝ} (hg : ∀ m, 0 < nodeG γ m)
    (x : Fin N → ℝ) {p : Fin M → ℝ} (hspan : Submodule.span ℝ (Set.range (qVec p)) = ⊤)
    (μ : Fin 2 → ℝ) {σ2 : Fin 2 → ℝ} (hσ : ∀ k, 0 < σ2 k)
    (hgrad : gradQSigma γ x p μ σ2 ≠ 0) :
    0 < dotProduct (gradQSigma γ x p μ σ2) (fisherUpdate γ x p μ σ2 - σ2) := by
  rw [fisherUpdate_eq_add_inv_mulVec_grad hg x hspan μ hσ, add_sub_cancel_left]
  let I := fisherInfo γ p σ2
  have hIunit : IsUnit I.det := isUnit_fisherInfo_det hg hspan hσ
  let y := I⁻¹ *ᵥ gradQSigma γ x p μ σ2
  have hy_ne : y ≠ 0 := fun hy => hgrad <| by
    have hmul := congrArg (fun v => I *ᵥ v) hy
    simpa [y, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hIunit, Matrix.one_mulVec] using hmul
  have hgrad_eq : gradQSigma γ x p μ σ2 = I *ᵥ y := by
    simp [y, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hIunit, Matrix.one_mulVec]
  calc 0 < dotProduct y (I *ᵥ y) := by
        simpa [star_trivial] using (fisherInfo_posDef hg hspan hσ).dotProduct_mulVec_pos hy_ne
    _ = dotProduct (I *ᵥ y) y := dotProduct_comm _ _
    _ = dotProduct (gradQSigma γ x p μ σ2) y := by rw [hgrad_eq]

/-- Hessian decomposition `H = -I + R` (`prop:mstep-fisher`). -/
theorem mstepHessSigma_eq_neg_fisherInfo_add_fisherRemainder (γ : Fin N → Fin M → ℝ)
    (x : Fin N → ℝ) (p : Fin M → ℝ) (μ : Fin 2 → ℝ) {σ2 : Fin 2 → ℝ} (hσ : ∀ k, 0 < σ2 k) :
    mstepHessSigma γ x p μ σ2 = -fisherInfo γ p σ2 + fisherRemainder γ x p μ σ2 := by
  ext i j
  simp only [mstepHessSigma, fisherInfo, fisherRemainder, Matrix.add_apply, Matrix.neg_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [Matrix.vecMulVec_apply]
  have hVne : nodeVar p m σ2 ≠ 0 := (nodeVar_pos hσ m).ne'
  field_simp [hVne]; ring

private lemma differentiableAt_fisherInfo_entry {γ : Fin N → Fin M → ℝ}
    {p : Fin M → ℝ} {σstar : Fin 2 → ℝ} (hσ : ∀ k, 0 < σstar k) (i j : Fin 2) :
    DifferentiableAt ℝ (fun σ => fisherInfo γ p σ i j) σstar := by
  have hfn : (fun σ => fisherInfo γ p σ i j) = fun σ =>
      (1 / 2 : ℝ) * ∑ m, (nodeG γ m * qVec p m i * qVec p m j) * (nodeVar p m σ) ^ (-2 : ℤ) := by
    ext σ
    simp only [fisherInfo, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply, zpow_neg, zpow_two]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [Matrix.vecMulVec_apply]; ring
  rw [hfn]
  refine DifferentiableAt.const_mul (DifferentiableAt.fun_sum fun m _ => ?_) _
  exact DifferentiableAt.const_mul (DifferentiableAt.zpow
    (hasFDerivAt_nodeVar p m σstar).differentiableAt (Or.inl (nodeVar_pos hσ m).ne')) _

private lemma differentiableAt_fisherInfo_inv_entry {γ : Fin N → Fin M → ℝ}
    (hg : ∀ m, 0 < nodeG γ m) {p : Fin M → ℝ}
    (hspan : Submodule.span ℝ (Set.range (qVec p)) = ⊤)
    {σstar : Fin 2 → ℝ} (hσ : ∀ k, 0 < σstar k) (i j : Fin 2) :
    DifferentiableAt ℝ (fun σ => (fisherInfo γ p σ)⁻¹ i j) σstar := by
  have hinv : (fun σ => (fisherInfo γ p σ)⁻¹ i j) =
      fun σ => (fisherInfo γ p σ).det⁻¹ * (fisherInfo γ p σ).adjugate i j := by
    ext σ; simp [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv]
  rw [hinv]
  have hdet : DifferentiableAt ℝ (fun σ => (fisherInfo γ p σ).det) σstar := by
    have hdet_eq : (fun σ => (fisherInfo γ p σ).det) = fun σ =>
        fisherInfo γ p σ 0 0 * fisherInfo γ p σ 1 1 -
          fisherInfo γ p σ 0 1 * fisherInfo γ p σ 1 0 := by ext σ; exact Matrix.det_fin_two _
    rw [hdet_eq]
    exact ((differentiableAt_fisherInfo_entry hσ 0 0).mul
      (differentiableAt_fisherInfo_entry hσ 1 1)).sub
      ((differentiableAt_fisherInfo_entry hσ 0 1).mul
      (differentiableAt_fisherInfo_entry hσ 1 0))
  have hadj : DifferentiableAt ℝ (fun σ => (fisherInfo γ p σ).adjugate i j) σstar := by
    fin_cases i <;> fin_cases j <;> simp only [Matrix.adjugate_fin_two]
    · exact differentiableAt_fisherInfo_entry hσ 1 1
    · exact (differentiableAt_fisherInfo_entry hσ 0 1).neg
    · exact (differentiableAt_fisherInfo_entry hσ 1 0).neg
    · exact differentiableAt_fisherInfo_entry hσ 0 0
  exact (hdet.inv (isUnit_fisherInfo_det hg hspan hσ).ne_zero).mul hadj

/-- Fréchet derivative of `fisherUpdate` at a fixed point `σ⋆` is `I⁻¹ R` (`prop:mstep-fisher`). -/
theorem hasFDerivAt_fisherUpdate_at_fixed {γ : Fin N → Fin M → ℝ} (hg : ∀ m, 0 < nodeG γ m)
    (x : Fin N → ℝ) {p : Fin M → ℝ} (hspan : Submodule.span ℝ (Set.range (qVec p)) = ⊤)
    (μ : Fin 2 → ℝ) {σstar : Fin 2 → ℝ} (hσ : ∀ k, 0 < σstar k)
    (hfixed : gradQSigma γ x p μ σstar = 0) :
    HasFDerivAt (fisherUpdate γ x p μ)
      (((fisherInfo γ p σstar)⁻¹ * fisherRemainder γ x p μ σstar).toLin'.toContinuousLinearMap)
      σstar := by
  have hev : fisherUpdate γ x p μ =ᶠ[nhds σstar]
      fun σ => σ + (fisherInfo γ p σ)⁻¹ *ᵥ gradQSigma γ x p μ σ := by
    have hopen : IsOpen (⋂ k : Fin 2, {σ : Fin 2 → ℝ | 0 < σ k}) :=
      isOpen_iInter_of_finite fun k => isOpen_lt continuous_const (continuous_apply k)
    filter_upwards [hopen.mem_nhds (by simpa [Set.mem_iInter] using hσ)] with σ hσ'
    exact fisherUpdate_eq_add_inv_mulVec_grad hg x hspan μ (by simpa [Set.mem_iInter] using hσ')
  refine HasFDerivAt.congr_of_eventuallyEq ?_ hev
  have hhess := hasFDerivAt_gradQSigma γ x p μ hσ
  have hprod : HasFDerivAt (fun σ => (fisherInfo γ p σ)⁻¹ *ᵥ gradQSigma γ x p μ σ)
      (((fisherInfo γ p σstar)⁻¹ *
        mstepHessSigma γ x p μ σstar).toLin'.toContinuousLinearMap) σstar := by
    have hpi : ∀ i : Fin 2, HasFDerivAt
        (fun σ => ((fisherInfo γ p σ)⁻¹ *ᵥ gradQSigma γ x p μ σ) i)
        (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ => ℝ) i ∘L
          ((fisherInfo γ p σstar)⁻¹ * mstepHessSigma γ x p μ σstar).toLin'.toContinuousLinearMap)
        σstar := fun i => by
      have hcoord : (fun σ => ((fisherInfo γ p σ)⁻¹ *ᵥ gradQSigma γ x p μ σ) i) =
          fun σ => ∑ j : Fin 2, (fisherInfo γ p σ)⁻¹ i j * gradQSigma γ x p μ σ j := by
        ext σ; simp [Matrix.mulVec, dotProduct]
      rw [hcoord]
      have hterm : ∀ j : Fin 2, HasFDerivAt
          (fun σ => (fisherInfo γ p σ)⁻¹ i j * gradQSigma γ x p μ σ j)
          ((fisherInfo γ p σstar)⁻¹ i j •
            (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ => ℝ) j ∘L
              (mstepHessSigma γ x p μ σstar).toLin'.toContinuousLinearMap)) σstar := fun j => by
        have hf := (differentiableAt_fisherInfo_inv_entry hg hspan hσ i j).hasFDerivAt
        have hg_deriv : HasFDerivAt (fun σ => gradQSigma γ x p μ σ j)
            (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ => ℝ) j ∘L
              (mstepHessSigma γ x p μ σstar).toLin'.toContinuousLinearMap) σstar :=
          (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ => ℝ) j).hasFDerivAt.comp
            σstar hhess
        have hzero : gradQSigma γ x p μ σstar j = 0 := congrFun hfixed j
        refine (hf.fun_mul hg_deriv).congr_fderiv ?_
        simp [hzero]
      refine (HasFDerivAt.fun_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin 2))) =>
        hterm j).congr_fderiv ?_
      ext v
      simp only [add_apply, smul_apply, smul_eq_mul,
        ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.proj_apply,
        LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
        Matrix.mul_apply, Fin.sum_univ_two]
      ring
    refine (hasFDerivAt_pi.mpr hpi).congr_fderiv ?_
    ext v k; simp
  refine ((hasFDerivAt_id σstar).add hprod).congr_fderiv ?_
  ext v k
  have hdec := mstepHessSigma_eq_neg_fisherInfo_add_fisherRemainder γ x p μ hσ
  have hIunit : IsUnit (fisherInfo γ p σstar).det := isUnit_fisherInfo_det hg hspan hσ
  simp only [add_apply, ContinuousLinearMap.id_apply, LinearMap.coe_toContinuousLinearMap',
    Matrix.toLin'_apply]
  have hmat : ((fisherInfo γ p σstar)⁻¹ * fisherRemainder γ x p μ σstar) *ᵥ v =
      v + ((fisherInfo γ p σstar)⁻¹ * mstepHessSigma γ x p μ σstar) *ᵥ v := by
    rw [hdec, Matrix.mul_add, Matrix.mul_neg, Matrix.nonsing_inv_mul _ hIunit,
      Matrix.add_mulVec, Matrix.neg_mulVec, Matrix.one_mulVec]
    abel
  exact (congrFun hmat k).symm

private lemma exists_diag_similarity_of_posDef_mul_hermitian {I R : Matrix (Fin 2) (Fin 2) ℝ}
    (hIpos : I.PosDef) (hR : R.IsHermitian) :
    ∃ (P Pinv : Matrix (Fin 2) (Fin 2) ℝ) (lam : Fin 2 → ℝ),
      Pinv * P = 1 ∧ P * Pinv = 1 ∧ Pinv * (I⁻¹ * R) * P = Matrix.diagonal lam := by
  let hI := hIpos.isHermitian
  let U : Matrix (Fin 2) (Fin 2) ℝ := hI.eigenvectorUnitary
  let d : Fin 2 → ℝ := hI.eigenvalues
  have hd_pos : ∀ i, 0 < d i := fun i => hIpos.eigenvalues_pos i
  have hI_spec : I = U * Matrix.diagonal d * star U := by
    simpa [U, d, Unitary.conjStarAlgAut_apply] using hI.spectral_theorem
  have hU_star_mul : star U * U = 1 := Unitary.coe_star_mul_self hI.eigenvectorUnitary
  have hU_mul_star : U * star U = 1 := Unitary.coe_mul_star_self hI.eigenvectorUnitary
  have hU_conj_mul : ∀ f g : Fin 2 → ℝ, (U * Matrix.diagonal f * star U) *
      (U * Matrix.diagonal g * star U) = U * (Matrix.diagonal f * Matrix.diagonal g) * star U :=
    fun f g => by
      calc U * Matrix.diagonal f * star U * (U * Matrix.diagonal g * star U)
          = U * (Matrix.diagonal f * ((star U * U) * (Matrix.diagonal g * star U))) := by
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [hU_star_mul]; simp only [Matrix.one_mul, Matrix.mul_assoc]
  have hU_diag_one : ∀ f g : Fin 2 → ℝ, (∀ i, f i * g i = 1) →
      (U * Matrix.diagonal f * star U) * (U * Matrix.diagonal g * star U) = 1 := fun f g hfg => by
    rw [hU_conj_mul, Matrix.diagonal_mul_diagonal]
    have hdiag : Matrix.diagonal (fun i => f i * g i) = 1 := by
      ext i j; by_cases hij : i = j
      · subst hij; simp [hfg i]
      · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
    rw [hdiag, Matrix.mul_one, hU_mul_star]
  let S : Matrix (Fin 2) (Fin 2) ℝ :=
    U * Matrix.diagonal (fun i => (Real.sqrt (d i))⁻¹) * star U
  let Sinv : Matrix (Fin 2) (Fin 2) ℝ :=
    U * Matrix.diagonal (fun i => Real.sqrt (d i)) * star U
  have hS_sq : S * S = I⁻¹ := by
    refine (Matrix.inv_eq_left_inv ?_).symm
    calc S * S * I = (U * (Matrix.diagonal (fun i => (Real.sqrt (d i))⁻¹) *
            Matrix.diagonal (fun i => (Real.sqrt (d i))⁻¹)) * star U) *
            (U * Matrix.diagonal d * star U) := by
          rw [← hU_conj_mul, ← hI_spec]
      _ = U * (Matrix.diagonal (fun i => (Real.sqrt (d i))⁻¹ * (Real.sqrt (d i))⁻¹) *
            Matrix.diagonal d) * star U := by
          rw [Matrix.diagonal_mul_diagonal, hU_conj_mul]
      _ = 1 := by
          rw [Matrix.diagonal_mul_diagonal]
          have hdiag : Matrix.diagonal (fun i =>
              (Real.sqrt (d i))⁻¹ * (Real.sqrt (d i))⁻¹ * d i) = 1 := by
            ext i j; by_cases hij : i = j
            · subst hij; simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
              have hsq : Real.sqrt (d i) ^ 2 = d i := Real.sq_sqrt (hd_pos i).le
              rw [show (Real.sqrt (d i))⁻¹ * (Real.sqrt (d i))⁻¹ * d i =
                (Real.sqrt (d i))⁻¹ * (Real.sqrt (d i))⁻¹ * Real.sqrt (d i) ^ 2 by rw [hsq]]
              field_simp [(Real.sqrt_pos.mpr (hd_pos i)).ne']
            · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
          rw [hdiag, Matrix.mul_one, hU_mul_star]
  have hS_inv : S * Sinv = 1 :=
    hU_diag_one _ _ fun i => inv_mul_cancel₀ (Real.sqrt_pos.mpr (hd_pos i)).ne'
  have hSinv_S : Sinv * S = 1 :=
    hU_diag_one _ _ fun i => mul_inv_cancel₀ (Real.sqrt_pos.mpr (hd_pos i)).ne'
  have hS_sym : S.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    simp only [S, Matrix.transpose_mul, Matrix.diagonal_transpose]
    have hstar : star U = Uᵀ := Matrix.conjTranspose_eq_transpose_of_trivial U
    rw [hstar, Matrix.transpose_transpose, Matrix.mul_assoc]
  let B : Matrix (Fin 2) (Fin 2) ℝ := S * R * S
  have hS_t : Sᵀ = S := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hS_sym.eq
  have hR_t : Rᵀ = R := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hR.eq
  have hB : B.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    calc (S * R * S)ᵀ = Sᵀ * (S * R)ᵀ := Matrix.transpose_mul (S * R) S
      _ = Sᵀ * (Rᵀ * Sᵀ) := by rw [Matrix.transpose_mul S R]
      _ = S * (R * S) := by rw [hS_t, hR_t]
      _ = S * R * S := (Matrix.mul_assoc S R S).symm
  let V : Matrix (Fin 2) (Fin 2) ℝ := hB.eigenvectorUnitary
  let lam : Fin 2 → ℝ := hB.eigenvalues
  have hB_spec : B = V * Matrix.diagonal lam * star V := by
    simpa [V, lam, Unitary.conjStarAlgAut_apply] using hB.spectral_theorem
  have hV_star_mul : star V * V = 1 := Unitary.coe_star_mul_self hB.eigenvectorUnitary
  have hV_mul_star : V * star V = 1 := Unitary.coe_mul_star_self hB.eigenvectorUnitary
  refine ⟨S * V, star V * Sinv, lam, ?_, ?_, ?_⟩
  · calc (star V * Sinv) * (S * V) = star V * (Sinv * S) * V := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hSinv_S, Matrix.mul_one, hV_star_mul]
  · calc (S * V) * (star V * Sinv) = S * (V * star V) * Sinv := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hV_mul_star, Matrix.mul_one, hS_inv]
  · have hM_eq : I⁻¹ * R = S * S * R := by rw [hS_sq]
    have hassoc : (star V * Sinv) * (S * S * R) * (S * V) =
        star V * ((Sinv * S) * (S * R * S)) * V := by
      simp only [Matrix.mul_assoc]
    rw [hM_eq, hassoc, hSinv_S, Matrix.one_mul]
    change star V * B * V = Matrix.diagonal lam
    rw [hB_spec]
    calc star V * (V * Matrix.diagonal lam * star V) * V
        = (star V * V) * Matrix.diagonal lam * (star V * V) := by simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal lam := by rw [hV_star_mul, Matrix.one_mul, Matrix.mul_one]

/-- Local linear convergence of `fisherUpdate` near a fixed point `σ⋆` when the spectral radius
of `I⁻¹ R` is strictly less than `ρ < 1` (`prop:mstep-fisher`). -/
theorem fisherUpdate_local_linear_convergence {γ : Fin N → Fin M → ℝ} (hg : ∀ m, 0 < nodeG γ m)
    (x : Fin N → ℝ) {p : Fin M → ℝ} (hspan : Submodule.span ℝ (Set.range (qVec p)) = ⊤)
    (μ : Fin 2 → ℝ) {σstar : Fin 2 → ℝ} (hσ : ∀ k, 0 < σstar k)
    (hfixed : gradQSigma γ x p μ σstar = 0)
    {ρ : ℝ} (hspec : spectralRadius ℝ
      (((fisherInfo γ p σstar)⁻¹ * fisherRemainder γ x p μ σstar).toLin') < ENNReal.ofReal ρ)
    (hρ_lt : ρ < 1) :
    ∃ δ > 0, ∃ C > 0, ∀ σ0 ∈ Metric.ball σstar δ, ∀ k : ℕ,
      ‖(fisherUpdate γ x p μ)^[k] σ0 - σstar‖ ≤ C * ρ ^ k * ‖σ0 - σstar‖ := by
  have hρ_pos : 0 < ρ := by
    by_contra hle
    have h0 : ENNReal.ofReal ρ = 0 := ENNReal.ofReal_of_nonpos (not_lt.mp hle)
    rw [h0] at hspec; exact not_lt_zero hspec
  let M := (fisherInfo γ p σstar)⁻¹ * fisherRemainder γ x p μ σstar
  obtain ⟨P, Pinv, lam, hP_inv, hP_inv_right, hdiag_M⟩ :=
    exists_diag_similarity_of_posDef_mul_hermitian (fisherInfo_posDef hg hspan hσ)
      (fisherRemainder_isHermitian γ x p μ σstar)
  have mulVec_assoc : ∀ (A B : Matrix (Fin 2) (Fin 2) ℝ) (w : Fin 2 → ℝ),
      A *ᵥ (B *ᵥ w) = (A * B) *ᵥ w := fun A B w => by rw [← Matrix.mulVec_mulVec]
  have hlam_spec : ∀ i : Fin 2, lam i ∈ spectrum ℝ M.toLin' := fun i => by
    by_contra hnot
    rw [spectrum.notMem_iff, isUnit_iff_exists_inv'] at hnot
    obtain ⟨L, hL⟩ := hnot
    let v : Fin 2 → ℝ := P *ᵥ Pi.single i 1
    have hv1 : Pinv *ᵥ v = Pi.single i 1 := by
      simp only [v, Matrix.mulVec_mulVec, hP_inv, Matrix.one_mulVec]
    have hv_ne : v ≠ 0 := fun hv0 => by
      rw [hv0, Matrix.mulVec_zero] at hv1; simpa using congrFun hv1 i
    have hv_eig : M *ᵥ v = lam i • v := by
      have h1 : Pinv *ᵥ (M *ᵥ v) = lam i • (Pinv *ᵥ v) := by
        calc Pinv *ᵥ (M *ᵥ v) = (Pinv * M * P) *ᵥ Pi.single i 1 := by
              simp only [v, Matrix.mulVec_mulVec, Matrix.mul_assoc]
          _ = Matrix.diagonal lam *ᵥ Pi.single i 1 := by rw [hdiag_M]
          _ = lam i • Pi.single i 1 := by ext j; simp [Pi.single_apply]
          _ = lam i • (Pinv *ᵥ v) := by rw [hv1]
      have h2 := congrArg (fun w => P *ᵥ w) h1
      rw [Matrix.mulVec_smul] at h2
      have hL2 : P *ᵥ (Pinv *ᵥ (M *ᵥ v)) = M *ᵥ v := by
        rw [mulVec_assoc P Pinv (M *ᵥ v), hP_inv_right, Matrix.one_mulVec]
      have hR2 : P *ᵥ (Pinv *ᵥ v) = v := by
        rw [mulVec_assoc P Pinv v, hP_inv_right, Matrix.one_mulVec]
      rwa [hL2, hR2] at h2
    have hzero : (algebraMap ℝ ((Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) (lam i) - M.toLin') v = 0 := by
      simp [Algebra.algebraMap_eq_smul_one, LinearMap.sub_apply, Matrix.toLin'_apply, hv_eig]
    have hL_v : (L * (algebraMap ℝ _ (lam i) - M.toLin')) v = L 0 := by
      change L ((algebraMap ℝ _ (lam i) - M.toLin') v) = L 0; rw [hzero]
    rw [hL] at hL_v
    exact hv_ne (by simpa using hL_v)
  have hlam_bound : ∀ i : Fin 2, |lam i| < ρ := fun i => by
    have hle : (‖lam i‖₊ : ℝ≥0∞) ≤ spectralRadius ℝ M.toLin' := by
      rw [spectralRadius_eq_of_unital]; exact le_biSup (fun k => (‖k‖₊ : ℝ≥0∞)) (hlam_spec i)
    have hlt := hle.trans_lt hspec
    rw [ENNReal.ofReal_eq_coe_nnreal hρ_pos.le, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe] at hlt
    simpa [Real.norm_eq_abs] using hlt
  let r : ℝ := max |lam 0| |lam 1|
  have hr_nonneg : 0 ≤ r := le_trans (abs_nonneg _) (le_max_left _ _)
  have hr_lt : r < ρ := max_lt (hlam_bound 0) (hlam_bound 1)
  have hM_contr : ∀ v : Fin 2 → ℝ, ‖Pinv *ᵥ (M *ᵥ v)‖ ≤ r * ‖Pinv *ᵥ v‖ := fun v => by
    have heq : Pinv *ᵥ (M *ᵥ v) = Matrix.diagonal lam *ᵥ (Pinv *ᵥ v) := by
      calc Pinv *ᵥ (M *ᵥ v) = Pinv *ᵥ (M *ᵥ (P *ᵥ (Pinv *ᵥ v))) := by
            conv_rhs => rw [mulVec_assoc P Pinv v, hP_inv_right, Matrix.one_mulVec]
        _ = (Pinv * M * P) *ᵥ (Pinv *ᵥ v) := by simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = Matrix.diagonal lam *ᵥ (Pinv *ᵥ v) := by rw [hdiag_M]
    rw [heq, pi_norm_le_iff_of_nonneg (mul_nonneg hr_nonneg (norm_nonneg _))]
    intro i; simp only [Matrix.mulVec_diagonal, Real.norm_eq_abs, abs_mul]
    have hli : |lam i| ≤ r := by fin_cases i <;> [exact le_max_left _ _; exact le_max_right _ _]
    exact mul_le_mul hli (norm_le_pi_norm (Pinv *ᵥ v) i) (abs_nonneg _) hr_nonneg
  let Pclm : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) := P.toLin'.toContinuousLinearMap
  let Pinvclm : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) := Pinv.toLin'.toContinuousLinearMap
  let C₁ : ℝ := ‖Pclm‖ + 1
  let C₂ : ℝ := ‖Pinvclm‖ + 1
  have hC₁pos : 0 < C₁ := by dsimp [C₁]; linarith [norm_nonneg Pclm]
  have hC₂pos : 0 < C₂ := by dsimp [C₂]; linarith [norm_nonneg Pinvclm]
  have hPbound : ∀ v : Fin 2 → ℝ, ‖v‖ ≤ C₁ * ‖Pinv *ᵥ v‖ := fun v => by
    have hv : v = Pclm (Pinv *ᵥ v) := by
      simp [Pclm, Matrix.mulVec_mulVec, hP_inv_right, Matrix.one_mulVec]
    calc ‖v‖ = ‖Pclm (Pinv *ᵥ v)‖ := by conv_lhs => rw [hv]
      _ ≤ ‖Pclm‖ * ‖Pinv *ᵥ v‖ := Pclm.le_opNorm _
      _ ≤ C₁ * ‖Pinv *ᵥ v‖ := mul_le_mul_of_nonneg_right (by dsimp [C₁]; linarith) (norm_nonneg _)
  have hPinvbound : ∀ v : Fin 2 → ℝ, ‖Pinv *ᵥ v‖ ≤ C₂ * ‖v‖ := fun v => by
    calc ‖Pinv *ᵥ v‖ = ‖Pinvclm v‖ := rfl
      _ ≤ ‖Pinvclm‖ * ‖v‖ := Pinvclm.le_opNorm _
      _ ≤ C₂ * ‖v‖ := mul_le_mul_of_nonneg_right (by dsimp [C₂]; linarith) (norm_nonneg _)
  let ε : ℝ := (ρ - r) / (C₁ * C₂)
  have hε : 0 < ε := div_pos (sub_pos.mpr hr_lt) (mul_pos hC₁pos hC₂pos)
  have hfderiv := hasFDerivAt_fisherUpdate_at_fixed hg x hspan μ hσ hfixed
  have hTfixed : fisherUpdate γ x p μ σstar = σstar :=
    (fisherUpdate_fixed_iff_grad_eq_zero hg x hspan μ hσ).mpr hfixed
  have hlo := (hasFDerivAt_iff_isLittleO_nhds_zero.mp hfderiv).bound hε
  rw [Metric.eventually_nhds_iff] at hlo
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hlo
  refine ⟨δ₁ / (C₁ * C₂), div_pos hδ₁_pos (mul_pos hC₁pos hC₂pos), C₁ * C₂,
    mul_pos hC₁pos hC₂pos, fun σ0 hσ0 k => ?_⟩
  have hstep : ∀ σ : Fin 2 → ℝ, ‖Pinv *ᵥ (σ - σstar)‖ < δ₁ / C₁ →
      ‖Pinv *ᵥ (fisherUpdate γ x p μ σ - σstar)‖ ≤ ρ * ‖Pinv *ᵥ (σ - σstar)‖ := fun σ hσb => by
    have hnorm : ‖σ - σstar‖ < δ₁ := by
      have := hPbound (σ - σstar)
      have hmul : C₁ * ‖Pinv *ᵥ (σ - σstar)‖ < C₁ * (δ₁ / C₁) := mul_lt_mul_of_pos_left hσb hC₁pos
      rw [mul_div_cancel₀ _ hC₁pos.ne'] at hmul; linarith
    have hrem := hδ₁ (mem_ball_zero_iff.mpr hnorm)
    rw [hTfixed] at hrem
    have heq : Pinv *ᵥ (fisherUpdate γ x p μ σ - σstar) = Pinv *ᵥ (M *ᵥ (σ - σstar)) +
        Pinv *ᵥ (fisherUpdate γ x p μ σ - σstar - M *ᵥ (σ - σstar)) := by
      rw [← Matrix.mulVec_add]; congr 1; abel
    have hcoeff : C₂ * (ε * C₁) = ρ - r := by dsimp [ε]; field_simp [hC₁pos.ne', hC₂pos.ne']
    have hrem' : ‖fisherUpdate γ x p μ σ - σstar - M *ᵥ (σ - σstar)‖ ≤ ε * ‖σ - σstar‖ := by
      simpa [M, LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply] using hrem
    calc ‖Pinv *ᵥ (fisherUpdate γ x p μ σ - σstar)‖
        ≤ ‖Pinv *ᵥ (M *ᵥ (σ - σstar))‖ +
            ‖Pinv *ᵥ (fisherUpdate γ x p μ σ - σstar - M *ᵥ (σ - σstar))‖ := by
          rw [heq]; exact norm_add_le _ _
      _ ≤ r * ‖Pinv *ᵥ (σ - σstar)‖ +
            C₂ * ‖fisherUpdate γ x p μ σ - σstar - M *ᵥ (σ - σstar)‖ :=
          add_le_add (hM_contr _) (hPinvbound _)
      _ ≤ r * ‖Pinv *ᵥ (σ - σstar)‖ + C₂ * (ε * ‖σ - σstar‖) :=
          add_le_add_right (mul_le_mul_of_nonneg_left hrem' hC₂pos.le) _
      _ ≤ r * ‖Pinv *ᵥ (σ - σstar)‖ + C₂ * (ε * (C₁ * ‖Pinv *ᵥ (σ - σstar)‖)) :=
          add_le_add_right (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hPbound _) hε.le) hC₂pos.le) _
      _ = ρ * ‖Pinv *ᵥ (σ - σstar)‖ := by
          rw [show C₂ * (ε * (C₁ * ‖Pinv *ᵥ (σ - σstar)‖)) =
            (C₂ * (ε * C₁)) * ‖Pinv *ᵥ (σ - σstar)‖ by ring, hcoeff]; ring
  have hσ0_p : ‖Pinv *ᵥ (σ0 - σstar)‖ < δ₁ / C₁ := by
    rw [Metric.mem_ball, dist_eq_norm] at hσ0
    have h1 := hPinvbound (σ0 - σstar)
    have h2 : C₂ * ‖σ0 - σstar‖ < C₂ * (δ₁ / (C₁ * C₂)) := mul_lt_mul_of_pos_left hσ0 hC₂pos
    have h3 : C₂ * (δ₁ / (C₁ * C₂)) = δ₁ / C₁ := by field_simp [hC₁pos.ne', hC₂pos.ne']
    linarith
  have hind : ∀ k : ℕ, ‖Pinv *ᵥ ((fisherUpdate γ x p μ)^[k] σ0 - σstar)‖ ≤
      ρ ^ k * ‖Pinv *ᵥ (σ0 - σstar)‖ ∧
      ‖Pinv *ᵥ ((fisherUpdate γ x p μ)^[k] σ0 - σstar)‖ < δ₁ / C₁ := fun k => by
    induction k with
    | zero => simpa using hσ0_p
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      have hk := hstep _ ih.2
      refine ⟨?_, ?_⟩
      · calc ‖Pinv *ᵥ (fisherUpdate γ x p μ ((fisherUpdate γ x p μ)^[k] σ0) - σstar)‖
            ≤ ρ * ‖Pinv *ᵥ ((fisherUpdate γ x p μ)^[k] σ0 - σstar)‖ := hk
          _ ≤ ρ * (ρ ^ k * ‖Pinv *ᵥ (σ0 - σstar)‖) := mul_le_mul_of_nonneg_left ih.1 hρ_pos.le
          _ = ρ ^ (k + 1) * ‖Pinv *ᵥ (σ0 - σstar)‖ := by ring
      · have hle : ρ * ‖Pinv *ᵥ ((fisherUpdate γ x p μ)^[k] σ0 - σstar)‖ ≤
            1 * ‖Pinv *ᵥ ((fisherUpdate γ x p μ)^[k] σ0 - σstar)‖ :=
          mul_le_mul_of_nonneg_right hρ_lt.le (norm_nonneg _)
        linarith [ih.2]
  calc ‖(fisherUpdate γ x p μ)^[k] σ0 - σstar‖
      ≤ C₁ * ‖Pinv *ᵥ ((fisherUpdate γ x p μ)^[k] σ0 - σstar)‖ := hPbound _
    _ ≤ C₁ * (ρ ^ k * ‖Pinv *ᵥ (σ0 - σstar)‖) := mul_le_mul_of_nonneg_left (hind k).1 hC₁pos.le
    _ ≤ C₁ * (ρ ^ k * (C₂ * ‖σ0 - σstar‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hPinvbound _)
          (pow_nonneg hρ_pos.le _)) hC₁pos.le
    _ = C₁ * C₂ * ρ ^ k * ‖σ0 - σstar‖ := by ring

end FisherScoring

end

end Papers.arxiv_2611_21863
