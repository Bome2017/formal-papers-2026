module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Shvets, "Growing Alphabets in
   Canonical Shuffle Experiments: Likelihood-Ratio Laws, Estimation Bounds, and Low-Budget
   Equivariant Design", arXiv:2603.18080 (v2), https://arxiv.org/abs/2603.18080v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_18080.MultinomialFisher
public import Papers.arxiv_2603_18080.ChiSquareBound

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Matrix.PosDef

/-!
# Near-Vertex Cramér–Rao and Locally Unbiased Minimax Bounds

This module formalizes the near-vertex Cramér–Rao lower bound and locally unbiased minimax
consequences of Alex Shvets,
*"Growing Alphabets in Canonical Shuffle Experiments: Likelihood-Ratio Laws, Estimation Bounds,
and Low-Budget Equivariant Design"* (`arXiv:2603.18080v2`):

1. **Near-vertex geometry and Helmert basis**: near-vertex parameter `nearVertexParam`,
   elementary tangent edge vectors `vertexEdgeVec`, Gram matrix `vertexEdgeGram`, and explicit
   Helmert orthonormal basis `helmertMatrix` of `tangentSubspace`.
2. **Finite-sample Cramér–Rao bound**: positive definiteness
   `posDef_tangentFisher`, AM–HM trace inequality `sq_card_le_trace_mul_trace_inv`, trace upper
   bound `trace_tangentFisher_le`, multivariate Cramér–Rao Loewner bound
   `cramer_rao_tangent_matrix`, and near-vertex risk lower bound `nearVertex_cramer_rao`.
3. **Locally unbiased minimax lower bounds**: channel tangent
   injectivity `IsChannelInjectiveOnTangent`, existence of an unbiased linear estimator on the
   simplex interior, fixed-$\rho$ bound `local_minimax_lower_bound`, and sharp limit
   `local_minimax_lower_bound_sharp`.

## Main declarations

- `Papers.arxiv_2603_18080.nearVertexParam`, `Papers.arxiv_2603_18080.vertexEdgeVec`,
  `Papers.arxiv_2603_18080.vertexEdgeGram`, `Papers.arxiv_2603_18080.helmertMatrix`
- `Papers.arxiv_2603_18080.cramer_rao_tangent_matrix`,
  `Papers.arxiv_2603_18080.trace_inv_tangentFisher_le_histRisk`,
  `Papers.arxiv_2603_18080.nearVertex_cramer_rao`
- `Papers.arxiv_2603_18080.IsChannelInjectiveOnTangent`,
  `Papers.arxiv_2603_18080.LocallyUnbiasedOnInterior`,
  `Papers.arxiv_2603_18080.local_minimax_lower_bound`,
  `Papers.arxiv_2603_18080.local_minimax_lower_bound_sharp`

## Source correspondence

- `04__.tex` (`arXiv:2603.18080v2`):
  `\label{thm:near-vertex-cr}`,
  `\label{cor:local-minimax}`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Finset Filter
open scoped BigOperators ENNReal Matrix Topology

namespace Papers.arxiv_2603_18080

section NearVertexCramerRao

variable {Y : Type*} {d n : ℕ}

/-- Near-vertex parameter $\theta^{(\rho)} = (1 - (d - 1)\rho, \rho, \dots, \rho)$. -/
def nearVertexParam (d : ℕ) (ρ : ℝ) (x : Fin d) : ℝ :=
  if x.1 = 0 then 1 - ((d : ℝ) - 1) * ρ else ρ

/-- Unfolding formula for `nearVertexParam`. -/
lemma nearVertexParam_def (d : ℕ) (ρ : ℝ) :
    nearVertexParam d ρ = fun x : Fin d ↦ if x.1 = 0 then 1 - ((d : ℝ) - 1) * ρ else ρ := rfl

/-- Coordinate evaluation of `nearVertexParam` at index $0$. -/
@[simp, grind =] lemma nearVertexParam_zero (hd : 1 ≤ d) (ρ : ℝ) :
    nearVertexParam d ρ ⟨0, hd⟩ = 1 - ((d : ℝ) - 1) * ρ := by simp [nearVertexParam_def]

/-- Coordinate evaluation of `nearVertexParam` at any nonzero index. -/
@[simp, grind =] lemma nearVertexParam_of_ne_zero (ρ : ℝ) {x : Fin d} (hx : x.1 ≠ 0) :
    nearVertexParam d ρ x = ρ := by simp [nearVertexParam_def, hx]

/-- When $1 \le d$, $0 \le \rho$, and $(d - 1)\rho \le 1$, `nearVertexParam d ρ` belongs to
`SimplexSet`. -/
theorem nearVertexParam_mem_simplexSet (hd : 1 ≤ d) {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ1 : ((d : ℝ) - 1) * ρ ≤ 1) : nearVertexParam d ρ ∈ SimplexSet := by
  rw [mem_simplexSet_iff, isProbDist_iff]
  refine ⟨fun x ↦ ?_, ?_⟩
  · by_cases hx : x.1 = 0
    · simp only [nearVertexParam_def, hx, ↓reduceIte]; linarith
    · simp only [nearVertexParam_def, hx, ↓reduceIte]; exact hρ0
  · let x₀ : Fin d := ⟨0, hd⟩
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x₀), nearVertexParam_zero hd]
    have hc : ∀ x ∈ Finset.univ.erase x₀, nearVertexParam d ρ x = ρ := fun x hx ↦
      nearVertexParam_of_ne_zero ρ fun h ↦ (Finset.mem_erase.mp hx).1 (Fin.ext h)
    rw [Finset.sum_congr rfl hc, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hd, Nat.cast_one]; ring

/-- Strict positivity of every coordinate of `nearVertexParam d ρ` for $0 < \rho$ and
$(d - 1)\rho < 1$. -/
lemma nearVertexParam_pos {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ((d : ℝ) - 1) * ρ < 1)
    (x : Fin d) : 0 < nearVertexParam d ρ x := by
  by_cases hx : x.1 = 0
  · simp only [nearVertexParam_def, hx, ↓reduceIte]; linarith
  · simp only [nearVertexParam_def, hx, ↓reduceIte]; exact hρ0

/-- Elementary tangent perturbation $w_j = e_j - e_0$. -/
def vertexEdgeVec (d : ℕ) (j : Fin d) (x : Fin d) : ℝ :=
  (if x = j then 1 else 0) - (if x.1 = 0 then 1 else 0)

/-- Unfolding formula for `vertexEdgeVec`. -/
lemma vertexEdgeVec_def (d : ℕ) (j : Fin d) : vertexEdgeVec d j =
    fun x : Fin d ↦ (if x = j then 1 else 0) - (if x.1 = 0 then 1 else 0) := rfl

/-- Pointwise evaluation of `vertexEdgeVec`. -/
lemma vertexEdgeVec_apply (d : ℕ) (j x : Fin d) :
    vertexEdgeVec d j x = (if x = j then 1 else 0) - (if x.1 = 0 then 1 else 0) := rfl

lemma sum_vertexEdgeVec_mul (hd : 1 ≤ d) (j : Fin d) (f : Fin d → ℝ) :
    ∑ x : Fin d, vertexEdgeVec d j x * f x = f j - f ⟨0, hd⟩ := by
  simp only [vertexEdgeVec_apply, sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib]
  have hfilt : (Finset.univ.filter fun x : Fin d ↦ x.1 = 0) = {⟨0, hd⟩} := by
    ext x; simp [Fin.ext_iff]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← Finset.sum_filter, hfilt,
    Finset.sum_singleton]

/-- Every `vertexEdgeVec d j` lies in `tangentSubspace d` when $1 \le d$. -/
lemma vertexEdgeVec_mem_tangentSubspace (hd : 1 ≤ d) (j : Fin d) :
    vertexEdgeVec d j ∈ tangentSubspace d := by
  rw [mem_tangentSubspace_iff]; simpa using sum_vertexEdgeVec_mul hd j (fun _ ↦ 1)

/-- Lower bound $q_{\theta^{(\rho)}}(y) \ge (1 - (d - 1)\rho) W(y \mid 0)$. -/
lemma marginalOutputDist_nearVertexParam_ge [Fintype Y] (hd : 1 ≤ d) {W : Fin d → Y → ℝ}
    (hW : IsDiscreteMarkovKernel W) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (y : Y) :
    (1 - ((d : ℝ) - 1) * ρ) * W ⟨0, hd⟩ y ≤
      marginalOutputDist W (nearVertexParam d ρ) y := by
  rw [marginalOutputDist_apply, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ⟨0, hd⟩),
    nearVertexParam_zero hd]
  have htail : 0 ≤ ∑ x ∈ Finset.univ.erase ⟨0, hd⟩, nearVertexParam d ρ x * W x y :=
    Finset.sum_nonneg fun x hx ↦ mul_nonneg
      (by rw [nearVertexParam_of_ne_zero ρ fun h ↦ (Finset.mem_erase.mp hx).1 (Fin.ext h)]
          exact hρ0)
      (hW.nonneg x y)
  linarith

/-- Fisher quadratic form bound along $w_j = e_j - e_0$:
$w_j^\top I_{\theta^{(\rho)}}(W) w_j \le \frac{n \chi_\ast(W)}{1 - (d - 1)\rho}$. -/
theorem vertexEdgeVec_fisher_le [Fintype Y] (hd : 2 ≤ d) {W : Fin d → Y → ℝ}
    (hW : IsDiscreteMarkovKernel W) (hpos : HasFullSupport W) {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ1 : ((d : ℝ) - 1) * ρ < 1) (j : Fin d) :
    vertexEdgeVec d j ⬝ᵥ (channelFisherMatrix W (nearVertexParam d ρ) n *ᵥ vertexEdgeVec d j) ≤
      (n : ℝ) * maxPairwiseChiSq W / (1 - ((d : ℝ) - 1) * ρ) := by
  have hd1 : 1 ≤ d := by omega
  have hden : 0 < 1 - ((d : ℝ) - 1) * ρ := sub_pos.mpr hρ1
  rw [dotProduct_mulVec_channelFisherMatrix_self W _ n (vertexEdgeVec_mem_tangentSubspace hd1 j)]
  simp_rw [sum_vertexEdgeVec_mul hd1 j (fun x ↦ W x _)]
  have hle_chi : ∑ y : Y, (W j y - W ⟨0, hd1⟩ y) ^ 2 /
      marginalOutputDist W (nearVertexParam d ρ) y ≤
      pairwiseChiSq W ⟨0, hd1⟩ j / (1 - ((d : ℝ) - 1) * ρ) := by
    rw [pairwiseChiSq_def, Finset.sum_div]
    refine Finset.sum_le_sum fun y _ ↦ ?_
    rw [div_div, mul_comm (W ⟨0, hd1⟩ y)]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos hden (hpos ⟨0, hd1⟩ y))
      (marginalOutputDist_nearVertexParam_ge hd1 hW hρ0 y)
  have hchi_le : pairwiseChiSq W ⟨0, hd1⟩ j ≤ maxPairwiseChiSq W := by
    by_cases hj0 : j = ⟨0, hd1⟩
    · subst hj0; rw [pairwiseChiSq_self]
      have : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.mpr hd
      exact maxPairwiseChiSq_nonneg hW
    · exact pairwiseChiSq_le_maxPairwiseChiSq W (Ne.symm hj0)
  calc (n : ℝ) * ∑ y : Y, (W j y - W ⟨0, hd1⟩ y) ^ 2 /
        marginalOutputDist W (nearVertexParam d ρ) y
      ≤ (n : ℝ) * (pairwiseChiSq W ⟨0, hd1⟩ j / (1 - ((d : ℝ) - 1) * ρ)) :=
        mul_le_mul_of_nonneg_left hle_chi (Nat.cast_nonneg n)
    _ ≤ (n : ℝ) * (maxPairwiseChiSq W / (1 - ((d : ℝ) - 1) * ρ)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hchi_le hden.le) (Nat.cast_nonneg n)
    _ = (n : ℝ) * maxPairwiseChiSq W / (1 - ((d : ℝ) - 1) * ρ) := by ring

/-- Gram matrix $S = \sum_{j \neq 0} w_j w_j^\top$. -/
def vertexEdgeGram (d : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ j.1 ≠ 0),
    Matrix.vecMulVec (vertexEdgeVec d j) (vertexEdgeVec d j)

/-- Unfolding formula for `vertexEdgeGram`. -/
lemma vertexEdgeGram_def (d : ℕ) : vertexEdgeGram d =
    ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ j.1 ≠ 0),
      Matrix.vecMulVec (vertexEdgeVec d j) (vertexEdgeVec d j) := rfl

/-- Exact quadratic form of `vertexEdgeGram d` on `tangentSubspace d`:
$u^\top S u = \|u\|_2^2 + d u_0^2 \ge \|u\|_2^2$. -/
theorem vertexEdgeGram_quad_form (hd : 1 ≤ d) {u : Fin d → ℝ}
    (hu : u ∈ tangentSubspace d) :
    u ⬝ᵥ (vertexEdgeGram d *ᵥ u) = (∑ x : Fin d, u x ^ 2) + (d : ℝ) * u ⟨0, hd⟩ ^ 2 := by
  rw [vertexEdgeGram_def, Matrix.sum_mulVec, dotProduct_sum]
  have hterm : ∀ j : Fin d, u ⬝ᵥ (Matrix.vecMulVec (vertexEdgeVec d j) (vertexEdgeVec d j) *ᵥ u) =
      (u j - u ⟨0, hd⟩) ^ 2 := fun j ↦ by
    have huv : u ⬝ᵥ vertexEdgeVec d j = u j - u ⟨0, hd⟩ := by
      simpa [dotProduct, mul_comm] using sum_vertexEdgeVec_mul hd j u
    have hmul : Matrix.vecMulVec (vertexEdgeVec d j) (vertexEdgeVec d j) *ᵥ u =
        (vertexEdgeVec d j ⬝ᵥ u) • vertexEdgeVec d j := by
      ext x
      simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
        Finset.sum_mul]
      exact Finset.sum_congr rfl fun x' _ ↦ by ring
    rw [hmul, dotProduct_smul, smul_eq_mul, dotProduct_comm (vertexEdgeVec d j) u, huv, sq,
      mul_comm]
  simp_rw [hterm]
  have hfilt : Finset.univ.filter (fun j : Fin d ↦ j.1 ≠ 0) = Finset.univ.erase ⟨0, hd⟩ := by
    ext j; simp [Fin.ext_iff]
  rw [hfilt, ← add_zero (∑ j ∈ Finset.univ.erase ⟨0, hd⟩, (u j - u ⟨0, hd⟩) ^ 2),
    ← show (u ⟨0, hd⟩ - u ⟨0, hd⟩) ^ 2 = 0 by ring,
    add_comm _ ((u ⟨0, hd⟩ - u ⟨0, hd⟩) ^ 2),
    Finset.add_sum_erase Finset.univ (fun j : Fin d ↦ (u j - u ⟨0, hd⟩) ^ 2)
      (Finset.mem_univ ⟨0, hd⟩)]
  have hexp : ∑ j : Fin d, (u j - u ⟨0, hd⟩) ^ 2 =
      (∑ j : Fin d, u j ^ 2) - 2 * u ⟨0, hd⟩ * (∑ j : Fin d, u j) +
        (d : ℝ) * u ⟨0, hd⟩ ^ 2 := by
    calc ∑ j : Fin d, (u j - u ⟨0, hd⟩) ^ 2
        = ∑ j : Fin d, (u j ^ 2 - 2 * u ⟨0, hd⟩ * u j + u ⟨0, hd⟩ ^ 2) :=
          Finset.sum_congr rfl fun j _ ↦ by ring
      _ = (∑ j : Fin d, u j ^ 2) - 2 * u ⟨0, hd⟩ * (∑ j : Fin d, u j) +
            (d : ℝ) * u ⟨0, hd⟩ ^ 2 := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hexp, mem_tangentSubspace_iff.mp hu]; ring

/-- On `tangentSubspace d`, $u^\top u \le u^\top S u$. -/
lemma dotProduct_le_vertexEdgeGram (hd : 1 ≤ d) {u : Fin d → ℝ}
    (hu : u ∈ tangentSubspace d) : u ⬝ᵥ u ≤ u ⬝ᵥ (vertexEdgeGram d *ᵥ u) := by
  rw [vertexEdgeGram_quad_form hd hu, show u ⬝ᵥ u = ∑ x : Fin d, u x ^ 2 by simp [dotProduct, sq]]
  linarith [mul_nonneg (Nat.cast_nonneg d) (sq_nonneg (u ⟨0, hd⟩))]

/-- Explicit Helmert matrix $H \in \mathbb{R}^{d \times (d - 1)}$ whose columns form an
orthonormal basis of $T_d$. -/
noncomputable def helmertMatrix (d : ℕ) : Matrix (Fin d) (Fin (d - 1)) ℝ :=
  Matrix.of fun x k ↦
    let c : ℝ := 1 / √(((k.1 + 1 : ℕ) : ℝ) * ((k.1 + 2 : ℕ) : ℝ))
    if x.1 ≤ k.1 then c
    else if x.1 = k.1 + 1 then -((k.1 + 1 : ℕ) : ℝ) * c
    else 0

/-- Unfolding formula for `helmertMatrix`. -/
lemma helmertMatrix_def (d : ℕ) :
    helmertMatrix d = Matrix.of fun (x : Fin d) (k : Fin (d - 1)) ↦
      let c : ℝ := 1 / √(((k.1 + 1 : ℕ) : ℝ) * ((k.1 + 2 : ℕ) : ℝ))
      if x.1 ≤ k.1 then c
      else if x.1 = k.1 + 1 then -((k.1 + 1 : ℕ) : ℝ) * c
      else 0 := rfl

/-- Entrywise evaluation of `helmertMatrix`. -/
lemma helmertMatrix_apply (d : ℕ) (x : Fin d) (k : Fin (d - 1)) :
    helmertMatrix d x k =
      let c : ℝ := 1 / √(((k.1 + 1 : ℕ) : ℝ) * ((k.1 + 2 : ℕ) : ℝ))
      if x.1 ≤ k.1 then c
      else if x.1 = k.1 + 1 then -((k.1 + 1 : ℕ) : ℝ) * c
      else 0 := rfl

private lemma sum_fin_helmert_map (d : ℕ) (k : Fin (d - 1)) (φ : ℝ → ℝ) (h0 : φ 0 = 0) :
    ∑ x : Fin d, φ (helmertMatrix d x k) =
      ((k.1 + 1 : ℕ) : ℝ) * φ (1 / √(((k.1 + 1 : ℕ) : ℝ) * ((k.1 + 2 : ℕ) : ℝ))) +
        φ (-((k.1 + 1 : ℕ) : ℝ) * (1 / √(((k.1 + 1 : ℕ) : ℝ) * ((k.1 + 2 : ℕ) : ℝ)))) := by
  let c : ℝ := 1 / √(((k.1 + 1 : ℕ) : ℝ) * ((k.1 + 2 : ℕ) : ℝ))
  let f : ℕ → ℝ := fun x ↦
    φ (if x ≤ k.1 then c else if x = k.1 + 1 then -((k.1 + 1 : ℕ) : ℝ) * c else 0)
  rw [show (∑ x : Fin d, φ (helmertMatrix d x k)) = ∑ x : Fin d, f x.1 from rfl,
    Fin.sum_univ_eq_sum_range f d, ← Finset.sum_range_add_sum_Ico f (by omega : k.1 + 2 ≤ d),
    Finset.sum_range_succ]
  have h1 : ∑ x ∈ Finset.range (k.1 + 1), f x = ((k.1 + 1 : ℕ) : ℝ) * φ c := by
    calc ∑ x ∈ Finset.range (k.1 + 1), f x
        = ∑ _x ∈ Finset.range (k.1 + 1), φ c :=
          Finset.sum_congr rfl fun x hx ↦ by
            simp [f, Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)]
      _ = ((k.1 + 1 : ℕ) : ℝ) * φ c := by simp
  have h2 : f (k.1 + 1) = φ (-((k.1 + 1 : ℕ) : ℝ) * c) := by
    dsimp [f]; split_ifs <;> first | omega | rfl
  have h3 : ∑ x ∈ Finset.Ico (k.1 + 2) d, f x = 0 := Finset.sum_eq_zero fun x hx ↦ by
    have := (Finset.mem_Ico.mp hx).1; dsimp [f]; split_ifs <;> [omega; omega; exact h0]
  rw [h1, h2, h3, add_zero]

private lemma helmert_sum_col (d : ℕ) (k : Fin (d - 1)) :
    ∑ x : Fin d, helmertMatrix d x k = 0 := by
  have h := sum_fin_helmert_map d k id rfl
  dsimp at h; rw [h]; ring

/-- Every vector $H z$ lies in `tangentSubspace d`. -/
lemma helmertMatrix_mulVec_mem_tangentSubspace (d : ℕ) (z : Fin (d - 1) → ℝ) :
    helmertMatrix d *ᵥ z ∈ tangentSubspace d := by
  rw [mem_tangentSubspace_iff]; simp only [Matrix.mulVec, dotProduct]; rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun k _ ↦ by
    simp_rw [← Finset.sum_mul, helmert_sum_col d k, zero_mul]

/-- Orthonormality of the Helmert columns: $H^\top H = I_{d - 1}$. -/
theorem helmertMatrix_transpose_mul_self (d : ℕ) :
    (helmertMatrix d)ᵀ * helmertMatrix d = 1 := by
  ext i j; rw [Matrix.mul_apply, Matrix.one_apply]; simp only [Matrix.transpose_apply]
  have horth : ∀ k₁ k₂ : Fin (d - 1), k₁.1 < k₂.1 →
      ∑ x : Fin d, helmertMatrix d x k₁ * helmertMatrix d x k₂ = 0 := fun k₁ k₂ hlt ↦ by
    let c₂ : ℝ := 1 / √(((k₂.1 + 1 : ℕ) : ℝ) * ((k₂.1 + 2 : ℕ) : ℝ))
    have hprod : ∀ x : Fin d, helmertMatrix d x k₁ * helmertMatrix d x k₂ =
        helmertMatrix d x k₁ * c₂ := fun x ↦ by
      by_cases hx : x.1 ≤ k₁.1 + 1
      · simp [helmertMatrix_apply, (by omega : x.1 ≤ k₂.1), c₂]
      · have h0 : helmertMatrix d x k₁ = 0 := by
          rw [helmertMatrix_apply]; split_ifs <;> first | omega | rfl
        rw [h0, zero_mul, zero_mul]
    simp_rw [hprod, ← Finset.sum_mul, helmert_sum_col d k₁, zero_mul]
  rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
  · simp only [Fin.ne_of_lt hlt, ↓reduceIte]; exact horth i j hlt
  · obtain rfl : i = j := Fin.ext heq
    simp only [↓reduceIte]; simp_rw [← sq]; rw [sum_fin_helmert_map d i (· ^ 2) (by norm_num)]
    let c : ℝ := 1 / √(((i.1 + 1 : ℕ) : ℝ) * ((i.1 + 2 : ℕ) : ℝ))
    have hden : (0 : ℝ) < ((i.1 + 1 : ℕ) : ℝ) * ((i.1 + 2 : ℕ) : ℝ) := by positivity
    have hc2 : c ^ 2 = 1 / (((i.1 + 1 : ℕ) : ℝ) * ((i.1 + 2 : ℕ) : ℝ)) := by
      dsimp [c]; rw [div_pow, one_pow, Real.sq_sqrt hden.le]
    calc ((i.1 + 1 : ℕ) : ℝ) * c ^ 2 + (-((i.1 + 1 : ℕ) : ℝ) * c) ^ 2
        = ((i.1 + 1 : ℕ) : ℝ) * ((i.1 + 2 : ℕ) : ℝ) * c ^ 2 := by push_cast; ring
      _ = 1 := by rw [hc2]; field_simp [hden.ne']
  · simp only [Fin.ne_of_gt hgt, ↓reduceIte]; simp_rw [mul_comm (helmertMatrix d _ i)]
    exact horth j i hgt

private noncomputable def helmertRaw (x k : ℕ) : ℝ :=
  let c : ℝ := 1 / √(((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ))
  if x ≤ k then c else if x = k + 1 then -((k + 1 : ℕ) : ℝ) * c else 0

private lemma helmertRaw_le_sq {a b k : ℕ} (hab : a ≤ b) (hbk : b ≤ k) :
    helmertRaw a k * helmertRaw b k =
      1 / ((k + 1 : ℕ) : ℝ) - 1 / ((k + 2 : ℕ) : ℝ) := by
  have ha : helmertRaw a k = 1 / √(((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ)) := by
    dsimp [helmertRaw]; split_ifs <;> first | omega | rfl
  have hb : helmertRaw b k = 1 / √(((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ)) := by
    dsimp [helmertRaw]; split_ifs; rfl
  rw [ha, hb]
  have hp1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hp2 : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
  rw [← mul_div_mul_comm, mul_one, ← Real.sqrt_mul (mul_nonneg hp1.le hp2.le),
    Real.sqrt_mul_self (mul_nonneg hp1.le hp2.le)]
  push_cast; field_simp [hp1.ne', hp2.ne']; ring

/-- Completeness of the Helmert basis on $T_d$: $H H^\top = P_T$ for $1 \le d$. -/
theorem helmertMatrix_mul_transpose (hd : 1 ≤ d) :
    helmertMatrix d * (helmertMatrix d)ᵀ = tangentProj d := by
  have hsymm : ∀ a b : Fin d, a.1 ≤ b.1 →
      (helmertMatrix d * (helmertMatrix d)ᵀ) a b = tangentProj d a b := fun a b hab ↦ by
    rw [Matrix.mul_apply, tangentProj_apply]; simp only [Matrix.transpose_apply]
    let f : ℕ → ℝ := fun k ↦ 1 / ((k + 1 : ℕ) : ℝ)
    let g : ℕ → ℝ := fun k ↦ helmertRaw a.1 k * helmertRaw b.1 k
    change ∑ k : Fin (d - 1), g k.1 = _
    rw [Fin.sum_univ_eq_sum_range g (d - 1),
      ← Finset.sum_range_add_sum_Ico g (by omega : b.1 ≤ d - 1)]
    have htail : ∑ k ∈ Finset.Ico b.1 (d - 1), g k = f b.1 - f (d - 1) := by
      rw [Finset.sum_congr rfl fun k hk ↦ helmertRaw_le_sq hab (Finset.mem_Ico.mp hk).1,
        Finset.sum_Ico_eq_sum_range]
      have htel := Finset.sum_range_sub' (fun k ↦ f (b.1 + k)) (d - 1 - b.1)
      rw [show b.1 + (d - 1 - b.1) = d - 1 by omega] at htel
      convert htel using 2 with k
    rw [htail, show f (d - 1) = 1 / (d : ℝ) by dsimp [f]; rw [Nat.sub_add_cancel hd]]
    by_cases hb0 : b.1 = 0
    · have hab_eq : a = b := Fin.ext ((Nat.eq_zero_of_le_zero (hab.trans_eq hb0)).trans hb0.symm)
      simp [hb0, hab_eq, f]
    · have hb_pos : 0 < b.1 := Nat.pos_of_ne_zero hb0
      rw [show Finset.range b.1 = Finset.range ((b.1 - 1) + 1) by congr 1; omega,
        Finset.sum_range_succ, Finset.sum_eq_zero fun k hk ↦ by
          have : k + 1 < b.1 := by have := Finset.mem_range.mp hk; omega
          dsimp [g, helmertRaw]; split_ifs <;> first | omega | ring, zero_add]
      let kb := b.1 - 1
      have hp1 : (0 : ℝ) < ((kb + 1 : ℕ) : ℝ) := by positivity
      have hp2 : (0 : ℝ) < ((kb + 2 : ℕ) : ℝ) := by positivity
      have hkb : helmertRaw b.1 kb =
          -((kb + 1 : ℕ) : ℝ) / √(((kb + 1 : ℕ) : ℝ) * ((kb + 2 : ℕ) : ℝ)) := by
        dsimp [helmertRaw]; split_ifs <;> [omega; ring; omega]
      by_cases hab_eq : a = b
      · subst hab_eq; simp only [↓reduceIte]
        have ha1 : (a.1 : ℝ) + 1 ≠ 0 := by positivity
        have hdiag : g (a.1 - 1) = 1 - f a.1 := by
          change helmertRaw a.1 kb * helmertRaw a.1 kb = _
          rw [hkb, ← mul_div_mul_comm, ← Real.sqrt_mul (mul_nonneg hp1.le hp2.le),
            Real.sqrt_mul_self (mul_nonneg hp1.le hp2.le)]
          dsimp [f, kb]
          rw [show ((a.1 - 1 + 1 : ℕ) : ℝ) = (a.1 : ℝ) by rw [Nat.sub_add_cancel hb_pos],
            show ((a.1 - 1 + 2 : ℕ) : ℝ) = (a.1 : ℝ) + 1 by
              rw [show a.1 - 1 + 2 = a.1 + 1 by omega]; push_cast; ring]
          push_cast; field_simp [ha1]; ring
        rw [hdiag]; ring
      · simp only [hab_eq, ↓reduceIte]
        have ha_le : a.1 ≤ kb := by
          have : a.1 ≠ b.1 := fun h ↦ hab_eq (Fin.ext h); dsimp [kb]; omega
        have hb1 : (b.1 : ℝ) + 1 ≠ 0 := by positivity
        have hoff : g (b.1 - 1) = -f b.1 := by
          change helmertRaw a.1 kb * helmertRaw b.1 kb = _
          have hka : helmertRaw a.1 kb = 1 / √(((kb + 1 : ℕ) : ℝ) * ((kb + 2 : ℕ) : ℝ)) := by
            dsimp [helmertRaw]; split_ifs; rfl
          rw [hka, hkb, ← mul_div_mul_comm, one_mul, ← Real.sqrt_mul (mul_nonneg hp1.le hp2.le),
            Real.sqrt_mul_self (mul_nonneg hp1.le hp2.le)]
          dsimp [f, kb]
          rw [show ((b.1 - 1 + 2 : ℕ) : ℝ) = (b.1 : ℝ) + 1 by
            rw [show b.1 - 1 + 2 = b.1 + 1 by omega]; push_cast; ring]
          push_cast; field_simp [hp1.ne', hb1]
        rw [hoff]; ring
  ext a b
  rcases le_or_gt a.1 b.1 with hab | hba
  · exact hsymm a b hab
  · have hT1 : (helmertMatrix d * (helmertMatrix d)ᵀ) a b =
        (helmertMatrix d * (helmertMatrix d)ᵀ) b a := by simp [Matrix.mul_apply, mul_comm]
    have hT2 : tangentProj d a b = tangentProj d b a := by simp [eq_comm]
    rw [hT1, hT2]; exact hsymm b a hba.le

/-- Bessel's inequality for the orthonormal columns of $H$:
$\sum_{i=0}^{d-2} (H^\top w)_i^2 \le \sum_{x=0}^{d-1} w_x^2$. -/
lemma sum_sq_helmertMatrix_transpose_mulVec_le (d : ℕ) (w : Fin d → ℝ) :
    ∑ i : Fin (d - 1), ((helmertMatrix d)ᵀ *ᵥ w) i ^ 2 ≤ ∑ x : Fin d, w x ^ 2 := by
  let p : Fin d → ℝ := helmertMatrix d *ᵥ ((helmertMatrix d)ᵀ *ᵥ w)
  have h1 : p ⬝ᵥ p = ((helmertMatrix d)ᵀ *ᵥ w) ⬝ᵥ ((helmertMatrix d)ᵀ *ᵥ p) := by
    dsimp [p]; rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
  have hp_sq : p ⬝ᵥ p = ∑ i : Fin (d - 1), ((helmertMatrix d)ᵀ *ᵥ w) i ^ 2 := by
    rw [h1]; dsimp [p]
    rw [Matrix.mulVec_mulVec, helmertMatrix_transpose_mul_self d, Matrix.one_mulVec]
    simp [dotProduct, sq]
  have hcross : p ⬝ᵥ w = p ⬝ᵥ p := by
    rw [hp_sq]; dsimp [p]
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    simp [dotProduct, sq]
  have hdiff : 0 ≤ (w - p) ⬝ᵥ (w - p) := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  have hexpand : (w - p) ⬝ᵥ (w - p) = (w ⬝ᵥ w) - 2 * (p ⬝ᵥ w) + (p ⬝ᵥ p) := by
    simp only [dotProduct, Pi.sub_apply, Finset.mul_sum]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ by ring
  rw [hexpand, hcross] at hdiff
  have hw_sq : w ⬝ᵥ w = ∑ x : Fin d, w x ^ 2 := by simp [dotProduct, sq]
  linarith [hp_sq, hw_sq]

/-- Positive definiteness of the $(d - 1) \times (d - 1)$ reduced Fisher matrix
$H^\top I_\theta(W) H$ on $\mathbb{R}^{d - 1}$ when $I_\theta(W)$ is positive definite on
$T_d$. -/
theorem posDef_tangentFisher [Fintype Y] {W : Fin d → Y → ℝ} {θ : Fin d → ℝ}
    (hpd : ∀ u ∈ tangentSubspace d, u ≠ 0 → 0 < u ⬝ᵥ (channelFisherMatrix W θ n *ᵥ u)) :
    ((helmertMatrix d)ᵀ * channelFisherMatrix W θ n * helmertMatrix d).PosDef := by
  have hsymm :
      ((helmertMatrix d)ᵀ * channelFisherMatrix W θ n * helmertMatrix d).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, (isSymm_channelFisherMatrix W θ n).eq, Matrix.mul_assoc]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun z hz ↦ ?_
  have hu_ne : helmertMatrix d *ᵥ z ≠ 0 := by
    intro hu0; apply hz
    have hz0 : (helmertMatrix d)ᵀ *ᵥ (helmertMatrix d *ᵥ z) = 0 := by rw [hu0, Matrix.mulVec_zero]
    rwa [Matrix.mulVec_mulVec, helmertMatrix_transpose_mul_self d, Matrix.one_mulVec] at hz0
  rw [star_trivial, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  exact hpd _ (helmertMatrix_mulVec_mem_tangentSubspace d z) hu_ne

private lemma isHermitian_spectral_decomp {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.IsHermitian) :
    ∃ U : Matrix (Fin m) (Fin m) ℝ,
      U * Uᵀ = 1 ∧ Uᵀ * U = 1 ∧ M = U * Matrix.diagonal hM.eigenvalues * Uᵀ := by
  classical
  refine ⟨(hM.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ), ?_, ?_, ?_⟩
  · simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self hM.eigenvectorUnitary
  · simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hM.eigenvectorUnitary
  · simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using hM.spectral_theorem

/-- Arithmetic-harmonic mean trace inequality for any real positive definite matrix $M$:
$m^2 \le \mathrm{tr}(M)\,\mathrm{tr}(M^{-1})$. -/
theorem sq_card_le_trace_mul_trace_inv {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.PosDef) : (m : ℝ) ^ 2 ≤ M.trace * M⁻¹.trace := by
  classical
  obtain ⟨U, hUU, hUtU, hM_eq⟩ := isHermitian_spectral_decomp hM.isHermitian
  let eig : Fin m → ℝ := hM.isHermitian.eigenvalues
  have heig_pos : ∀ i : Fin m, 0 < eig i := hM.eigenvalues_pos
  have hMinv_eq : M⁻¹ = U * Matrix.diagonal (fun i ↦ (eig i)⁻¹) * Uᵀ := by
    have hmul : M * (U * Matrix.diagonal (fun i ↦ (eig i)⁻¹) * Uᵀ) = 1 := by
      have hdiag : Matrix.diagonal eig * Matrix.diagonal (fun i ↦ (eig i)⁻¹) = 1 := by
        ext i j; by_cases hij : i = j
        · subst hij; simp [mul_inv_cancel₀ (heig_pos i).ne']
        · simp [hij]
      calc M * (U * Matrix.diagonal (fun i ↦ (eig i)⁻¹) * Uᵀ)
          = U * Matrix.diagonal eig * (Uᵀ * U) * Matrix.diagonal (fun i ↦ (eig i)⁻¹) * Uᵀ := by
            rw [hM_eq]; dsimp [eig]; simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal eig * Matrix.diagonal (fun i ↦ (eig i)⁻¹)) * Uᵀ := by
            rw [hUtU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hdiag, Matrix.mul_one, hUU]
    have := hM.isUnit.invertible; exact Matrix.inv_eq_right_inv hmul
  rw [show M.trace = ∑ i : Fin m, eig i by
      simpa [eig] using hM.isHermitian.trace_eq_sum_eigenvalues,
    show M⁻¹.trace = ∑ i : Fin m, (eig i)⁻¹ by
      rw [hMinv_eq, Matrix.trace_mul_cycle, hUtU, Matrix.one_mul, Matrix.trace_diagonal]]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m))
    (fun i ↦ √(eig i)) (fun i ↦ 1 / √(eig i))
  have h1 : ∑ i : Fin m, √(eig i) * (1 / √(eig i)) = (m : ℝ) := by
    simp_rw [fun i : Fin m ↦ mul_one_div_cancel (Real.sqrt_pos.mpr (heig_pos i)).ne']; simp
  have h2 : ∑ i : Fin m, √(eig i) ^ 2 = ∑ i : Fin m, eig i :=
    Finset.sum_congr rfl fun i _ ↦ Real.sq_sqrt (heig_pos i).le
  have h3 : ∑ i : Fin m, (1 / √(eig i)) ^ 2 = ∑ i : Fin m, (eig i)⁻¹ :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [div_pow, one_pow, Real.sq_sqrt (heig_pos i).le, one_div]
  rw [h1, h2, h3] at hcs; exact hcs

/-- Trace upper bound $\mathrm{tr}(H^\top I_{\theta^{(\rho)}}(W) H) \le
\frac{n(d - 1)\chi_\ast(W)}{1 - (d - 1)\rho}$. -/
theorem trace_tangentFisher_le [Fintype Y] (hd : 2 ≤ d) {W : Fin d → Y → ℝ}
    (hW : IsDiscreteMarkovKernel W) (hpos : HasFullSupport W) {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ1 : ((d : ℝ) - 1) * ρ < 1) :
    ((helmertMatrix d)ᵀ * channelFisherMatrix W (nearVertexParam d ρ) n *
      helmertMatrix d).trace ≤
      (n : ℝ) * ((d : ℝ) - 1) * maxPairwiseChiSq W / (1 - ((d : ℝ) - 1) * ρ) := by
  classical
  have hd1 : 1 ≤ d := by omega
  obtain ⟨H, hH_eq⟩ : ∃ H, H = helmertMatrix d := ⟨_, rfl⟩
  obtain ⟨I, hI_eq⟩ : ∃ I, I = channelFisherMatrix W (nearVertexParam d ρ) n := ⟨_, rfl⟩
  rw [← hH_eq, ← hI_eq]
  have hHTH : Hᵀ * H = 1 := hH_eq ▸ helmertMatrix_transpose_mul_self d
  have hHHT : H * Hᵀ = tangentProj d := hH_eq ▸ helmertMatrix_mul_transpose hd1
  have hI_symm : I.IsSymm := hI_eq ▸ isSymm_channelFisherMatrix W (nearVertexParam d ρ) n
  let M : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ := Hᵀ * I * H
  let K : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ := Hᵀ * vertexEdgeGram d * H
  have hM_psd : M.PosSemidef := by
    have hI_psd : I.PosSemidef := hI_eq ▸
      posSemidef_channelFisherMatrix hW (nearVertexParam_mem_simplexSet hd1 hρ0 hρ1.le) n
    simpa [M, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hI_psd.conjTranspose_mul_mul_same H
  have hK_symm : (K - 1).IsHermitian := by
    have hS_symm : (vertexEdgeGram d)ᵀ = vertexEdgeGram d := by
      rw [vertexEdgeGram_def, Matrix.transpose_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ext a b; simp [Matrix.vecMulVec, mul_comm]
    rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_one,
      Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hS_symm,
      ← Matrix.mul_assoc]
  have hK_psd : (K - 1).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hK_symm fun z ↦ ?_
    rw [star_trivial, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub]
    have hHz : (H *ᵥ z) ᵥ* H = z := by
      rw [← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hHTH, Matrix.one_mulVec]
    have hleft : z ⬝ᵥ z = (H *ᵥ z) ⬝ᵥ (H *ᵥ z) := by rw [Matrix.dotProduct_mulVec, hHz]
    have hright : z ⬝ᵥ (K *ᵥ z) = (H *ᵥ z) ⬝ᵥ (vertexEdgeGram d *ᵥ (H *ᵥ z)) := by
      dsimp [K]
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
    rw [hleft, hright, hH_eq]
    exact sub_nonneg.mpr
      (dotProduct_le_vertexEdgeGram hd1 (helmertMatrix_mulVec_mem_tangentSubspace d z))
  have htr_le : M.trace ≤ (M * K).trace := by
    obtain ⟨U, _, _, hM_eq⟩ := isHermitian_spectral_decomp hM_psd.isHermitian
    let eig : Fin (d - 1) → ℝ := hM_psd.isHermitian.eigenvalues
    have hdiff_nn : 0 ≤ (M * (K - 1)).trace := by
      rw [hM_eq, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm U]
      let P : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ := Uᵀ * (K - 1) * U
      have hP_psd : P.PosSemidef := by
        simpa [P, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using
          hK_psd.conjTranspose_mul_mul_same U
      rw [show (Matrix.diagonal hM_psd.isHermitian.eigenvalues * (Uᵀ * (K - 1)) * U).trace =
            (Matrix.diagonal eig * P).trace by dsimp [eig, P]; simp only [Matrix.mul_assoc],
        show (Matrix.diagonal eig * P).trace = ∑ i : Fin (d - 1), eig i * P i i by
          simp [Matrix.trace]]
      exact Finset.sum_nonneg fun i _ ↦
        mul_nonneg (hM_psd.eigenvalues_nonneg i) hP_psd.diag_nonneg
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub] at hdiff_nn; linarith
  have hMK_eq : (M * K).trace =
      ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ j.1 ≠ 0),
        vertexEdgeVec d j ⬝ᵥ (I *ᵥ vertexEdgeVec d j) := by
    simp only [K, vertexEdgeGram_def, Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hcyc : (M * (Hᵀ * Matrix.vecMulVec (vertexEdgeVec d j) (vertexEdgeVec d j) * H)).trace =
        ((H * M * Hᵀ) * Matrix.vecMulVec (vertexEdgeVec d j) (vertexEdgeVec d j)).trace := by
      rw [← Matrix.mul_assoc M (Hᵀ * _) H, Matrix.trace_mul_comm,
        ← Matrix.mul_assoc H M (Hᵀ * _), ← Matrix.mul_assoc (H * M) Hᵀ]
    have hproj : H * M * Hᵀ = I := by
      have hHT : (H * Hᵀ) * I * (H * Hᵀ) = I := by
        rw [hHHT, hI_eq]
        simp only [channelFisherMatrix_def, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_assoc, tangentProj_mul_tangentProj hd1]
        congr 1
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, tangentProj_mul_tangentProj hd1,
          Matrix.mul_assoc]
      simpa [M, Matrix.mul_assoc] using hHT
    rw [hcyc, hproj]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply,
      dotProduct, Matrix.mulVec]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hsym : I b a = I a b := hI_symm.apply a b
    rw [hsym]; ring
  have hcard : (Finset.univ.filter (fun j : Fin d ↦ j.1 ≠ 0)).card = d - 1 := by
    have hfilt : Finset.univ.filter (fun j : Fin d ↦ j.1 ≠ 0) =
        Finset.univ.erase ⟨0, hd1⟩ := by ext j; simp [Fin.ext_iff]
    rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have hsum_le :
      ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ j.1 ≠ 0),
        vertexEdgeVec d j ⬝ᵥ (I *ᵥ vertexEdgeVec d j) ≤
      (n : ℝ) * ((d : ℝ) - 1) * maxPairwiseChiSq W / (1 - ((d : ℝ) - 1) * ρ) := by
    calc ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ j.1 ≠ 0),
          vertexEdgeVec d j ⬝ᵥ (I *ᵥ vertexEdgeVec d j)
        ≤ ∑ _j ∈ Finset.univ.filter (fun j : Fin d ↦ j.1 ≠ 0),
            ((n : ℝ) * maxPairwiseChiSq W / (1 - ((d : ℝ) - 1) * ρ)) :=
          Finset.sum_le_sum fun j _ ↦ by
            rw [hI_eq]; exact vertexEdgeVec_fisher_le hd hW hpos hρ0 hρ1 j
      _ = (n : ℝ) * ((d : ℝ) - 1) * maxPairwiseChiSq W / (1 - ((d : ℝ) - 1) * ρ) := by
          rw [Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_sub hd1, Nat.cast_one]; ring
  rw [← hMK_eq] at hsum_le
  exact htr_le.trans hsum_le

/-- Directional log-likelihood score function on `ValidHist n` at $\theta_0$ along $v$. -/
noncomputable def histScore [Fintype Y] (W : Fin d → Y → ℝ) (θ₀ v : Fin d → ℝ)
    (N : ValidHist (Y := Y) n) : ℝ :=
  ∑ y : Y, (N.1 y : ℝ) * ((∑ x : Fin d, v x * W x y) / marginalOutputDist W θ₀ y)

/-- Unfolding formula for `histScore`. -/
lemma histScore_def [Fintype Y] (W : Fin d → Y → ℝ) (θ₀ v : Fin d → ℝ)
    (N : ValidHist (Y := Y) n) : histScore W θ₀ v N =
      ∑ y : Y, (N.1 y : ℝ) * ((∑ x : Fin d, v x * W x y) / marginalOutputDist W θ₀ y) := rfl

private lemma hasDerivAt_iidTupleDist (W : Fin d → Y → ℝ) (θ₀ v : Fin d → ℝ)
    (hq : ∀ y : Y, 0 < marginalOutputDist W θ₀ y) (n : ℕ) (y : Fin n → Y) :
    HasDerivAt (fun t : ℝ ↦ iidTupleDist W (θ₀ + t • v) n y)
      (iidTupleDist W θ₀ n y *
        ∑ i : Fin n, (∑ x : Fin d, v x * W x (y i)) / marginalOutputDist W θ₀ (y i)) 0 := by
  have hprod := HasDerivAt.fun_finsetProd (u := (Finset.univ : Finset (Fin n)))
    (f := fun i (t : ℝ) ↦ marginalOutputDist W (θ₀ + t • v) (y i))
    (f' := fun i ↦ ∑ x : Fin d, v x * W x (y i)) (x := (0 : ℝ))
    fun i _ ↦ hasDerivAt_marginalOutputDist W θ₀ v (y i)
  rw [show (fun t : ℝ ↦ ∏ i : Fin n, marginalOutputDist W (θ₀ + t • v) (y i)) =
      fun t : ℝ ↦ iidTupleDist W (θ₀ + t • v) n y from by ext t; simp [iidTupleDist_apply]]
    at hprod
  refine hprod.congr_deriv ?_
  simp only [smul_eq_mul, zero_smul, add_zero, iidTupleDist_apply]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ marginalOutputDist W θ₀ (y j))
    (Finset.mem_univ i)]
  field_simp [(hq (y i)).ne']
  rw [mul_div_cancel_right₀ _ (hq (y i)).ne']

private lemma hasDerivAt_iidHistDist [Fintype Y] [DecidableEq Y] (W : Fin d → Y → ℝ)
    (θ₀ v : Fin d → ℝ) (hq : ∀ y : Y, 0 < marginalOutputDist W θ₀ y) (n : ℕ)
    (N : ValidHist (Y := Y) n) :
    HasDerivAt (fun t : ℝ ↦ iidHistDist W (θ₀ + t • v) n N)
      (iidHistDist W θ₀ n N * histScore W θ₀ v N) 0 := by
  have hsum := HasDerivAt.fun_sum
    (u := Finset.univ.filter (fun y : Fin n → Y ↦ tupleToHist y = N))
    (A := fun y (t : ℝ) ↦ iidTupleDist W (θ₀ + t • v) n y)
    (A' := fun y ↦ iidTupleDist W θ₀ n y * histScore W θ₀ v N)
    (x := (0 : ℝ))
    fun y hy ↦ by
      have hsc : ∑ i : Fin n, (∑ x : Fin d, v x * W x (y i)) / marginalOutputDist W θ₀ (y i) =
          histScore W θ₀ v N := by
        rw [sum_tuple_eq_sum_tupleToHist y
          (fun z ↦ (∑ x : Fin d, v x * W x z) / marginalOutputDist W θ₀ z),
          (Finset.mem_filter.mp hy).2, histScore_def]
      rw [← hsc]; exact hasDerivAt_iidTupleDist W θ₀ v hq n y
  simpa [iidHistDist_apply, Finset.sum_mul] using hsum

private lemma sum_iidTupleDist_mul_single [Fintype Y] {W : Fin d → Y → ℝ}
    (hW : IsDiscreteMarkovKernel W) {θ : Fin d → ℝ} (hθ : θ ∈ SimplexSet) {n : ℕ}
    (i : Fin n) (g : Y → ℝ) :
    ∑ y : Fin n → Y, iidTupleDist W θ n y * g (y i) =
      ∑ z : Y, marginalOutputDist W θ z * g z := by
  classical
  have hq := isProbDist_marginalOutputDist hW hθ
  let f : Fin n → Y → ℝ := fun j z ↦
    if j = i then marginalOutputDist W θ z * g z else marginalOutputDist W θ z
  have hprod : ∀ y : Fin n → Y, iidTupleDist W θ n y * g (y i) = ∏ j : Fin n, f j (y j) :=
    fun y ↦ by
      rw [iidTupleDist_apply,
        ← Finset.mul_prod_erase Finset.univ (fun j ↦ marginalOutputDist W θ (y j))
          (Finset.mem_univ i),
        ← Finset.mul_prod_erase Finset.univ (fun j ↦ f j (y j)) (Finset.mem_univ i)]
      have h2 : ∏ j ∈ Finset.univ.erase i, f j (y j) =
          ∏ j ∈ Finset.univ.erase i, marginalOutputDist W θ (y j) :=
        Finset.prod_congr rfl fun j hj ↦ by simp [f, (Finset.mem_erase.mp hj).1]
      simp only [f, ↓reduceIte, h2]; ring
  simp_rw [hprod]
  rw [← Fintype.prod_sum, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have htail : ∏ j ∈ Finset.univ.erase i, ∑ z : Y, f j z = 1 :=
    Finset.prod_eq_one fun j hj ↦ by
      simp only [f, (Finset.mem_erase.mp hj).1, ↓reduceIte]; exact hq.sum_eq_one
  rw [htail]; simp [f]

private lemma sum_iidTupleDist_mul_pair_ne [Fintype Y] {W : Fin d → Y → ℝ}
    (hW : IsDiscreteMarkovKernel W) {θ : Fin d → ℝ} (hθ : θ ∈ SimplexSet) {n : ℕ}
    {i₁ i₂ : Fin n} (hne : i₁ ≠ i₂) (g : Y → ℝ) :
    ∑ y : Fin n → Y, iidTupleDist W θ n y * (g (y i₁) * g (y i₂)) =
      (∑ z : Y, marginalOutputDist W θ z * g z) ^ 2 := by
  classical
  have hq := isProbDist_marginalOutputDist hW hθ
  let f : Fin n → Y → ℝ := fun j z ↦
    if j = i₁ ∨ j = i₂ then marginalOutputDist W θ z * g z else marginalOutputDist W θ z
  have hi₂ : i₂ ∈ Finset.univ.erase i₁ := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
  have hprod : ∀ y : Fin n → Y,
      iidTupleDist W θ n y * (g (y i₁) * g (y i₂)) = ∏ j : Fin n, f j (y j) := fun y ↦ by
    rw [iidTupleDist_apply,
      ← Finset.mul_prod_erase Finset.univ (fun j ↦ marginalOutputDist W θ (y j))
        (Finset.mem_univ i₁),
      ← Finset.mul_prod_erase (Finset.univ.erase i₁) (fun j ↦ marginalOutputDist W θ (y j)) hi₂,
      ← Finset.mul_prod_erase Finset.univ (fun j ↦ f j (y j)) (Finset.mem_univ i₁),
      ← Finset.mul_prod_erase (Finset.univ.erase i₁) (fun j ↦ f j (y j)) hi₂]
    have h3 : ∏ j ∈ (Finset.univ.erase i₁).erase i₂, f j (y j) =
        ∏ j ∈ (Finset.univ.erase i₁).erase i₂, marginalOutputDist W θ (y j) :=
      Finset.prod_congr rfl fun j hj ↦ by
        simp [f, (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1, (Finset.mem_erase.mp hj).1]
    simp only [f, true_or, or_true, ↓reduceIte, h3]; ring
  simp_rw [hprod]
  rw [← Fintype.prod_sum, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₁),
    ← Finset.mul_prod_erase (Finset.univ.erase i₁) _ hi₂]
  have h3 : ∏ j ∈ (Finset.univ.erase i₁).erase i₂, ∑ z : Y, f j z = 1 :=
    Finset.prod_eq_one fun j hj ↦ by
      simp only [f, (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1,
        (Finset.mem_erase.mp hj).1, or_self, ↓reduceIte]; exact hq.sum_eq_one
  rw [h3]; simp [f, sq]

private lemma sum_marginalOutputDist_mul_score_eq_zero [Fintype Y] {W : Fin d → Y → ℝ}
    (hW : IsDiscreteMarkovKernel W) (θ : Fin d → ℝ)
    (hq : ∀ y : Y, 0 < marginalOutputDist W θ y) {v : Fin d → ℝ}
    (hv : v ∈ tangentSubspace d) :
    ∑ z : Y, marginalOutputDist W θ z *
      ((∑ x : Fin d, v x * W x z) / marginalOutputDist W θ z) = 0 := by
  rw [Finset.sum_congr rfl fun z _ ↦ mul_div_cancel₀ _ (hq z).ne', Finset.sum_comm]
  simp_rw [← Finset.mul_sum, hW.sum_eq_one, mul_one]; exact mem_tangentSubspace_iff.mp hv

private lemma sum_iidHistDist_mul_histScore_eq_zero [Fintype Y] [DecidableEq Y]
    {W : Fin d → Y → ℝ} (hW : IsDiscreteMarkovKernel W) {θ : Fin d → ℝ} (hθ : θ ∈ SimplexSet)
    (hq : ∀ y : Y, 0 < marginalOutputDist W θ y) (n : ℕ) {v : Fin d → ℝ}
    (hv : v ∈ tangentSubspace d) :
    ∑ N : ValidHist (Y := Y) n, iidHistDist W θ n N * histScore W θ v N = 0 := by
  set g : Y → ℝ := fun z ↦ (∑ x : Fin d, v x * W x z) / marginalOutputDist W θ z
  have hg_mean := sum_marginalOutputDist_mul_score_eq_zero hW θ hq hv
  have hsum := sum_iidHistDist_mul W θ n (histScore W θ v)
  simp only [smul_eq_mul] at hsum; rw [hsum]
  rw [Finset.sum_congr rfl fun y _ ↦ by
    rw [histScore_def, ← sum_tuple_eq_sum_tupleToHist y g, Finset.mul_sum]]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hs := sum_iidTupleDist_mul_single hW hθ i g; rw [hs]; exact hg_mean

private lemma sum_iidHistDist_mul_histScore_sq [Fintype Y] [DecidableEq Y] {W : Fin d → Y → ℝ}
    (hW : IsDiscreteMarkovKernel W) {θ : Fin d → ℝ} (hθ : θ ∈ SimplexSet)
    (hq : ∀ y : Y, 0 < marginalOutputDist W θ y) (n : ℕ) {v : Fin d → ℝ}
    (hv : v ∈ tangentSubspace d) :
    ∑ N : ValidHist (Y := Y) n, iidHistDist W θ n N * histScore W θ v N ^ 2 =
      v ⬝ᵥ (channelFisherMatrix W θ n *ᵥ v) := by
  set g : Y → ℝ := fun z ↦ (∑ x : Fin d, v x * W x z) / marginalOutputDist W θ z
  have hg_mean := sum_marginalOutputDist_mul_score_eq_zero hW θ hq hv
  have hsum := sum_iidHistDist_mul W θ n (fun N ↦ histScore W θ v N ^ 2)
  simp only [smul_eq_mul] at hsum; rw [hsum, dotProduct_mulVec_channelFisherMatrix_self W θ n hv]
  have htuple : ∀ y : Fin n → Y, iidTupleDist W θ n y * histScore W θ v (tupleToHist y) ^ 2 =
      ∑ i : Fin n, ∑ j : Fin n, iidTupleDist W θ n y * (g (y i) * g (y j)) := fun y ↦ by
    rw [histScore_def, ← sum_tuple_eq_sum_tupleToHist y g, sq, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
  simp_rw [htuple]; rw [Finset.sum_comm]
  have houter : ∀ i : Fin n,
      (∑ y : Fin n → Y, ∑ j : Fin n, iidTupleDist W θ n y * (g (y i) * g (y j))) =
        ∑ z : Y, (∑ x : Fin d, v x * W x z) ^ 2 / marginalOutputDist W θ z := fun i ↦ by
    rw [Finset.sum_comm, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    have hdiag : ∑ y : Fin n → Y, iidTupleDist W θ n y * (g (y i) * g (y i)) =
        ∑ z : Y, (∑ x : Fin d, v x * W x z) ^ 2 / marginalOutputDist W θ z := by
      simp_rw [← sq]; rw [sum_iidTupleDist_mul_single hW hθ i (fun z ↦ g z ^ 2)]
      exact Finset.sum_congr rfl fun z _ ↦ by dsimp [g]; field_simp [(hq z).ne']
    have hoff : ∑ j ∈ Finset.univ.erase i,
        ∑ y : Fin n → Y, iidTupleDist W θ n y * (g (y i) * g (y j)) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        have hp := sum_iidTupleDist_mul_pair_ne hW hθ (Finset.mem_erase.mp hj).1.symm g
        rw [hp, hg_mean]; ring
    rw [hdiag, hoff, add_zero]
  simp_rw [houter, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Finite-sample multivariate Cramér–Rao Loewner inequality on the tangent subspace $T_d$ in
the Helmert basis $H$. -/
theorem cramer_rao_tangent_matrix [Fintype Y] [DecidableEq Y] {W : Fin d → Y → ℝ}
    (hW : IsDiscreteMarkovKernel W) {θ₀ : Fin d → ℝ} (hθ₀ : θ₀ ∈ SimplexSet)
    (hq : ∀ y : Y, 0 < marginalOutputDist W θ₀ y)
    (hpd : ∀ u ∈ tangentSubspace d, u ≠ 0 → 0 < u ⬝ᵥ (channelFisherMatrix W θ₀ n *ᵥ u))
    {est : ValidHist (Y := Y) n → Fin d → ℝ} (hest : LocallyUnbiasedAt W n θ₀ est)
    (z : Fin (d - 1) → ℝ) :
    z ⬝ᵥ (((helmertMatrix d)ᵀ * channelFisherMatrix W θ₀ n * helmertMatrix d)⁻¹ *ᵥ z) ≤
      ∑ N : ValidHist (Y := Y) n,
        iidHistDist W θ₀ n N * ((helmertMatrix d *ᵥ z) ⬝ᵥ (est N - θ₀)) ^ 2 := by
  let H := helmertMatrix d
  let I := channelFisherMatrix W θ₀ n
  let I_T : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ := Hᵀ * I * H
  have hI_T_pd : I_T.PosDef := posDef_tangentFisher hpd
  have := hI_T_pd.isUnit.invertible
  let c : Fin (d - 1) → ℝ := I_T⁻¹ *ᵥ z
  let u : Fin d → ℝ := H *ᵥ z
  let v : Fin d → ℝ := H *ᵥ c
  have hv_mem : v ∈ tangentSubspace d := helmertMatrix_mulVec_mem_tangentSubspace d c
  have hcov : ∑ N : ValidHist (Y := Y) n,
      iidHistDist W θ₀ n N * ((u ⬝ᵥ (est N - θ₀)) * histScore W θ₀ v N) = u ⬝ᵥ v := by
    have hderiv_eq := (HasDerivAt.fun_sum fun N (_ : N ∈ Finset.univ) ↦
      (hasDerivAt_iidHistDist W θ₀ v hq n N).smul_const (est N)).unique (hest.2 v hv_mem)
    have h1 : ∑ N : ValidHist (Y := Y) n,
        iidHistDist W θ₀ n N * ((u ⬝ᵥ est N) * histScore W θ₀ v N) = u ⬝ᵥ v := by
      have hrew : ∑ N : ValidHist (Y := Y) n,
          iidHistDist W θ₀ n N * ((u ⬝ᵥ est N) * histScore W θ₀ v N) =
          u ⬝ᵥ ∑ N : ValidHist (Y := Y) n,
            (iidHistDist W θ₀ n N * histScore W θ₀ v N) • est N := by
        simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun N _ ↦ ?_
        rw [mul_comm (∑ i, u i * est N i), ← mul_assoc, Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ ↦ by ring
      rw [hrew, hderiv_eq]
    have h2 : ∑ N : ValidHist (Y := Y) n,
        iidHistDist W θ₀ n N * ((u ⬝ᵥ θ₀) * histScore W θ₀ v N) = 0 := by
      have hpull : ∑ N : ValidHist (Y := Y) n,
          iidHistDist W θ₀ n N * ((u ⬝ᵥ θ₀) * histScore W θ₀ v N) =
          (u ⬝ᵥ θ₀) * ∑ N : ValidHist (Y := Y) n, iidHistDist W θ₀ n N * histScore W θ₀ v N := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun N _ ↦ by ring
      rw [hpull, sum_iidHistDist_mul_histScore_eq_zero hW hθ₀ hq n hv_mem, mul_zero]
    have hdiff : ∑ N : ValidHist (Y := Y) n,
        iidHistDist W θ₀ n N * ((u ⬝ᵥ (est N - θ₀)) * histScore W θ₀ v N) =
        (∑ N : ValidHist (Y := Y) n, iidHistDist W θ₀ n N * ((u ⬝ᵥ est N) * histScore W θ₀ v N)) -
          ∑ N : ValidHist (Y := Y) n,
            iidHistDist W θ₀ n N * ((u ⬝ᵥ θ₀) * histScore W θ₀ v N) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun N _ ↦ by rw [dotProduct_sub]; ring
    rw [hdiff, h1, h2, sub_zero]
  have huv : u ⬝ᵥ v = z ⬝ᵥ (I_T⁻¹ *ᵥ z) := by
    have hHz : (H *ᵥ z) ᵥ* H = z := by
      rw [← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
        helmertMatrix_transpose_mul_self d, Matrix.one_mulVec]
    dsimp [u, v, c]; rw [Matrix.dotProduct_mulVec, hHz]
  have hvIv : v ⬝ᵥ (I *ᵥ v) = z ⬝ᵥ (I_T⁻¹ *ᵥ z) := by
    have hIc : I_T *ᵥ c = z := by
      dsimp [c]; rw [Matrix.mulVec_mulVec, Matrix.mul_inv_of_invertible I_T, Matrix.one_mulVec]
    have h1 : v ⬝ᵥ (I *ᵥ v) = c ⬝ᵥ (I_T *ᵥ c) := by
      dsimp [v]
      calc (H *ᵥ c) ⬝ᵥ (I *ᵥ (H *ᵥ c))
          = (I *ᵥ (H *ᵥ c)) ⬝ᵥ (H *ᵥ c) := dotProduct_comm _ _
        _ = ((I *ᵥ (H *ᵥ c)) ᵥ* H) ⬝ᵥ c := Matrix.dotProduct_mulVec _ H c
        _ = (Hᵀ *ᵥ (I *ᵥ (H *ᵥ c))) ⬝ᵥ c := by rw [← Matrix.mulVec_transpose]
        _ = c ⬝ᵥ (Hᵀ *ᵥ (I *ᵥ (H *ᵥ c))) := dotProduct_comm _ _
        _ = c ⬝ᵥ (I_T *ᵥ c) := by
            dsimp [I_T]
            rw [Matrix.mul_assoc Hᵀ I H, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    rw [h1, hIc, dotProduct_comm]
  have hH := isProbDist_iidHistDist hW hθ₀ n
  have hres_nn : 0 ≤ ∑ N : ValidHist (Y := Y) n,
      iidHistDist W θ₀ n N * (u ⬝ᵥ (est N - θ₀) - histScore W θ₀ v N) ^ 2 :=
    Finset.sum_nonneg fun N _ ↦ mul_nonneg (hH.nonneg N) (sq_nonneg _)
  have hexpand :
      ∑ N : ValidHist (Y := Y) n,
          iidHistDist W θ₀ n N * (u ⬝ᵥ (est N - θ₀) - histScore W θ₀ v N) ^ 2 =
        (∑ N : ValidHist (Y := Y) n, iidHistDist W θ₀ n N * (u ⬝ᵥ (est N - θ₀)) ^ 2) -
          2 * (∑ N : ValidHist (Y := Y) n,
            iidHistDist W θ₀ n N * ((u ⬝ᵥ (est N - θ₀)) * histScore W θ₀ v N)) +
          ∑ N : ValidHist (Y := Y) n, iidHistDist W θ₀ n N * histScore W θ₀ v N ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun N _ ↦ by ring
  rw [hexpand, hcov, huv, sum_iidHistDist_mul_histScore_sq hW hθ₀ hq n hv_mem, hvIv] at hres_nn
  dsimp [I_T, u] at hres_nn ⊢; linarith

/-- Trace-inverse Cramér–Rao bound on `histRisk`:
$\mathrm{tr}\bigl((H^\top I_{\theta_0}(W) H)^{-1}\bigr) \le
\mathbb{E}_{\theta_0}\|\widehat\theta - \theta_0\|_2^2$. -/
theorem trace_inv_tangentFisher_le_histRisk [Fintype Y] [DecidableEq Y]
    {W : Fin d → Y → ℝ} (hW : IsDiscreteMarkovKernel W) {θ₀ : Fin d → ℝ} (hθ₀ : θ₀ ∈ SimplexSet)
    (hq : ∀ y : Y, 0 < marginalOutputDist W θ₀ y)
    (hpd : ∀ u ∈ tangentSubspace d, u ≠ 0 → 0 < u ⬝ᵥ (channelFisherMatrix W θ₀ n *ᵥ u))
    {est : ValidHist (Y := Y) n → Fin d → ℝ} (hest : LocallyUnbiasedAt W n θ₀ est) :
    ((helmertMatrix d)ᵀ * channelFisherMatrix W θ₀ n * helmertMatrix d)⁻¹.trace ≤
      histRisk W n θ₀ est := by
  let I_T := (helmertMatrix d)ᵀ * channelFisherMatrix W θ₀ n * helmertMatrix d
  have hdiag : ∀ i : Fin (d - 1),
      I_T⁻¹ i i ≤ ∑ N : ValidHist (Y := Y) n,
        iidHistDist W θ₀ n N * ((helmertMatrix d *ᵥ Pi.single i 1) ⬝ᵥ (est N - θ₀)) ^ 2 :=
    fun i ↦ by
      have hquad : (Pi.single i (1 : ℝ)) ⬝ᵥ (I_T⁻¹ *ᵥ Pi.single i 1) = I_T⁻¹ i i := by
        simp only [dotProduct, Matrix.mulVec, Pi.single_apply, ite_mul, one_mul, zero_mul,
          mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [← hquad]; exact cramer_rao_tangent_matrix hW hθ₀ hq hpd hest (Pi.single i 1)
  have hsum : I_T⁻¹.trace ≤ ∑ N : ValidHist (Y := Y) n, iidHistDist W θ₀ n N *
      ∑ i : Fin (d - 1), ((helmertMatrix d *ᵥ Pi.single i 1) ⬝ᵥ (est N - θ₀)) ^ 2 := by
    calc I_T⁻¹.trace
        ≤ ∑ i : Fin (d - 1), ∑ N : ValidHist (Y := Y) n,
            iidHistDist W θ₀ n N * ((helmertMatrix d *ᵥ Pi.single i 1) ⬝ᵥ (est N - θ₀)) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ hdiag i
      _ = ∑ N : ValidHist (Y := Y) n, iidHistDist W θ₀ n N *
            ∑ i : Fin (d - 1), ((helmertMatrix d *ᵥ Pi.single i 1) ⬝ᵥ (est N - θ₀)) ^ 2 := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun N _ ↦ (Finset.mul_sum Finset.univ _ _).symm
  refine hsum.trans ?_
  have hH := isProbDist_iidHistDist hW hθ₀ n
  rw [histRisk_def]
  refine Finset.sum_le_sum fun N _ ↦ mul_le_mul_of_nonneg_left ?_ (hH.nonneg N)
  have hcongr :
      ∑ i : Fin (d - 1), ((helmertMatrix d *ᵥ Pi.single i 1) ⬝ᵥ (est N - θ₀)) ^ 2 =
        ∑ i : Fin (d - 1), ((helmertMatrix d)ᵀ *ᵥ (est N - θ₀)) i ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by
      congr 1; rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      simp [dotProduct, Pi.single_apply]
  rw [hcongr]; exact sum_sq_helmertMatrix_transpose_mulVec_le d (est N - θ₀)

private lemma maxPairwiseChiSq_pos_of_posDefOnTangent [Fintype Y] (hd : 2 ≤ d)
    (hn : 1 ≤ n) {W : Fin d → Y → ℝ} (hW : IsDiscreteMarkovKernel W) (hpos : HasFullSupport W)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ((d : ℝ) - 1) * ρ < 1)
    (hpd : ∀ u ∈ tangentSubspace d, u ≠ 0 →
      0 < u ⬝ᵥ (channelFisherMatrix W (nearVertexParam d ρ) n *ᵥ u)) :
    0 < maxPairwiseChiSq W := by
  have hd1 : 1 ≤ d := by omega
  let j₁ : Fin d := ⟨1, hd⟩
  have hw_ne : vertexEdgeVec d j₁ ≠ 0 := fun h0 ↦ by
    have hval := congr_fun h0 j₁; simp [vertexEdgeVec_apply, j₁] at hval
  have hpos_q := hpd _ (vertexEdgeVec_mem_tangentSubspace hd1 j₁) hw_ne
  have hle := vertexEdgeVec_fisher_le (n := n) hd hW hpos hρ0 hρ1 j₁
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hden : 0 < 1 - ((d : ℝ) - 1) * ρ := sub_pos.mpr hρ1
  have hmul : 0 < (n : ℝ) * maxPairwiseChiSq W :=
    lt_of_lt_of_le (mul_pos hpos_q hden) ((le_div_iff₀ hden).mp hle)
  exact pos_of_mul_pos_right hmul hn_pos.le

/-- **Near-vertex Cramér–Rao bound**: if $I_{\theta^{(\rho)}}(W)$ is positive definite on $T_d$
and $\widehat\theta$ is locally unbiased at $\theta^{(\rho)}$ in tangent directions, then
$\mathbb{E}_{\theta^{(\rho)}}\|\widehat\theta - \theta^{(\rho)}\|_2^2 \ge
\frac{(d - 1)(1 - (d - 1)\rho)}{n \chi_\ast(W)}$. -/
theorem nearVertex_cramer_rao [Fintype Y] [DecidableEq Y] (hd : 2 ≤ d) (hn : 1 ≤ n)
    {W : Fin d → Y → ℝ} (hW : IsDiscreteMarkovKernel W) (hpos : HasFullSupport W)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ((d : ℝ) - 1) * ρ < 1)
    (hpd : ∀ u ∈ tangentSubspace d, u ≠ 0 →
      0 < u ⬝ᵥ (channelFisherMatrix W (nearVertexParam d ρ) n *ᵥ u))
    {est : ValidHist (Y := Y) n → Fin d → ℝ}
    (hest : LocallyUnbiasedAt W n (nearVertexParam d ρ) est) :
    ((d : ℝ) - 1) * (1 - ((d : ℝ) - 1) * ρ) / ((n : ℝ) * maxPairwiseChiSq W) ≤
      histRisk W n (nearVertexParam d ρ) est := by
  have hd1 : 1 ≤ d := by omega
  have hθ_mem := nearVertexParam_mem_simplexSet hd1 hρ0.le hρ1.le
  have hq := marginalOutputDist_pos hpos hθ_mem
  have hchi_pos := maxPairwiseChiSq_pos_of_posDefOnTangent hd hn hW hpos hρ0.le hρ1 hpd
  let I_T := (helmertMatrix d)ᵀ * channelFisherMatrix W (nearVertexParam d ρ) n * helmertMatrix d
  have hI_T_pd : I_T.PosDef := posDef_tangentFisher hpd
  have htr_pos : 0 < I_T.trace := by
    have : Nonempty (Fin (d - 1)) := ⟨⟨0, by omega⟩⟩; exact hI_T_pd.trace_pos
  have htr_le := trace_tangentFisher_le (n := n) hd hW hpos hρ0.le hρ1
  have hamhm := sq_card_le_trace_mul_trace_inv hI_T_pd
  have hcr := trace_inv_tangentFisher_le_histRisk hW hθ_mem hq hpd hest
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hden1 : 0 < 1 - ((d : ℝ) - 1) * ρ := sub_pos.mpr hρ1
  have hden2 : 0 < (n : ℝ) * maxPairwiseChiSq W := mul_pos hn_pos hchi_pos
  have hd_sub : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub hd1, Nat.cast_one]
  have hd2 : (2 : ℝ) ≤ d := Nat.ofNat_le_cast.mpr hd
  have hd_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hstep1 : ((d : ℝ) - 1) ^ 2 / I_T.trace ≤ I_T⁻¹.trace := by
    rw [div_le_iff₀ htr_pos, mul_comm I_T⁻¹.trace I_T.trace]; rwa [hd_sub] at hamhm
  have hstep2 : ((d : ℝ) - 1) ^ 2 /
      ((n : ℝ) * ((d : ℝ) - 1) * maxPairwiseChiSq W / (1 - ((d : ℝ) - 1) * ρ)) ≤
      ((d : ℝ) - 1) ^ 2 / I_T.trace :=
    div_le_div_of_nonneg_left (sq_nonneg _) htr_pos htr_le
  have heq : ((d : ℝ) - 1) ^ 2 /
      ((n : ℝ) * ((d : ℝ) - 1) * maxPairwiseChiSq W / (1 - ((d : ℝ) - 1) * ρ)) =
      ((d : ℝ) - 1) * (1 - ((d : ℝ) - 1) * ρ) / ((n : ℝ) * maxPairwiseChiSq W) := by
    field_simp [hd_pos.ne', hden1.ne', hden2.ne']
  exact ((heq ▸ hstep2).trans hstep1).trans hcr

/-- Channel injectivity on the tangent space $T_d$: $\sum_x u_x W(y \mid x) = 0$ for all $y$
forces $u = 0$. -/
def IsChannelInjectiveOnTangent (W : Fin d → Y → ℝ) : Prop :=
  ∀ u ∈ tangentSubspace d, (∀ y : Y, ∑ x : Fin d, u x * W x y = 0) → u = 0

/-- Unfolding formula for `IsChannelInjectiveOnTangent`. -/
lemma isChannelInjectiveOnTangent_def (W : Fin d → Y → ℝ) :
    IsChannelInjectiveOnTangent W =
      (∀ u ∈ tangentSubspace d, (∀ y : Y, ∑ x : Fin d, u x * W x y = 0) → u = 0) := rfl

/-- Characterization of `IsChannelInjectiveOnTangent`. -/
@[simp, grind =] lemma isChannelInjectiveOnTangent_iff {W : Fin d → Y → ℝ} :
    IsChannelInjectiveOnTangent W ↔
      ∀ u ∈ tangentSubspace d, (∀ y : Y, ∑ x : Fin d, u x * W x y = 0) → u = 0 := Iff.rfl

/-- For any $n \ge 1$ and any $\theta$ with strictly positive marginal output probabilities,
$I_\theta(W)$ is positive definite on $T_d$ if and only if `IsChannelInjectiveOnTangent W`. -/
theorem posDefOnTangent_iff_isChannelInjectiveOnTangent [Fintype Y] (hn : 1 ≤ n)
    {W : Fin d → Y → ℝ} {θ : Fin d → ℝ} (hq : ∀ y : Y, 0 < marginalOutputDist W θ y) :
    (∀ u ∈ tangentSubspace d, u ≠ 0 → 0 < u ⬝ᵥ (channelFisherMatrix W θ n *ᵥ u)) ↔
      IsChannelInjectiveOnTangent W := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  constructor
  · intro hpd u hu hzero; by_contra hu0
    have hpos := hpd u hu hu0
    rw [dotProduct_mulVec_channelFisherMatrix_self W θ n hu] at hpos; simp [hzero] at hpos
  · intro hinj u hu hu0
    rw [dotProduct_mulVec_channelFisherMatrix_self W θ n hu]
    refine mul_pos hn_pos (Finset.sum_pos' (fun y _ ↦ div_nonneg (sq_nonneg _) (hq y).le) ?_)
    by_contra! hle
    exact hu0 (hinj u hu fun y ↦ by
      have hy := hle y (Finset.mem_univ y)
      exact sq_eq_zero_iff.mp (le_antisymm
        (by rw [div_le_iff₀ (hq y)] at hy; linarith) (sq_nonneg _)))

/-- An estimator is locally unbiased on the interior of $\Delta_d$ if it is `LocallyUnbiasedAt`
every $\theta \in \Delta_d$ with strictly positive coordinates. -/
def LocallyUnbiasedOnInterior [Fintype Y] [DecidableEq Y] (W : Fin d → Y → ℝ) (n : ℕ)
    (est : ValidHist (Y := Y) n → Fin d → ℝ) : Prop :=
  ∀ θ ∈ SimplexSet, (∀ x : Fin d, 0 < θ x) → LocallyUnbiasedAt W n θ est

/-- Unfolding formula for `LocallyUnbiasedOnInterior`. -/
lemma locallyUnbiasedOnInterior_def [Fintype Y] [DecidableEq Y] (W : Fin d → Y → ℝ) (n : ℕ)
    (est : ValidHist (Y := Y) n → Fin d → ℝ) : LocallyUnbiasedOnInterior W n est =
      (∀ θ ∈ SimplexSet, (∀ x : Fin d, 0 < θ x) → LocallyUnbiasedAt W n θ est) := rfl

/-- Non-vacuity of `LocallyUnbiasedOnInterior`: whenever $n \ge 1$ and
`IsChannelInjectiveOnTangent W`, there exists an unbiased linear histogram estimator in
`LocallyUnbiasedOnInterior W n`. -/
theorem exists_locallyUnbiasedOnInterior_of_isChannelInjectiveOnTangent [Fintype Y]
    [DecidableEq Y] (hn : 1 ≤ n) {W : Fin d → Y → ℝ}
    (hW : IsDiscreteMarkovKernel W) (hinj : IsChannelInjectiveOnTangent W) :
    ∃ est : ValidHist (Y := Y) n → Fin d → ℝ, LocallyUnbiasedOnInterior W n est := by
  let WM : Matrix (Fin d) Y ℝ := Matrix.of W
  have hGram_pd : (WM * WMᵀ).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (by
      rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.transpose_mul,
        Matrix.transpose_transpose]) fun u hu ↦ ?_
    have hnorm : u ⬝ᵥ ((WM * WMᵀ) *ᵥ u) = ∑ y : Y, (∑ x : Fin d, u x * W x y) ^ 2 := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
      simp [dotProduct, Matrix.vecMul, WM, sq, mul_comm]
    rw [star_trivial, hnorm]
    refine Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ?_
    by_contra! hle
    have hzero : ∀ y : Y, ∑ x : Fin d, u x * W x y = 0 := fun y ↦
      sq_eq_zero_iff.mp (le_antisymm (hle y (Finset.mem_univ y)) (sq_nonneg _))
    have hu_mem : u ∈ tangentSubspace d := by
      rw [mem_tangentSubspace_iff]
      calc ∑ x : Fin d, u x = ∑ x : Fin d, u x * ∑ y : Y, W x y := by
            simp_rw [hW.sum_eq_one, mul_one]
        _ = ∑ y : Y, ∑ x : Fin d, u x * W x y := by simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        _ = 0 := by simp [hzero]
    exact hu (hinj u hu_mem hzero)
  have := hGram_pd.isUnit.invertible
  let G : Matrix Y (Fin d) ℝ := WMᵀ * (WM * WMᵀ)⁻¹
  have hWG : WM * G = 1 := by dsimp [G]; rw [← Matrix.mul_assoc, Matrix.mul_inv_of_invertible]
  let est : ValidHist (Y := Y) n → Fin d → ℝ :=
    fun N a ↦ (1 / (n : ℝ)) * ∑ y : Y, (N.1 y : ℝ) * G y a
  have hunb_all : ∀ θ ∈ SimplexSet,
      ∑ N : ValidHist (Y := Y) n, iidHistDist W θ n N • est N = θ := by
    intro θ hθ; ext a
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hfib := sum_iidHistDist_mul W θ n (fun N ↦ est N a)
    simp only [smul_eq_mul] at hfib; rw [hfib]
    have hrew : ∀ y : Fin n → Y, iidTupleDist W θ n y * est (tupleToHist y) a =
        (1 / (n : ℝ)) * ∑ i : Fin n, iidTupleDist W θ n y * G (y i) a := fun y ↦ by
      dsimp [est]
      rw [← sum_tuple_eq_sum_tupleToHist y (fun z ↦ G z a), mul_left_comm, Finset.mul_sum]
    rw [Finset.sum_congr rfl fun y _ ↦ hrew y, ← Finset.mul_sum, Finset.sum_comm]
    have hsingle : ∀ i : Fin n,
        ∑ y : Fin n → Y, iidTupleDist W θ n y * G (y i) a = θ a := fun i ↦ by
      rw [sum_iidTupleDist_mul_single hW hθ i (fun z ↦ G z a)]
      simp only [marginalOutputDist_apply, Finset.sum_mul]; rw [Finset.sum_comm]
      calc ∑ x : Fin d, ∑ z : Y, θ x * W x z * G z a
          = ∑ x : Fin d, θ x * (WM * G) x a :=
            Finset.sum_congr rfl fun x _ ↦ by
              simp [WM, Matrix.mul_apply, Finset.mul_sum, mul_assoc]
        _ = θ a := by simp [hWG, Matrix.one_apply]
    simp_rw [hsingle, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [(Nat.cast_ne_zero.mpr (by omega) : (n : ℝ) ≠ 0)]
  refine ⟨est, fun θ hθ hθ_pos ↦ ⟨hunb_all θ hθ, fun v hv ↦ ?_⟩⟩
  have hcoord : ∀ x : Fin d, ∀ᶠ t : ℝ in 𝓝 0, 0 ≤ (θ + t • v) x := fun x ↦ by
    have hcont : ContinuousAt (fun t : ℝ ↦ θ x + t * v x) 0 :=
      continuousAt_const.add (continuousAt_id.mul continuousAt_const)
    filter_upwards [hcont.eventually (eventually_gt_nhds (by simpa using hθ_pos x))] with t ht
    simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using ht.le
  have hev : ∀ᶠ t : ℝ in 𝓝 0,
      (∑ N : ValidHist (Y := Y) n, iidHistDist W (θ + t • v) n N • est N) = θ + t • v := by
    filter_upwards [Filter.eventually_all.mpr hcoord] with t ht
    refine hunb_all (θ + t • v) (mem_simplexSet_iff.mpr (isProbDist_iff.mpr ⟨ht, ?_⟩))
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, (mem_simplexSet_iff.mp hθ).sum_eq_one,
      mem_tangentSubspace_iff.mp hv, mul_zero, add_zero]
  exact (((hasDerivAt_const (0 : ℝ) θ).add
    ((hasDerivAt_id' (0 : ℝ)).smul_const v)).congr_deriv (by simp)).congr_of_eventuallyEq hev

/-- **Locally unbiased minimax lower bound** (fixed $\rho$): for every $0 < \rho < 1/(d - 1)$
and every locally unbiased estimator, worst-case risk over $\Delta_d$ is at least
$\frac{(d - 1)(1 - (d - 1)\rho)}{n \chi_\ast(W)}$. -/
theorem local_minimax_lower_bound [Fintype Y] [DecidableEq Y] (hd : 2 ≤ d) (hn : 1 ≤ n)
    {W : Fin d → Y → ℝ} (hW : IsDiscreteMarkovKernel W) (hpos : HasFullSupport W)
    (hinj : IsChannelInjectiveOnTangent W) {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρ1 : ((d : ℝ) - 1) * ρ < 1) :
    ((d : ℝ) - 1) * (1 - ((d : ℝ) - 1) * ρ) / ((n : ℝ) * maxPairwiseChiSq W) ≤
      sInf {r : ℝ | ∃ est : ValidHist (Y := Y) n → Fin d → ℝ,
        LocallyUnbiasedOnInterior W n est ∧
          r = sSup {s : ℝ | ∃ θ ∈ SimplexSet, s = histRisk W n θ est}} := by
  have hne : {r : ℝ | ∃ est : ValidHist (Y := Y) n → Fin d → ℝ,
      LocallyUnbiasedOnInterior W n est ∧
        r = sSup {s : ℝ | ∃ θ ∈ SimplexSet, s = histRisk W n θ est}}.Nonempty := by
    obtain ⟨est, hest⟩ :=
      exists_locallyUnbiasedOnInterior_of_isChannelInjectiveOnTangent hn hW hinj
    exact ⟨_, est, hest, rfl⟩
  refine le_csInf hne ?_
  rintro r ⟨est, hest, rfl⟩
  have hθ_mem := nearVertexParam_mem_simplexSet (by omega : 1 ≤ d) hρ0.le hρ1.le
  have hpd := (posDefOnTangent_iff_isChannelInjectiveOnTangent hn
    (marginalOutputDist_pos hpos hθ_mem)).mpr hinj
  exact (nearVertex_cramer_rao hd hn hW hpos hρ0 hρ1 hpd
    (hest (nearVertexParam d ρ) hθ_mem (nearVertexParam_pos hρ0 hρ1))).trans
    (le_csSup (bddAbove_histRisk_simplex hW n est) ⟨nearVertexParam d ρ, hθ_mem, rfl⟩)

/-- **Sharp locally unbiased minimax lower bound** ($\rho \to 0^+$):
$\inf_{\widehat\theta\,\mathrm{loc.\ unbiased}} \sup_{\theta \in \Delta_d}
\mathbb{E}_\theta\|\widehat\theta - \theta\|_2^2 \ge \frac{d - 1}{n \chi_\ast(W)}$. -/
theorem local_minimax_lower_bound_sharp [Fintype Y] [DecidableEq Y] (hd : 2 ≤ d)
    (hn : 1 ≤ n) {W : Fin d → Y → ℝ} (hW : IsDiscreteMarkovKernel W) (hpos : HasFullSupport W)
    (hinj : IsChannelInjectiveOnTangent W) :
    ((d : ℝ) - 1) / ((n : ℝ) * maxPairwiseChiSq W) ≤
      sInf {r : ℝ | ∃ est : ValidHist (Y := Y) n → Fin d → ℝ,
        LocallyUnbiasedOnInterior W n est ∧
          r = sSup {s : ℝ | ∃ θ ∈ SimplexSet, s = histRisk W n θ est}} := by
  have hd2 : (2 : ℝ) ≤ d := Nat.ofNat_le_cast.mpr hd
  have hd_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hne : {r : ℝ | ∃ est : ValidHist (Y := Y) n → Fin d → ℝ,
      LocallyUnbiasedOnInterior W n est ∧
        r = sSup {s : ℝ | ∃ θ ∈ SimplexSet, s = histRisk W n θ est}}.Nonempty := by
    obtain ⟨est, hest⟩ :=
      exists_locallyUnbiasedOnInterior_of_isChannelInjectiveOnTangent hn hW hinj
    exact ⟨_, est, hest, rfl⟩
  refine le_csInf hne ?_
  rintro r ⟨est, hest, rfl⟩
  let u : ℕ → ℝ := fun k ↦
    ((d : ℝ) - 1) * (1 - ((d : ℝ) - 1) * (1 / (((k + 2 : ℕ) : ℝ) * ((d : ℝ) - 1)))) /
      ((n : ℝ) * maxPairwiseChiSq W)
  have hu_le : ∀ k : ℕ, u k ≤ sSup {s : ℝ | ∃ θ ∈ SimplexSet, s = histRisk W n θ est} :=
    fun k ↦ by
      let ρ : ℝ := 1 / (((k + 2 : ℕ) : ℝ) * ((d : ℝ) - 1))
      have hρ0 : 0 < ρ := by positivity
      have hρ1 : ((d : ℝ) - 1) * ρ < 1 := by
        dsimp [ρ]; rw [mul_one_div, div_lt_one (by positivity)]
        have hk2 : (2 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := Nat.ofNat_le_cast.mpr (by omega)
        nlinarith
      have hθ_mem := nearVertexParam_mem_simplexSet (by omega : 1 ≤ d) hρ0.le hρ1.le
      exact (local_minimax_lower_bound hd hn hW hpos hinj hρ0 hρ1).trans
        (csInf_le ⟨0, fun _ ⟨e, _, hr⟩ ↦ hr ▸ (histRisk_nonneg hW hθ_mem e).trans
          (le_csSup (bddAbove_histRisk_simplex hW n e) ⟨_, hθ_mem, rfl⟩)⟩ ⟨est, hest, rfl⟩)
  have htend_inv : Tendsto (fun k : ℕ ↦ 1 / ((k + 2 : ℕ) : ℝ)) atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun k ↦ by
      simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
  have htend_u : Tendsto u atTop (𝓝 (((d : ℝ) - 1) / ((n : ℝ) * maxPairwiseChiSq W))) := by
    rw [show u = fun k : ℕ ↦
        ((d : ℝ) - 1) * (1 - 1 / ((k + 2 : ℕ) : ℝ)) / ((n : ℝ) * maxPairwiseChiSq W) from
      funext fun k ↦ by dsimp [u]; field_simp [hd_pos.ne'],
      show ((d : ℝ) - 1) / ((n : ℝ) * maxPairwiseChiSq W) =
        ((d : ℝ) - 1) * (1 - 0) / ((n : ℝ) * maxPairwiseChiSq W) by ring]
    exact (((tendsto_const_nhds (x := (1 : ℝ))).sub htend_inv).const_mul ((d : ℝ) - 1)).div_const
      ((n : ℝ) * maxPairwiseChiSq W)
  exact le_of_tendsto' htend_u hu_le

end NearVertexCramerRao

end Papers.arxiv_2603_18080
