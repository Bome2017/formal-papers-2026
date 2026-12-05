module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kimon Fountoulakis, David Martínez-Rubio,
   "Complexity of Classical Acceleration for $\ell_1$-Regularized PageRank",
   arXiv:2602.21138 (v2), https://arxiv.org/abs/2602.21138. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.NormalizedCheeger
public import PaperLib.Combinatorics.SpectralGraph.NormalizedLaplacian
public import PaperLib.Optimization.FirstOrder.ProximalGradient
public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Real.Sign
public import Papers.arxiv_2602_21138.SoftThreshold

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# $\ell_1$-Regularized Personalized PageRank Objective, KKT Conditions, and Solution Path

This module formalizes under standard Lean axioms the $\ell_1$-regularized personalized
PageRank (RPPR) composite optimization problem on a finite simple graph `G : SimpleGraph V`:
the PageRank matrix `Q = α • I + ((1 - α) / 2) • L`, its spectral enclosure `α I ≤ Q ≤ I`
and `(1 - α)`-contraction of `I - Q`, the smooth PageRank quadratic `f`, the degree-weighted
$\ell_1$ regularizer `g_ρ`, the proximal-gradient operator `T_{α,ρ}` and residual `r(x)`, the
unique nonnegative minimizer `x*(ρ)`, coordinatewise KKT conditions, sparsity `vol(S*) ≤ 1 / ρ`,
initial objective gap bounds, proximal-gradient monotonicity, and solution-path monotonicity.
Componentwise monotonicity of the forward-backward map holds for all `z, z'` with `∀ i, z' i ≤ z i`
without assuming nonnegativity, and graphs with isolated vertices are permitted; degree positivity
`0 < G.degree v` is assumed only where division by `G.degree v` occurs (`initial_gap_le_div_deg`,
`initial_gap_le_half`, `norm_rpprOpt_le_one`, `pagerankMatrix_apply_self_of_degree_pos`).

## Main declarations

- **Support and seed**: `supportFinset`, `seedVec` (using `SimpleGraph.vol` from
  `PaperLib.Combinatorics.SpectralGraph.NormalizedCheeger`).
- **PageRank matrix and spectral enclosure**: `pagerankMatrix`, `isSymm_pagerankMatrix`,
  `alpha_mul_norm_sq_le_inner_pagerankMatrix`, `inner_pagerankMatrix_le_norm_sq`,
  `norm_pagerankMatrix_mulVec_le`, `norm_sub_pagerankMatrix_mulVec_le`.
- **Smooth objective, regularizer, and composite RPPR objective**: `pagerankRhs`,
  `pagerankSmooth`, `pagerankGrad`, `pagerankReg`, `pagerankErealReg`, `rpprObj`,
  `hasLipschitzGrad_pagerankSmooth`, `strongConvexOn_pagerankSmooth`, `strongConvexOn_rpprObj`.
- **Proximal operator and fixed-point optimality**: `rpprForward`, `rpprProx`,
  `rpprProx_apply_eq_sign_mul_max`, `proximalMap_pagerankErealReg`, `proxGradStep_pagerank`,
  `rpprProxGrad`, `rpprResidual`, `rpprResidual_le_iff`, `norm_rpprProxGrad_sub_le`.
- **Minimizer, KKT, sparsity, initial gap, and monotonicity**: `rpprOpt`, `rpprOptSupp`,
  `rpprInactive`, `rpprProxGrad_eq_self_iff_eq_rpprOpt`, `rpprResidual_eq_zero_iff`,
  `rpprProx_rpprForward_mono`, `rpprProxGrad_mono`, `rpprOpt_nonneg`,
  `pagerankGrad_rpprOpt_of_pos`, `pagerankGrad_rpprOpt_of_eq_zero`, `eq_rpprOpt_of_kkt`,
  `isMinOn_rpprObj_iff_kkt`, `rpprOpt_anti`, `vol_rpprOptSupp_le`,
  `vol_rpprOptSupp_seedVec_le`, `initial_gap_le_div_deg`, `initial_gap_le_half`,
  `norm_rpprOpt_le_sqrt_two_div`, `norm_rpprOpt_le_one`.

## Source correspondence

Corresponds to `main.tex` (v2, lines 269–347, 811–834, 905–937,
and 1989–2001):
-  (lines 269–322), ,
  ,  (lines 340–347): `SimpleGraph.vol`,
  `pagerankMatrix`, `pagerankSmooth`, `pagerankReg`, `rpprObj`, `rpprProx`,
  `rpprProx_apply_eq_sign_mul_max`, `rpprOpt`, `pagerankGrad_rpprOpt_of_pos`,
  `pagerankGrad_rpprOpt_of_eq_zero`, `eq_rpprOpt_of_kkt`, `isMinOn_rpprObj_iff_kkt`,
  `vol_rpprOptSupp_le`, `norm_rpprOpt_le_sqrt_two_div`.
-  (lines 811–834): `rpprObj_zero`, `initial_gap_le_div_deg`,
  `initial_gap_le_half`, `norm_rpprOpt_le_one`.
-  (lines 905–910): `rpprOpt_anti`.
-  (lines 913–937): `rpprProx_rpprForward_mono`,
  `rpprProxGrad_mono`.
- Appendix E stopping criterion (lines 1989–2001): `rpprProxGrad`, `rpprResidual`,
  `rpprResidual_le_iff`, `rpprProxGrad_eq_self_iff_eq_rpprOpt`, `rpprResidual_eq_zero_iff`.

## Formalization notes

None.
-/

@[expose] public section

open Filter Finset Matrix Set Topology
open scoped NNReal RealInnerProductSpace

namespace Papers.arxiv_2602_21138

/-! ### 1. Support and Seed Vector -/

section SupportAndSeed

/-- Support finset `{i : V | x i ≠ 0}` of a vector `x : EuclideanSpace ℝ V`. -/
noncomputable def supportFinset {V : Type*} [Fintype V] (x : EuclideanSpace ℝ V) : Finset V := by
  classical exact Finset.univ.filter fun i ↦ x i ≠ 0

/-- Definitional expansion of `supportFinset`. -/
theorem supportFinset_def {V : Type*} [Fintype V] (x : EuclideanSpace ℝ V) :
    supportFinset x = (by classical exact Finset.univ.filter fun i ↦ x i ≠ 0) := rfl

/-- Membership characterization for `supportFinset`. -/
@[simp, grind =]
theorem mem_supportFinset_iff {V : Type*} [Fintype V] (x : EuclideanSpace ℝ V) (i : V) :
    i ∈ supportFinset x ↔ x i ≠ 0 := by
  classical simp [supportFinset_def]

/-- The support of the zero vector is empty. -/
@[simp]
theorem supportFinset_zero {V : Type*} [Fintype V] :
    supportFinset (0 : EuclideanSpace ℝ V) = ∅ := by ext i; simp

/-- Single-vertex unit seed vector `e_v : EuclideanSpace ℝ V`. -/
noncomputable def seedVec {V : Type*} [DecidableEq V] (v : V) : EuclideanSpace ℝ V :=
  EuclideanSpace.single v 1

/-- Definitional expansion of `seedVec`. -/
theorem seedVec_def {V : Type*} [DecidableEq V] (v : V) :
    seedVec v = EuclideanSpace.single v 1 := rfl

/-- At the seed vertex `v`, `seedVec v v = 1`. -/
@[simp]
theorem seedVec_apply_self {V : Type*} [DecidableEq V] (v : V) : seedVec v v = 1 := by
  simp [seedVec_def]

/-- Away from the seed vertex `v`, `seedVec v i = 0`. -/
@[simp]
theorem seedVec_apply_of_ne {V : Type*} [DecidableEq V] {v i : V} (h : i ≠ v) :
    seedVec v i = 0 := by simp [seedVec_def, h]

/-- Coordinatewise nonnegativity of `seedVec v`. -/
theorem seedVec_nonneg {V : Type*} [DecidableEq V] (v i : V) : 0 ≤ seedVec v i := by
  by_cases h : i = v
  · subst h; simp
  · simp [h]

/-- The entries of `seedVec v` sum to `1`. -/
theorem sum_seedVec {V : Type*} [Fintype V] [DecidableEq V] (v : V) :
    ∑ i : V, seedVec v i = 1 := by
  rw [Fintype.sum_eq_single v]
  · simp
  · intro i hi; simp [hi]

end SupportAndSeed

/-! ### 2. PageRank Matrix and Spectral Enclosure -/

section InnerHelpers

private lemma inner_toLp_mulVec_eq_dotProduct {V : Type*} [Fintype V] (A : Matrix V V ℝ)
    (x y : EuclideanSpace ℝ V) :
    ⟪x, WithLp.toLp 2 (A *ᵥ x.ofLp)⟫ = dotProduct x.ofLp (A *ᵥ x.ofLp) ∧
      ⟪y, WithLp.toLp 2 (A *ᵥ x.ofLp)⟫ = dotProduct y.ofLp (A *ᵥ x.ofLp) := by
  refine ⟨?_, ?_⟩
  · rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  · rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

end InnerHelpers

section PagerankMatrix

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The PageRank quadratic matrix `Q = α • I + ((1 - α) / 2) • ℒ(G)`. -/
noncomputable def pagerankMatrix (α : ℝ) : Matrix V V ℝ :=
  α • (1 : Matrix V V ℝ) + ((1 - α) / 2) • G.normLapMatrix

/-- Definitional expansion of `pagerankMatrix`. -/
theorem pagerankMatrix_def (α : ℝ) :
    pagerankMatrix G α = α • (1 : Matrix V V ℝ) + ((1 - α) / 2) • G.normLapMatrix := rfl

/-- `pagerankMatrix G α` is symmetric. -/
theorem isSymm_pagerankMatrix (α : ℝ) : (pagerankMatrix G α).IsSymm := by
  rw [pagerankMatrix_def]
  exact ((Matrix.isSymm_one (n := V) (α := ℝ)).smul α).add (G.isSymm_normLapMatrix.smul _)

/-- At a non-isolated vertex (`0 < G.degree i`), `(pagerankMatrix G α) i i = (1 + α) / 2`. -/
theorem pagerankMatrix_apply_self_of_degree_pos (α : ℝ) {i : V} (hi : 0 < G.degree i) :
    pagerankMatrix G α i i = (1 + α) / 2 := by
  rw [pagerankMatrix_def, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
    Matrix.one_apply_eq, G.normLapMatrix_apply_self_of_degree_pos hi]
  simp only [smul_eq_mul, mul_one]; ring

/-- At an isolated vertex (`G.degree i = 0`), `(pagerankMatrix G α) i i = α`. -/
theorem pagerankMatrix_apply_self_of_degree_eq_zero (α : ℝ) {i : V} (hi : G.degree i = 0) :
    pagerankMatrix G α i i = α := by
  rw [pagerankMatrix_def, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
    Matrix.one_apply_eq, G.normLapMatrix_apply_self_of_degree_eq_zero hi]
  simp

/-- Off-diagonal entry of `pagerankMatrix G α` along an edge `G.Adj i j`. -/
theorem pagerankMatrix_apply_of_adj (α : ℝ) {i j : V} (hij : G.Adj i j) :
    pagerankMatrix G α i j =
      -((1 - α) / 2) * (Real.sqrt ((G.degree i : ℝ) * G.degree j))⁻¹ := by
  rw [pagerankMatrix_def, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
    Matrix.one_apply_ne hij.ne, G.normLapMatrix_apply_of_adj hij]
  simp only [smul_eq_mul, mul_zero, zero_add]; ring

/-- Off-diagonal entry of `pagerankMatrix G α` between non-adjacent distinct vertices. -/
theorem pagerankMatrix_apply_of_ne_not_adj (α : ℝ) {i j : V} (hne : i ≠ j)
    (hnadj : ¬ G.Adj i j) : pagerankMatrix G α i j = 0 := by
  rw [pagerankMatrix_def, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
    Matrix.one_apply_ne hne, G.normLapMatrix_apply_of_ne_not_adj hne hnadj]
  simp

/-- For `α ≤ 1`, every off-diagonal entry of `pagerankMatrix G α` is nonpositive. -/
theorem pagerankMatrix_offDiag_nonpos {α : ℝ} (hα : α ≤ 1) {i j : V} (hne : i ≠ j) :
    pagerankMatrix G α i j ≤ 0 := by
  by_cases hadj : G.Adj i j
  · rw [pagerankMatrix_apply_of_adj G α hadj]
    have h1 : 0 ≤ (1 - α) / 2 := by linarith
    have h2 : 0 ≤ (Real.sqrt ((G.degree i : ℝ) * G.degree j))⁻¹ := by positivity
    nlinarith
  · rw [pagerankMatrix_apply_of_ne_not_adj G α hne hadj]

/-- Lower spectral bound `α * ‖x‖ ^ 2 ≤ ⟪x, Q x⟫` for `α ≤ 1`. -/
theorem alpha_mul_norm_sq_le_inner_pagerankMatrix {α : ℝ} (hα : α ≤ 1)
    (x : EuclideanSpace ℝ V) :
    α * ‖x‖ ^ 2 ≤ ⟪x, WithLp.toLp 2 (pagerankMatrix G α *ᵥ x.ofLp)⟫ := by
  rw [(inner_toLp_mulVec_eq_dotProduct (pagerankMatrix G α) x x).1, pagerankMatrix_def,
    Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_add, dotProduct_smul, dotProduct_smul]
  have hnorm : dotProduct x.ofLp x.ofLp = ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  have hpsd : 0 ≤ dotProduct x.ofLp (G.normLapMatrix *ᵥ x.ofLp) := by
    simpa only [star_trivial] using G.posSemidef_normLapMatrix.dotProduct_mulVec_nonneg x.ofLp
  simp only [smul_eq_mul, hnorm]
  nlinarith

/-- Upper spectral bound `⟪x, Q x⟫ ≤ ‖x‖ ^ 2` for `α ≤ 1`. -/
theorem inner_pagerankMatrix_le_norm_sq {α : ℝ} (hα : α ≤ 1) (x : EuclideanSpace ℝ V) :
    ⟪x, WithLp.toLp 2 (pagerankMatrix G α *ᵥ x.ofLp)⟫ ≤ ‖x‖ ^ 2 := by
  rw [(inner_toLp_mulVec_eq_dotProduct (pagerankMatrix G α) x x).1, pagerankMatrix_def,
    Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_add, dotProduct_smul, dotProduct_smul]
  have hnorm : dotProduct x.ofLp x.ofLp = ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  have hupp := G.dotProduct_normLapMatrix_mulVec_le_two_mul x.ofLp
  simp only [smul_eq_mul, hnorm] at hupp ⊢
  nlinarith

private lemma norm_one_sub_normLapMatrix_mulVec_le (z : EuclideanSpace ℝ V) :
    ‖WithLp.toLp 2 (((1 : Matrix V V ℝ) - G.normLapMatrix) *ᵥ z.ofLp)‖ ≤ ‖z‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq]
  have hcoord : ∀ i : V,
      ((((1 : Matrix V V ℝ) - G.normLapMatrix) *ᵥ z.ofLp) i) ^ 2 ≤
        (if G.degree i = 0 then (z i) ^ 2 else 0) +
          ∑ j ∈ G.neighborFinset i, (z j) ^ 2 / G.degree j := by
    intro i
    by_cases hi : G.degree i = 0
    · have hrow : (((1 : Matrix V V ℝ) - G.normLapMatrix) *ᵥ z.ofLp) i = z i := by
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, Matrix.mulVec]
        have hsum0 : dotProduct (G.normLapMatrix i) z.ofLp = 0 := by
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          by_cases hij : i = j
          · subst hij; rw [G.normLapMatrix_apply_self_of_degree_eq_zero hi, zero_mul]
          · have hnadj : ¬ G.Adj i j := fun h ↦ by
              have hcard : 0 < G.degree i := by
                rw [← G.card_neighborFinset_eq_degree]
                exact Finset.card_pos.mpr ⟨j, (G.mem_neighborFinset i j).mpr h⟩
              omega
            rw [G.normLapMatrix_apply_of_ne_not_adj hij hnadj, zero_mul]
        rw [hsum0, sub_zero]
      rw [hrow]; split_ifs
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ by positivity)
    · have hipos : 0 < G.degree i := Nat.pos_of_ne_zero hi
      have hrow : (((1 : Matrix V V ℝ) - G.normLapMatrix) *ᵥ z.ofLp) i =
          ∑ j ∈ G.neighborFinset i,
            (1 / Real.sqrt (G.degree i)) * (z j / Real.sqrt (G.degree j)) := by
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, Matrix.mulVec, dotProduct,
          ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j ↦ G.Adj i j)]
        have hfilt : Finset.univ.filter (fun j ↦ G.Adj i j) = G.neighborFinset i := by
          ext j; simp [G.mem_neighborFinset]
        have h1 : ∑ j ∈ Finset.univ.filter (fun j ↦ G.Adj i j),
            G.normLapMatrix i j * z.ofLp j =
            -∑ j ∈ G.neighborFinset i,
              (1 / Real.sqrt (G.degree i)) * (z j / Real.sqrt (G.degree j)) := by
          rw [hfilt, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [G.normLapMatrix_apply_of_adj_eq_inv_mul ((G.mem_neighborFinset i j).mp hj), mul_inv]
          ring
        have h2 : ∑ j ∈ Finset.univ.filter (fun j ↦ ¬ G.Adj i j),
            G.normLapMatrix i j * z.ofLp j = z i := by
          rw [Finset.sum_eq_single i]
          · rw [G.normLapMatrix_apply_self_of_degree_pos hipos, one_mul]
          · intro j hj hji
            rw [G.normLapMatrix_apply_of_ne_not_adj hji.symm (Finset.mem_filter.mp hj).2,
              zero_mul]
          · intro h; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i,
              G.loopless.irrefl i⟩) h
        rw [h1, h2]
        have hsub : z.ofLp i -
            (-∑ j ∈ G.neighborFinset i,
              1 / Real.sqrt (G.degree i) * (z.ofLp j / Real.sqrt (G.degree j)) + z.ofLp i) =
            ∑ j ∈ G.neighborFinset i,
              1 / Real.sqrt (G.degree i) * (z.ofLp j / Real.sqrt (G.degree j)) := by ring
        exact hsub
      rw [hrow]; split_ifs
      rw [zero_add]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (G.neighborFinset i)
        (fun _ ↦ 1 / Real.sqrt (G.degree i)) (fun j ↦ z j / Real.sqrt (G.degree j))
      have hdeg_pos : (0 : ℝ) < G.degree i := Nat.cast_pos.mpr hipos
      have hfirst : ∑ _j ∈ G.neighborFinset i, (1 / Real.sqrt (G.degree i)) ^ 2 = 1 := by
        rw [Finset.sum_const, G.card_neighborFinset_eq_degree, nsmul_eq_mul, one_div, inv_pow,
          Real.sq_sqrt hdeg_pos.le, mul_inv_cancel₀ hdeg_pos.ne']
      rw [hfirst, one_mul] at hcs
      refine hcs.trans_eq (Finset.sum_congr rfl fun j _ ↦ ?_)
      rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  calc ∑ i : V, (WithLp.toLp 2 (((1 : Matrix V V ℝ) - G.normLapMatrix) *ᵥ z.ofLp) i) ^ 2
      ≤ ∑ i : V, ((if G.degree i = 0 then (z i) ^ 2 else 0) +
          ∑ j ∈ G.neighborFinset i, (z j) ^ 2 / G.degree j) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        simpa only [WithLp.ofLp_toLp] using hcoord i
    _ = (∑ i : V, if G.degree i = 0 then (z i) ^ 2 else 0) +
          ∑ j : V, if G.degree j = 0 then 0 else (z j) ^ 2 := by
        rw [Finset.sum_add_distrib]; congr 1
        have hswap :
            ∑ i : V, ∑ j ∈ G.neighborFinset i, (z j) ^ 2 / G.degree j =
              ∑ i : V, ∑ j : V, if G.Adj i j then (z j) ^ 2 / G.degree j else 0 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Finset.sum_filter]
          exact Finset.sum_congr (by ext j; simp [G.mem_neighborFinset]) fun _ _ ↦ rfl
        rw [hswap, Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hdegj : (G.degree j : ℝ) = ∑ i : V, if G.Adj i j then (1 : ℝ) else 0 := by
          rw [← G.card_neighborFinset_eq_degree, Finset.card_eq_sum_ones, Nat.cast_sum,
            ← Finset.sum_filter]
          refine Finset.sum_congr (by ext i; simp [G.mem_neighborFinset, G.adj_comm]) fun _ _ ↦ ?_
          simp
        have hcard : ∑ i : V, (if G.Adj i j then (z j) ^ 2 / G.degree j else 0) =
            (G.degree j : ℝ) * ((z j) ^ 2 / G.degree j) := by
          rw [hdegj, Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp
        rw [hcard]
        by_cases hj : G.degree j = 0
        · simp [hj]
        · have hjpos : (0 : ℝ) < G.degree j := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hj)
          split_ifs
          exact mul_div_cancel₀ _ hjpos.ne'
    _ = ∑ i : V, (z i) ^ 2 := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp

/-- Contraction bound `‖z - Q z‖ ≤ (1 - α) * ‖z‖` for `α ≤ 1`. -/
theorem norm_sub_pagerankMatrix_mulVec_le {α : ℝ} (hα : α ≤ 1) (z : EuclideanSpace ℝ V) :
    ‖z - WithLp.toLp 2 (pagerankMatrix G α *ᵥ z.ofLp)‖ ≤ (1 - α) * ‖z‖ := by
  have hdecomp :
      z - WithLp.toLp 2 (pagerankMatrix G α *ᵥ z.ofLp) =
        ((1 - α) / 2) • z +
          ((1 - α) / 2) • WithLp.toLp 2 (((1 : Matrix V V ℝ) - G.normLapMatrix) *ᵥ z.ofLp) := by
    ext i
    simp only [WithLp.ofLp_sub, Pi.sub_apply, WithLp.ofLp_add, Pi.add_apply,
      WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, pagerankMatrix_def, Matrix.add_mulVec,
      Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.sub_mulVec]
    ring
  have hc : 0 ≤ (1 - α) / 2 := by linarith
  calc ‖z - WithLp.toLp 2 (pagerankMatrix G α *ᵥ z.ofLp)‖
      = ‖((1 - α) / 2) • z + ((1 - α) / 2) •
          WithLp.toLp 2 (((1 : Matrix V V ℝ) - G.normLapMatrix) *ᵥ z.ofLp)‖ := by rw [hdecomp]
    _ ≤ ‖((1 - α) / 2) • z‖ + ‖((1 - α) / 2) •
          WithLp.toLp 2 (((1 : Matrix V V ℝ) - G.normLapMatrix) *ᵥ z.ofLp)‖ := norm_add_le _ _
    _ = ((1 - α) / 2) * ‖z‖ + ((1 - α) / 2) *
          ‖WithLp.toLp 2 (((1 : Matrix V V ℝ) - G.normLapMatrix) *ᵥ z.ofLp)‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hc]
    _ ≤ ((1 - α) / 2) * ‖z‖ + ((1 - α) / 2) * ‖z‖ := by
        gcongr; exact norm_one_sub_normLapMatrix_mulVec_le G z
    _ = (1 - α) * ‖z‖ := by ring

/-- Operator-norm bound `‖Q z‖ ≤ ‖z‖` for `0 ≤ α` and `α ≤ 1`. -/
theorem norm_pagerankMatrix_mulVec_le {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (z : EuclideanSpace ℝ V) :
    ‖WithLp.toLp 2 (pagerankMatrix G α *ᵥ z.ofLp)‖ ≤ ‖z‖ := by
  have hdecomp :
      WithLp.toLp 2 (pagerankMatrix G α *ᵥ z.ofLp) =
        ((1 + α) / 2) • z -
          ((1 - α) / 2) • WithLp.toLp 2 (((1 : Matrix V V ℝ) - G.normLapMatrix) *ᵥ z.ofLp) := by
    ext i
    simp only [WithLp.ofLp_sub, Pi.sub_apply, WithLp.ofLp_smul, Pi.smul_apply,
      smul_eq_mul, pagerankMatrix_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.sub_mulVec]
    change α * z.ofLp i + (1 - α) / 2 * (G.normLapMatrix *ᵥ z.ofLp) i =
      (1 + α) / 2 * z.ofLp i - (1 - α) / 2 * (z.ofLp i - (G.normLapMatrix *ᵥ z.ofLp) i)
    ring
  have hc1 : 0 ≤ (1 + α) / 2 := by linarith
  have hc2 : 0 ≤ (1 - α) / 2 := by linarith
  calc ‖WithLp.toLp 2 (pagerankMatrix G α *ᵥ z.ofLp)‖
      = ‖((1 + α) / 2) • z - ((1 - α) / 2) •
          WithLp.toLp 2 (((1 : Matrix V V ℝ) - G.normLapMatrix) *ᵥ z.ofLp)‖ := by rw [hdecomp]
    _ ≤ ‖((1 + α) / 2) • z‖ + ‖((1 - α) / 2) •
          WithLp.toLp 2 (((1 : Matrix V V ℝ) - G.normLapMatrix) *ᵥ z.ofLp)‖ := norm_sub_le _ _
    _ = ((1 + α) / 2) * ‖z‖ + ((1 - α) / 2) *
          ‖WithLp.toLp 2 (((1 : Matrix V V ℝ) - G.normLapMatrix) *ᵥ z.ofLp)‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hc1, Real.norm_of_nonneg hc2]
    _ ≤ ((1 + α) / 2) * ‖z‖ + ((1 - α) / 2) * ‖z‖ := by
        gcongr; exact norm_one_sub_normLapMatrix_mulVec_le G z
    _ = ‖z‖ := by ring

end PagerankMatrix

/-! ### 3. Smooth PageRank Objective, Regularizer, and Composite RPPR Objective -/

section ObjectiveReg

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Degree-weighted $\ell_1$ regularizer `g_ρ(x) = α ρ ∑ i, √(d_i) |x_i|`. -/
noncomputable def pagerankReg (α ρ : ℝ) (x : EuclideanSpace ℝ V) : ℝ :=
  α * ρ * ∑ i : V, Real.sqrt (G.degree i) * |x i|

/-- Definitional expansion of `pagerankReg`. -/
theorem pagerankReg_def (α ρ : ℝ) (x : EuclideanSpace ℝ V) :
    pagerankReg G α ρ x = α * ρ * ∑ i : V, Real.sqrt (G.degree i) * |x i| := rfl

/-- At `x = 0`, the regularizer evaluates to `0`. -/
@[simp]
theorem pagerankReg_zero (α ρ : ℝ) : pagerankReg G α ρ 0 = 0 := by simp [pagerankReg_def]

/-- Nonnegativity of `pagerankReg G α ρ x` for `0 ≤ α` and `0 ≤ ρ`. -/
theorem pagerankReg_nonneg {α ρ : ℝ} (hα : 0 ≤ α) (hρ : 0 ≤ ρ)
    (x : EuclideanSpace ℝ V) : 0 ≤ pagerankReg G α ρ x := by
  rw [pagerankReg_def]
  exact mul_nonneg (mul_nonneg hα hρ)
    (Finset.sum_nonneg fun i _ ↦ mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _))

/-- Extended-real coercion of `pagerankReg`. -/
noncomputable def pagerankErealReg (α ρ : ℝ) (x : EuclideanSpace ℝ V) : EReal :=
  (pagerankReg G α ρ x : EReal)

/-- Definitional expansion of `pagerankErealReg`. -/
theorem pagerankErealReg_def (α ρ : ℝ) (x : EuclideanSpace ℝ V) :
    pagerankErealReg G α ρ x = (pagerankReg G α ρ x : EReal) := rfl

/-- Convexity of the weighted $\ell_1$ regularizer `pagerankReg` on `Set.univ`. -/
theorem convexOn_pagerankReg {α ρ : ℝ} (hα : 0 ≤ α) (hρ : 0 ≤ ρ) :
    ConvexOn ℝ Set.univ (pagerankReg G α ρ) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
  simp only [pagerankReg_def, smul_eq_mul]
  have hsum :
      ∑ i : V, Real.sqrt (G.degree i) * |(a • x + b • y) i| ≤
        ∑ i : V, (a * (Real.sqrt (G.degree i) * |x i|) +
          b * (Real.sqrt (G.degree i) * |y i|)) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have htri : |a * x i + b * y i| ≤ a * |x i| + b * |y i| := by
      calc |a * x i + b * y i|
          ≤ |a * x i| + |b * y i| := abs_add_le _ _
        _ = a * |x i| + b * |y i| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    have hcoord : (a • x + b • y) i = a * x i + b * y i := rfl
    rw [hcoord]; nlinarith [Real.sqrt_nonneg (G.degree i)]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have hmul := mul_le_mul_of_nonneg_left hsum (mul_nonneg hα hρ)
  linarith

/-- Continuity of `pagerankReg G α ρ`. -/
@[continuity, fun_prop]
theorem continuous_pagerankReg (α ρ : ℝ) : Continuous (pagerankReg G α ρ) := by
  rw [show pagerankReg G α ρ =
      fun x : EuclideanSpace ℝ V ↦ α * ρ * ∑ i : V, Real.sqrt (G.degree i) * |x i| from
    funext (pagerankReg_def G α ρ)]
  fun_prop

/-- Properness of `pagerankErealReg G α ρ`. -/
theorem isProper_pagerankErealReg (α ρ : ℝ) : TauCeti.IsProper (pagerankErealReg G α ρ) :=
  TauCeti.isProper_coe (pagerankReg G α ρ)

/-- Lower semicontinuity of `pagerankErealReg G α ρ`. -/
theorem lowerSemicontinuous_pagerankErealReg (α ρ : ℝ) :
    LowerSemicontinuous (pagerankErealReg G α ρ) := by
  intro x r hr
  rcases eq_or_ne r ⊥ with rfl | hr_bot
  · exact Eventually.of_forall fun y ↦ bot_lt_iff_ne_bot.2 (EReal.coe_ne_bot _)
  rcases eq_or_ne r ⊤ with rfl | hr_top
  · exact absurd hr not_top_lt
  rw [← EReal.coe_toReal hr_top hr_bot] at hr ⊢
  have hlt : r.toReal < pagerankReg G α ρ x := EReal.coe_lt_coe_iff.mp hr
  filter_upwards [(continuous_pagerankReg G α ρ).continuousAt.eventually
    (isOpen_Ioi.mem_nhds hlt)] with y hy
  exact EReal.coe_lt_coe_iff.mpr hy

/-- Convexity of the real epigraph of `pagerankErealReg G α ρ` for `0 ≤ α` and `0 ≤ ρ`. -/
theorem convex_epigraph_pagerankErealReg {α ρ : ℝ} (hα : 0 ≤ α) (hρ : 0 ≤ ρ) :
    Convex ℝ {p : EuclideanSpace ℝ V × ℝ | pagerankErealReg G α ρ p.1 ≤ p.2} := by
  have heq :
      {p : EuclideanSpace ℝ V × ℝ | pagerankErealReg G α ρ p.1 ≤ p.2} =
        {p : EuclideanSpace ℝ V × ℝ | p.1 ∈ Set.univ ∧ pagerankReg G α ρ p.1 ≤ p.2} := by
    ext p; simp [pagerankErealReg_def]
  rw [heq]
  exact (convexOn_pagerankReg G hα hρ).convex_epigraph

end ObjectiveReg

section ObjectiveSmooth

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Linear-term RHS vector `b = α D^{-1/2} s` in `EuclideanSpace ℝ V`. -/
noncomputable def pagerankRhs (α : ℝ) (s : EuclideanSpace ℝ V) : EuclideanSpace ℝ V :=
  WithLp.toLp 2 (α • (G.invSqrtDegMatrix *ᵥ s.ofLp))

/-- Definitional expansion of `pagerankRhs`. -/
theorem pagerankRhs_def (α : ℝ) (s : EuclideanSpace ℝ V) :
    pagerankRhs G α s = WithLp.toLp 2 (α • (G.invSqrtDegMatrix *ᵥ s.ofLp)) := rfl

/-- Coordinate evaluation of `pagerankRhs`. -/
@[simp]
theorem pagerankRhs_apply (α : ℝ) (s : EuclideanSpace ℝ V) (i : V) :
    pagerankRhs G α s i = α * ((Real.sqrt (G.degree i))⁻¹ * s i) := by
  rw [pagerankRhs_def, WithLp.ofLp_toLp, Pi.smul_apply, smul_eq_mul,
    G.invSqrtDegMatrix_mulVec_apply]

/-- Coordinatewise nonnegativity of `pagerankRhs G α s` when `0 ≤ α` and `∀ i, 0 ≤ s i`. -/
theorem pagerankRhs_nonneg {α : ℝ} (hα : 0 ≤ α) {s : EuclideanSpace ℝ V}
    (hs : ∀ i, 0 ≤ s i) (i : V) : 0 ≤ pagerankRhs G α s i := by
  rw [pagerankRhs_apply]
  exact mul_nonneg hα (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (hs i))

/-- Smooth PageRank quadratic objective `f(x) = (1 / 2) ⟪x, Q x⟫ - ⟪b, x⟫`. -/
noncomputable def pagerankSmooth (α : ℝ) (s x : EuclideanSpace ℝ V) : ℝ :=
  (1 / 2 : ℝ) * ⟪x, WithLp.toLp 2 (pagerankMatrix G α *ᵥ x.ofLp)⟫ - ⟪pagerankRhs G α s, x⟫

/-- Definitional expansion of `pagerankSmooth`. -/
theorem pagerankSmooth_def (α : ℝ) (s x : EuclideanSpace ℝ V) :
    pagerankSmooth G α s x =
      (1 / 2 : ℝ) * ⟪x, WithLp.toLp 2 (pagerankMatrix G α *ᵥ x.ofLp)⟫ -
        ⟪pagerankRhs G α s, x⟫ := rfl

/-- At `x = 0`, the smooth PageRank objective evaluates to `0`. -/
@[simp]
theorem pagerankSmooth_zero (α : ℝ) (s : EuclideanSpace ℝ V) :
    pagerankSmooth G α s 0 = 0 := by simp [pagerankSmooth_def]

/-- Gradient `∇f(x) = Q x - b` of the smooth PageRank objective. -/
noncomputable def pagerankGrad (α : ℝ) (s x : EuclideanSpace ℝ V) : EuclideanSpace ℝ V :=
  WithLp.toLp 2 (pagerankMatrix G α *ᵥ x.ofLp) - pagerankRhs G α s

/-- Definitional expansion of `pagerankGrad`. -/
theorem pagerankGrad_def (α : ℝ) (s x : EuclideanSpace ℝ V) :
    pagerankGrad G α s x = WithLp.toLp 2 (pagerankMatrix G α *ᵥ x.ofLp) - pagerankRhs G α s :=
  rfl

/-- Coordinate evaluation of `pagerankGrad`. -/
@[simp]
theorem pagerankGrad_apply (α : ℝ) (s x : EuclideanSpace ℝ V) (i : V) :
    pagerankGrad G α s x i = (pagerankMatrix G α *ᵥ x.ofLp) i - pagerankRhs G α s i := by
  rw [pagerankGrad_def, WithLp.ofLp_sub, Pi.sub_apply, WithLp.ofLp_toLp]

/-- Composite $\ell_1$-regularized personalized PageRank objective `F_ρ(x) = f(x) + g_ρ(x)`. -/
noncomputable def rpprObj (α ρ : ℝ) (s x : EuclideanSpace ℝ V) : ℝ :=
  pagerankSmooth G α s x + pagerankReg G α ρ x

/-- Definitional expansion of `rpprObj`. -/
theorem rpprObj_def (α ρ : ℝ) (s x : EuclideanSpace ℝ V) :
    rpprObj G α ρ s x = pagerankSmooth G α s x + pagerankReg G α ρ x := rfl

/-- At `x = 0`, the composite RPPR objective evaluates to `0`. -/
@[simp]
theorem rpprObj_zero (α ρ : ℝ) (s : EuclideanSpace ℝ V) :
    rpprObj G α ρ s 0 = 0 := by simp [rpprObj_def]

/-- Identification of `TauCeti.compositeObj` with `rpprObj`. -/
@[simp]
theorem compositeObj_pagerankSmooth_pagerankErealReg (α ρ : ℝ) (s : EuclideanSpace ℝ V) :
    TauCeti.compositeObj (pagerankSmooth G α s) (pagerankErealReg G α ρ) = rpprObj G α ρ s := by
  ext x; simp [TauCeti.compositeObj_def, pagerankErealReg_def, rpprObj_def]

private noncomputable def pagerankLinOp (α : ℝ) :
    EuclideanSpace ℝ V →ₗ[ℝ] EuclideanSpace ℝ V where
  toFun x := WithLp.toLp 2 (pagerankMatrix G α *ᵥ x.ofLp)
  map_add' x y := by ext i; simp [Matrix.mulVec_add]
  map_smul' c x := by ext i; simp [Matrix.mulVec_smul]

private noncomputable def pagerankCLM (α : ℝ) :
    EuclideanSpace ℝ V →L[ℝ] EuclideanSpace ℝ V :=
  (pagerankLinOp G α).toContinuousLinearMap

private lemma pagerankCLM_apply (α : ℝ) (x : EuclideanSpace ℝ V) :
    pagerankCLM G α x = WithLp.toLp 2 (pagerankMatrix G α *ᵥ x.ofLp) := rfl

private lemma inner_pagerankCLM_comm (α : ℝ) (x y : EuclideanSpace ℝ V) :
    ⟪x, pagerankCLM G α y⟫ = ⟪pagerankCLM G α x, y⟫ := by
  rw [pagerankCLM_apply, pagerankCLM_apply,
    (inner_toLp_mulVec_eq_dotProduct (pagerankMatrix G α) y x).2,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  change dotProduct x.ofLp (pagerankMatrix G α *ᵥ y.ofLp) =
    dotProduct y.ofLp (pagerankMatrix G α *ᵥ x.ofLp)
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    (isSymm_pagerankMatrix G α).eq, dotProduct_comm]

/-- Fréchet differentiability of `pagerankSmooth` with gradient `pagerankGrad`. -/
theorem hasFDerivAt_pagerankSmooth (α : ℝ) (s x : EuclideanSpace ℝ V) :
    HasFDerivAt (pagerankSmooth G α s) (innerSL ℝ (pagerankGrad G α s x)) x := by
  let T := pagerankCLM G α
  have hquad : HasFDerivAt (fun y : EuclideanSpace ℝ V ↦ ⟪y, T y⟫) (2 • innerSL ℝ (T x)) x := by
    refine ((hasFDerivAt_id x).inner ℝ T.hasFDerivAt).congr_fderiv ?_
    ext h
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, fderivInnerCLM_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, smul_apply, nsmul_eq_mul,
      Nat.cast_ofNat, innerSL_apply_apply]
    change ⟪x, T h⟫ + ⟪h, T x⟫ = _
    rw [inner_pagerankCLM_comm G α x h, real_inner_comm h (T x)]; ring
  have hhalf : HasFDerivAt (fun y : EuclideanSpace ℝ V ↦ (1 / 2 : ℝ) * ⟪y, T y⟫)
      (innerSL ℝ (T x)) x := by
    refine (hquad.const_mul (1 / 2 : ℝ)).congr_fderiv ?_
    ext h
    simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, innerSL_apply_apply]
    ring
  refine (hhalf.sub (innerSL ℝ (pagerankRhs G α s)).hasFDerivAt).congr_fderiv ?_
  ext h
  simp only [sub_apply, innerSL_apply_apply, pagerankGrad_def, inner_sub_left]
  rfl

/-- `1`-smoothness (`HasLipschitzGrad 1`) of `pagerankSmooth` for `0 ≤ α ≤ 1`. -/
theorem hasLipschitzGrad_pagerankSmooth {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (s : EuclideanSpace ℝ V) :
    TauCeti.HasLipschitzGrad 1 (pagerankSmooth G α s) (pagerankGrad G α s) := by
  refine ⟨zero_le_one, hasFDerivAt_pagerankSmooth G α s, fun x y ↦ ?_⟩
  rw [one_mul, pagerankGrad_def, pagerankGrad_def, sub_sub_sub_cancel_right]
  have hdiff :
      WithLp.toLp 2 (pagerankMatrix G α *ᵥ x.ofLp) -
          WithLp.toLp 2 (pagerankMatrix G α *ᵥ y.ofLp) =
        WithLp.toLp 2 (pagerankMatrix G α *ᵥ (x - y).ofLp) := by
    ext i; simp [Matrix.mulVec_sub]
  rw [hdiff]
  exact norm_pagerankMatrix_mulVec_le G hα0 hα1 (x - y)

/-- `α`-strong convexity of `pagerankSmooth` on `Set.univ` for `α ≤ 1`. -/
theorem strongConvexOn_pagerankSmooth {α : ℝ} (hα1 : α ≤ 1) (s : EuclideanSpace ℝ V) :
    StrongConvexOn Set.univ α (pagerankSmooth G α s) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  let T := pagerankCLM G α
  have hdiff :
      pagerankSmooth G α s (a • x + b • y) -
          (a * pagerankSmooth G α s x + b * pagerankSmooth G α s y) =
        -(a * b * ((1 / 2 : ℝ) * ⟪x - y, T (x - y)⟫)) := by
    simp only [pagerankSmooth_def]
    change (1 / 2 : ℝ) * ⟪a • x + b • y, T (a • x + b • y)⟫ - ⟪pagerankRhs G α s, a • x + b • y⟫ -
        (a * ((1 / 2 : ℝ) * ⟪x, T x⟫ - ⟪pagerankRhs G α s, x⟫) +
          b * ((1 / 2 : ℝ) * ⟪y, T y⟫ - ⟪pagerankRhs G α s, y⟫)) =
      -(a * b * ((1 / 2 : ℝ) * ⟪x - y, T (x - y)⟫))
    rw [map_add, map_smul, map_smul, map_sub, inner_add_left, inner_add_right, inner_add_right,
      inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right, inner_smul_right,
      inner_smul_right, inner_add_right, inner_smul_right, inner_smul_right,
      inner_sub_left, inner_sub_right, inner_sub_right, RCLike.conj_to_real]
    have hcomm : ⟪y, T x⟫ = ⟪x, T y⟫ := by
      rw [inner_pagerankCLM_comm G α y x, real_inner_comm (T y) x]
    have hby1 : ⟪b • y, T x⟫ = b * ⟪x, T y⟫ := by
      rw [inner_smul_left, RCLike.conj_to_real, hcomm]
    have hby2 : ⟪b • y, T y⟫ = b * ⟪y, T y⟫ := by
      rw [inner_smul_left, RCLike.conj_to_real]
    rw [hcomm, hby1, hby2]
    have ha' : a ^ 2 - a = -(a * b) := by rw [show b = 1 - a by linarith]; ring
    have hb' : b ^ 2 - b = -(a * b) := by rw [show a = 1 - b by linarith]; ring
    calc (1 / 2 : ℝ) * (a * (a * ⟪x, T x⟫) + a * (b * ⟪x, T y⟫) +
            (a * (b * ⟪x, T y⟫) + b * (b * ⟪y, T y⟫))) -
          (a * ⟪pagerankRhs G α s, x⟫ + b * ⟪pagerankRhs G α s, y⟫) -
          (a * ((1 / 2 : ℝ) * ⟪x, T x⟫ - ⟪pagerankRhs G α s, x⟫) +
            b * ((1 / 2 : ℝ) * ⟪y, T y⟫ - ⟪pagerankRhs G α s, y⟫))
        = (1 / 2 : ℝ) * ((a ^ 2 - a) * ⟪x, T x⟫ + 2 * (a * b) * ⟪x, T y⟫ +
            (b ^ 2 - b) * ⟪y, T y⟫) := by ring
      _ = -(a * b * ((1 / 2 : ℝ) * (⟪x, T x⟫ - ⟪x, T y⟫ - (⟪x, T y⟫ - ⟪y, T y⟫)))) := by
          rw [ha', hb']; ring
  have hspec : α * ‖x - y‖ ^ 2 ≤ ⟪x - y, T (x - y)⟫ :=
    alpha_mul_norm_sq_le_inner_pagerankMatrix G hα1 (x - y)
  have hab0 : 0 ≤ a * b := mul_nonneg ha hb
  dsimp only; simp only [smul_eq_mul] at hdiff ⊢; nlinarith

/-- `α`-strong convexity of the composite RPPR objective `rpprObj` on `Set.univ`. -/
theorem strongConvexOn_rpprObj {α ρ : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hρ : 0 ≤ ρ)
    (s : EuclideanSpace ℝ V) :
    StrongConvexOn Set.univ α (rpprObj G α ρ s) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hsm := (strongConvexOn_pagerankSmooth G hα1 s).2
    (Set.mem_univ x) (Set.mem_univ y) ha hb hab
  have hrg := (convexOn_pagerankReg G hα0 hρ).2
    (Set.mem_univ x) (Set.mem_univ y) ha hb hab
  dsimp only at hsm ⊢; simp only [rpprObj_def, smul_eq_mul] at hsm hrg ⊢; linarith

end ObjectiveSmooth

/-! ### 4. Proximal Operator, Forward-Backward Map, and Contraction -/

section ProxOnly

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Coordinatewise soft-thresholding proximal map `prox_{c ‖D^{1/2}·‖_1}(w)`. -/
noncomputable def rpprProx (c : ℝ) (w : EuclideanSpace ℝ V) : EuclideanSpace ℝ V :=
  WithLp.toLp 2 fun i ↦ softThreshold (c * Real.sqrt (G.degree i)) (w i)

/-- Definitional expansion of `rpprProx`. -/
theorem rpprProx_def (c : ℝ) (w : EuclideanSpace ℝ V) :
    rpprProx G c w =
      WithLp.toLp 2 fun i ↦ softThreshold (c * Real.sqrt (G.degree i)) (w i) := rfl

/-- Coordinate evaluation of `rpprProx`. -/
@[simp]
theorem rpprProx_apply (c : ℝ) (w : EuclideanSpace ℝ V) (i : V) :
    rpprProx G c w i = softThreshold (c * Real.sqrt (G.degree i)) (w i) := by
  rw [rpprProx_def, WithLp.ofLp_toLp]

/-- Coordinate evaluation of `rpprProx` in signed soft-thresholding form
`sign(w_i) * max(|w_i| - c * √(d_i), 0)` for `0 ≤ c`. -/
theorem rpprProx_apply_eq_sign_mul_max {c : ℝ} (hc : 0 ≤ c) (w : EuclideanSpace ℝ V) (i : V) :
    rpprProx G c w i = Real.sign (w i) * max (|w i| - c * Real.sqrt (G.degree i)) 0 := by
  rw [rpprProx_apply]
  have hlam : 0 ≤ c * Real.sqrt (G.degree i) := mul_nonneg hc (Real.sqrt_nonneg _)
  rcases lt_trichotomy (w i) 0 with hneg | hzero | hpos
  · rw [Real.sign_of_neg hneg, neg_one_mul, abs_of_neg hneg]
    rcases le_total (w i) (-(c * Real.sqrt (G.degree i))) with hle | hge
    · rw [softThreshold_of_le_neg hlam hle, max_eq_left (by linarith)]; ring
    · rw [softThreshold_of_abs_le (abs_le.mpr ⟨hge, by linarith⟩),
        max_eq_right (by linarith), neg_zero]
  · rw [hzero, Real.sign_zero, zero_mul, softThreshold_of_abs_le (by simpa using hlam)]
  · rw [Real.sign_of_pos hpos, one_mul, abs_of_pos hpos]
    rcases le_total (c * Real.sqrt (G.degree i)) (w i) with hle | hge
    · rw [softThreshold_of_ge hlam hle, max_eq_left (sub_nonneg.mpr hle)]
    · rw [softThreshold_of_abs_le (abs_le.mpr ⟨by linarith, hge⟩),
        max_eq_right (sub_nonpos.mpr hge)]

/-- Identification of `TauCeti.proximalMap (pagerankErealReg G α ρ)` with `rpprProx`. -/
theorem proximalMap_pagerankErealReg {η α ρ : ℝ} (hη : 0 < η) (hα : 0 ≤ α) (hρ : 0 ≤ ρ)
    (w : EuclideanSpace ℝ V) :
    TauCeti.proximalMap (pagerankErealReg G α ρ) (Real.toNNReal η) w =
      rpprProx G (η * α * ρ) w := by
  have hτ : 0 < Real.toNNReal η := Real.toNNReal_pos.2 hη
  symm
  refine (TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent
    (isProper_pagerankErealReg G α ρ) (convex_epigraph_pagerankErealReg G hα hρ)
    (lowerSemicontinuous_pagerankErealReg G α ρ) hτ).2 ?_
  rw [TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff]
  intro z
  rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ,
    TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ, dist_eq_norm, dist_eq_norm,
    Real.coe_toNNReal η hη.le, pagerankErealReg_def, pagerankErealReg_def,
    ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
  have hsum :
      ∑ i : V, ((1 / 2 : ℝ) * (w i - rpprProx G (η * α * ρ) w i) ^ 2 +
          (η * α * ρ * Real.sqrt (G.degree i)) * |rpprProx G (η * α * ρ) w i|) ≤
        ∑ i : V, ((1 / 2 : ℝ) * (w i - z i) ^ 2 +
          (η * α * ρ * Real.sqrt (G.degree i)) * |z i|) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hlam : 0 ≤ η * α * ρ * Real.sqrt (G.degree i) :=
      mul_nonneg (mul_nonneg (mul_nonneg hη.le hα) hρ) (Real.sqrt_nonneg _)
    rw [rpprProx_apply]
    exact (proximal_le_forall_iff_eq_softThreshold hlam (w i) _).mpr rfl (z i)
  have hid : ∀ y : EuclideanSpace ℝ V,
      pagerankReg G α ρ y + ‖w - y‖ ^ 2 / (2 * η) =
        η⁻¹ * ∑ i : V, ((1 / 2 : ℝ) * (w i - y i) ^ 2 +
          (η * α * ρ * Real.sqrt (G.degree i)) * |y i|) := by
    intro y
    have hterm_add : ∑ i : V, ((1 / 2 : ℝ) * (w i - y i) ^ 2 +
          η * α * ρ * Real.sqrt (G.degree i) * |y i|) =
        (∑ i : V, (1 / 2 : ℝ) * (w i - y i) ^ 2) +
          ∑ i : V, η * α * ρ * Real.sqrt (G.degree i) * |y i| := Finset.sum_add_distrib
    have hmul_eq : ∀ i : V, η * α * ρ * Real.sqrt (G.degree i) * |y i| =
        η * (α * ρ * (Real.sqrt (G.degree i) * |y i|)) := fun i ↦ by ring
    rw [pagerankReg_def, EuclideanSpace.real_norm_sq_eq]
    have h1 : η⁻¹ * ∑ i : V, (1 / 2 : ℝ) * (w i - y i) ^ 2 =
        (∑ i : V, (w i - y i) ^ 2) / (2 * η) := by
      rw [← Finset.mul_sum]; field_simp
    have h2 : η⁻¹ * ∑ i : V, η * α * ρ * Real.sqrt (G.degree i) * |y i| =
        α * ρ * ∑ i : V, Real.sqrt (G.degree i) * |y i| := by
      have hsum_eq : ∑ i : V, η * α * ρ * Real.sqrt (G.degree i) * |y i| =
          η * (α * ρ * ∑ i : V, Real.sqrt (G.degree i) * |y i|) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ hmul_eq i
      rw [hsum_eq, inv_mul_cancel_left₀ hη.ne']
    have hlhs : α * ρ * ∑ i : V, Real.sqrt (G.degree i) * |y i| + ‖w - y‖ ^ 2 / (2 * η) =
        η⁻¹ * ∑ i : V, ((1 / 2 : ℝ) * (w i - y i) ^ 2 +
          η * α * ρ * Real.sqrt (G.degree i) * |y i|) := by
      rw [hterm_add, mul_add, h1, h2, EuclideanSpace.real_norm_sq_eq]
      have heq : ∑ x : V, (w - y) x ^ 2 = ∑ x : V, (w x - y x) ^ 2 := rfl
      rw [heq, add_comm]
    rw [← hlhs, EuclideanSpace.real_norm_sq_eq]
  rw [hid (rpprProx G (η * α * ρ) w), hid z]
  exact mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hη.le)

private lemma norm_rpprProx_sub_le {c : ℝ} (hc : 0 ≤ c) (u v : EuclideanSpace ℝ V) :
    ‖rpprProx G c u - rpprProx G c v‖ ≤ ‖u - v‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [WithLp.ofLp_sub, Pi.sub_apply, WithLp.ofLp_sub, Pi.sub_apply, rpprProx_apply, rpprProx_apply,
    sq_le_sq]
  exact abs_softThreshold_sub_softThreshold_le (mul_nonneg hc (Real.sqrt_nonneg _)) _ _

end ProxOnly

section ProxGradStepSection

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Forward gradient step `u(x) = x - η • ∇f(x)`. -/
noncomputable def rpprForward (α η : ℝ) (s x : EuclideanSpace ℝ V) : EuclideanSpace ℝ V :=
  x - η • pagerankGrad G α s x

/-- Definitional expansion of `rpprForward`. -/
theorem rpprForward_def (α η : ℝ) (s x : EuclideanSpace ℝ V) :
    rpprForward G α η s x = x - η • pagerankGrad G α s x := rfl

/-- Coordinate evaluation of `rpprForward`. -/
@[simp]
theorem rpprForward_apply (α η : ℝ) (s x : EuclideanSpace ℝ V) (i : V) :
    rpprForward G α η s x i = x i - η * pagerankGrad G α s x i := by
  rw [rpprForward_def, WithLp.ofLp_sub, Pi.sub_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]

/-- Identification of `TauCeti.proxGradStep` for RPPR with `rpprProx ∘ rpprForward`. -/
theorem proxGradStep_pagerank {η α ρ : ℝ} (hη : 0 < η) (hα : 0 ≤ α) (hρ : 0 ≤ ρ)
    (s x : EuclideanSpace ℝ V) :
    TauCeti.proxGradStep (pagerankGrad G α s) (pagerankErealReg G α ρ) (Real.toNNReal η) x =
      rpprProx G (η * α * ρ) (rpprForward G α η s x) := by
  rw [TauCeti.proxGradStep_def, Real.coe_toNNReal η hη.le, ← rpprForward_def,
    proximalMap_pagerankErealReg G hη hα hρ]

/-- Unit-step proximal-gradient operator `T_{α,ρ}(x) = prox_{g_ρ}(x - ∇f(x))`. -/
noncomputable def rpprProxGrad (α ρ : ℝ) (s x : EuclideanSpace ℝ V) : EuclideanSpace ℝ V :=
  rpprProx G (α * ρ) (rpprForward G α 1 s x)

/-- Definitional expansion of `rpprProxGrad`. -/
theorem rpprProxGrad_def (α ρ : ℝ) (s x : EuclideanSpace ℝ V) :
    rpprProxGrad G α ρ s x = rpprProx G (α * ρ) (rpprForward G α 1 s x) := rfl

/-- Coordinate evaluation of `rpprProxGrad`. -/
@[simp]
theorem rpprProxGrad_apply (α ρ : ℝ) (s x : EuclideanSpace ℝ V) (i : V) :
    rpprProxGrad G α ρ s x i =
      softThreshold (α * ρ * Real.sqrt (G.degree i)) (x i - pagerankGrad G α s x i) := by
  rw [rpprProxGrad_def, rpprProx_apply, rpprForward_apply, one_mul]

/-- Fixed-point $\ell_\infty$ residual `r(x) = ‖x - T_{α,ρ}(x)‖_∞`. -/
noncomputable def rpprResidual (α ρ : ℝ) (s x : EuclideanSpace ℝ V) : ℝ :=
  ‖WithLp.ofLp (x - rpprProxGrad G α ρ s x)‖

/-- Definitional expansion of `rpprResidual`. -/
theorem rpprResidual_def (α ρ : ℝ) (s x : EuclideanSpace ℝ V) :
    rpprResidual G α ρ s x = ‖WithLp.ofLp (x - rpprProxGrad G α ρ s x)‖ := rfl

/-- Supremum-norm characterization of `rpprResidual`: for `0 ≤ ε`,
`rpprResidual G α ρ s x ≤ ε ↔ ∀ i : V, |x i - rpprProxGrad G α ρ s x i| ≤ ε`. -/
theorem rpprResidual_le_iff {α ρ ε : ℝ} (hε : 0 ≤ ε) (s x : EuclideanSpace ℝ V) :
    rpprResidual G α ρ s x ≤ ε ↔ ∀ i : V, |x i - rpprProxGrad G α ρ s x i| ≤ ε := by
  rw [rpprResidual_def, pi_norm_le_iff_of_nonneg hε]
  simp only [WithLp.ofLp_sub, Pi.sub_apply, Real.norm_eq_abs]

/-- The unit-step prox-gradient map `rpprProxGrad` is a `(1 - α)`-contraction for `0 ≤ α ≤ 1`
and `0 ≤ ρ`. -/
theorem norm_rpprProxGrad_sub_le {α ρ : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hρ : 0 ≤ ρ)
    (s x y : EuclideanSpace ℝ V) :
    ‖rpprProxGrad G α ρ s x - rpprProxGrad G α ρ s y‖ ≤ (1 - α) * ‖x - y‖ := by
  rw [rpprProxGrad_def, rpprProxGrad_def]
  refine (norm_rpprProx_sub_le G (mul_nonneg hα0 hρ) _ _).trans ?_
  have hdiff :
      rpprForward G α 1 s x - rpprForward G α 1 s y =
        (x - y) - WithLp.toLp 2 (pagerankMatrix G α *ᵥ (x - y).ofLp) := by
    ext i
    simp only [WithLp.ofLp_sub, Pi.sub_apply, rpprForward_apply, one_mul, pagerankGrad_apply,
      Matrix.mulVec_sub]
    ring
  rw [hdiff]
  exact norm_sub_pagerankMatrix_mulVec_le G hα1 (x - y)

end ProxGradStepSection

/-! ### 5. Unique Minimizer, Fixed-Point, Monotonicity, KKT, Sparsity, and Initial Gap -/

section MinimizerAndProperties

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The unique global minimizer `x*(ρ)` of the RPPR objective `rpprObj G α ρ s` (returning `0`
if no global minimizer exists). -/
noncomputable def rpprOpt (α ρ : ℝ) (s : EuclideanSpace ℝ V) : EuclideanSpace ℝ V := by
  classical exact
    if h : ∃ xStar : EuclideanSpace ℝ V, IsMinOn (rpprObj G α ρ s) Set.univ xStar then h.choose
    else 0

/-- Definitional expansion of `rpprOpt`. -/
theorem rpprOpt_def (α ρ : ℝ) (s : EuclideanSpace ℝ V) :
    rpprOpt G α ρ s =
      (by classical exact
        if h : ∃ xStar : EuclideanSpace ℝ V, IsMinOn (rpprObj G α ρ s) Set.univ xStar then h.choose
        else 0) := rfl

private lemma existsUnique_isMinOn_rpprObj {α ρ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hρ : 0 ≤ ρ)
    (s : EuclideanSpace ℝ V) :
    ∃! xStar : EuclideanSpace ℝ V, IsMinOn (rpprObj G α ρ s) Set.univ xStar := by
  have hcont : Continuous (rpprObj G α ρ s) :=
    (hasLipschitzGrad_pagerankSmooth G hα0.le hα1 s).continuous.add (continuous_pagerankReg G α ρ)
  have hcoerc : ∀ x : EuclideanSpace ℝ V,
      (α / 2) * ‖x‖ ^ 2 - ‖pagerankRhs G α s‖ * ‖x‖ ≤ rpprObj G α ρ s x := by
    intro x
    have hquad := alpha_mul_norm_sq_le_inner_pagerankMatrix G hα1 x
    have hcs := real_inner_le_norm (pagerankRhs G α s) x
    have hreg := pagerankReg_nonneg G hα0.le hρ x
    rw [rpprObj_def, pagerankSmooth_def]; linarith
  set R : ℝ := 2 * ‖pagerankRhs G α s‖ / α + 1
  have hR : 0 < R := by positivity
  have hgt : ∀ x : EuclideanSpace ℝ V, R < ‖x‖ → rpprObj G α ρ s 0 < rpprObj G α ρ s x := by
    intro x hx
    have hco := hcoerc x
    have hnorm : 0 < ‖x‖ := hR.trans hx
    have hmul : 2 * ‖pagerankRhs G α s‖ < α * ‖x‖ := by
      rw [mul_comm α]
      exact (div_lt_iff₀ hα0).mp (by linarith : 2 * ‖pagerankRhs G α s‖ / α < ‖x‖)
    have hpos : 0 < ((α / 2) * ‖x‖ - ‖pagerankRhs G α s‖) * ‖x‖ := mul_pos (by linarith) hnorm
    rw [rpprObj_zero]; nlinarith
  have hne : (Metric.closedBall (0 : EuclideanSpace ℝ V) R).Nonempty :=
    ⟨0, Metric.mem_closedBall_self hR.le⟩
  obtain ⟨xStar, _, hxStar_min⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ V) R).exists_isMinOn hne hcont.continuousOn
  have hmin : IsMinOn (rpprObj G α ρ s) Set.univ xStar := by
    rw [isMinOn_univ_iff]
    intro x
    by_cases hx : ‖x‖ ≤ R
    · exact hxStar_min (by simpa [Metric.mem_closedBall, dist_zero_right] using hx)
    · push Not at hx
      exact (hxStar_min (Metric.mem_closedBall_self hR.le)).trans (hgt x hx).le
  refine ⟨xStar, hmin, fun y hy ↦ ?_⟩
  have hsc := strongConvexOn_half_mul_norm_sub_sq_le_of_isMinOn
    (strongConvexOn_rpprObj G hα0.le hα1 hρ s) (Set.mem_univ xStar) hmin (Set.mem_univ y)
  have hle : rpprObj G α ρ s y ≤ rpprObj G α ρ s xStar := hy (Set.mem_univ xStar)
  have hnorm0 : ‖y - xStar‖ ^ 2 ≤ 0 := by nlinarith [half_pos hα0]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hnorm0 (sq_nonneg _))))

/-- Global optimality of `rpprOpt G α ρ s` for `0 < α ≤ 1` and `0 ≤ ρ`. -/
theorem isMinOn_rpprOpt {α ρ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hρ : 0 ≤ ρ)
    (s : EuclideanSpace ℝ V) : IsMinOn (rpprObj G α ρ s) Set.univ (rpprOpt G α ρ s) := by
  classical
  have hex : ∃ xStar : EuclideanSpace ℝ V, IsMinOn (rpprObj G α ρ s) Set.univ xStar :=
    (existsUnique_isMinOn_rpprObj G hα0 hα1 hρ s).exists
  rw [rpprOpt_def, dite_eq_left_of_eq_true (eq_true hex)]
  exact hex.choose_spec

/-- Uniqueness of the global minimizer `rpprOpt G α ρ s`. -/
theorem rpprOpt_unique {α ρ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hρ : 0 ≤ ρ)
    (s : EuclideanSpace ℝ V) {x : EuclideanSpace ℝ V}
    (hx : IsMinOn (rpprObj G α ρ s) Set.univ x) : x = rpprOpt G α ρ s := by
  obtain ⟨_, _, huniq⟩ := existsUnique_isMinOn_rpprObj G hα0 hα1 hρ s
  exact (huniq x hx).trans (huniq (rpprOpt G α ρ s) (isMinOn_rpprOpt G hα0 hα1 hρ s)).symm

/-- Equivalence between global minimality for `rpprObj` and equality with `rpprOpt`. -/
theorem isMinOn_rpprObj_iff_eq_rpprOpt {α ρ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hρ : 0 ≤ ρ)
    (s x : EuclideanSpace ℝ V) : IsMinOn (rpprObj G α ρ s) Set.univ x ↔ x = rpprOpt G α ρ s :=
  ⟨rpprOpt_unique G hα0 hα1 hρ s, fun h ↦ h ▸ isMinOn_rpprOpt G hα0 hα1 hρ s⟩

/-- Optimal support finset `S* = supp(x*(ρ))`. -/
noncomputable def rpprOptSupp (α ρ : ℝ) (s : EuclideanSpace ℝ V) : Finset V :=
  supportFinset (rpprOpt G α ρ s)

/-- Definitional expansion of `rpprOptSupp`. -/
theorem rpprOptSupp_def (α ρ : ℝ) (s : EuclideanSpace ℝ V) :
    rpprOptSupp G α ρ s = supportFinset (rpprOpt G α ρ s) := rfl

/-- Membership characterization for `rpprOptSupp`. -/
@[simp]
theorem mem_rpprOptSupp_iff (α ρ : ℝ) (s : EuclideanSpace ℝ V) (i : V) :
    i ∈ rpprOptSupp G α ρ s ↔ rpprOpt G α ρ s i ≠ 0 :=
  mem_supportFinset_iff (rpprOpt G α ρ s) i

/-- Optimal inactive vertex finset `I* = V \ S*`. -/
noncomputable def rpprInactive (α ρ : ℝ) (s : EuclideanSpace ℝ V) : Finset V :=
  Finset.univ \ rpprOptSupp G α ρ s

/-- Definitional expansion of `rpprInactive`. -/
theorem rpprInactive_def (α ρ : ℝ) (s : EuclideanSpace ℝ V) :
    rpprInactive G α ρ s = Finset.univ \ rpprOptSupp G α ρ s := rfl

/-- Membership characterization for `rpprInactive`. -/
@[simp]
theorem mem_rpprInactive_iff (α ρ : ℝ) (s : EuclideanSpace ℝ V) (i : V) :
    i ∈ rpprInactive G α ρ s ↔ rpprOpt G α ρ s i = 0 := by simp [rpprInactive_def]

/-- Fixed-point optimality characterization: `rpprProxGrad G α ρ s x = x ↔ x = rpprOpt G α ρ s`. -/
theorem rpprProxGrad_eq_self_iff_eq_rpprOpt {α ρ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hρ : 0 ≤ ρ)
    (s x : EuclideanSpace ℝ V) :
    rpprProxGrad G α ρ s x = x ↔ x = rpprOpt G α ρ s := by
  have h1 : rpprProxGrad G α ρ s x =
      TauCeti.proxGradStep (pagerankGrad G α s) (pagerankErealReg G α ρ) (Real.toNNReal 1) x := by
    rw [proxGradStep_pagerank G zero_lt_one hα0.le hρ s x, one_mul, rpprProxGrad_def]
  have hfconv : ConvexOn ℝ Set.univ (pagerankSmooth G α s) :=
    (strongConvexOn_pagerankSmooth G hα1 s).convexOn
      (fun r ↦ mul_nonneg (half_pos hα0).le (sq_nonneg r))
  rw [h1, TauCeti.proxGradStep_eq_self_iff_forall_erealCompositeObj_le
    (isProper_pagerankErealReg G α ρ) (lowerSemicontinuous_pagerankErealReg G α ρ)
    (convex_epigraph_pagerankErealReg G hα0.le hρ) (Real.toNNReal_pos.2 zero_lt_one)
    hfconv (hasFDerivAt_pagerankSmooth G α s) x]
  have hobj : (∀ z : EuclideanSpace ℝ V,
      TauCeti.erealCompositeObj (pagerankSmooth G α s) (pagerankErealReg G α ρ) x ≤
        TauCeti.erealCompositeObj (pagerankSmooth G α s) (pagerankErealReg G α ρ) z) ↔
      IsMinOn (rpprObj G α ρ s) Set.univ x := by
    rw [isMinOn_univ_iff]
    refine forall_congr' fun z ↦ ?_
    rw [TauCeti.erealCompositeObj_def, TauCeti.erealCompositeObj_def, pagerankErealReg_def,
      pagerankErealReg_def, rpprObj_def, rpprObj_def, ← EReal.coe_add, ← EReal.coe_add,
      EReal.coe_le_coe_iff]
  exact hobj.trans (isMinOn_rpprObj_iff_eq_rpprOpt G hα0 hα1 hρ s x)

/-- `rpprOpt G α ρ s` is a fixed point of `rpprProxGrad G α ρ s`. -/
@[simp]
theorem rpprProxGrad_rpprOpt {α ρ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hρ : 0 ≤ ρ)
    (s : EuclideanSpace ℝ V) :
    rpprProxGrad G α ρ s (rpprOpt G α ρ s) = rpprOpt G α ρ s :=
  (rpprProxGrad_eq_self_iff_eq_rpprOpt G hα0 hα1 hρ s (rpprOpt G α ρ s)).mpr rfl

/-- Zero-residual characterization: `rpprResidual G α ρ s x = 0 ↔ x = rpprOpt G α ρ s`. -/
theorem rpprResidual_eq_zero_iff {α ρ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hρ : 0 ≤ ρ)
    (s x : EuclideanSpace ℝ V) :
    rpprResidual G α ρ s x = 0 ↔ x = rpprOpt G α ρ s := by
  rw [rpprResidual_def, norm_eq_zero]
  have hsub : WithLp.ofLp (x - rpprProxGrad G α ρ s x) = 0 ↔ rpprProxGrad G α ρ s x = x := by
    constructor
    · intro h
      have h' : x - rpprProxGrad G α ρ s x = 0 := by ext i; exact congrFun h i
      exact (sub_eq_zero.mp h').symm
    · intro h; rw [h, sub_self]; rfl
  exact hsub.trans (rpprProxGrad_eq_self_iff_eq_rpprOpt G hα0 hα1 hρ s x)

/-- Componentwise monotonicity of forward-backward PageRank steps for step size `1 / L`
(`α ≤ 1` and `1 ≤ L`). -/
theorem rpprProx_rpprForward_mono {α L c : ℝ} (hα1 : α ≤ 1) (hL : 1 ≤ L)
    (s z z' : EuclideanSpace ℝ V) (hzz' : ∀ i, z' i ≤ z i) (i : V) :
    rpprProx G (c * α) (rpprForward G α (1 / L) s z') i ≤
      rpprProx G (c * α) (rpprForward G α (1 / L) s z) i := by
  rw [rpprProx_apply, rpprProx_apply]
  refine monotone_softThreshold (c * α * Real.sqrt (G.degree i)) ?_
  rw [rpprForward_apply, rpprForward_apply, pagerankGrad_apply, pagerankGrad_apply]
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hmul : (pagerankMatrix G α *ᵥ z.ofLp) i - (pagerankMatrix G α *ᵥ z'.ofLp) i =
      pagerankMatrix G α i i * (z i - z' i) +
        ∑ j ∈ Finset.univ.erase i, pagerankMatrix G α i j * (z j - z' j) := by
    have hsum : (pagerankMatrix G α *ᵥ z.ofLp) i - (pagerankMatrix G α *ᵥ z'.ofLp) i =
        ∑ j : V, pagerankMatrix G α i j * (z j - z' j) := by
      simp only [Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change pagerankMatrix G α i j * z j - pagerankMatrix G α i j * z' j = _
      ring
    rw [hsum, ← Finset.add_sum_erase Finset.univ (fun j ↦ pagerankMatrix G α i j * (z j - z' j))
      (Finset.mem_univ i)]
  have hdiff :
      (z i - (1 / L) * ((pagerankMatrix G α *ᵥ z.ofLp) i - pagerankRhs G α s i)) -
          (z' i - (1 / L) * ((pagerankMatrix G α *ᵥ z'.ofLp) i - pagerankRhs G α s i)) =
        (1 - (1 / L) * pagerankMatrix G α i i) * (z i - z' i) +
          ∑ j ∈ Finset.univ.erase i, (-(1 / L) * pagerankMatrix G α i j) * (z j - z' j) := by
    have h1 : (z i - (1 / L) * ((pagerankMatrix G α *ᵥ z.ofLp) i - pagerankRhs G α s i)) -
        (z' i - (1 / L) * ((pagerankMatrix G α *ᵥ z'.ofLp) i - pagerankRhs G α s i)) =
        (z i - z' i) - (1 / L) * ((pagerankMatrix G α *ᵥ z.ofLp) i -
          (pagerankMatrix G α *ᵥ z'.ofLp) i) := by ring
    rw [h1, hmul, mul_add]
    have hneg : -(1 / L * ∑ j ∈ Finset.univ.erase i, pagerankMatrix G α i j * (z j - z' j)) =
        ∑ j ∈ Finset.univ.erase i, (-(1 / L) * pagerankMatrix G α i j) * (z j - z' j) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    linarith [hneg]
  have hdiag : 0 ≤ 1 - (1 / L) * pagerankMatrix G α i i := by
    have hQii : pagerankMatrix G α i i ≤ 1 := by
      by_cases hi : G.degree i = 0
      · rw [pagerankMatrix_apply_self_of_degree_eq_zero G α hi]; exact hα1
      · rw [pagerankMatrix_apply_self_of_degree_pos G α (Nat.pos_of_ne_zero hi)]; linarith
    have h1L : 1 / L ≤ 1 := div_le_one_of_le₀ hL hLpos.le
    nlinarith [div_nonneg zero_le_one hLpos.le]
  have hoff : 0 ≤ ∑ j ∈ Finset.univ.erase i,
      (-(1 / L) * pagerankMatrix G α i j) * (z j - z' j) := by
    refine Finset.sum_nonneg fun j hj ↦ ?_
    have hQij := pagerankMatrix_offDiag_nonpos G hα1 (Finset.mem_erase.mp hj).1.symm
    have hcoeff : 0 ≤ -(1 / L) * pagerankMatrix G α i j :=
      mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (div_nonneg zero_le_one hLpos.le)) hQij
    exact mul_nonneg hcoeff (sub_nonneg.mpr (hzz' j))
  linarith [mul_nonneg hdiag (sub_nonneg.mpr (hzz' i))]

/-- Componentwise monotonicity of the unit-step prox-gradient operator `rpprProxGrad` (`α ≤ 1`). -/
theorem rpprProxGrad_mono {α ρ : ℝ} (hα1 : α ≤ 1)
    (s z z' : EuclideanSpace ℝ V) (hzz' : ∀ i, z' i ≤ z i) (i : V) :
    rpprProxGrad G α ρ s z' i ≤ rpprProxGrad G α ρ s z i := by
  simpa only [rpprProxGrad_def, div_one, mul_comm ρ α] using
    rpprProx_rpprForward_mono G (c := ρ) hα1 le_rfl s z z' hzz' i

/-- Nonnegativity of the optimal solution `rpprOpt G α ρ s` for `0 < α ≤ 1`, `0 ≤ ρ`, and
`∀ i, 0 ≤ s i`. -/
theorem rpprOpt_nonneg {α ρ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hρ : 0 ≤ ρ)
    {s : EuclideanSpace ℝ V} (hs : ∀ i, 0 ≤ s i) (i : V) :
    0 ≤ rpprOpt G α ρ s i := by
  let x := rpprOpt G α ρ s
  let y : EuclideanSpace ℝ V := WithLp.toLp 2 fun j ↦ |x j|
  have hy_apply : ∀ j, y j = |x j| := fun _ ↦ rfl
  have hreg : pagerankReg G α ρ y = pagerankReg G α ρ x := by
    simp only [pagerankReg_def, hy_apply, abs_abs]
  have hrhs : ⟪pagerankRhs G α s, x⟫ ≤ ⟪pagerankRhs G α s, y⟫ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    change x j * pagerankRhs G α s j ≤ y j * pagerankRhs G α s j
    rw [hy_apply]
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (pagerankRhs_nonneg G hα0.le hs j)
  have hquad : ⟪y, WithLp.toLp 2 (pagerankMatrix G α *ᵥ y.ofLp)⟫ ≤
      ⟪x, WithLp.toLp 2 (pagerankMatrix G α *ᵥ x.ofLp)⟫ := by
    rw [(inner_toLp_mulVec_eq_dotProduct (pagerankMatrix G α) y y).1,
      (inner_toLp_mulVec_eq_dotProduct (pagerankMatrix G α) x x).1]
    simp only [dotProduct, Matrix.mulVec, dotProduct]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    change |x j| * (pagerankMatrix G α j k * |x k|) ≤ x j * (pagerankMatrix G α j k * x k)
    by_cases hjk : j = k
    · subst hjk
      rw [show |x j| * (pagerankMatrix G α j j * |x j|) =
          pagerankMatrix G α j j * (|x j| * |x j|) by ring,
        show x j * (pagerankMatrix G α j j * x j) = pagerankMatrix G α j j * (x j * x j) by ring,
        ← sq, ← sq, sq_abs]
    · have hQ := pagerankMatrix_offDiag_nonpos G hα1 hjk
      have hle : x j * x k ≤ |x j| * |x k| := by rw [← abs_mul]; exact le_abs_self _
      nlinarith [mul_le_mul_of_nonpos_left hle hQ]
  have hobj : rpprObj G α ρ s y ≤ rpprObj G α ρ s x := by
    simp only [rpprObj_def, pagerankSmooth_def, hreg]; linarith
  have hy_min : IsMinOn (rpprObj G α ρ s) Set.univ y :=
    isMinOn_univ_iff.mpr fun z ↦ hobj.trans (isMinOn_univ_iff.mp (isMinOn_rpprOpt G hα0 hα1 hρ s) z)
  have hcoord : x i = |x i| := by
    simpa [hy_apply] using (congrFun (congrArg WithLp.ofLp
      (rpprOpt_unique G hα0 hα1 hρ s hy_min)) i).symm
  rw [hcoord]; exact abs_nonneg _

/-- Necessity of KKT equality on positive coordinates: if `0 < α ≤ 1`, `0 ≤ ρ`, and
`0 < rpprOpt G α ρ s i`, then
`pagerankGrad G α s (rpprOpt G α ρ s) i = -α * ρ * √(G.degree i)`. -/
theorem pagerankGrad_rpprOpt_of_pos {α ρ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hρ : 0 ≤ ρ)
    {s : EuclideanSpace ℝ V} {i : V} (hi : 0 < rpprOpt G α ρ s i) :
    pagerankGrad G α s (rpprOpt G α ρ s) i = -α * ρ * Real.sqrt (G.degree i) := by
  have hfp := congrFun (congrArg WithLp.ofLp (rpprProxGrad_rpprOpt G hα0 hα1 hρ s)) i
  change rpprProxGrad G α ρ s (rpprOpt G α ρ s) i = rpprOpt G α ρ s i at hfp
  rw [rpprProxGrad_apply] at hfp
  have hlam : 0 ≤ α * ρ * Real.sqrt (G.degree i) :=
    mul_nonneg (mul_nonneg hα0.le hρ) (Real.sqrt_nonneg _)
  have hpos : 0 < softThreshold (α * ρ * Real.sqrt (G.degree i))
      (rpprOpt G α ρ s i - pagerankGrad G α s (rpprOpt G α ρ s) i) := by rwa [hfp]
  rw [softThreshold_of_ge hlam ((softThreshold_pos_iff hlam).mp hpos).le] at hfp
  linarith

/-- Necessity of KKT interval condition on zero coordinates: if `rpprOpt G α ρ s i = 0`, then
`-α * ρ * √(G.degree i) ≤ pagerankGrad G α s (rpprOpt G α ρ s) i ≤ 0`. -/
theorem pagerankGrad_rpprOpt_of_eq_zero {α ρ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hρ : 0 ≤ ρ)
    {s : EuclideanSpace ℝ V} (hs : ∀ i, 0 ≤ s i) {i : V} (hi : rpprOpt G α ρ s i = 0) :
    -α * ρ * Real.sqrt (G.degree i) ≤ pagerankGrad G α s (rpprOpt G α ρ s) i ∧
      pagerankGrad G α s (rpprOpt G α ρ s) i ≤ 0 := by
  have hfp := congrFun (congrArg WithLp.ofLp (rpprProxGrad_rpprOpt G hα0 hα1 hρ s)) i
  change rpprProxGrad G α ρ s (rpprOpt G α ρ s) i = rpprOpt G α ρ s i at hfp
  rw [rpprProxGrad_apply, hi, zero_sub] at hfp
  have hlam : 0 ≤ α * ρ * Real.sqrt (G.degree i) :=
    mul_nonneg (mul_nonneg hα0.le hρ) (Real.sqrt_nonneg _)
  have habs := (softThreshold_eq_zero_iff hlam).mp hfp
  rw [abs_neg] at habs
  refine ⟨by linarith [(abs_le.mp habs).1], ?_⟩
  rw [pagerankGrad_apply]
  have hQx : (pagerankMatrix G α *ᵥ (rpprOpt G α ρ s).ofLp) i ≤ 0 := by
    rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    have hdiag : pagerankMatrix G α i i * (rpprOpt G α ρ s).ofLp i = 0 := by
      rw [hi, mul_zero]
    rw [hdiag, zero_add]
    refine Finset.sum_nonpos fun j hj ↦ ?_
    exact mul_nonpos_of_nonpos_of_nonneg
      (pagerankMatrix_offDiag_nonpos G hα1 (Finset.mem_erase.mp hj).1.symm)
      (rpprOpt_nonneg G hα0 hα1 hρ hs j)
  linarith [pagerankRhs_nonneg G hα0.le hs i]

/-- Sufficiency of the coordinatewise KKT conditions for optimality. -/
theorem eq_rpprOpt_of_kkt {α ρ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hρ : 0 ≤ ρ)
    {s x : EuclideanSpace ℝ V} (hx : ∀ i, 0 ≤ x i)
    (hpos : ∀ i, 0 < x i → pagerankGrad G α s x i = -α * ρ * Real.sqrt (G.degree i))
    (hzero : ∀ i, x i = 0 →
      -α * ρ * Real.sqrt (G.degree i) ≤ pagerankGrad G α s x i ∧
        pagerankGrad G α s x i ≤ 0) :
    x = rpprOpt G α ρ s := by
  rw [← rpprProxGrad_eq_self_iff_eq_rpprOpt G hα0 hα1 hρ s x]
  ext i
  change rpprProxGrad G α ρ s x i = x i
  rw [rpprProxGrad_apply]
  have hlam : 0 ≤ α * ρ * Real.sqrt (G.degree i) :=
    mul_nonneg (mul_nonneg hα0.le hρ) (Real.sqrt_nonneg _)
  rcases (hx i).eq_or_lt with h0 | hlt
  · rw [← h0, zero_sub]
    obtain ⟨hl, hu⟩ := hzero i h0.symm
    exact softThreshold_of_abs_le
      (by rw [abs_neg]; exact abs_le.mpr ⟨by linarith, by linarith⟩)
  · rw [hpos i hlt, softThreshold_of_ge hlam (by linarith)]; ring

/-- Complete KKT optimality characterization for `rpprObj G α ρ s`. -/
theorem isMinOn_rpprObj_iff_kkt {α ρ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hρ : 0 ≤ ρ)
    {s : EuclideanSpace ℝ V} (hs : ∀ i, 0 ≤ s i) (x : EuclideanSpace ℝ V) :
    IsMinOn (rpprObj G α ρ s) Set.univ x ↔
      (∀ i, 0 ≤ x i) ∧
        (∀ i, 0 < x i → pagerankGrad G α s x i = -α * ρ * Real.sqrt (G.degree i)) ∧
        (∀ i, x i = 0 →
          -α * ρ * Real.sqrt (G.degree i) ≤ pagerankGrad G α s x i ∧
            pagerankGrad G α s x i ≤ 0) := by
  rw [isMinOn_rpprObj_iff_eq_rpprOpt G hα0 hα1 hρ s x]
  refine ⟨?_, fun ⟨hx, hpos, hzero⟩ ↦ eq_rpprOpt_of_kkt G hα0 hα1 hρ hx hpos hzero⟩
  rintro rfl
  exact ⟨rpprOpt_nonneg G hα0 hα1 hρ hs,
    fun _ hi ↦ pagerankGrad_rpprOpt_of_pos G hα0 hα1 hρ hi,
    fun _ hi ↦ pagerankGrad_rpprOpt_of_eq_zero G hα0 hα1 hρ hs hi⟩

/-- Monotonicity of the $\ell_1$-regularized PageRank solution path: for `0 ≤ ρ ≤ ρ'`,
`x*(ρ') ≤ x*(ρ)` componentwise. -/
theorem rpprOpt_anti {α ρ ρ' : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hρ : 0 ≤ ρ) (hρρ' : ρ ≤ ρ')
    {s : EuclideanSpace ℝ V} (hs : ∀ i, 0 ≤ s i) (i : V) :
    rpprOpt G α ρ' s i ≤ rpprOpt G α ρ s i := by
  have hρ' : 0 ≤ ρ' := hρ.trans hρρ'
  let a := rpprOpt G α ρ' s; let b := rpprOpt G α ρ s
  let u : EuclideanSpace ℝ V := WithLp.toLp 2 fun j ↦ min (a j) (b j)
  let v : EuclideanSpace ℝ V := WithLp.toLp 2 fun j ↦ max (a j) (b j)
  have hu : ∀ j, u j = min (a j) (b j) := fun _ ↦ rfl
  have hv : ∀ j, v j = max (a j) (b j) := fun _ ↦ rfl
  have ha0 : ∀ j, 0 ≤ a j := rpprOpt_nonneg G hα0 hα1 hρ' hs
  have hb0 : ∀ j, 0 ≤ b j := rpprOpt_nonneg G hα0 hα1 hρ hs
  have hsum_lin : ⟪pagerankRhs G α s, v⟫ + ⟪pagerankRhs G α s, u⟫ =
      ⟪pagerankRhs G α s, b⟫ + ⟪pagerankRhs G α s, a⟫ := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change v j * pagerankRhs G α s j + u j * pagerankRhs G α s j =
      b j * pagerankRhs G α s j + a j * pagerankRhs G α s j
    rw [hv, hu]
    have hminmax : max (a j) (b j) + min (a j) (b j) = b j + a j := by
      rw [add_comm (b j) (a j)]; exact max_add_min _ _
    calc max (a j) (b j) * pagerankRhs G α s j + min (a j) (b j) * pagerankRhs G α s j
        = (max (a j) (b j) + min (a j) (b j)) * pagerankRhs G α s j := by ring
      _ = (b j + a j) * pagerankRhs G α s j := by rw [hminmax]
      _ = b j * pagerankRhs G α s j + a j * pagerankRhs G α s j := by ring
  have hquad :
      ⟪v, WithLp.toLp 2 (pagerankMatrix G α *ᵥ v.ofLp)⟫ +
          ⟪u, WithLp.toLp 2 (pagerankMatrix G α *ᵥ u.ofLp)⟫ ≤
        ⟪b, WithLp.toLp 2 (pagerankMatrix G α *ᵥ b.ofLp)⟫ +
          ⟪a, WithLp.toLp 2 (pagerankMatrix G α *ᵥ a.ofLp)⟫ := by
    rw [(inner_toLp_mulVec_eq_dotProduct (pagerankMatrix G α) v v).1,
      (inner_toLp_mulVec_eq_dotProduct (pagerankMatrix G α) u u).1,
      (inner_toLp_mulVec_eq_dotProduct (pagerankMatrix G α) b b).1,
      (inner_toLp_mulVec_eq_dotProduct (pagerankMatrix G α) a a).1]
    simp only [dotProduct, Matrix.mulVec, dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ ?_
    change v j * (pagerankMatrix G α j k * v k) + u j * (pagerankMatrix G α j k * u k) ≤
      b j * (pagerankMatrix G α j k * b k) + a j * (pagerankMatrix G α j k * a k)
    rw [hv, hu, hv, hu]
    by_cases hjk : j = k
    · subst hjk
      rcases le_total (a j) (b j) with h | h
      · rw [max_eq_right h, min_eq_left h]
      · rw [max_eq_left h, min_eq_right h]; ring_nf; exact le_rfl
    · have hprod : b j * b k + a j * a k ≤
          max (a j) (b j) * max (a k) (b k) + min (a j) (b j) * min (a k) (b k) := by
        rcases le_total (a j) (b j) with hj | hj <;> rcases le_total (a k) (b k) with hk | hk
        · rw [max_eq_right hj, max_eq_right hk, min_eq_left hj, min_eq_left hk]
        · rw [max_eq_right hj, max_eq_left hk, min_eq_left hj, min_eq_right hk]; nlinarith
        · rw [max_eq_left hj, max_eq_right hk, min_eq_right hj, min_eq_left hk]; nlinarith
        · rw [max_eq_left hj, max_eq_left hk, min_eq_right hj, min_eq_right hk]; ring_nf; rfl
      linarith [mul_le_mul_of_nonpos_left hprod (pagerankMatrix_offDiag_nonpos G hα1 hjk)]
  have hreg : pagerankReg G α ρ v + pagerankReg G α ρ' u ≤
      pagerankReg G α ρ b + pagerankReg G α ρ' a := by
    simp only [pagerankReg_def]
    have hsum_terms :
        ∑ j : V, (ρ * (Real.sqrt (G.degree j) * |v j|) +
            ρ' * (Real.sqrt (G.degree j) * |u j|) -
          (ρ * (Real.sqrt (G.degree j) * |b j|) +
            ρ' * (Real.sqrt (G.degree j) * |a j|))) ≤ 0 := by
      refine Finset.sum_nonpos fun j _ ↦ ?_
      rw [hv, hu]
      rw [abs_of_nonneg (le_max_of_le_left (ha0 j)), abs_of_nonneg (hb0 j),
        abs_of_nonneg (ha0 j), abs_of_nonneg (le_min (ha0 j) (hb0 j))]
      have hminmax : max (a j) (b j) + min (a j) (b j) = a j + b j := max_add_min _ _
      have hminle : min (a j) (b j) ≤ a j := min_le_left _ _
      have hmax_eq : max (a j) (b j) = a j + b j - min (a j) (b j) := by linarith
      have hfac : ρ * (Real.sqrt (G.degree j) * max (a j) (b j)) +
            ρ' * (Real.sqrt (G.degree j) * min (a j) (b j)) -
          (ρ * (Real.sqrt (G.degree j) * b j) +
            ρ' * (Real.sqrt (G.degree j) * a j)) =
          Real.sqrt (G.degree j) * ((ρ' - ρ) * (min (a j) (b j) - a j)) := by
        rw [hmax_eq]; ring
      rw [hfac]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _)
        (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hρρ') (sub_nonpos.mpr hminle))
    have heq :
        (α * ρ * ∑ j : V, Real.sqrt (G.degree j) * |v j|) +
            (α * ρ' * ∑ j : V, Real.sqrt (G.degree j) * |u j|) -
          ((α * ρ * ∑ j : V, Real.sqrt (G.degree j) * |b j|) +
            (α * ρ' * ∑ j : V, Real.sqrt (G.degree j) * |a j|)) =
          α * ∑ j : V, (ρ * (Real.sqrt (G.degree j) * |v j|) +
            ρ' * (Real.sqrt (G.degree j) * |u j|) -
            (ρ * (Real.sqrt (G.degree j) * |b j|) +
              ρ' * (Real.sqrt (G.degree j) * |a j|))) := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
    linarith [mul_nonpos_of_nonneg_of_nonpos hα0.le hsum_terms]
  have hobj : rpprObj G α ρ s v + rpprObj G α ρ' s u ≤
      rpprObj G α ρ s b + rpprObj G α ρ' s a := by
    simp only [rpprObj_def, pagerankSmooth_def]; linarith
  have ha_min : rpprObj G α ρ' s a ≤ rpprObj G α ρ' s u :=
    isMinOn_univ_iff.mp (isMinOn_rpprOpt G hα0 hα1 hρ' s) u
  have hv_eq : v = b := by
    refine rpprOpt_unique G hα0 hα1 hρ s (isMinOn_univ_iff.mpr fun z ↦ ?_)
    have hbv : rpprObj G α ρ s v ≤ rpprObj G α ρ s b := by linarith
    exact hbv.trans (isMinOn_univ_iff.mp (isMinOn_rpprOpt G hα0 hα1 hρ s) z)
  have hvi := congrFun (congrArg WithLp.ofLp hv_eq) i
  change max (a i) (b i) = b i at hvi
  exact (le_max_left (a i) (b i)).trans_eq hvi

/-- Sparsity guarantee: for `0 < α ≤ 1`, `0 < ρ`, `∀ i, 0 ≤ s i`, and `∑ i, s i ≤ 1`, the optimal
support satisfies `vol(S*) ≤ 1 / ρ`. -/
theorem vol_rpprOptSupp_le {α ρ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hρ : 0 < ρ)
    {s : EuclideanSpace ℝ V} (hs0 : ∀ i, 0 ≤ s i) (hs1 : ∑ i : V, s i ≤ 1) :
    (G.vol (rpprOptSupp G α ρ s) : ℝ) ≤ 1 / ρ := by
  let x := rpprOpt G α ρ s
  let S := rpprOptSupp G α ρ s
  have hvol :
      α * ρ * (G.vol S : ℝ) =
        ∑ i ∈ S, Real.sqrt (G.degree i) * (-pagerankGrad G α s x i) := by
    rw [SimpleGraph.vol_def, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hx_pos : 0 < x i := lt_of_le_of_ne (rpprOpt_nonneg G hα0 hα1 hρ.le hs0 i)
      ((mem_rpprOptSupp_iff G α ρ s i).mp hi).symm
    rw [pagerankGrad_rpprOpt_of_pos G hα0 hα1 hρ.le hx_pos]
    have hsq := Real.mul_self_sqrt (Nat.cast_nonneg (G.degree i))
    calc α * ρ * (G.degree i : ℝ)
        = α * ρ * (Real.sqrt (G.degree i) * Real.sqrt (G.degree i)) := by rw [hsq]
      _ = Real.sqrt (G.degree i) * -(-α * ρ * Real.sqrt (G.degree i)) := by ring
  have hrhs : ∑ i ∈ S, Real.sqrt (G.degree i) * pagerankRhs G α s i ≤ α := by
    have hterm : ∀ i : V, Real.sqrt (G.degree i) * pagerankRhs G α s i ≤ α * s i := by
      intro i; rw [pagerankRhs_apply]
      by_cases hi : G.degree i = 0
      · simp only [hi, Nat.cast_zero, Real.sqrt_zero, zero_mul, _root_.inv_zero]
        exact mul_nonneg hα0.le (hs0 i)
      · have hne : Real.sqrt (G.degree i) ≠ 0 :=
          (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hi))).ne'
        rw [← mul_assoc, mul_comm (Real.sqrt (G.degree i)) α, mul_assoc, mul_inv_cancel_left₀ hne]
    calc ∑ i ∈ S, Real.sqrt (G.degree i) * pagerankRhs G α s i
        ≤ ∑ i ∈ S, α * s i := Finset.sum_le_sum fun i _ ↦ hterm i
      _ ≤ ∑ i : V, α * s i :=
          Finset.sum_le_univ_sum_of_nonneg fun i ↦ mul_nonneg hα0.le (hs0 i)
      _ = α * ∑ i : V, s i := (Finset.mul_sum _ _ _).symm
      _ ≤ α := by nlinarith [hα0.le]
  have hQ : 0 ≤ ∑ i ∈ S, Real.sqrt (G.degree i) * (pagerankMatrix G α *ᵥ x.ofLp) i := by
    let d : V → ℝ := fun i ↦ Real.sqrt (G.degree i)
    have hQd : pagerankMatrix G α *ᵥ d = α • d := by
      rw [pagerankMatrix_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
        Matrix.one_mulVec, G.normLapMatrix_mulVec_sqrtDeg_eq_zero, smul_zero, add_zero]
    have htot : ∑ i : V, d i * (pagerankMatrix G α *ᵥ x.ofLp) i = α * ∑ i : V, d i * x i := by
      change dotProduct d (pagerankMatrix G α *ᵥ x.ofLp) = _
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        (isSymm_pagerankMatrix G α).eq, hQd, smul_dotProduct, smul_eq_mul]
      simp only [dotProduct, Finset.mul_sum]
    have htot_nonneg : 0 ≤ ∑ i : V, d i * (pagerankMatrix G α *ᵥ x.ofLp) i := by
      rw [htot]
      exact mul_nonneg hα0.le (Finset.sum_nonneg fun i _ ↦
        mul_nonneg (Real.sqrt_nonneg _) (rpprOpt_nonneg G hα0 hα1 hρ.le hs0 i))
    have hcompl : ∑ i ∈ Finset.univ \ S, d i * (pagerankMatrix G α *ᵥ x.ofLp) i ≤ 0 := by
      refine Finset.sum_nonpos fun i hi ↦ ?_
      have hxi : x i = 0 := not_not.mp ((mem_rpprOptSupp_iff G α ρ s i).not.mp
        (Finset.mem_sdiff.mp hi).2)
      have hQxi : (pagerankMatrix G α *ᵥ x.ofLp) i ≤ 0 := by
        rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
        have hdiag : pagerankMatrix G α i i * x.ofLp i = 0 := by
          rw [hxi, mul_zero]
        rw [hdiag, zero_add]
        refine Finset.sum_nonpos fun j hj ↦ ?_
        exact mul_nonpos_of_nonpos_of_nonneg
          (pagerankMatrix_offDiag_nonpos G hα1 (Finset.mem_erase.mp hj).1.symm)
          (rpprOpt_nonneg G hα0 hα1 hρ.le hs0 j)
      exact mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) hQxi
    linarith [Finset.sum_sdiff (s₁ := S) (s₂ := Finset.univ)
      (f := fun i ↦ d i * (pagerankMatrix G α *ᵥ x.ofLp) i) (Finset.subset_univ S)]
  have hgrad_split :
      ∑ i ∈ S, Real.sqrt (G.degree i) * (-pagerankGrad G α s x i) =
        (∑ i ∈ S, Real.sqrt (G.degree i) * pagerankRhs G α s i) -
          ∑ i ∈ S, Real.sqrt (G.degree i) * (pagerankMatrix G α *ᵥ x.ofLp) i := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [pagerankGrad_apply]; ring
  rw [le_div_iff₀ hρ]
  exact le_of_mul_le_mul_left (by linarith) hα0

/-- Sparsity guarantee specialized to the single-vertex seed `s = seedVec v`. -/
theorem vol_rpprOptSupp_seedVec_le {α ρ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hρ : 0 < ρ)
    (v : V) : (G.vol (rpprOptSupp G α ρ (seedVec v)) : ℝ) ≤ 1 / ρ :=
  vol_rpprOptSupp_le G hα0 hα1 hρ (seedVec_nonneg v) (sum_seedVec v).le

/-- Initial objective gap bound `F_ρ(0) - F_ρ(x*(ρ)) ≤ α / (2 d_v)` for `s = seedVec v`
when `0 < G.degree v`. -/
theorem initial_gap_le_div_deg {α ρ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hρ : 0 ≤ ρ)
    {v : V} (hv : 0 < G.degree v) :
    rpprObj G α ρ (seedVec v) 0 - rpprObj G α ρ (seedVec v) (rpprOpt G α ρ (seedVec v)) ≤
      α / (2 * (G.degree v : ℝ)) := by
  let x := rpprOpt G α ρ (seedVec v)
  let b := pagerankRhs G α (seedVec v)
  have hreg : 0 ≤ pagerankReg G α ρ x := pagerankReg_nonneg G hα0.le hρ x
  have hquad : α * ‖x‖ ^ 2 ≤ ⟪x, WithLp.toLp 2 (pagerankMatrix G α *ᵥ x.ofLp)⟫ :=
    alpha_mul_norm_sq_le_inner_pagerankMatrix G hα1 x
  have hcs : ⟪b, x⟫ ≤ ‖b‖ * ‖x‖ := real_inner_le_norm b x
  have hb_norm_sq : ‖b‖ ^ 2 = α ^ 2 / (G.degree v : ℝ) := by
    rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_eq_single v]
    · simp only [b, pagerankRhs_apply, seedVec_apply_self, mul_one, mul_pow, inv_pow]
      rw [Real.sq_sqrt (Nat.cast_nonneg _), div_eq_mul_inv]
    · intro i hi; simp [b, pagerankRhs_apply, seedVec_apply_of_ne hi]
  have hsq : 0 ≤ (α / 2) * (‖x‖ - ‖b‖ / α) ^ 2 := by positivity
  have hquad_b : ‖b‖ * ‖x‖ - (α / 2) * ‖x‖ ^ 2 ≤ ‖b‖ ^ 2 / (2 * α) := by
    have hid : ‖b‖ ^ 2 / (2 * α) - (‖b‖ * ‖x‖ - (α / 2) * ‖x‖ ^ 2) =
        (α / 2) * (‖x‖ - ‖b‖ / α) ^ 2 := by field_simp; ring
    linarith
  have hvpos : (0 : ℝ) < G.degree v := Nat.cast_pos.mpr hv
  have hdiv : ‖b‖ ^ 2 / (2 * α) = α / (2 * (G.degree v : ℝ)) := by rw [hb_norm_sq]; field_simp
  rw [rpprObj_zero, zero_sub]
  change -(pagerankSmooth G α (seedVec v) x + pagerankReg G α ρ x) ≤ _
  rw [pagerankSmooth_def]
  change -( (1 / 2 : ℝ) * ⟪x, WithLp.toLp 2 (pagerankMatrix G α *ᵥ x.ofLp)⟫ - ⟪b, x⟫ +
    pagerankReg G α ρ x) ≤ _
  linarith

/-- Initial objective gap bound `F_ρ(0) - F_ρ(x*(ρ)) ≤ α / 2` for `s = seedVec v`
when `0 < G.degree v`. -/
theorem initial_gap_le_half {α ρ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hρ : 0 ≤ ρ)
    {v : V} (hv : 0 < G.degree v) :
    rpprObj G α ρ (seedVec v) 0 - rpprObj G α ρ (seedVec v) (rpprOpt G α ρ (seedVec v)) ≤
      α / 2 := by
  refine (initial_gap_le_div_deg G hα0 hα1 hρ hv).trans ?_
  have hv1 : (1 : ℝ) ≤ (G.degree v : ℝ) := by exact_mod_cast hv
  exact div_le_div_of_nonneg_left hα0.le (by positivity) (by linarith)

/-- Euclidean distance-to-optimizer bound `‖x*(ρ)‖_2 ≤ √(2 * (F_ρ(0) - F_ρ(x*(ρ))) / α)`. -/
theorem norm_rpprOpt_le_sqrt_two_div {α ρ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hρ : 0 ≤ ρ)
    (s : EuclideanSpace ℝ V) :
    ‖rpprOpt G α ρ s‖ ≤
      Real.sqrt (2 * (rpprObj G α ρ s 0 - rpprObj G α ρ s (rpprOpt G α ρ s)) / α) := by
  have hsc := strongConvexOn_half_mul_norm_sub_sq_le_of_isMinOn
    (strongConvexOn_rpprObj G hα0.le hα1 hρ s)
    (Set.mem_univ _) (isMinOn_rpprOpt G hα0 hα1 hρ s)
    (Set.mem_univ (0 : EuclideanSpace ℝ V))
  rw [zero_sub, norm_neg] at hsc
  have hsq : ‖rpprOpt G α ρ s‖ ^ 2 ≤
      2 * (rpprObj G α ρ s 0 - rpprObj G α ρ s (rpprOpt G α ρ s)) / α := by
    rw [le_div_iff₀ hα0]
    linarith
  exact Real.le_sqrt_of_sq_le hsq

/-- Euclidean norm bound `‖x*(ρ)‖_2 ≤ 1` for `s = seedVec v` when `0 < G.degree v`. -/
theorem norm_rpprOpt_le_one {α ρ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hρ : 0 ≤ ρ)
    {v : V} (hv : 0 < G.degree v) :
    ‖rpprOpt G α ρ (seedVec v)‖ ≤ 1 := by
  have hsc := strongConvexOn_half_mul_norm_sub_sq_le_of_isMinOn
    (strongConvexOn_rpprObj G hα0.le hα1 hρ (seedVec v))
    (Set.mem_univ _) (isMinOn_rpprOpt G hα0 hα1 hρ (seedVec v))
    (Set.mem_univ (0 : EuclideanSpace ℝ V))
  have hgap := initial_gap_le_half G hα0 hα1 hρ hv
  rw [zero_sub, norm_neg] at hsc
  have hsq : α / 2 * ‖rpprOpt G α ρ (seedVec v)‖ ^ 2 ≤ α / 2 * 1 := by linarith
  have hnorm_sq : ‖rpprOpt G α ρ (seedVec v)‖ ^ 2 ≤ 1 :=
    le_of_mul_le_mul_left hsq (half_pos hα0)
  rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one, one_pow]
  exact hnorm_sq

end MinimizerAndProperties

end Papers.arxiv_2602_21138

end
