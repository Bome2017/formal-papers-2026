module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meixia Lin, Ziyang Zeng, Yangjing Zhang,
   "Graph-Guided Fused Regularization for Single- and Multi-Task Regression on Spatiotemporal Data",
   arXiv:2602.14480 (2026-02-16), https://arxiv.org/abs/2602.14480v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4 (licensed
   under Apache-2.0); no endorsement by the original authors is implied. See
   Papers/arxiv_2602_14480/README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Papers.arxiv_2602_14480.ProximalCalculus

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Body

/-!
# MultiGGFL Primal-Dual State Space, KKT System, and KKT Residual

This module formalizes the primal-dual state space `H = (Θ, (W, Z, U), (S, T, R))`, the KKT
optimality conditions, the proximal KKT residual mapping `\mathcal{R}(H)`, the
saddle-point objective lower bound, and KKT existence (`Corollary 28.3.1` of Rockafellar) from
Section 4 (`\label{sec: alg}`, lines 536–554 and 688–706 of
`GGFL_arxiv.tex`) of `arXiv:2602.14480v1`.

## Main declarations

* **State spaces & constructors**: `SlackSpace`, `HPRState`, `mkSlack`, `mkHPRState`.
* **KKT system & residual**: `IsMultiGGFLKKT`, `kktResidual`,
  `isMultiGGFLKKT_iff_kktResidual_eq_zero`, `kkt_saddle_lower_bound`,
  `proximalOp_quadLoss_eq_self_of_grad_eq`, `exists_isMultiGGFLKKT`.

## Source correspondence

Corresponds to `GGFL_arxiv.tex`, Section `\label{sec: alg}`:
* KKT system `\label{eq:KKT}` (lines 536–554): `SlackSpace`, `HPRState`, `IsMultiGGFLKKT`,
  `exists_isMultiGGFLKKT`, `kkt_saddle_lower_bound`.
* KKT residual `\mathcal{R}(H)` (lines 688–706): `kktResidual`,
  `isMultiGGFLKKT_iff_kktResidual_eq_zero`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2602_14480

open scoped Matrix.Norms.Frobenius Papers.arxiv_2602_14480 ENNReal NNReal InnerProductSpace
  Topology
open Filter

/-! ### 1. Primal-Dual State Space, KKT System, and KKT Residual -/


/-- Three-block slack / multiplier Hilbert space `ℝ^{(t-1)×s×m} × ℝ^{t×|ℰ|×m} × ℝ^{t×s×m}`
equipped with the `ℓ₂` (Frobenius) product norm. -/
abbrev SlackSpace {s : ℕ} (t m : ℕ) (G : SimpleGraph (Fin s)) [DecidableRel G.Adj] : Type :=
  WithLp 2 (MultiTensor (t - 1) s m ×
    WithLp 2 (MultiTensor t (Fintype.card (SpatialEdge G)) m × MultiTensor t s m))

/-- Seven-tuple primal-dual Hilbert state space `H = (Θ, (W, Z, U), (S, T, R))` for Algorithm 1. -/
abbrev HPRState {s : ℕ} (t m : ℕ) (G : SimpleGraph (Fin s)) [DecidableRel G.Adj] : Type :=
  WithLp 2 (MultiTensor t s m × WithLp 2 (SlackSpace t m G × SlackSpace t m G))

/-- Helper constructor assembling `(W, Z, U)` into `SlackSpace t m G`. -/
def mkSlack {t s m : ℕ} {G : SimpleGraph (Fin s)} [DecidableRel G.Adj]
    (W : MultiTensor (t - 1) s m) (Z : MultiTensor t (Fintype.card (SpatialEdge G)) m)
    (U : MultiTensor t s m) : SlackSpace t m G :=
  WithLp.toLp 2 (W, WithLp.toLp 2 (Z, U))

/-- Definitional expansion of `mkSlack`. -/
theorem mkSlack_def {t s m : ℕ} {G : SimpleGraph (Fin s)} [DecidableRel G.Adj]
    (W : MultiTensor (t - 1) s m) (Z : MultiTensor t (Fintype.card (SpatialEdge G)) m)
    (U : MultiTensor t s m) :
    mkSlack W Z U = WithLp.toLp 2 (W, WithLp.toLp 2 (Z, U)) := rfl

/-- Helper constructor assembling `H = (Θ, (W, Z, U), (S, T, R))` into `HPRState t m G`. -/
def mkHPRState {t s m : ℕ} {G : SimpleGraph (Fin s)} [DecidableRel G.Adj]
    (Θ : MultiTensor t s m)
    (W : MultiTensor (t - 1) s m) (Z : MultiTensor t (Fintype.card (SpatialEdge G)) m)
    (U : MultiTensor t s m)
    (S : MultiTensor (t - 1) s m) (T : MultiTensor t (Fintype.card (SpatialEdge G)) m)
    (R : MultiTensor t s m) :
    HPRState t m G :=
  WithLp.toLp 2 (Θ, WithLp.toLp 2 (mkSlack W Z U, mkSlack S T R))

/-- Definitional expansion of `mkHPRState`. -/
theorem mkHPRState_def {t s m : ℕ} {G : SimpleGraph (Fin s)} [DecidableRel G.Adj]
    (Θ : MultiTensor t s m)
    (W : MultiTensor (t - 1) s m) (Z : MultiTensor t (Fintype.card (SpatialEdge G)) m)
    (U : MultiTensor t s m)
    (S : MultiTensor (t - 1) s m) (T : MultiTensor t (Fintype.card (SpatialEdge G)) m)
    (R : MultiTensor t s m) :
    mkHPRState Θ W Z U S T R =
      WithLp.toLp 2 (Θ, WithLp.toLp 2 (mkSlack W Z U, mkSlack S T R)) := rfl

/-- KKT optimality conditions `\label{eq:KKT}` (lines 543–553 of `GGFL_arxiv.tex`) for a
primal-dual pair `H = (Θ, (W, Z, U), (S, T, R))`. -/
def IsMultiGGFLKKT {t s m n : ℕ} (p q : ℝ≥0∞)
    (G : SimpleGraph (Fin s)) [DecidableRel G.Adj] (w : SpatialEdge G → ℝ)
    (X : Fin n → Matrix (Fin t) (Fin s) ℝ) (y : Fin m → EuclideanSpace ℝ (Fin n))
    (lam1 lam2 lamt lamg : ℝ) (H : HPRState t m G) : Prop :=
  let Θ := H.ofLp.1
  let W := H.ofLp.2.ofLp.1.ofLp.1
  let Z := H.ofLp.2.ofLp.1.ofLp.2.ofLp.1
  let U := H.ofLp.2.ofLp.1.ofLp.2.ofLp.2
  let S := H.ofLp.2.ofLp.2.ofLp.1
  let T := H.ofLp.2.ofLp.2.ofLp.2.ofLp.1
  let R := H.ofLp.2.ofLp.2.ofLp.2.ofLp.2
  gradQuadLoss X y Θ + (tempDiffOp t s m).adjoint S + (spatialDiffOp G t m).adjoint T + R = 0 ∧
    (∀ W', tempReg p lamt W + ⟪S, W' - W⟫_ℝ ≤ tempReg p lamt W') ∧
    (∀ Z', spatialReg q G w lamg Z + ⟪T, Z' - Z⟫_ℝ ≤ spatialReg q G w lamg Z') ∧
    (∀ U', sparseGroupReg lam1 lam2 U + ⟪R, U' - U⟫_ℝ ≤ sparseGroupReg lam1 lam2 U') ∧
    tempDiffOp t s m Θ - W = 0 ∧
    spatialDiffOp G t m Θ - Z = 0 ∧
    Θ - U = 0

/-- Proximal KKT residual mapping `ℛ(H)` (lines 691–703 of `GGFL_arxiv.tex`). -/
noncomputable def kktResidual {t s m n : ℕ} (p q : ℝ≥0∞)
    (G : SimpleGraph (Fin s)) [DecidableRel G.Adj] (w : SpatialEdge G → ℝ)
    (X : Fin n → Matrix (Fin t) (Fin s) ℝ) (y : Fin m → EuclideanSpace ℝ (Fin n))
    (lam1 lam2 lamt lamg : ℝ) (H : HPRState t m G) : HPRState t m G :=
  let Θ := H.ofLp.1
  let W := H.ofLp.2.ofLp.1.ofLp.1
  let Z := H.ofLp.2.ofLp.1.ofLp.2.ofLp.1
  let U := H.ofLp.2.ofLp.1.ofLp.2.ofLp.2
  let S := H.ofLp.2.ofLp.2.ofLp.1
  let T := H.ofLp.2.ofLp.2.ofLp.2.ofLp.1
  let R := H.ofLp.2.ofLp.2.ofLp.2.ofLp.2
  mkHPRState
    (Θ - VariationalAnalysis.proximalOp (fun z ↦ (quadLoss X y z : EReal)) 1
      (Θ - ((tempDiffOp t s m).adjoint S + (spatialDiffOp G t m).adjoint T + R)))
    (W - VariationalAnalysis.proximalOp (fun z ↦ (tempReg p lamt z : EReal)) 1 (W + S))
    (Z - VariationalAnalysis.proximalOp (fun z ↦ (spatialReg q G w lamg z : EReal)) 1 (Z + T))
    (U - VariationalAnalysis.proximalOp (fun z ↦ (sparseGroupReg lam1 lam2 z : EReal)) 1 (U + R))
    (tempDiffOp t s m Θ - W)
    (spatialDiffOp G t m Θ - Z)
    (Θ - U)

/-- Definitional expansion of `kktResidual`. -/
theorem kktResidual_def {t s m n : ℕ} (p q : ℝ≥0∞)
    (G : SimpleGraph (Fin s)) [DecidableRel G.Adj] (w : SpatialEdge G → ℝ)
    (X : Fin n → Matrix (Fin t) (Fin s) ℝ) (y : Fin m → EuclideanSpace ℝ (Fin n))
    (lam1 lam2 lamt lamg : ℝ) (H : HPRState t m G) :
    kktResidual p q G w X y lam1 lam2 lamt lamg H =
      mkHPRState
        (H.ofLp.1 - VariationalAnalysis.proximalOp (fun z ↦ (quadLoss X y z : EReal)) 1
          (H.ofLp.1 - ((tempDiffOp t s m).adjoint H.ofLp.2.ofLp.2.ofLp.1 +
            (spatialDiffOp G t m).adjoint H.ofLp.2.ofLp.2.ofLp.2.ofLp.1 +
            H.ofLp.2.ofLp.2.ofLp.2.ofLp.2)))
        (H.ofLp.2.ofLp.1.ofLp.1 -
          VariationalAnalysis.proximalOp (fun z ↦ (tempReg p lamt z : EReal)) 1
            (H.ofLp.2.ofLp.1.ofLp.1 + H.ofLp.2.ofLp.2.ofLp.1))
        (H.ofLp.2.ofLp.1.ofLp.2.ofLp.1 -
          VariationalAnalysis.proximalOp (fun z ↦ (spatialReg q G w lamg z : EReal)) 1
            (H.ofLp.2.ofLp.1.ofLp.2.ofLp.1 + H.ofLp.2.ofLp.2.ofLp.2.ofLp.1))
        (H.ofLp.2.ofLp.1.ofLp.2.ofLp.2 -
          VariationalAnalysis.proximalOp (fun z ↦ (sparseGroupReg lam1 lam2 z : EReal)) 1
            (H.ofLp.2.ofLp.1.ofLp.2.ofLp.2 + H.ofLp.2.ofLp.2.ofLp.2.ofLp.2))
        (tempDiffOp t s m H.ofLp.1 - H.ofLp.2.ofLp.1.ofLp.1)
        (spatialDiffOp G t m H.ofLp.1 - H.ofLp.2.ofLp.1.ofLp.2.ofLp.1)
        (H.ofLp.1 - H.ofLp.2.ofLp.1.ofLp.2.ofLp.2) := rfl

/-- Convexity of the least-squares fidelity `quadLoss X y` on `MultiTensor t s m`. -/
theorem convexOn_quadLoss {t s m n : ℕ} (X : Fin n → Matrix (Fin t) (Fin s) ℝ)
    (y : Fin m → EuclideanSpace ℝ (Fin n)) :
    ConvexOn ℝ Set.univ (quadLoss X y) := by
  refine ⟨convex_univ, fun Θ₁ _ Θ₂ _ a b ha hb hab ↦ ?_⟩
  simp only [quadLoss_def, smul_eq_mul, Finset.mul_sum]
  have hsum : ∑ r : Fin m, (1 / 2 : ℝ) * ‖y r - predOp X ((a • Θ₁ + b • Θ₂) r)‖ ^ 2 ≤
      ∑ r : Fin m, (a * ((1 / 2 : ℝ) * ‖y r - predOp X (Θ₁ r)‖ ^ 2) +
        b * ((1 / 2 : ℝ) * ‖y r - predOp X (Θ₂ r)‖ ^ 2)) := by
    refine Finset.sum_le_sum fun r _ ↦ ?_
    have hlin : y r - predOp X ((a • Θ₁ + b • Θ₂) r) =
        a • (y r - predOp X (Θ₁ r)) + b • (y r - predOp X (Θ₂ r)) := by
      have h1 : (a • Θ₁ + b • Θ₂) r = a • Θ₁ r + b • Θ₂ r := rfl
      rw [h1, map_add, map_smul, map_smul]
      calc y r - (a • predOp X (Θ₁ r) + b • predOp X (Θ₂ r))
          = (a + b) • y r - (a • predOp X (Θ₁ r) + b • predOp X (Θ₂ r)) := by rw [hab, one_smul]
        _ = a • (y r - predOp X (Θ₁ r)) + b • (y r - predOp X (Θ₂ r)) := by
            rw [add_smul, smul_sub, smul_sub]; abel
    have hnorm_le : ‖y r - predOp X ((a • Θ₁ + b • Θ₂) r)‖ ≤
        a * ‖y r - predOp X (Θ₁ r)‖ + b * ‖y r - predOp X (Θ₂ r)‖ := by
      rw [hlin]
      exact (norm_add_le _ _).trans (by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
    have hsq_le : ‖y r - predOp X ((a • Θ₁ + b • Θ₂) r)‖ ^ 2 ≤
        (a * ‖y r - predOp X (Θ₁ r)‖ + b * ‖y r - predOp X (Θ₂ r)‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
    have hquad : (a * ‖y r - predOp X (Θ₁ r)‖ + b * ‖y r - predOp X (Θ₂ r)‖) ^ 2 ≤
        a * ‖y r - predOp X (Θ₁ r)‖ ^ 2 + b * ‖y r - predOp X (Θ₂ r)‖ ^ 2 := by
      have hdiff : a * ‖y r - predOp X (Θ₁ r)‖ ^ 2 + b * ‖y r - predOp X (Θ₂ r)‖ ^ 2 -
          (a * ‖y r - predOp X (Θ₁ r)‖ + b * ‖y r - predOp X (Θ₂ r)‖) ^ 2 =
          a * b * (‖y r - predOp X (Θ₁ r)‖ - ‖y r - predOp X (Θ₂ r)‖) ^ 2 := by
        calc a * ‖y r - predOp X (Θ₁ r)‖ ^ 2 + b * ‖y r - predOp X (Θ₂ r)‖ ^ 2 -
              (a * ‖y r - predOp X (Θ₁ r)‖ + b * ‖y r - predOp X (Θ₂ r)‖) ^ 2
            = (a + b) * (a * ‖y r - predOp X (Θ₁ r)‖ ^ 2 + b * ‖y r - predOp X (Θ₂ r)‖ ^ 2) -
                (a * ‖y r - predOp X (Θ₁ r)‖ + b * ‖y r - predOp X (Θ₂ r)‖) ^ 2 := by
              rw [hab, one_mul]
          _ = a * b * (‖y r - predOp X (Θ₁ r)‖ - ‖y r - predOp X (Θ₂ r)‖) ^ 2 := by ring
      nlinarith [sq_nonneg (‖y r - predOp X (Θ₁ r)‖ - ‖y r - predOp X (Θ₂ r)‖),
        mul_nonneg ha hb]
    linarith
  simpa [Finset.sum_add_distrib, ← Finset.mul_sum] using hsum

/-- Continuity of `quadLoss X y`. -/
theorem continuous_quadLoss {t s m n : ℕ} (X : Fin n → Matrix (Fin t) (Fin s) ℝ)
    (y : Fin m → EuclideanSpace ℝ (Fin n)) :
    Continuous (quadLoss X y) :=
  continuous_const.mul (continuous_finsetSum Finset.univ fun r _ ↦
    ((continuous_const.sub ((predOp X).continuous.comp
      (PiLp.continuous_apply 2 _ r))).norm.pow 2))

/-- Nonnegativity of `quadLoss X y`. -/
theorem quadLoss_nonneg {t s m n : ℕ} (X : Fin n → Matrix (Fin t) (Fin s) ℝ)
    (y : Fin m → EuclideanSpace ℝ (Fin n)) (Θ : MultiTensor t s m) :
    0 ≤ quadLoss X y Θ :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Gradient inequality for `quadLoss X y`. -/
theorem quadLoss_subgrad_ineq {t s m n : ℕ} (X : Fin n → Matrix (Fin t) (Fin s) ℝ)
    (y : Fin m → EuclideanSpace ℝ (Fin n)) (Θ z : MultiTensor t s m) :
    quadLoss X y Θ + ⟪gradQuadLoss X y Θ, z - Θ⟫_ℝ ≤ quadLoss X y z := by
  simp only [quadLoss_def, PiLp.inner_apply, gradQuadLoss_apply, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun r _ ↦ ?_
  have hadj : ⟪(ContinuousLinearMap.adjoint (predOp X)) ((predOp X) (Θ.ofLp r) - y r),
      (z - Θ).ofLp r⟫_ℝ =
      ⟪(predOp X) (Θ.ofLp r) - y r, (predOp X) ((z - Θ).ofLp r)⟫_ℝ :=
    ContinuousLinearMap.adjoint_inner_left (predOp X)
      ((z - Θ).ofLp r) ((predOp X) (Θ.ofLp r) - y r)
  rw [hadj]
  have hsub_r : (z - Θ).ofLp r = z.ofLp r - Θ.ofLp r := rfl
  rw [hsub_r]
  have hdiff : y r - predOp X (z.ofLp r) =
      (y r - predOp X (Θ.ofLp r)) - predOp X (z.ofLp r - Θ.ofLp r) := by
    rw [map_sub]; abel
  have hnorm : ‖y r - predOp X (z.ofLp r)‖ ^ 2 =
      ‖y r - predOp X (Θ.ofLp r)‖ ^ 2 -
        2 * ⟪y r - predOp X (Θ.ofLp r), predOp X (z.ofLp r - Θ.ofLp r)⟫_ℝ +
        ‖predOp X (z.ofLp r - Θ.ofLp r)‖ ^ 2 := by
    rw [hdiff, norm_sub_sq_real]
  have hneg : ⟪predOp X (Θ.ofLp r) - y r, predOp X (z.ofLp r - Θ.ofLp r)⟫_ℝ =
      -⟪y r - predOp X (Θ.ofLp r), predOp X (z.ofLp r - Θ.ofLp r)⟫_ℝ := by
    rw [← inner_neg_left, neg_sub]
  have hsq : 0 ≤ ‖predOp X (z.ofLp r - Θ.ofLp r)‖ ^ 2 := sq_nonneg _
  linarith

/-- Convexity of the temporal penalty `tempReg p lamt` for `0 ≤ lamt`. -/
theorem convexOn_tempReg {t s m : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] {lamt : ℝ}
    (hlamt : 0 ≤ lamt) :
    ConvexOn ℝ Set.univ (tempReg (t := t) (s := s) (m := m) p lamt) := by
  refine ⟨convex_univ, fun W₁ _ W₂ _ a b ha hb hab ↦ ?_⟩
  simp only [tempReg_def, smul_eq_mul, Finset.mul_sum]
  have hsum : ∑ r' : Fin m, ∑ i' : Fin (t - 1),
      lamt * ‖WithLp.toLp p (fun j : Fin s ↦ (a • W₁ + b • W₂) r' i' j)‖ ≤
      ∑ r' : Fin m, ∑ i' : Fin (t - 1),
        (a * (lamt * ‖WithLp.toLp p (fun j : Fin s ↦ W₁ r' i' j)‖) +
         b * (lamt * ‖WithLp.toLp p (fun j : Fin s ↦ W₂ r' i' j)‖)) := by
    refine Finset.sum_le_sum fun r' _ ↦ Finset.sum_le_sum fun i' _ ↦ ?_
    have hlin : WithLp.toLp p (fun j : Fin s ↦ (a • W₁ + b • W₂) r' i' j) =
        a • WithLp.toLp p (fun j : Fin s ↦ W₁ r' i' j) +
          b • WithLp.toLp p (fun j : Fin s ↦ W₂ r' i' j) := rfl
    rw [hlin]
    have hn := (convexOn_norm convex_univ).2
      (Set.mem_univ (WithLp.toLp p (fun j : Fin s ↦ W₁ r' i' j)))
      (Set.mem_univ (WithLp.toLp p (fun j : Fin s ↦ W₂ r' i' j))) ha hb hab
    simp only [smul_eq_mul] at hn; nlinarith
  simpa [Finset.sum_add_distrib, ← Finset.mul_sum] using hsum

/-- Continuity of `tempReg p lamt`. -/
theorem continuous_tempReg {t s m : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] (lamt : ℝ) :
    Continuous (tempReg (t := t) (s := s) (m := m) p lamt) := by
  have heq : tempReg (t := t) (s := s) (m := m) p lamt = fun W' ↦
      lamt * ∑ r' : Fin m, ∑ i' : Fin (t - 1),
        ‖WithLp.toLp p (fun j : Fin s ↦ W' r' i' j)‖ := rfl
  rw [heq]
  refine continuous_const.mul (continuous_finsetSum Finset.univ fun r' _ ↦
    continuous_finsetSum Finset.univ fun i' _ ↦ ?_)
  have hmap : Continuous (fun v : EuclideanSpace ℝ (Fin s) ↦ WithLp.toLp p v.ofLp) :=
    (PiLp.continuous_toLp p (fun _ : Fin s ↦ ℝ)).comp
      (PiLp.continuous_ofLp 2 (fun _ : Fin s ↦ ℝ))
  have hvec : Continuous (fun W' : MultiTensor (t - 1) s m ↦
      (WithLp.toLp 2 (fun j : Fin s ↦ W' r' i' j) : EuclideanSpace ℝ (Fin s))) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin s ↦ ℝ)).comp
      (continuous_pi fun j ↦ (continuous_apply j).comp ((continuous_apply i').comp
        (PiLp.continuous_apply 2 _ r')))
  exact continuous_norm.comp (hmap.comp hvec)

/-- Nonnegativity of `tempReg p lamt` for `0 ≤ lamt`. -/
theorem tempReg_nonneg {t s m : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] {lamt : ℝ} (hlamt : 0 ≤ lamt)
    (W : MultiTensor (t - 1) s m) :
    0 ≤ tempReg p lamt W :=
  mul_nonneg hlamt (Finset.sum_nonneg fun r _ ↦ Finset.sum_nonneg fun i _ ↦
    norm_nonneg (WithLp.toLp p (fun j : Fin s ↦ W r i j)))

/-- Convexity of the spatial graph penalty `spatialReg q G w lamg` for `0 ≤ lamg`, `0 ≤ w`. -/
theorem convexOn_spatialReg {t s m : ℕ} (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (G : SimpleGraph (Fin s)) [DecidableRel G.Adj] (w : SpatialEdge G → ℝ) {lamg : ℝ}
    (hlamg : 0 ≤ lamg) (hw : ∀ e, 0 ≤ w e) :
    ConvexOn ℝ Set.univ (spatialReg (t := t) (m := m) q G w lamg) := by
  refine ⟨convex_univ, fun Z₁ _ Z₂ _ a b ha hb hab ↦ ?_⟩
  simp only [spatialReg_def, smul_eq_mul, Finset.mul_sum]
  have hsum : ∑ r' : Fin m, ∑ idx' : Fin (Fintype.card (SpatialEdge G)),
      lamg * (w (spatialEdgeOfFin G idx') *
        ‖WithLp.toLp q (fun i' : Fin t ↦ (a • Z₁ + b • Z₂) r' i' idx')‖) ≤
      ∑ r' : Fin m, ∑ idx' : Fin (Fintype.card (SpatialEdge G)),
        (a * (lamg * (w (spatialEdgeOfFin G idx') *
          ‖WithLp.toLp q (fun i' : Fin t ↦ Z₁ r' i' idx')‖)) +
         b * (lamg * (w (spatialEdgeOfFin G idx') *
          ‖WithLp.toLp q (fun i' : Fin t ↦ Z₂ r' i' idx')‖))) := by
    refine Finset.sum_le_sum fun r' _ ↦ Finset.sum_le_sum fun idx' _ ↦ ?_
    have hlin : WithLp.toLp q (fun i' : Fin t ↦ (a • Z₁ + b • Z₂) r' i' idx') =
        a • WithLp.toLp q (fun i' : Fin t ↦ Z₁ r' i' idx') +
          b • WithLp.toLp q (fun i' : Fin t ↦ Z₂ r' i' idx') := rfl
    rw [hlin]
    have hn := (convexOn_norm convex_univ).2
      (Set.mem_univ (WithLp.toLp q (fun i' : Fin t ↦ Z₁ r' i' idx')))
      (Set.mem_univ (WithLp.toLp q (fun i' : Fin t ↦ Z₂ r' i' idx'))) ha hb hab
    simp only [smul_eq_mul] at hn
    have hlw : 0 ≤ lamg * w (spatialEdgeOfFin G idx') :=
      mul_nonneg hlamg (hw (spatialEdgeOfFin G idx'))
    nlinarith
  simpa [Finset.sum_add_distrib, ← Finset.mul_sum] using hsum

/-- Continuity of `spatialReg q G w lamg`. -/
theorem continuous_spatialReg {t s m : ℕ} (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (G : SimpleGraph (Fin s)) [DecidableRel G.Adj] (w : SpatialEdge G → ℝ) (lamg : ℝ) :
    Continuous (spatialReg (t := t) (m := m) q G w lamg) := by
  have heq : spatialReg (t := t) (m := m) q G w lamg = fun Z' ↦
      lamg * ∑ r' : Fin m, ∑ idx' : Fin (Fintype.card (SpatialEdge G)),
        w (spatialEdgeOfFin G idx') *
          ‖WithLp.toLp q (fun i' : Fin t ↦ Z' r' i' idx')‖ := rfl
  rw [heq]
  refine continuous_const.mul (continuous_finsetSum Finset.univ fun r' _ ↦
    continuous_finsetSum Finset.univ fun idx' _ ↦ continuous_const.mul ?_)
  have hmap : Continuous (fun v : EuclideanSpace ℝ (Fin t) ↦ WithLp.toLp q v.ofLp) :=
    (PiLp.continuous_toLp q (fun _ : Fin t ↦ ℝ)).comp
      (PiLp.continuous_ofLp 2 (fun _ : Fin t ↦ ℝ))
  have hvec : Continuous (fun Z' : MultiTensor t (Fintype.card (SpatialEdge G)) m ↦
      (WithLp.toLp 2 (fun i' : Fin t ↦ Z' r' i' idx') : EuclideanSpace ℝ (Fin t))) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin t ↦ ℝ)).comp
      (continuous_pi fun i' ↦ (continuous_apply idx').comp ((continuous_apply i').comp
        (PiLp.continuous_apply 2 _ r')))
  exact continuous_norm.comp (hmap.comp hvec)

/-- Nonnegativity of `spatialReg q G w lamg` for `0 ≤ lamg`, `0 ≤ w`. -/
theorem spatialReg_nonneg {t s m : ℕ} (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (G : SimpleGraph (Fin s)) [DecidableRel G.Adj] (w : SpatialEdge G → ℝ) {lamg : ℝ}
    (hlamg : 0 ≤ lamg) (hw : ∀ e, 0 ≤ w e)
    (Z : MultiTensor t (Fintype.card (SpatialEdge G)) m) :
    0 ≤ spatialReg q G w lamg Z :=
  mul_nonneg hlamg (Finset.sum_nonneg fun r _ ↦ Finset.sum_nonneg fun idx' _ ↦
    mul_nonneg (hw (spatialEdgeOfFin G idx'))
      (norm_nonneg (WithLp.toLp q (fun i' : Fin t ↦ Z r i' idx'))))

/-- Convexity of the sparse group Lasso penalty `sparseGroupReg lam1 lam2`. -/
theorem convexOn_sparseGroupReg {t s m : ℕ} {lam1 lam2 : ℝ}
    (hlam1 : 0 ≤ lam1) (hlam2 : 0 ≤ lam2) :
    ConvexOn ℝ Set.univ (sparseGroupReg (t := t) (s := s) (m := m) lam1 lam2) := by
  refine ⟨convex_univ, fun U₁ _ U₂ _ a b ha hb hab ↦ ?_⟩
  simp only [sparseGroupReg_def, smul_eq_mul, Finset.mul_sum]
  have hsum : ∑ i' : Fin t, ∑ j' : Fin s,
      (lam1 * ‖WithLp.toLp 1 (taskTube (a • U₁ + b • U₂) i' j').ofLp‖ +
        lam2 * ‖taskTube (a • U₁ + b • U₂) i' j'‖) ≤
      ∑ i' : Fin t, ∑ j' : Fin s,
        (a * (lam1 * ‖WithLp.toLp 1 (taskTube U₁ i' j').ofLp‖ + lam2 * ‖taskTube U₁ i' j'‖) +
         b * (lam1 * ‖WithLp.toLp 1 (taskTube U₂ i' j').ofLp‖ + lam2 * ‖taskTube U₂ i' j'‖)) := by
    refine Finset.sum_le_sum fun i' _ ↦ Finset.sum_le_sum fun j' _ ↦ ?_
    have hlin : taskTube (a • U₁ + b • U₂) i' j' =
        a • taskTube U₁ i' j' + b • taskTube U₂ i' j' := by ext r; simp
    rw [hlin]
    have hn1 : ‖WithLp.toLp 1 (a • taskTube U₁ i' j' + b • taskTube U₂ i' j').ofLp‖ ≤
        a * ‖WithLp.toLp 1 (taskTube U₁ i' j').ofLp‖ +
          b * ‖WithLp.toLp 1 (taskTube U₂ i' j').ofLp‖ := by
      have hlin1 : WithLp.toLp 1 (a • taskTube U₁ i' j' + b • taskTube U₂ i' j').ofLp =
          a • WithLp.toLp 1 (taskTube U₁ i' j').ofLp +
            b • WithLp.toLp 1 (taskTube U₂ i' j').ofLp := rfl
      rw [hlin1]
      simpa only [smul_eq_mul] using (convexOn_norm convex_univ).2
        (Set.mem_univ (WithLp.toLp 1 (taskTube U₁ i' j').ofLp))
        (Set.mem_univ (WithLp.toLp 1 (taskTube U₂ i' j').ofLp)) ha hb hab
    have hn2 : ‖a • taskTube U₁ i' j' + b • taskTube U₂ i' j'‖ ≤
        a * ‖taskTube U₁ i' j'‖ + b * ‖taskTube U₂ i' j'‖ := by
      simpa only [smul_eq_mul] using (convexOn_norm convex_univ).2
        (Set.mem_univ (taskTube U₁ i' j')) (Set.mem_univ (taskTube U₂ i' j')) ha hb hab
    nlinarith [mul_nonneg ha hlam1, mul_nonneg hb hlam1, mul_nonneg ha hlam2, mul_nonneg hb hlam2]
  simpa [Finset.sum_add_distrib, ← Finset.mul_sum] using hsum

/-- Continuity of `sparseGroupReg lam1 lam2`. -/
theorem continuous_sparseGroupReg {t s m : ℕ} (lam1 lam2 : ℝ) :
    Continuous (sparseGroupReg (t := t) (s := s) (m := m) lam1 lam2) := by
  have heq : sparseGroupReg (t := t) (s := s) (m := m) lam1 lam2 = fun U' ↦
      ∑ i' : Fin t, ∑ j' : Fin s,
        (lam1 * ‖WithLp.toLp 1 (taskTube U' i' j').ofLp‖ +
          lam2 * ‖taskTube U' i' j'‖) := rfl
  rw [heq]
  refine continuous_finsetSum Finset.univ fun i' _ ↦ continuous_finsetSum Finset.univ fun j' _ ↦
    (continuous_const.mul (continuous_norm.comp ?_)).add
      (continuous_const.mul (continuous_norm.comp ?_))
  · have hmap : Continuous (fun u : EuclideanSpace ℝ (Fin m) ↦ WithLp.toLp 1 u.ofLp) :=
      (PiLp.continuous_toLp 1 (fun _ : Fin m ↦ ℝ)).comp
        (PiLp.continuous_ofLp 2 (fun _ : Fin m ↦ ℝ))
    have hvec : Continuous (fun U' : MultiTensor t s m ↦ taskTube U' i' j') :=
      (PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).comp
        (continuous_pi fun r ↦ (continuous_apply j').comp ((continuous_apply i').comp
          (PiLp.continuous_apply 2 _ r)))
    exact hmap.comp hvec
  · exact (PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).comp
      (continuous_pi fun r ↦ (continuous_apply j').comp ((continuous_apply i').comp
        (PiLp.continuous_apply 2 _ r)))

/-- Nonnegativity of `sparseGroupReg lam1 lam2` for `0 ≤ lam1`, `0 ≤ lam2`. -/
theorem sparseGroupReg_nonneg {t s m : ℕ} {lam1 lam2 : ℝ}
    (hlam1 : 0 ≤ lam1) (hlam2 : 0 ≤ lam2) (U : MultiTensor t s m) :
    0 ≤ sparseGroupReg lam1 lam2 U :=
  Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
    add_nonneg (mul_nonneg hlam1 (norm_nonneg (WithLp.toLp 1 (taskTube U i j).ofLp)))
      (mul_nonneg hlam2 (norm_nonneg (taskTube U i j)))

private lemma eq_zero_of_forall_inner_nonneg {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (v : V) (h : ∀ w : V, 0 ≤ ⟪v, w⟫_ℝ) : v = 0 := by
  have h1 := h (-v)
  rw [inner_neg_right, real_inner_self_eq_norm_sq] at h1
  have hsq : ‖v‖ ^ 2 = 0 := le_antisymm (neg_nonneg.mp h1) (sq_nonneg _)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)

private lemma hasGradientAt_inner_sub {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] (g x₀ : V) :
    HasGradientAt (fun x : V ↦ ⟪g, x - x₀⟫_ℝ) g x₀ := by
  rw [hasGradientAt_iff_isLittleO]
  have hzero : (fun x : V ↦ ⟪g, x - x₀⟫_ℝ - ⟪g, x₀ - x₀⟫_ℝ - ⟪g, x - x₀⟫_ℝ) = 0 := by
    ext x; simp
  rw [hzero]; exact Asymptotics.isLittleO_zero _ _

private lemma hasGradientAt_add_fn {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] {f₁ f₂ : V → ℝ} {g₁ g₂ x : V}
    (h1 : HasGradientAt f₁ g₁ x) (h2 : HasGradientAt f₂ g₂ x) :
    HasGradientAt (fun y : V ↦ f₁ y + f₂ y) (g₁ + g₂) x := by
  have h12 := h1.hasFDerivAt.add h2.hasFDerivAt
  rw [HasGradientAt, HasGradientAtFilter, map_add]
  exact h12

/-- Exact equivalence `IsMultiGGFLKKT ... H ↔ kktResidual ... H = 0` (line 705). -/
theorem isMultiGGFLKKT_iff_kktResidual_eq_zero {t s m n : ℕ} (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (G : SimpleGraph (Fin s)) [DecidableRel G.Adj]
    (w : SpatialEdge G → ℝ) (X : Fin n → Matrix (Fin t) (Fin s) ℝ)
    (y : Fin m → EuclideanSpace ℝ (Fin n)) {lam1 lam2 lamt lamg : ℝ}
    (hlam1 : 0 ≤ lam1) (hlam2 : 0 ≤ lam2) (hlamt : 0 ≤ lamt) (hlamg : 0 ≤ lamg)
    (hw : ∀ e, 0 ≤ w e) (H : HPRState t m G) :
    IsMultiGGFLKKT p q G w X y lam1 lam2 lamt lamg H ↔
      kktResidual p q G w X y lam1 lam2 lamt lamg H = 0 := by
  let Θ := H.ofLp.1
  let W := H.ofLp.2.ofLp.1.ofLp.1
  let Z := H.ofLp.2.ofLp.1.ofLp.2.ofLp.1
  let U := H.ofLp.2.ofLp.1.ofLp.2.ofLp.2
  let S := H.ofLp.2.ofLp.2.ofLp.1
  let T := H.ofLp.2.ofLp.2.ofLp.2.ofLp.1
  let R := H.ofLp.2.ofLp.2.ofLp.2.ofLp.2
  have h1_iff :
      gradQuadLoss X y Θ + (tempDiffOp t s m).adjoint S + (spatialDiffOp G t m).adjoint T + R = 0 ↔
        Θ - VariationalAnalysis.proximalOp (fun z ↦ (quadLoss X y z : EReal)) 1
          (Θ - ((tempDiffOp t s m).adjoint S + (spatialDiffOp G t m).adjoint T + R)) = 0 := by
    rw [sub_eq_zero, eq_comm (a := Θ), proximalOp_coe_eq_iff (convexOn_quadLoss X y)
      (continuous_quadLoss X y)]
    set g := (tempDiffOp t s m).adjoint S + (spatialDiffOp G t m).adjoint T + R
    have hsub_arg : Θ - g - Θ = -g := by abel
    simp_rw [hsub_arg, inner_neg_left]
    constructor
    · intro h0 Θ'
      have hdiff_ineq := quadLoss_subgrad_ineq X y Θ Θ'
      have h0' : gradQuadLoss X y Θ + g = 0 := by simpa only [g, add_assoc] using h0
      have hg_eq : gradQuadLoss X y Θ = -g := eq_neg_of_add_eq_zero_left h0'
      rw [← inner_neg_left, ← hg_eq]
      exact hdiff_ineq
    · intro hsub
      have hnonneg : ∀ v : MultiTensor t s m, 0 ≤ ⟪gradQuadLoss X y Θ + g, v⟫_ℝ := by
        intro v
        have hquad_exp (s : ℝ) (hs : s ≠ 0) :
            (quadLoss X y (Θ + s • v) - quadLoss X y Θ) / s =
              ⟪gradQuadLoss X y Θ, v⟫_ℝ +
                (s / 2) * ∑ r : Fin m, ‖predOp X (v r)‖ ^ 2 := by
          have hsum_term : ∑ r : Fin m,
              ((1 / 2 : ℝ) * ‖y r - predOp X ((Θ + s • v) r)‖ ^ 2 -
                (1 / 2 : ℝ) * ‖y r - predOp X (Θ r)‖ ^ 2) =
              s * ∑ r : Fin m, ⟪(predOp X).adjoint (predOp X (Θ r) - y r), v r⟫_ℝ +
                (s ^ 2 / 2) * ∑ r : Fin m, ‖predOp X (v r)‖ ^ 2 := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            have hadj : ⟪(predOp X).adjoint (predOp X (Θ r) - y r), v r⟫_ℝ =
                ⟪predOp X (Θ r) - y r, predOp X (v r)⟫_ℝ :=
              ContinuousLinearMap.adjoint_inner_left (predOp X) (v r)
                (predOp X (Θ r) - y r)
            have hdiff : y r - predOp X ((Θ + s • v) r) =
                (y r - predOp X (Θ r)) - s • predOp X (v r) := by
              have h1 : (Θ + s • v) r = Θ r + s • v r := rfl
              rw [h1, map_add, map_smul]; abel
            have hnorm : ‖y r - predOp X ((Θ + s • v) r)‖ ^ 2 =
                ‖y r - predOp X (Θ r)‖ ^ 2 -
                  2 * s * ⟪y r - predOp X (Θ r), predOp X (v r)⟫_ℝ +
                  s ^ 2 * ‖predOp X (v r)‖ ^ 2 := by
              rw [hdiff, norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
                mul_pow, sq_abs]; ring
            have hneg : ⟪y r - predOp X (Θ r), predOp X (v r)⟫_ℝ =
                -⟪predOp X (Θ r) - y r, predOp X (v r)⟫_ℝ := by
              rw [← inner_neg_left, neg_sub]
            rw [hadj, hnorm, hneg]; ring
          have hnum : quadLoss X y (Θ + s • v) - quadLoss X y Θ =
              ∑ r : Fin m, ((1 / 2 : ℝ) * ‖y r - predOp X ((Θ + s • v) r)‖ ^ 2 -
                (1 / 2 : ℝ) * ‖y r - predOp X (Θ r)‖ ^ 2) := by
            simp only [quadLoss_def, Finset.mul_sum, ← Finset.sum_sub_distrib]
          have hg_eq : ⟪gradQuadLoss X y Θ, v⟫_ℝ =
              ∑ r : Fin m, ⟪(predOp X).adjoint (predOp X (Θ r) - y r), v r⟫_ℝ := by
            simp only [PiLp.inner_apply, gradQuadLoss_apply]
          rw [hnum, hsum_term, hg_eq]
          field_simp [hs]
        have hlim : Tendsto
            (fun s : ℝ ↦ ⟪gradQuadLoss X y Θ, v⟫_ℝ +
              (s / 2) * ∑ r : Fin m, ‖predOp X (v r)‖ ^ 2)
            (nhdsWithin 0 (Set.Ioi 0)) (𝓝 ⟪gradQuadLoss X y Θ, v⟫_ℝ) := by
          have hc : Continuous (fun s : ℝ ↦ ⟪gradQuadLoss X y Θ, v⟫_ℝ +
              (s / 2) * ∑ r : Fin m, ‖predOp X (v r)‖ ^ 2) := by fun_prop
          have hcw : ContinuousAt (fun s : ℝ ↦ ⟪gradQuadLoss X y Θ, v⟫_ℝ +
              (s / 2) * ∑ r : Fin m, ‖predOp X (v r)‖ ^ 2) 0 := hc.continuousAt
          simpa using hcw.tendsto.mono_left nhdsWithin_le_nhds
        have hev : ∀ᶠ s : ℝ in nhdsWithin 0 (Set.Ioi 0),
            -⟪g, v⟫_ℝ ≤ ⟪gradQuadLoss X y Θ, v⟫_ℝ +
              (s / 2) * ∑ r : Fin m, ‖predOp X (v r)‖ ^ 2 := by
          refine eventually_nhdsWithin_of_forall fun s (hs : 0 < s) ↦ ?_
          rw [← hquad_exp s hs.ne']
          have h1 := hsub (Θ + s • v)
          have harg : (Θ + s • v) - Θ = s • v := add_sub_cancel_left Θ (s • v)
          rw [harg, real_inner_smul_right] at h1
          rw [le_div_iff₀ hs]
          nlinarith [mul_comm s ⟪g, v⟫_ℝ]
        have hle := ge_of_tendsto hlim hev
        rw [inner_add_left]; linarith
      have hg0 := eq_zero_of_forall_inner_nonneg (gradQuadLoss X y Θ + g) hnonneg
      simpa only [g, add_assoc] using hg0
  have hW_iff : (∀ W', tempReg p lamt W + ⟪S, W' - W⟫_ℝ ≤ tempReg p lamt W') ↔
      W - VariationalAnalysis.proximalOp (fun z ↦ (tempReg p lamt z : EReal)) 1 (W + S) = 0 := by
    rw [sub_eq_zero, eq_comm (a := W), proximalOp_coe_eq_iff (convexOn_tempReg p hlamt)
      (continuous_tempReg p lamt)]
    simp only [add_sub_cancel_left]
  have hZ_iff : (∀ Z', spatialReg q G w lamg Z + ⟪T, Z' - Z⟫_ℝ ≤ spatialReg q G w lamg Z') ↔
      Z - VariationalAnalysis.proximalOp
        (fun z ↦ (spatialReg q G w lamg z : EReal)) 1 (Z + T) = 0 := by
    rw [sub_eq_zero, eq_comm (a := Z), proximalOp_coe_eq_iff (convexOn_spatialReg q G w hlamg hw)
      (continuous_spatialReg q G w lamg)]
    simp only [add_sub_cancel_left]
  have hU_iff : (∀ U', sparseGroupReg lam1 lam2 U + ⟪R, U' - U⟫_ℝ ≤ sparseGroupReg lam1 lam2 U') ↔
      U - VariationalAnalysis.proximalOp
        (fun z ↦ (sparseGroupReg lam1 lam2 z : EReal)) 1 (U + R) = 0 := by
    rw [sub_eq_zero, eq_comm (a := U), proximalOp_coe_eq_iff (convexOn_sparseGroupReg hlam1 hlam2)
      (continuous_sparseGroupReg lam1 lam2)]
    simp only [add_sub_cancel_left]
  simp only [IsMultiGGFLKKT, kktResidual, mkHPRState, mkSlack]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
    apply WithLp.ofLp_injective; apply Prod.ext
    · exact h1_iff.mp h1
    · apply WithLp.ofLp_injective; apply Prod.ext
      · apply WithLp.ofLp_injective; apply Prod.ext
        · exact hW_iff.mp h2
        · apply WithLp.ofLp_injective; apply Prod.ext
          · exact hZ_iff.mp h3
          · exact hU_iff.mp h4
      · apply WithLp.ofLp_injective; apply Prod.ext
        · exact h5
        · apply WithLp.ofLp_injective; apply Prod.ext
          · exact h6
          · exact h7
  · intro h0
    have h1 : Θ - VariationalAnalysis.proximalOp (fun z ↦ (quadLoss X y z : EReal)) 1
        (Θ - ((tempDiffOp t s m).adjoint S + (spatialDiffOp G t m).adjoint T + R)) = 0 :=
      congrArg (fun V : HPRState t m G ↦ V.ofLp.1) h0
    have h2 : W - VariationalAnalysis.proximalOp (fun z ↦ (tempReg p lamt z : EReal)) 1
        (W + S) = 0 :=
      congrArg (fun V : HPRState t m G ↦ V.ofLp.2.ofLp.1.ofLp.1) h0
    have h3 : Z - VariationalAnalysis.proximalOp (fun z ↦ (spatialReg q G w lamg z : EReal)) 1
        (Z + T) = 0 :=
      congrArg (fun V : HPRState t m G ↦ V.ofLp.2.ofLp.1.ofLp.2.ofLp.1) h0
    have h4 : U - VariationalAnalysis.proximalOp (fun z ↦ (sparseGroupReg lam1 lam2 z : EReal)) 1
        (U + R) = 0 :=
      congrArg (fun V : HPRState t m G ↦ V.ofLp.2.ofLp.1.ofLp.2.ofLp.2) h0
    have h5 : tempDiffOp t s m Θ - W = 0 :=
      congrArg (fun V : HPRState t m G ↦ V.ofLp.2.ofLp.2.ofLp.1) h0
    have h6 : spatialDiffOp G t m Θ - Z = 0 :=
      congrArg (fun V : HPRState t m G ↦ V.ofLp.2.ofLp.2.ofLp.2.ofLp.1) h0
    have h7 : Θ - U = 0 :=
      congrArg (fun V : HPRState t m G ↦ V.ofLp.2.ofLp.2.ofLp.2.ofLp.2) h0
    exact ⟨h1_iff.mpr h1, hW_iff.mpr h2, hZ_iff.mpr h3, hU_iff.mpr h4, h5, h6, h7⟩

/-- Saddle-point lower bound: for any KKT pair `H*` and arbitrary `(Θ, W, Z, U)`,
`F(Θ, W, Z, U) - F(Θ*, W*, Z*, U*) ≥ -⟪(S*, T*, R*), (𝒫Θ - W, 𝒬Θ - Z, Θ - U)⟫`. -/
theorem kkt_saddle_lower_bound {t s m n : ℕ} (p q : ℝ≥0∞)
    (G : SimpleGraph (Fin s)) [DecidableRel G.Adj] (w : SpatialEdge G → ℝ)
    (X : Fin n → Matrix (Fin t) (Fin s) ℝ) (y : Fin m → EuclideanSpace ℝ (Fin n))
    (lam1 lam2 lamt lamg : ℝ) {Hstar : HPRState t m G}
    (hKKT : IsMultiGGFLKKT p q G w X y lam1 lam2 lamt lamg Hstar)
    (Θ : MultiTensor t s m) (W : MultiTensor (t - 1) s m)
    (Z : MultiTensor t (Fintype.card (SpatialEdge G)) m) (U : MultiTensor t s m) :
    let Θs := Hstar.ofLp.1;
    let Ws := Hstar.ofLp.2.ofLp.1.ofLp.1;
    let Zs := Hstar.ofLp.2.ofLp.1.ofLp.2.ofLp.1;
    let Us := Hstar.ofLp.2.ofLp.1.ofLp.2.ofLp.2;
    let Ss := Hstar.ofLp.2.ofLp.2.ofLp.1;
    let Ts := Hstar.ofLp.2.ofLp.2.ofLp.2.ofLp.1;
    let Rs := Hstar.ofLp.2.ofLp.2.ofLp.2.ofLp.2;
    -(⟪Ss, tempDiffOp t s m Θ - W⟫_ℝ + ⟪Ts, spatialDiffOp G t m Θ - Z⟫_ℝ + ⟪Rs, Θ - U⟫_ℝ) ≤
      multiGgflConstrainedObj p q G w X y lam1 lam2 lamt lamg Θ W Z U -
        multiGgflConstrainedObj p q G w X y lam1 lam2 lamt lamg Θs Ws Zs Us := by
  intro Θs Ws Zs Us Ss Ts Rs
  obtain ⟨hgrad, hW_sub, hZ_sub, hU_sub, hPW, hQZ, hΘU⟩ := hKKT
  have hl_ineq : quadLoss X y Θs + ⟪gradQuadLoss X y Θs, Θ - Θs⟫_ℝ ≤ quadLoss X y Θ :=
    quadLoss_subgrad_ineq X y Θs Θ
  have hgrad_assoc : gradQuadLoss X y Θs +
      ((tempDiffOp t s m).adjoint Ss + (spatialDiffOp G t m).adjoint Ts + Rs) = 0 := by
    simpa only [add_assoc] using hgrad
  have hgrad_eq : gradQuadLoss X y Θs =
      -((tempDiffOp t s m).adjoint Ss + (spatialDiffOp G t m).adjoint Ts + Rs) :=
    eq_neg_of_add_eq_zero_left hgrad_assoc
  have hadj_S : ⟪(tempDiffOp t s m).adjoint Ss, Θ - Θs⟫_ℝ = ⟪Ss, tempDiffOp t s m (Θ - Θs)⟫_ℝ :=
    ContinuousLinearMap.adjoint_inner_left _ _ _
  have hadj_T : ⟪(spatialDiffOp G t m).adjoint Ts, Θ - Θs⟫_ℝ =
      ⟪Ts, spatialDiffOp G t m (Θ - Θs)⟫_ℝ :=
    ContinuousLinearMap.adjoint_inner_left _ _ _
  rw [hgrad_eq, inner_neg_left, inner_add_left, inner_add_left, hadj_S, hadj_T] at hl_ineq
  have hW_eq : tempDiffOp t s m Θs = Ws := sub_eq_zero.mp hPW
  have hZ_eq : spatialDiffOp G t m Θs = Zs := sub_eq_zero.mp hQZ
  have hU_eq : Θs = Us := sub_eq_zero.mp hΘU
  have hcancel : (⟪Ss, tempDiffOp t s m (Θ - Θs)⟫_ℝ + ⟪Ts, spatialDiffOp G t m (Θ - Θs)⟫_ℝ +
      ⟪Rs, Θ - Θs⟫_ℝ) - (⟪Ss, W - Ws⟫_ℝ + ⟪Ts, Z - Zs⟫_ℝ + ⟪Rs, U - Us⟫_ℝ) =
      ⟪Ss, tempDiffOp t s m Θ - W⟫_ℝ + ⟪Ts, spatialDiffOp G t m Θ - Z⟫_ℝ + ⟪Rs, Θ - U⟫_ℝ := by
    rw [map_sub, map_sub, inner_sub_right, inner_sub_right, inner_sub_right,
      inner_sub_right, inner_sub_right, inner_sub_right, hW_eq, hZ_eq, hU_eq,
      inner_sub_right, inner_sub_right, inner_sub_right]; ring
  have h1 := hW_sub W
  have h2 := hZ_sub Z
  have h3 := hU_sub U
  change -(⟪Ss, tempDiffOp t s m Θ - W⟫_ℝ + ⟪Ts, spatialDiffOp G t m Θ - Z⟫_ℝ + ⟪Rs, Θ - U⟫_ℝ) ≤
    (quadLoss X y Θ + tempReg p lamt W + spatialReg q G w lamg Z + sparseGroupReg lam1 lam2 U) -
      (quadLoss X y Θs + tempReg p lamt Ws + spatialReg q G w lamg Zs +
        sparseGroupReg lam1 lam2 Us)
  linarith [hl_ineq, h1, h2, h3, hcancel]

/-- If `gradQuadLoss X y Θ + g = 0`, then `prox_{quadLoss X y}(Θ - g) = Θ`. -/
theorem proximalOp_quadLoss_eq_self_of_grad_eq {t s m n : ℕ}
    (X : Fin n → Matrix (Fin t) (Fin s) ℝ) (y : Fin m → EuclideanSpace ℝ (Fin n))
    (Θ g : MultiTensor t s m) (hg : gradQuadLoss X y Θ + g = 0) :
    VariationalAnalysis.proximalOp (fun z ↦ (quadLoss X y z : EReal)) 1 (Θ - g) = Θ := by
  rw [proximalOp_coe_eq_iff (convexOn_quadLoss X y) (continuous_quadLoss X y)]
  intro z
  have hsub_eq : (Θ - g) - Θ = gradQuadLoss X y Θ := by
    calc (Θ - g) - Θ = -g := by abel
      _ = gradQuadLoss X y Θ + g - g := by rw [hg, zero_sub]
      _ = gradQuadLoss X y Θ := add_sub_cancel_right _ _
  rw [hsub_eq]
  exact quadLoss_subgrad_ineq X y Θ z

private lemma isTopologicalAddGroup_withLp2Prod {A B : Type*}
    [NormedAddCommGroup A] [NormedAddCommGroup B] :
    IsTopologicalAddGroup (WithLp 2 (A × B)) where
  continuous_add := continuous_iff_continuousAt.mpr fun p ↦
    Metric.tendsto_nhds_nhds.mpr fun ε hε ↦ ⟨ε / 2, half_pos hε, fun {q} hq ↦ by
      rw [dist_eq_norm] at hq ⊢
      have hq1 : ‖q.1 - p.1‖ < ε / 2 := (max_lt_iff.mp hq).1
      have hq2 : ‖q.2 - p.2‖ < ε / 2 := (max_lt_iff.mp hq).2
      calc ‖(q.1 + q.2) - (p.1 + p.2)‖ = ‖(q.1 - p.1) + (q.2 - p.2)‖ := by abel_nf
        _ ≤ ‖q.1 - p.1‖ + ‖q.2 - p.2‖ := norm_add_le _ _
        _ < ε := by linarith⟩
  continuous_neg := continuous_iff_continuousAt.mpr fun x ↦
    Metric.tendsto_nhds_nhds.mpr fun ε hε ↦ ⟨ε, hε, fun {y'} hy' ↦ by
      rw [dist_eq_norm] at hy' ⊢
      calc ‖-y' - -x‖ = ‖-(y' - x)‖ := by abel_nf
        _ = ‖y' - x‖ := norm_neg _
        _ < ε := hy'⟩

private lemma continuousSMul_withLp2Prod {A B : Type*}
    [NormedAddCommGroup A] [NormedAddCommGroup B] [NormedSpace ℝ A] [NormedSpace ℝ B] :
    ContinuousSMul ℝ (WithLp 2 (A × B)) :=
  ⟨continuous_iff_continuousAt.mpr fun p ↦
    Metric.tendsto_nhds_nhds.mpr fun ε hε ↦
      ⟨min (ε / (2 * (‖p.2‖ + 1))) (min 1 (ε / (2 * (|p.1| + 1)))),
        lt_min (div_pos hε (by positivity)) (lt_min zero_lt_one (div_pos hε (by positivity))),
        fun {q} hq ↦ by
          rw [dist_eq_norm] at hq ⊢
          have hq1 : |q.1 - p.1| < min (ε / (2 * (‖p.2‖ + 1))) (min 1 (ε / (2 * (|p.1| + 1)))) := by
            simpa [Real.norm_eq_abs] using (max_lt_iff.mp hq).1
          have hq2 : ‖q.2 - p.2‖ < min (ε / (2 * (‖p.2‖ + 1))) (min 1 (ε / (2 * (|p.1| + 1)))) :=
            (max_lt_iff.mp hq).2
          have h1a : |q.1 - p.1| < ε / (2 * (‖p.2‖ + 1)) := (lt_min_iff.mp hq1).1
          have h2a : ‖q.2 - p.2‖ < 1 := (lt_min_iff.mp (lt_min_iff.mp hq2).2).1
          have h2b : ‖q.2 - p.2‖ < ε / (2 * (|p.1| + 1)) := (lt_min_iff.mp (lt_min_iff.mp hq2).2).2
          calc ‖q.1 • q.2 - p.1 • p.2‖
              = ‖(q.1 • q.2 - q.1 • p.2) + (q.1 • p.2 - p.1 • p.2)‖ := by
                rw [sub_add_sub_cancel]
            _ = ‖q.1 • (q.2 - p.2) + (q.1 - p.1) • p.2‖ := by
                rw [smul_sub, sub_smul]
            _ = ‖((q.1 - p.1) • (q.2 - p.2) + p.1 • (q.2 - p.2)) + (q.1 - p.1) • p.2‖ := by
                have hs : (q.1 - p.1) • (q.2 - p.2) + p.1 • (q.2 - p.2) = q.1 • (q.2 - p.2) := by
                  rw [← add_smul, sub_add_cancel]
                rw [hs]
            _ = ‖(q.1 - p.1) • (q.2 - p.2) + (q.1 - p.1) • p.2 + p.1 • (q.2 - p.2)‖ := by
                rw [add_assoc, add_comm (p.1 • (q.2 - p.2)), ← add_assoc]
            _ ≤ ‖(q.1 - p.1) • (q.2 - p.2)‖ + ‖(q.1 - p.1) • p.2‖ + ‖p.1 • (q.2 - p.2)‖ :=
                (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
            _ = |q.1 - p.1| * ‖q.2 - p.2‖ + |q.1 - p.1| * ‖p.2‖ + |p.1| * ‖q.2 - p.2‖ := by
                simp [norm_smul, Real.norm_eq_abs]
            _ < ε := by
                have h1 : |q.1 - p.1| * ‖q.2 - p.2‖ ≤ |q.1 - p.1| * 1 :=
                  mul_le_mul_of_nonneg_left h2a.le (abs_nonneg _)
                have h2 : |q.1 - p.1| * (‖p.2‖ + 1) < ε / 2 := by
                  have := (lt_div_iff₀ (by positivity : 0 < 2 * (‖p.2‖ + 1))).mp h1a
                  linarith
                have h3 : |p.1| * ‖q.2 - p.2‖ < ε / 2 := by
                  have := (lt_div_iff₀ (by positivity : 0 < 2 * (|p.1| + 1))).mp h2b
                  nlinarith [norm_nonneg (q.2 - p.2), abs_nonneg p.1]
                linarith⟩⟩

/-- Existence of a KKT pair `H*` (`Corollary 28.3.1` of Rockafellar, line 554 of `GGFL_arxiv.tex`)
whenever `0 < λ₁` or `predOp X` is injective and all parameters/weights are nonnegative. -/
theorem exists_isMultiGGFLKKT {t s m n : ℕ} (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (G : SimpleGraph (Fin s)) [DecidableRel G.Adj] (w : SpatialEdge G → ℝ)
    (X : Fin n → Matrix (Fin t) (Fin s) ℝ) (y : Fin m → EuclideanSpace ℝ (Fin n))
    {lam1 lam2 lamt lamg : ℝ} (hlam1 : 0 ≤ lam1) (hlam2 : 0 ≤ lam2)
    (hlamt : 0 ≤ lamt) (hlamg : 0 ≤ lamg) (hw : ∀ e, 0 ≤ w e)
    (hcoerc : 0 < lam1 ∨ Function.Injective (predOp X)) :
    ∃ Hstar : HPRState t m G, IsMultiGGFLKKT p q G w X y lam1 lam2 lamt lamg Hstar := by
  obtain ⟨Θstar, hmin⟩ := exists_isMinOn_multiGgflObj p q G w X y hlam1 hlam2 hlamt hlamg hw hcoerc
  let f1 (Y : SlackSpace t m G) : ℝ :=
    tempReg p lamt Y.ofLp.1 + spatialReg q G w lamg Y.ofLp.2.ofLp.1 +
      sparseGroupReg lam1 lam2 Y.ofLp.2.ofLp.2
  let B2 (Θ : MultiTensor t s m) : SlackSpace t m G :=
    mkSlack (tempDiffOp t s m Θ) (spatialDiffOp G t m Θ) Θ
  have hf1_conv : ConvexOn ℝ Set.univ f1 := by
    refine ⟨convex_univ, fun Y₁ _ Y₂ _ a b ha hb hab ↦ ?_⟩
    have hW := (convexOn_tempReg (t := t) (s := s) (m := m) p hlamt).2
      (Set.mem_univ Y₁.ofLp.1) (Set.mem_univ Y₂.ofLp.1) ha hb hab
    have hZ := (convexOn_spatialReg (t := t) (m := m) q G w hlamg hw).2
      (Set.mem_univ Y₁.ofLp.2.ofLp.1) (Set.mem_univ Y₂.ofLp.2.ofLp.1) ha hb hab
    have hU := (convexOn_sparseGroupReg (t := t) (s := s) (m := m) hlam1 hlam2).2
      (Set.mem_univ Y₁.ofLp.2.ofLp.2) (Set.mem_univ Y₂.ofLp.2.ofLp.2) ha hb hab
    change tempReg p lamt (a • Y₁.ofLp.1 + b • Y₂.ofLp.1) +
        spatialReg q G w lamg (a • Y₁.ofLp.2.ofLp.1 + b • Y₂.ofLp.2.ofLp.1) +
        sparseGroupReg lam1 lam2 (a • Y₁.ofLp.2.ofLp.2 + b • Y₂.ofLp.2.ofLp.2) ≤
      a * (tempReg p lamt Y₁.ofLp.1 + spatialReg q G w lamg Y₁.ofLp.2.ofLp.1 +
        sparseGroupReg lam1 lam2 Y₁.ofLp.2.ofLp.2) +
      b * (tempReg p lamt Y₂.ofLp.1 + spatialReg q G w lamg Y₂.ofLp.2.ofLp.1 +
        sparseGroupReg lam1 lam2 Y₂.ofLp.2.ofLp.2)
    dsimp only [smul_eq_mul] at hW hZ hU; linarith
  have hf1_cont : Continuous f1 := by
    have hof1 : Continuous (fun Y : SlackSpace t m G ↦ Y.ofLp.1) :=
      continuous_fst.comp continuous_induced_dom
    have hof2 : Continuous (fun Y : SlackSpace t m G ↦ Y.ofLp.2.ofLp.1) :=
      continuous_fst.comp (continuous_induced_dom.comp (continuous_snd.comp continuous_induced_dom))
    have hof3 : Continuous (fun Y : SlackSpace t m G ↦ Y.ofLp.2.ofLp.2) :=
      continuous_snd.comp (continuous_induced_dom.comp (continuous_snd.comp continuous_induced_dom))
    exact (((continuous_tempReg p lamt).comp hof1).add
      ((continuous_spatialReg q G w lamg).comp hof2)).add
      ((continuous_sparseGroupReg lam1 lam2).comp hof3)
  let E := WithLp 2 (SlackSpace t m G × ℝ)
  let C : Set E :=
    ⋃ Θ : MultiTensor t s m, {p₀ : E |
      quadLoss X y Θ - quadLoss X y Θstar +
        f1 (p₀.ofLp.1 + B2 Θ) - f1 (B2 Θstar) < p₀.ofLp.2}
  have hB2_lin (a b : ℝ) (Θ₁ Θ₂ : MultiTensor t s m) :
      B2 (a • Θ₁ + b • Θ₂) = a • B2 Θ₁ + b • B2 Θ₂ := by
    apply WithLp.ofLp_injective; apply Prod.ext
    · exact (map_add (tempDiffOp t s m) _ _).trans (by rw [map_smul, map_smul]; rfl)
    · apply WithLp.ofLp_injective; apply Prod.ext
      · exact (map_add (spatialDiffOp G t m) _ _).trans (by rw [map_smul, map_smul]; rfl)
      · rfl
  have hC_conv : Convex ℝ C := by
    intro p₁ hp₁ p₂ hp₂ a b ha hb hab
    rw [Set.mem_iUnion] at hp₁ hp₂ ⊢
    obtain ⟨Θ₁, h1⟩ := hp₁
    obtain ⟨Θ₂, h2⟩ := hp₂
    refine ⟨a • Θ₁ + b • Θ₂, ?_⟩
    have hcomb : (a • p₁ + b • p₂).ofLp.1 + B2 (a • Θ₁ + b • Θ₂) =
        a • (p₁.ofLp.1 + B2 Θ₁) + b • (p₂.ofLp.1 + B2 Θ₂) := by
      change a • p₁.ofLp.1 + b • p₂.ofLp.1 + B2 (a • Θ₁ + b • Θ₂) =
        a • (p₁.ofLp.1 + B2 Θ₁) + b • (p₂.ofLp.1 + B2 Θ₂)
      rw [hB2_lin, smul_add, smul_add]; abel
    have h1' : quadLoss X y Θ₁ - quadLoss X y Θstar +
        f1 (p₁.ofLp.1 + B2 Θ₁) - f1 (B2 Θstar) < p₁.ofLp.2 := h1
    have h2' : quadLoss X y Θ₂ - quadLoss X y Θstar +
        f1 (p₂.ofLp.1 + B2 Θ₂) - f1 (B2 Θstar) < p₂.ofLp.2 := h2
    change quadLoss X y (a • Θ₁ + b • Θ₂) - quadLoss X y Θstar +
      f1 ((a • p₁ + b • p₂).ofLp.1 + B2 (a • Θ₁ + b • Θ₂)) - f1 (B2 Θstar) <
      (a • p₁ + b • p₂).ofLp.2
    rw [hcomb]
    have hl := (convexOn_quadLoss X y).2 (Set.mem_univ Θ₁) (Set.mem_univ Θ₂) ha hb hab
    have hf := hf1_conv.2 (Set.mem_univ (p₁.ofLp.1 + B2 Θ₁))
      (Set.mem_univ (p₂.ofLp.1 + B2 Θ₂)) ha hb hab
    simp only [smul_eq_mul] at hl hf
    have hconst : a * (quadLoss X y Θstar + f1 (B2 Θstar)) +
        b * (quadLoss X y Θstar + f1 (B2 Θstar)) =
        quadLoss X y Θstar + f1 (B2 Θstar) := by rw [← add_mul, hab, one_mul]
    have hrhs : (a • p₁ + b • p₂).ofLp.2 = a * p₁.ofLp.2 + b * p₂.ofLp.2 := rfl
    rw [hrhs]
    by_cases ha0 : 0 < a
    · have hm1 := mul_lt_mul_of_pos_left h1' ha0
      have hm2 := mul_le_mul_of_nonneg_left h2'.le hb
      linarith
    · have hb0 : 0 < b := by linarith
      have hm1 := mul_le_mul_of_nonneg_left h1'.le ha
      have hm2 := mul_lt_mul_of_pos_left h2' hb0
      linarith
  have : IsTopologicalAddGroup E := isTopologicalAddGroup_withLp2Prod
  have : ContinuousSMul ℝ E := continuousSMul_withLp2Prod
  have hC_open : IsOpen C := by
    refine isOpen_iUnion fun Θ ↦ isOpen_lt ?_ (continuous_snd.comp continuous_induced_dom)
    have hshift : Continuous (fun p₀ : E ↦ p₀.ofLp.1 + B2 Θ) := by
      have hadd_c : Continuous (fun u : SlackSpace t m G ↦ u + B2 Θ) :=
        Metric.continuous_iff.mpr fun u ε hε ↦ ⟨ε, hε, fun v hv ↦ by
          simpa [dist_eq_norm] using hv⟩
      exact hadd_c.comp (continuous_fst.comp continuous_induced_dom)
    have hcomp : Continuous (fun p₀ : E ↦ f1 (p₀.ofLp.1 + B2 Θ)) := hf1_cont.comp hshift
    exact ((continuous_const (y := quadLoss X y Θ - quadLoss X y Θstar)).add hcomp).sub
      (continuous_const (y := f1 (B2 Θstar)))
  have h0_notMem : (0 : E) ∉ C := by
    rw [Set.mem_iUnion]; rintro ⟨Θ, hlt⟩
    have hlt' : quadLoss X y Θ - quadLoss X y Θstar + f1 (B2 Θ) - f1 (B2 Θstar) < 0 := by
      simpa using hlt
    have hm : multiGgflObj p q G w X y lam1 lam2 lamt lamg Θstar ≤
        multiGgflObj p q G w X y lam1 lam2 lamt lamg Θ := hmin (Set.mem_univ Θ)
    rw [← multiGgflReforUnconsObj_eq_multiGgflObj, ← multiGgflReforUnconsObj_eq_multiGgflObj] at hm
    dsimp only [multiGgflReforUnconsObj_def, f1, B2, mkSlack] at hm hlt'
    linarith
  obtain ⟨f, hC_gt⟩ := geometric_hahn_banach_point_open hC_conv hC_open h0_notMem
  have h01_mem : WithLp.toLp 2 ((0 : SlackSpace t m G), (1 : ℝ)) ∈ C := by
    rw [Set.mem_iUnion]; refine ⟨Θstar, ?_⟩
    change quadLoss X y Θstar - quadLoss X y Θstar +
      f1 (0 + B2 Θstar) - f1 (B2 Θstar) < 1
    rw [zero_add]; norm_num
  let α : ℝ := f (WithLp.toLp 2 ((0 : SlackSpace t m G), (1 : ℝ)))
  have hα_pos : 0 < α := by simpa [α] using hC_gt _ h01_mem
  let φLM : SlackSpace t m G →ₗ[ℝ] ℝ :=
    { toFun := fun u ↦ f (WithLp.toLp 2 (u, (0 : ℝ)))
      map_add' := fun u₁ u₂ ↦ by
        have hadd : WithLp.toLp 2 (u₁ + u₂, (0 : ℝ)) =
            WithLp.toLp 2 (u₁, (0 : ℝ)) + WithLp.toLp 2 (u₂, (0 : ℝ)) := by
          apply WithLp.ofLp_injective; ext <;> simp
        rw [hadd, map_add]
      map_smul' := fun c u ↦ by
        have hsmul : WithLp.toLp 2 (c • u, (0 : ℝ)) =
            c • WithLp.toLp 2 (u, (0 : ℝ)) := by
          apply WithLp.ofLp_injective; ext <;> simp
        rw [hsmul, map_smul]; rfl }
  obtain ⟨Cf, hCf_pos, hCf_bound⟩ := f.bound
  let φ : StrongDual ℝ (SlackSpace t m G) :=
    φLM.mkContinuous Cf fun u ↦ by
      have hnorm : ‖WithLp.toLp 2 (u, (0 : ℝ))‖ = ‖u‖ := by
        have hsq : ‖WithLp.toLp 2 (u, (0 : ℝ))‖ ^ 2 = ‖u‖ ^ 2 := by
          rw [WithLp.prod_norm_sq_eq_of_L2]; simp
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
      calc ‖φLM u‖ = ‖f (WithLp.toLp 2 (u, (0 : ℝ)))‖ := rfl
        _ ≤ Cf * ‖WithLp.toLp 2 (u, (0 : ℝ))‖ := hCf_bound _
        _ = Cf * ‖u‖ := by rw [hnorm]
  have hf_split (u : SlackSpace t m G) (r : ℝ) :
      f (WithLp.toLp 2 (u, r)) = φ u + r * α := by
    have hdecomp : WithLp.toLp 2 (u, r) = WithLp.toLp 2 (u, (0 : ℝ)) +
        r • WithLp.toLp 2 ((0 : SlackSpace t m G), (1 : ℝ)) := by
      apply WithLp.ofLp_injective; ext <;> simp
    rw [hdecomp, map_add, map_smul, smul_eq_mul]; rfl
  let μstar : SlackSpace t m G :=
    -((1 / α) • (InnerProductSpace.toDual ℝ (SlackSpace t m G)).symm φ)
  have hkey (Θ : MultiTensor t s m) (u : SlackSpace t m G) :
      0 ≤ -⟪μstar, u⟫_ℝ + quadLoss X y Θ - quadLoss X y Θstar +
        f1 (u + B2 Θ) - f1 (B2 Θstar) := by
    have hμ_inner : -⟪μstar, u⟫_ℝ = (1 / α) * φ u := by
      have h_inner : ⟪μstar, u⟫_ℝ = -((1 / α) * φ u) := by
        dsimp only [μstar]
        rw [inner_neg_left, real_inner_smul_left, InnerProductSpace.toDual_symm_apply]
        rfl
      rw [h_inner, neg_neg]
    have hlim : Tendsto (fun ε : ℝ ↦ φ u + α * (quadLoss X y Θ - quadLoss X y Θstar +
        f1 (u + B2 Θ) - f1 (B2 Θstar) + ε)) (nhdsWithin 0 (Set.Ioi 0))
        (𝓝 (φ u + α * (quadLoss X y Θ - quadLoss X y Θstar +
          f1 (u + B2 Θ) - f1 (B2 Θstar) + 0))) := by
      have hc : Continuous (fun ε : ℝ ↦ φ u + α * (quadLoss X y Θ - quadLoss X y Θstar +
          f1 (u + B2 Θ) - f1 (B2 Θstar) + ε)) := by fun_prop
      have hcw : ContinuousAt (fun ε : ℝ ↦ φ u + α * (quadLoss X y Θ - quadLoss X y Θstar +
          f1 (u + B2 Θ) - f1 (B2 Θstar) + ε)) 0 := hc.continuousAt
      exact hcw.tendsto.mono_left nhdsWithin_le_nhds
    have hev : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
        0 ≤ φ u + α * (quadLoss X y Θ - quadLoss X y Θstar +
          f1 (u + B2 Θ) - f1 (B2 Θstar) + ε) := by
      refine eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) ↦ ?_
      have hmem : WithLp.toLp 2 (u, quadLoss X y Θ - quadLoss X y Θstar +
          f1 (u + B2 Θ) - f1 (B2 Θstar) + ε) ∈ C := by
        rw [Set.mem_iUnion]; refine ⟨Θ, ?_⟩
        change quadLoss X y Θ - quadLoss X y Θstar + f1 (u + B2 Θ) - f1 (B2 Θstar) <
          quadLoss X y Θ - quadLoss X y Θstar + f1 (u + B2 Θ) - f1 (B2 Θstar) + ε
        linarith
      have hgt : 0 < f (WithLp.toLp 2 (u, quadLoss X y Θ - quadLoss X y Θstar +
          f1 (u + B2 Θ) - f1 (B2 Θstar) + ε)) := by
        simpa using hC_gt _ hmem
      rw [hf_split] at hgt; nlinarith
    have hnonneg : 0 ≤ φ u + α * (quadLoss X y Θ - quadLoss X y Θstar +
        f1 (u + B2 Θ) - f1 (B2 Θstar)) := by
      simpa using ge_of_tendsto hlim hev
    rw [hμ_inner]
    have hdiv := mul_nonneg (inv_nonneg.mpr hα_pos.le) hnonneg
    have hcalc : α⁻¹ * (φ u + α * (quadLoss X y Θ - quadLoss X y Θstar +
        f1 (u + B2 Θ) - f1 (B2 Θstar))) =
        1 / α * φ u + quadLoss X y Θ - quadLoss X y Θstar +
          f1 (u + B2 Θ) - f1 (B2 Θstar) := by
      field_simp [hα_pos.ne']; ring
    linarith
  let Hstar : HPRState t m G := mkHPRState Θstar (tempDiffOp t s m Θstar)
    (spatialDiffOp G t m Θstar) Θstar μstar.ofLp.1 μstar.ofLp.2.ofLp.1 μstar.ofLp.2.ofLp.2
  refine ⟨Hstar, ?_, ?_, ?_, ?_, sub_self _, sub_self _, sub_self _⟩
  · have hmin_Θ : IsMinOn (fun Θ : MultiTensor t s m ↦
        quadLoss X y Θ + ⟪μstar, B2 Θ - B2 Θstar⟫_ℝ) Set.univ Θstar := by
      intro Θ _; dsimp only; simp only [sub_self, inner_zero_right, add_zero]
      have hk := hkey Θ (B2 Θstar - B2 Θ)
      have hadd_cancel : (B2 Θstar - B2 Θ) + B2 Θ = B2 Θstar := sub_add_cancel _ _
      have hinner_neg : -⟪μstar, B2 Θstar - B2 Θ⟫_ℝ = ⟪μstar, B2 Θ - B2 Θstar⟫_ℝ := by
        rw [← inner_neg_right, neg_sub]
      rw [hadd_cancel, hinner_neg, add_sub_cancel_right] at hk
      have hcomm : ⟪μstar, B2 Θ - B2 Θstar⟫_ℝ + quadLoss X y Θ - quadLoss X y Θstar =
          (quadLoss X y Θ + ⟪μstar, B2 Θ - B2 Θstar⟫_ℝ) - quadLoss X y Θstar := by ring
      rw [hcomm] at hk
      exact sub_nonneg.mp hk
    let gstar : MultiTensor t s m :=
      (tempDiffOp t s m).adjoint μstar.ofLp.1 +
        (spatialDiffOp G t m).adjoint μstar.ofLp.2.ofLp.1 + μstar.ofLp.2.ofLp.2
    have hinner_eq (Θ : MultiTensor t s m) :
        ⟪μstar, B2 Θ - B2 Θstar⟫_ℝ = ⟪gstar, Θ - Θstar⟫_ℝ := by
      have hBsub : B2 Θ - B2 Θstar = B2 (Θ - Θstar) := by
        have h := hB2_lin 1 (-1) Θ Θstar
        have h1 : (1 : ℝ) • Θ + (-1 : ℝ) • Θstar = Θ - Θstar := by
          rw [one_smul, neg_one_smul, ← sub_eq_add_neg]
        have h2 : (1 : ℝ) • B2 Θ + (-1 : ℝ) • B2 Θstar = B2 Θ - B2 Θstar := by
          rw [one_smul, neg_one_smul, ← sub_eq_add_neg]
        rw [h1, h2] at h
        exact h.symm
      rw [hBsub]
      have h1 : ⟪μstar, B2 (Θ - Θstar)⟫_ℝ =
          ⟪μstar.ofLp.1, tempDiffOp t s m (Θ - Θstar)⟫_ℝ +
          (⟪μstar.ofLp.2.ofLp.1, spatialDiffOp G t m (Θ - Θstar)⟫_ℝ +
            ⟪μstar.ofLp.2.ofLp.2, Θ - Θstar⟫_ℝ) := by
        dsimp only [B2, mkSlack]
        rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]
      have h2 : ⟪μstar.ofLp.1, tempDiffOp t s m (Θ - Θstar)⟫_ℝ =
          ⟪(tempDiffOp t s m).adjoint μstar.ofLp.1, Θ - Θstar⟫_ℝ :=
        (ContinuousLinearMap.adjoint_inner_left (tempDiffOp t s m) (Θ - Θstar)
          μstar.ofLp.1).symm
      have h3 : ⟪μstar.ofLp.2.ofLp.1, spatialDiffOp G t m (Θ - Θstar)⟫_ℝ =
          ⟪(spatialDiffOp G t m).adjoint μstar.ofLp.2.ofLp.1, Θ - Θstar⟫_ℝ :=
        (ContinuousLinearMap.adjoint_inner_left (spatialDiffOp G t m) (Θ - Θstar)
          μstar.ofLp.2.ofLp.1).symm
      have h4 : ⟪gstar, Θ - Θstar⟫_ℝ =
          ⟪(tempDiffOp t s m).adjoint μstar.ofLp.1, Θ - Θstar⟫_ℝ +
          ⟪(spatialDiffOp G t m).adjoint μstar.ofLp.2.ofLp.1, Θ - Θstar⟫_ℝ +
          ⟪μstar.ofLp.2.ofLp.2, Θ - Θstar⟫_ℝ := by
        dsimp only [gstar]; rw [inner_add_left, inner_add_left]
      linarith
    have hg_grad : HasGradientAt (fun Θ : MultiTensor t s m ↦
        ⟪μstar, B2 Θ - B2 Θstar⟫_ℝ) gstar Θstar := by
      have hfn : (fun Θ : MultiTensor t s m ↦ ⟪μstar, B2 Θ - B2 Θstar⟫_ℝ) =
          fun Θ ↦ ⟪gstar, Θ - Θstar⟫_ℝ := funext hinner_eq
      rw [hfn]
      exact hasGradientAt_inner_sub gstar Θstar
    have hsum : HasGradientAt (fun Θ : MultiTensor t s m ↦
        quadLoss X y Θ + ⟪μstar, B2 Θ - B2 Θstar⟫_ℝ)
        (gradQuadLoss X y Θstar + gstar) Θstar :=
      hasGradientAt_add_fn (hasGradientAt_quadLoss X y Θstar) hg_grad
    have hmin_loc : IsLocalMin (fun Θ : MultiTensor t s m ↦
        quadLoss X y Θ + ⟪μstar, B2 Θ - B2 Θstar⟫_ℝ) Θstar :=
      hmin_Θ.isLocalMin Filter.univ_mem
    have hfd0 := IsLocalMin.hasFDerivAt_eq_zero hmin_loc hsum.hasFDerivAt
    have hzero : gradQuadLoss X y Θstar + gstar = 0 :=
      (InnerProductSpace.toDual ℝ (MultiTensor t s m)).injective
        (by simpa only [map_zero] using hfd0)
    dsimp only [Hstar, mkHPRState, gstar] at hzero ⊢
    have hmk_eq : mkSlack μstar.ofLp.1 μstar.ofLp.2.ofLp.1 μstar.ofLp.2.ofLp.2 = μstar := rfl
    rw [hmk_eq]
    rw [← add_assoc, ← add_assoc] at hzero
    exact hzero
  · intro W'
    have hk := hkey Θstar (mkSlack (W' - tempDiffOp t s m Θstar) 0 0)
    have hinner_eq : ⟪μstar, mkSlack (W' - tempDiffOp t s m Θstar)
        (0 : MultiTensor t (Fintype.card (SpatialEdge G)) m) (0 : MultiTensor t s m)⟫_ℝ =
        ⟪μstar.ofLp.1, W' - tempDiffOp t s m Θstar⟫_ℝ := by
      change ⟪μstar.ofLp.1, W' - tempDiffOp t s m Θstar⟫_ℝ +
          (⟪μstar.ofLp.2.ofLp.1, 0⟫_ℝ + ⟪μstar.ofLp.2.ofLp.2, 0⟫_ℝ) =
        ⟪μstar.ofLp.1, W' - tempDiffOp t s m Θstar⟫_ℝ
      simp
    have hf_eq : f1 (mkSlack (W' - tempDiffOp t s m Θstar)
        (0 : MultiTensor t (Fintype.card (SpatialEdge G)) m) (0 : MultiTensor t s m) +
        B2 Θstar) =
        tempReg p lamt W' + spatialReg q G w lamg (spatialDiffOp G t m Θstar) +
          sparseGroupReg lam1 lam2 Θstar := by
      have hadd : mkSlack (W' - tempDiffOp t s m Θstar)
          (0 : MultiTensor t (Fintype.card (SpatialEdge G)) m) (0 : MultiTensor t s m) +
          B2 Θstar = mkSlack W' (spatialDiffOp G t m Θstar) Θstar := by
        apply WithLp.ofLp_injective; apply Prod.ext
        · change W' - tempDiffOp t s m Θstar + tempDiffOp t s m Θstar = W'; abel
        · apply WithLp.ofLp_injective; apply Prod.ext
          · change 0 + spatialDiffOp G t m Θstar = spatialDiffOp G t m Θstar; exact zero_add _
          · change 0 + Θstar = Θstar; exact zero_add _
      rw [hadd]; rfl
    rw [hinner_eq, hf_eq] at hk
    dsimp [Hstar, mkHPRState, mkSlack, f1, B2] at hk ⊢; linarith
  · intro Z'
    have hk := hkey Θstar (mkSlack 0 (Z' - spatialDiffOp G t m Θstar) 0)
    have hinner_eq : ⟪μstar, mkSlack (0 : MultiTensor (t - 1) s m)
        (Z' - spatialDiffOp G t m Θstar) (0 : MultiTensor t s m)⟫_ℝ =
        ⟪μstar.ofLp.2.ofLp.1, Z' - spatialDiffOp G t m Θstar⟫_ℝ := by
      change ⟪μstar.ofLp.1, 0⟫_ℝ +
          (⟪μstar.ofLp.2.ofLp.1, Z' - spatialDiffOp G t m Θstar⟫_ℝ +
            ⟪μstar.ofLp.2.ofLp.2, 0⟫_ℝ) =
        ⟪μstar.ofLp.2.ofLp.1, Z' - spatialDiffOp G t m Θstar⟫_ℝ
      simp
    have hf_eq : f1 (mkSlack (0 : MultiTensor (t - 1) s m)
        (Z' - spatialDiffOp G t m Θstar) (0 : MultiTensor t s m) + B2 Θstar) =
        tempReg p lamt (tempDiffOp t s m Θstar) + spatialReg q G w lamg Z' +
          sparseGroupReg lam1 lam2 Θstar := by
      have hadd : mkSlack (0 : MultiTensor (t - 1) s m)
          (Z' - spatialDiffOp G t m Θstar) (0 : MultiTensor t s m) + B2 Θstar =
          mkSlack (tempDiffOp t s m Θstar) Z' Θstar := by
        apply WithLp.ofLp_injective; apply Prod.ext
        · change 0 + tempDiffOp t s m Θstar = tempDiffOp t s m Θstar; exact zero_add _
        · apply WithLp.ofLp_injective; apply Prod.ext
          · change Z' - spatialDiffOp G t m Θstar + spatialDiffOp G t m Θstar = Z'; abel
          · change 0 + Θstar = Θstar; exact zero_add _
      rw [hadd]; rfl
    rw [hinner_eq, hf_eq] at hk
    dsimp [Hstar, mkHPRState, mkSlack, f1, B2] at hk ⊢; linarith
  · intro U'
    have hk := hkey Θstar (mkSlack 0 0 (U' - Θstar))
    have hinner_eq : ⟪μstar, mkSlack (0 : MultiTensor (t - 1) s m)
        (0 : MultiTensor t (Fintype.card (SpatialEdge G)) m) (U' - Θstar)⟫_ℝ =
        ⟪μstar.ofLp.2.ofLp.2, U' - Θstar⟫_ℝ := by
      change ⟪μstar.ofLp.1, 0⟫_ℝ +
          (⟪μstar.ofLp.2.ofLp.1, 0⟫_ℝ + ⟪μstar.ofLp.2.ofLp.2, U' - Θstar⟫_ℝ) =
        ⟪μstar.ofLp.2.ofLp.2, U' - Θstar⟫_ℝ
      simp
    have hf_eq : f1 (mkSlack (0 : MultiTensor (t - 1) s m)
        (0 : MultiTensor t (Fintype.card (SpatialEdge G)) m) (U' - Θstar) + B2 Θstar) =
        tempReg p lamt (tempDiffOp t s m Θstar) +
          spatialReg q G w lamg (spatialDiffOp G t m Θstar) +
          sparseGroupReg lam1 lam2 U' := by
      have hadd : mkSlack (0 : MultiTensor (t - 1) s m)
          (0 : MultiTensor t (Fintype.card (SpatialEdge G)) m) (U' - Θstar) + B2 Θstar =
          mkSlack (tempDiffOp t s m Θstar) (spatialDiffOp G t m Θstar) U' := by
        apply WithLp.ofLp_injective; apply Prod.ext
        · change 0 + tempDiffOp t s m Θstar = tempDiffOp t s m Θstar; exact zero_add _
        · apply WithLp.ofLp_injective; apply Prod.ext
          · change 0 + spatialDiffOp G t m Θstar = spatialDiffOp G t m Θstar; exact zero_add _
          · change U' - Θstar + Θstar = U'; abel
      rw [hadd]; rfl
    rw [hinner_eq, hf_eq] at hk
    dsimp [Hstar, mkHPRState, mkSlack, f1, B2] at hk ⊢; linarith

end Papers.arxiv_2602_14480
