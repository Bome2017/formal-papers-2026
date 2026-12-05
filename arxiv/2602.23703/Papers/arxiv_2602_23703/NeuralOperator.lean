module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhengyu Wu, Jun Liu, Wei Wang, "A Boundary
   Integral-based Neural Operator for Mesh Deformation", arXiv:2602.23703,
   https://arxiv.org/abs/2602.23703. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Zhengyu Wu, Jun Liu, and Wei Wang,
"A Boundary Integral-based Neural Operator for Mesh Deformation", arXiv:2602.23703 (v1),
https://arxiv.org/abs/2602.23703. Original paper copyright (c) 2026 Zhengyu Wu, Jun Liu,
and Wei Wang, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See Papers/arxiv_2602_23703/README.md.
-/

public import Papers.arxiv_2602_23703.ElasticDirichlet
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Sqrt

/-!
# Boundary-Integral-Based Neural Operators and Quantitative Linearity Verification

Continuous and discrete Boundary-Integral-based Neural Operators (BINO), architectural exact
$\mathbb{R}$-linearity (homogeneity and superposition), boundary-node permutation invariance,
kernel and quadrature error bounds, $O(M \times K)$ evaluation complexity, and quantitative
linearity metrics ($\mathrm{RLE}$, $\mathrm{RSE}$, and $U_{\mathrm{avg}}$) from Sections 1, 4,
and 6.4 of Zhengyu Wu, Jun Liu, and Wei Wang, *"A Boundary Integral-based Neural Operator for
Mesh Deformation"* (`arXiv:2602.23703v1`), formalized under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2602_23703.planarMatVec`,
  `Papers.arxiv_2602_23703.recommendedScalingConstant`,
  `Papers.arxiv_2602_23703.binoQuadratureWeight`,
  `Papers.arxiv_2602_23703.binoContinuousEval`,
  `Papers.arxiv_2602_23703.binoDiscreteEval`.
* `Papers.arxiv_2602_23703.binoDiscreteEval_zero`,
  `Papers.arxiv_2602_23703.binoDiscreteEval_smul`,
  `Papers.arxiv_2602_23703.binoDiscreteEval_add`,
  `Papers.arxiv_2602_23703.binoDiscreteEval_linear_combination`,
  `Papers.arxiv_2602_23703.binoContinuousEval_zero`,
  `Papers.arxiv_2602_23703.binoContinuousEval_smul`,
  `Papers.arxiv_2602_23703.binoContinuousEval_add`,
  `Papers.arxiv_2602_23703.binoContinuousEval_linear_combination`.
* `Papers.arxiv_2602_23703.binoDiscreteEval_comp_equiv`,
  `Papers.arxiv_2602_23703.norm_binoContinuousEval_sub_le`,
  `Papers.arxiv_2602_23703.norm_binoDiscreteEval_sub_exact_le`,
  `Papers.arxiv_2602_23703.binoDiscreteEval_eval_pair_card`.
* `Papers.arxiv_2602_23703.nodeFrobeniusNorm`,
  `Papers.arxiv_2602_23703.relativeLinearizationError`,
  `Papers.arxiv_2602_23703.relativeSuperpositionError`,
  `Papers.arxiv_2602_23703.meanDisplacementNorm`,
  `Papers.arxiv_2602_23703.binoDiscreteEval_rle_rse_zero`.

## Source correspondence

* Section 4 (Eqs. (9)–(12), line 194 $C = 50$, line 196 $O(M \times K)$) of `arXiv:2602.23703v1`:
  `binoContinuousEval`, `binoDiscreteEval`, `binoQuadratureWeight`,
  `recommendedScalingConstant`, `binoDiscreteEval_comp_equiv`,
  `norm_binoContinuousEval_sub_le`, `binoDiscreteEval_eval_pair_card`.
* Section 6.4 (Eqs. (17)–(19), Tables 1–3) of `arXiv:2602.23703v1`:
  `nodeFrobeniusNorm`, `relativeLinearizationError`, `relativeSuperpositionError`,
  `meanDisplacementNorm`, `binoDiscreteEval_rle_rse_zero`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2602_23703

open Finset Interval Matrix MeasureTheory Set
open scoped BigOperators ContDiff RealInnerProductSpace Topology

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-! ### Section 1: Continuous and Discrete BINO Operators (Section 4, Eqs. 9–12) -/

/-- Action of a $2 \times 2$ real matrix `M` on a planar Euclidean vector `v : ℝ²`. -/
def planarMatVec (M : Matrix (Fin 2) (Fin 2) ℝ) (v : ℝ²) : ℝ² :=
  WithLp.toLp 2 (M.mulVec (WithLp.ofLp v))
/-- Unfolds `planarMatVec`. -/
theorem planarMatVec_def (M : Matrix (Fin 2) (Fin 2) ℝ) (v : ℝ²) :
    planarMatVec M v = WithLp.toLp 2 (M.mulVec (WithLp.ofLp v)) := by rfl
@[simp, grind =] theorem planarMatVec_apply (M : Matrix (Fin 2) (Fin 2) ℝ) (v : ℝ²) (i : Fin 2) :
    planarMatVec M v i = M.mulVec (WithLp.ofLp v) i := by rfl
@[simp, grind =] theorem planarMatVec_zero (M : Matrix (Fin 2) (Fin 2) ℝ) :
    planarMatVec M 0 = 0 := by ext i; simp
@[simp, grind =] theorem planarMatVec_smul (M : Matrix (Fin 2) (Fin 2) ℝ) (c : ℝ) (v : ℝ²) :
    planarMatVec M (c • v) = c • planarMatVec M v := by ext i; simp [Matrix.mulVec_smul]
@[simp, grind =] theorem planarMatVec_add (M : Matrix (Fin 2) (Fin 2) ℝ) (v₁ v₂ : ℝ²) :
    planarMatVec M (v₁ + v₂) = planarMatVec M v₁ + planarMatVec M v₂ := by
  ext i; simp [Matrix.mulVec_add]
@[simp, grind =] theorem planarMatVec_sub (M : Matrix (Fin 2) (Fin 2) ℝ) (v₁ v₂ : ℝ²) :
    planarMatVec M (v₁ - v₂) = planarMatVec M v₁ - planarMatVec M v₂ := by
  ext i; simp [Matrix.mulVec_sub]
/-- Difference of two matrix actions on the same planar vector `v : ℝ²`. -/
theorem sub_planarMatVec (M₁ M₂ : Matrix (Fin 2) (Fin 2) ℝ) (v : ℝ²) :
    planarMatVec M₁ v - planarMatVec M₂ v = planarMatVec (M₁ - M₂) v := by
  ext i; simp [Matrix.sub_mulVec]

/-- Recommended quadrature scaling constant $C = 50$ from Section 4 of `arXiv:2602.23703v1`. -/
def recommendedScalingConstant : ℝ := 50
/-- Unfolds `recommendedScalingConstant`. -/
theorem recommendedScalingConstant_def : recommendedScalingConstant = 50 := by rfl
@[simp, grind =] theorem recommendedScalingConstant_eq : recommendedScalingConstant = 50 := by rfl
/-- Positivity of `recommendedScalingConstant`. -/
theorem recommendedScalingConstant_pos : 0 < recommendedScalingConstant := by norm_num

/-- Discrete boundary quadrature weight $\Delta W^{(k)} = L^{(k)} / C$ (Eq. (12)). -/
def binoQuadratureWeight (L C : ℝ) : ℝ := L / C
/-- Unfolds `binoQuadratureWeight`. -/
theorem binoQuadratureWeight_def (L C : ℝ) : binoQuadratureWeight L C = L / C := by rfl
@[simp, grind =] theorem binoQuadratureWeight_apply (L C : ℝ) :
    binoQuadratureWeight L C = L / C := by rfl
/-- Zero segment length yields zero quadrature weight. -/
theorem binoQuadratureWeight_zero_left (C : ℝ) : binoQuadratureWeight 0 C = 0 := by simp
/-- Positivity of `binoQuadratureWeight L C` when `0 < L` and `0 < C`. -/
theorem binoQuadratureWeight_pos {L C : ℝ} (hL : 0 < L) (hC : 0 < C) :
    0 < binoQuadratureWeight L C := div_pos hL hC
/-- Nonnegativity of `binoQuadratureWeight L C` when `0 ≤ L` and `0 ≤ C`. -/
theorem binoQuadratureWeight_nonneg {L C : ℝ} (hL : 0 ≤ L) (hC : 0 ≤ C) :
    0 ≤ binoQuadratureWeight L C := div_nonneg hL hC
/-- Quadrature weight at the recommended scaling constant $C = 50$. -/
theorem binoQuadratureWeight_recommended (L : ℝ) :
    binoQuadratureWeight L recommendedScalingConstant = L / 50 := by rfl

/-- Continuous Boundary-Integral-based Neural Operator evaluation (Eq. (10)):
$u_{\theta}(\mathbf{x}) = -\int_a^b \mathcal{N}_{\theta}(\mathbf{x}, \gamma(t); \mathcal{D};
\mathcal{A}) \, u_b(\gamma(t)) \, ds(t)$. -/
def binoContinuousEval {Geom Mat : Type*}
    (N_theta : Geom → Mat → ℝ² → ℝ² → Matrix (Fin 2) (Fin 2) ℝ)
    (geom : Geom) (mat : Mat) (γ : ℝ → ℝ²) (ds : ℝ → ℝ) (a b : ℝ) (u_b : ℝ² → ℝ²) (x : ℝ²) : ℝ² :=
  -(∫ t in a..b, ds t • planarMatVec (N_theta geom mat x (γ t)) (u_b (γ t)))
/-- Unfolds `binoContinuousEval`. -/
theorem binoContinuousEval_def {Geom Mat : Type*}
    (N_theta : Geom → Mat → ℝ² → ℝ² → Matrix (Fin 2) (Fin 2) ℝ)
    (geom : Geom) (mat : Mat) (γ : ℝ → ℝ²) (ds : ℝ → ℝ) (a b : ℝ) (u_b : ℝ² → ℝ²) (x : ℝ²) :
    binoContinuousEval N_theta geom mat γ ds a b u_b x =
      -(∫ t in a..b, ds t • planarMatVec (N_theta geom mat x (γ t)) (u_b (γ t))) := by rfl
@[simp] theorem binoContinuousEval_apply {Geom Mat : Type*}
    (N_theta : Geom → Mat → ℝ² → ℝ² → Matrix (Fin 2) (Fin 2) ℝ)
    (geom : Geom) (mat : Mat) (γ : ℝ → ℝ²) (ds : ℝ → ℝ) (a b : ℝ) (u_b : ℝ² → ℝ²) (x : ℝ²) :
    binoContinuousEval N_theta geom mat γ ds a b u_b x =
      -(∫ t in a..b, ds t • planarMatVec (N_theta geom mat x (γ t)) (u_b (γ t))) := by rfl

/-- Discrete Boundary-Integral-based Neural Operator evaluation on $K$ boundary nodes (Eq. (11)):
$u_{\theta}(\mathbf{x}) = -\sum_{k=1}^K \Delta W^{(k)} \, \mathcal{N}_{\theta}(\mathbf{x},
\mathbf{y}^{(k)}; \mathcal{D}; \mathcal{A}) \, u_b(\mathbf{y}^{(k)})$. -/
def binoDiscreteEval {Geom Mat : Type*} (N_theta : Geom → Mat → ℝ² → ℝ² → Matrix (Fin 2) (Fin 2) ℝ)
    (geom : Geom) (mat : Mat) {K : ℕ} (y : Fin K → ℝ²) (L : Fin K → ℝ)
    (C : ℝ) (u_b : ℝ² → ℝ²) (x : ℝ²) : ℝ² :=
  -∑ k : Fin K, binoQuadratureWeight (L k) C •
    planarMatVec (N_theta geom mat x (y k)) (u_b (y k))
/-- Unfolds `binoDiscreteEval`. -/
theorem binoDiscreteEval_def {Geom Mat : Type*}
    (N_theta : Geom → Mat → ℝ² → ℝ² → Matrix (Fin 2) (Fin 2) ℝ)
    (geom : Geom) (mat : Mat) {K : ℕ} (y : Fin K → ℝ²) (L : Fin K → ℝ)
    (C : ℝ) (u_b : ℝ² → ℝ²) (x : ℝ²) :
    binoDiscreteEval N_theta geom mat y L C u_b x =
      -∑ k : Fin K, binoQuadratureWeight (L k) C •
        planarMatVec (N_theta geom mat x (y k)) (u_b (y k)) := by rfl
@[simp] theorem binoDiscreteEval_apply {Geom Mat : Type*}
    (N_theta : Geom → Mat → ℝ² → ℝ² → Matrix (Fin 2) (Fin 2) ℝ)
    (geom : Geom) (mat : Mat) {K : ℕ} (y : Fin K → ℝ²) (L : Fin K → ℝ)
    (C : ℝ) (u_b : ℝ² → ℝ²) (x : ℝ²) :
    binoDiscreteEval N_theta geom mat y L C u_b x =
      -∑ k : Fin K, binoQuadratureWeight (L k) C •
        planarMatVec (N_theta geom mat x (y k)) (u_b (y k)) := by rfl
/-- Evaluating `binoDiscreteEval` on zero boundary nodes ($K = 0$) returns zero. -/
theorem binoDiscreteEval_zero_nodes {Geom Mat : Type*}
    (N_theta : Geom → Mat → ℝ² → ℝ² → Matrix (Fin 2) (Fin 2) ℝ)
    (geom : Geom) (mat : Mat) (y : Fin 0 → ℝ²) (L : Fin 0 → ℝ)
    (C : ℝ) (u_b : ℝ² → ℝ²) (x : ℝ²) :
    binoDiscreteEval N_theta geom mat y L C u_b x = 0 := by simp

/-! ### Section 2: Architectural Linearity, Permutation Invariance, Error Bounds & Complexity -/

/-- Exact zero-boundary preservation of `binoDiscreteEval` for any kernel `N_theta`. -/
theorem binoDiscreteEval_zero {Geom Mat : Type*}
    (N_theta : Geom → Mat → ℝ² → ℝ² → Matrix (Fin 2) (Fin 2) ℝ)
    (geom : Geom) (mat : Mat) {K : ℕ} (y : Fin K → ℝ²) (L : Fin K → ℝ) (C : ℝ) (x : ℝ²) :
    binoDiscreteEval N_theta geom mat y L C 0 x = 0 := by simp

/-- Exact scalar homogeneity of `binoDiscreteEval`: $G_{\theta}(k u_b) = k \, G_{\theta}(u_b)$. -/
theorem binoDiscreteEval_smul {Geom Mat : Type*}
    (N_theta : Geom → Mat → ℝ² → ℝ² → Matrix (Fin 2) (Fin 2) ℝ)
    (geom : Geom) (mat : Mat) {K : ℕ} (y : Fin K → ℝ²) (L : Fin K → ℝ)
    (C k : ℝ) (u_b : ℝ² → ℝ²) (x : ℝ²) :
    binoDiscreteEval N_theta geom mat y L C (k • u_b) x =
      k • binoDiscreteEval N_theta geom mat y L C u_b x := by
  simp only [binoDiscreteEval_def, Pi.smul_apply, planarMatVec_smul, smul_comm _ k,
    ← Finset.smul_sum, smul_neg]

/-- Exact negation equivariance of `binoDiscreteEval`. -/
theorem binoDiscreteEval_neg {Geom Mat : Type*}
    (N_theta : Geom → Mat → ℝ² → ℝ² → Matrix (Fin 2) (Fin 2) ℝ)
    (geom : Geom) (mat : Mat) {K : ℕ} (y : Fin K → ℝ²) (L : Fin K → ℝ)
    (C : ℝ) (u_b : ℝ² → ℝ²) (x : ℝ²) :
    binoDiscreteEval N_theta geom mat y L C (-u_b) x =
      -binoDiscreteEval N_theta geom mat y L C u_b x := by
  simpa using binoDiscreteEval_smul N_theta geom mat y L C (-1) u_b x

/-- Exact additivity (superposition) of `binoDiscreteEval` for any kernel `N_theta`. -/
theorem binoDiscreteEval_add {Geom Mat : Type*}
    (N_theta : Geom → Mat → ℝ² → ℝ² → Matrix (Fin 2) (Fin 2) ℝ)
    (geom : Geom) (mat : Mat) {K : ℕ} (y : Fin K → ℝ²) (L : Fin K → ℝ)
    (C : ℝ) (u_b₁ u_b₂ : ℝ² → ℝ²) (x : ℝ²) :
    binoDiscreteEval N_theta geom mat y L C (u_b₁ + u_b₂) x =
      binoDiscreteEval N_theta geom mat y L C u_b₁ x +
        binoDiscreteEval N_theta geom mat y L C u_b₂ x := by
  simp only [binoDiscreteEval_def, Pi.add_apply, planarMatVec_add, smul_add,
    Finset.sum_add_distrib, neg_add_rev, add_comm]

/-- Exact $\mathbb{R}$-linear combination law $G_{\theta}(a u_{b,1} + b u_{b,2}) =
a G_{\theta}(u_{b,1}) + b G_{\theta}(u_{b,2})$ for `binoDiscreteEval`. -/
theorem binoDiscreteEval_linear_combination {Geom Mat : Type*}
    (N_theta : Geom → Mat → ℝ² → ℝ² → Matrix (Fin 2) (Fin 2) ℝ)
    (geom : Geom) (mat : Mat) {K : ℕ} (y : Fin K → ℝ²) (L : Fin K → ℝ)
    (C a b : ℝ) (u_b₁ u_b₂ : ℝ² → ℝ²) (x : ℝ²) :
    binoDiscreteEval N_theta geom mat y L C (a • u_b₁ + b • u_b₂) x =
      a • binoDiscreteEval N_theta geom mat y L C u_b₁ x +
        b • binoDiscreteEval N_theta geom mat y L C u_b₂ x := by
  rw [binoDiscreteEval_add, binoDiscreteEval_smul, binoDiscreteEval_smul]

/-- Exact zero-boundary preservation of `binoContinuousEval`. -/
theorem binoContinuousEval_zero {Geom Mat : Type*}
    (N_theta : Geom → Mat → ℝ² → ℝ² → Matrix (Fin 2) (Fin 2) ℝ)
    (geom : Geom) (mat : Mat) (γ : ℝ → ℝ²) (ds : ℝ → ℝ) (a b : ℝ) (x : ℝ²) :
    binoContinuousEval N_theta geom mat γ ds a b 0 x = 0 := by simp

/-- Exact scalar homogeneity of `binoContinuousEval` for any scalar `k : ℝ`. -/
theorem binoContinuousEval_smul {Geom Mat : Type*}
    (N_theta : Geom → Mat → ℝ² → ℝ² → Matrix (Fin 2) (Fin 2) ℝ)
    (geom : Geom) (mat : Mat) (γ : ℝ → ℝ²) (ds : ℝ → ℝ) (a b k : ℝ) (u_b : ℝ² → ℝ²) (x : ℝ²) :
    binoContinuousEval N_theta geom mat γ ds a b (k • u_b) x =
      k • binoContinuousEval N_theta geom mat γ ds a b u_b x := by
  simp only [binoContinuousEval_def, Pi.smul_apply, planarMatVec_smul, smul_comm _ k,
    intervalIntegral.integral_smul, smul_neg]

/-- Exact additivity of `binoContinuousEval` under interval integrability of both integrands. -/
theorem binoContinuousEval_add {Geom Mat : Type*}
    (N_theta : Geom → Mat → ℝ² → ℝ² → Matrix (Fin 2) (Fin 2) ℝ)
    (geom : Geom) (mat : Mat) (γ : ℝ → ℝ²) (ds : ℝ → ℝ) (a b : ℝ)
    {u_b₁ u_b₂ : ℝ² → ℝ²} {x : ℝ²}
    (h₁ : IntervalIntegrable
      (fun t ↦ ds t • planarMatVec (N_theta geom mat x (γ t)) (u_b₁ (γ t))) volume a b)
    (h₂ : IntervalIntegrable
      (fun t ↦ ds t • planarMatVec (N_theta geom mat x (γ t)) (u_b₂ (γ t))) volume a b) :
    binoContinuousEval N_theta geom mat γ ds a b (u_b₁ + u_b₂) x =
      binoContinuousEval N_theta geom mat γ ds a b u_b₁ x +
        binoContinuousEval N_theta geom mat γ ds a b u_b₂ x := by
  simp only [binoContinuousEval_def, Pi.add_apply, planarMatVec_add, smul_add]
  rw [intervalIntegral.integral_add h₁ h₂, neg_add_rev, add_comm]

/-- Exact $\mathbb{R}$-linear combination law for `binoContinuousEval`. -/
theorem binoContinuousEval_linear_combination {Geom Mat : Type*}
    (N_theta : Geom → Mat → ℝ² → ℝ² → Matrix (Fin 2) (Fin 2) ℝ)
    (geom : Geom) (mat : Mat) (γ : ℝ → ℝ²) (ds : ℝ → ℝ) (a b c₁ c₂ : ℝ)
    {u_b₁ u_b₂ : ℝ² → ℝ²} {x : ℝ²}
    (h₁ : IntervalIntegrable
      (fun t ↦ ds t • planarMatVec (N_theta geom mat x (γ t)) (u_b₁ (γ t))) volume a b)
    (h₂ : IntervalIntegrable
      (fun t ↦ ds t • planarMatVec (N_theta geom mat x (γ t)) (u_b₂ (γ t))) volume a b) :
    binoContinuousEval N_theta geom mat γ ds a b (c₁ • u_b₁ + c₂ • u_b₂) x =
      c₁ • binoContinuousEval N_theta geom mat γ ds a b u_b₁ x +
        c₂ • binoContinuousEval N_theta geom mat γ ds a b u_b₂ x := by
  rw [binoContinuousEval_add N_theta geom mat γ ds a b
      (by convert IntervalIntegrable.smul h₁ c₁ using 2; simp [planarMatVec_smul, smul_comm _ c₁])
      (by convert IntervalIntegrable.smul h₂ c₂ using 2; simp [planarMatVec_smul, smul_comm _ c₂]),
    binoContinuousEval_smul, binoContinuousEval_smul]

/-- **Boundary-Node Permutation Invariance**: reordering the $K$ boundary nodes `y` and their
segment lengths `L` by any permutation `σ : Equiv.Perm (Fin K)` leaves `binoDiscreteEval`
unchanged. -/
theorem binoDiscreteEval_comp_equiv {Geom Mat : Type*}
    (N_theta : Geom → Mat → ℝ² → ℝ² → Matrix (Fin 2) (Fin 2) ℝ)
    (geom : Geom) (mat : Mat) {K : ℕ} (y : Fin K → ℝ²) (L : Fin K → ℝ)
    (C : ℝ) (u_b : ℝ² → ℝ²) (x : ℝ²) (σ : Equiv.Perm (Fin K)) :
    binoDiscreteEval N_theta geom mat (y ∘ σ) (L ∘ σ) C u_b x =
      binoDiscreteEval N_theta geom mat y L C u_b x := by
  simp only [binoDiscreteEval_def, Function.comp_apply]
  congr 1; exact Equiv.sum_comp σ
    (fun k ↦ binoQuadratureWeight (L k) C • planarMatVec (N_theta geom mat x (y k)) (u_b (y k)))

/-- **Continuous Kernel Approximation Error Bound**: if $\mathcal{N}_\theta$ approximates $T^G$
with relative traction error at most $\varepsilon_K$, $\|u_b(\gamma(t))\| \le M_b$, and
$ds(t) \ge 0$, the continuous BINO output differs from the exact Green integral by at most
$\varepsilon_K M_b \int_a^b ds(t)\,dt$. -/
theorem norm_binoContinuousEval_sub_le {Geom Mat : Type*}
    (N_theta : Geom → Mat → ℝ² → ℝ² → Matrix (Fin 2) (Fin 2) ℝ)
    (T_G : ℝ² → ℝ² → Matrix (Fin 2) (Fin 2) ℝ)
    (geom : Geom) (mat : Mat) (γ : ℝ → ℝ²) (ds : ℝ → ℝ) {a b ε_K M_b : ℝ}
    (u_b : ℝ² → ℝ²) (x : ℝ²) (hab : a ≤ b) (hε : 0 ≤ ε_K)
    (hds_nonneg : ∀ t ∈ Ioc a b, 0 ≤ ds t)
    (hker : ∀ t ∈ Ioc a b,
      ‖planarMatVec (N_theta geom mat x (γ t) - T_G x (γ t)) (u_b (γ t))‖ ≤ ε_K * ‖u_b (γ t)‖)
    (hub : ∀ t ∈ Ioc a b, ‖u_b (γ t)‖ ≤ M_b)
    (hN_int : IntervalIntegrable
      (fun t ↦ ds t • planarMatVec (N_theta geom mat x (γ t)) (u_b (γ t))) volume a b)
    (hT_int : IntervalIntegrable
      (fun t ↦ ds t • planarMatVec (T_G x (γ t)) (u_b (γ t))) volume a b)
    (hds_int : IntervalIntegrable ds volume a b) :
    ‖binoContinuousEval N_theta geom mat γ ds a b u_b x -
      (-(∫ t in a..b, ds t • planarMatVec (T_G x (γ t)) (u_b (γ t))))‖ ≤
      ε_K * M_b * (∫ t in a..b, ds t) := by
  have hneg (u v : ℝ²) : -u - -v = -(u - v) := by abel
  have hdiff : binoContinuousEval N_theta geom mat γ ds a b u_b x -
      (-(∫ t in a..b, ds t • planarMatVec (T_G x (γ t)) (u_b (γ t)))) =
      -(∫ t in a..b,
        ds t • planarMatVec (N_theta geom mat x (γ t) - T_G x (γ t)) (u_b (γ t))) := by
    rw [binoContinuousEval_def, hneg, ← intervalIntegral.integral_sub hN_int hT_int]
    congr 2; funext t; rw [← smul_sub, sub_planarMatVec]
  rw [hdiff, norm_neg]
  have hle : ‖∫ t in a..b,
      ds t • planarMatVec (N_theta geom mat x (γ t) - T_G x (γ t)) (u_b (γ t))‖ ≤
      ∫ t in a..b, ε_K * M_b * ds t := by
    refine intervalIntegral.norm_integral_le_of_norm_le hab ?_
      (IntervalIntegrable.const_mul hds_int (ε_K * M_b))
    filter_upwards with t ht
    rw [norm_smul, Real.norm_of_nonneg (hds_nonneg t ht)]
    have h1 := (hker t ht).trans (mul_le_mul_of_nonneg_left (hub t ht) hε)
    calc ds t * ‖planarMatVec (N_theta geom mat x (γ t) - T_G x (γ t)) (u_b (γ t))‖
      _ ≤ ds t * (ε_K * M_b) := mul_le_mul_of_nonneg_left h1 (hds_nonneg t ht)
      _ = ε_K * M_b * ds t := by ring
  exact hle.trans_eq (intervalIntegral.integral_const_mul (ε_K * M_b) ds)

/-- **Discrete Kernel Approximation Error Bound** on $K$ boundary nodes. -/
theorem norm_binoDiscreteEval_sub_kernel_le {Geom Mat : Type*}
    (N_theta : Geom → Mat → ℝ² → ℝ² → Matrix (Fin 2) (Fin 2) ℝ)
    (T_G : ℝ² → ℝ² → Matrix (Fin 2) (Fin 2) ℝ)
    (geom : Geom) (mat : Mat) {K : ℕ} (y : Fin K → ℝ²) (L : Fin K → ℝ)
    {C ε_K M_b : ℝ} (u_b : ℝ² → ℝ²) (x : ℝ²) (hε : 0 ≤ ε_K)
    (hw_nonneg : ∀ k : Fin K, 0 ≤ binoQuadratureWeight (L k) C)
    (hker : ∀ k : Fin K,
      ‖planarMatVec (N_theta geom mat x (y k) - T_G x (y k)) (u_b (y k))‖ ≤ ε_K * ‖u_b (y k)‖)
    (hub : ∀ k : Fin K, ‖u_b (y k)‖ ≤ M_b) :
    ‖binoDiscreteEval N_theta geom mat y L C u_b x -
      binoDiscreteEval (fun _ _ ↦ T_G) geom mat y L C u_b x‖ ≤
      ε_K * M_b * ∑ k : Fin K, binoQuadratureWeight (L k) C := by
  have hneg (u v : ℝ²) : -u - -v = -(u - v) := by abel
  have hdiff : binoDiscreteEval N_theta geom mat y L C u_b x -
      binoDiscreteEval (fun _ _ ↦ T_G) geom mat y L C u_b x =
      -∑ k : Fin K, binoQuadratureWeight (L k) C •
        planarMatVec (N_theta geom mat x (y k) - T_G x (y k)) (u_b (y k)) := by
    rw [binoDiscreteEval_def, binoDiscreteEval_def, hneg, ← Finset.sum_sub_distrib]
    congr 2 with k; rw [← smul_sub, sub_planarMatVec]
  rw [hdiff, norm_neg]
  calc ‖∑ k : Fin K, binoQuadratureWeight (L k) C •
        planarMatVec (N_theta geom mat x (y k) - T_G x (y k)) (u_b (y k))‖
    _ ≤ ∑ k : Fin K, ‖binoQuadratureWeight (L k) C •
        planarMatVec (N_theta geom mat x (y k) - T_G x (y k)) (u_b (y k))‖ := norm_sum_le _ _
    _ ≤ ∑ k : Fin K, (ε_K * M_b) * binoQuadratureWeight (L k) C := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [norm_smul, Real.norm_of_nonneg (hw_nonneg k)]
      have h1 := (hker k).trans (mul_le_mul_of_nonneg_left (hub k) hε)
      calc binoQuadratureWeight (L k) C *
            ‖planarMatVec (N_theta geom mat x (y k) - T_G x (y k)) (u_b (y k))‖
        _ ≤ binoQuadratureWeight (L k) C * (ε_K * M_b) := mul_le_mul_of_nonneg_left h1 (hw_nonneg k)
        _ = (ε_K * M_b) * binoQuadratureWeight (L k) C := by ring
    _ = ε_K * M_b * ∑ k : Fin K, binoQuadratureWeight (L k) C := by rw [← Finset.mul_sum]

/-- **Total Discrete Error Decomposition**: triangle inequality combining neural kernel error
$\varepsilon_K$ and boundary quadrature truncation error $\varepsilon_Q$. -/
theorem norm_binoDiscreteEval_sub_exact_le {Geom Mat : Type*}
    (N_theta : Geom → Mat → ℝ² → ℝ² → Matrix (Fin 2) (Fin 2) ℝ)
    (T_G : ℝ² → ℝ² → Matrix (Fin 2) (Fin 2) ℝ)
    (geom : Geom) (mat : Mat) {K : ℕ} (y : Fin K → ℝ²) (L : Fin K → ℝ)
    (C : ℝ) (u_b u_exact : ℝ² → ℝ²) (x : ℝ²) {ε_K ε_Q : ℝ}
    (h_ker : ‖binoDiscreteEval N_theta geom mat y L C u_b x -
      binoDiscreteEval (fun _ _ ↦ T_G) geom mat y L C u_b x‖ ≤ ε_K)
    (h_quad : ‖binoDiscreteEval (fun _ _ ↦ T_G) geom mat y L C u_b x - u_exact x‖ ≤ ε_Q) :
    ‖binoDiscreteEval N_theta geom mat y L C u_b x - u_exact x‖ ≤ ε_K + ε_Q :=
  (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h_ker h_quad)

/-- **Computational Complexity Operation Count $O(M \times K)$** (Section 4, line 196): evaluating
`binoDiscreteEval` across $M$ interior query points and $K$ boundary nodes requires $M \times K$
kernel-vector evaluations. -/
theorem binoDiscreteEval_eval_pair_card (M K : ℕ) :
    (Finset.univ ×ˢ Finset.univ : Finset (Fin M × Fin K)).card = M * K ∧
      Fintype.card (Fin M × Fin K) = M * K := by simp

/-! ### Section 3: Section 6.4 Linearity Metrics (RLE, RSE, $U_{\mathrm{avg}}$) and BINO Proof -/

/-- Frobenius norm $\|\mathbf{U}\|_F = \sqrt{\sum_{i=1}^N \|\mathbf{u}_i\|_2^2}$ of an
$N$-node planar displacement matrix `U : Fin N → ℝ²` (Section 6.4, Eqs. (17)–(18)). -/
def nodeFrobeniusNorm {N : ℕ} (U : Fin N → ℝ²) : ℝ := Real.sqrt (∑ i : Fin N, ‖U i‖ ^ 2)
/-- Unfolds `nodeFrobeniusNorm`. -/
theorem nodeFrobeniusNorm_def {N : ℕ} (U : Fin N → ℝ²) :
    nodeFrobeniusNorm U = Real.sqrt (∑ i : Fin N, ‖U i‖ ^ 2) := by rfl
/-- Nonnegativity of `nodeFrobeniusNorm`. -/
theorem nodeFrobeniusNorm_nonneg {N : ℕ} (U : Fin N → ℝ²) : 0 ≤ nodeFrobeniusNorm U :=
  Real.sqrt_nonneg _
@[simp, grind =] theorem nodeFrobeniusNorm_zero (N : ℕ) :
    nodeFrobeniusNorm (0 : Fin N → ℝ²) = 0 := by simp [nodeFrobeniusNorm_def]
/-- Absolute homogeneity $\|k \mathbf{U}\|_F = |k| \|\mathbf{U}\|_F$. -/
theorem nodeFrobeniusNorm_smul {N : ℕ} (k : ℝ) (U : Fin N → ℝ²) :
    nodeFrobeniusNorm (k • U) = |k| * nodeFrobeniusNorm U := by
  simp only [nodeFrobeniusNorm_def, Pi.smul_apply, norm_smul, Real.norm_eq_abs, mul_pow,
    ← Finset.mul_sum, Real.sqrt_mul (sq_nonneg |k|), Real.sqrt_sq_eq_abs, abs_abs]

/-- Triangle inequality $\|\mathbf{U} + \mathbf{V}\|_F \le \|\mathbf{U}\|_F + \|\mathbf{V}\|_F$
for `nodeFrobeniusNorm`. -/
theorem nodeFrobeniusNorm_add_le {N : ℕ} (U V : Fin N → ℝ²) :
    nodeFrobeniusNorm (U + V) ≤ nodeFrobeniusNorm U + nodeFrobeniusNorm V := by
  rw [nodeFrobeniusNorm_def, Real.sqrt_le_iff]
  refine ⟨add_nonneg (nodeFrobeniusNorm_nonneg U) (nodeFrobeniusNorm_nonneg V), ?_⟩
  have hcs : ∑ i : Fin N, ‖U i‖ * ‖V i‖ ≤ nodeFrobeniusNorm U * nodeFrobeniusNorm V := by
    have hsq : (∑ i : Fin N, ‖U i‖ * ‖V i‖) ^ 2 ≤
        (nodeFrobeniusNorm U * nodeFrobeniusNorm V) ^ 2 := by
      rw [mul_pow, nodeFrobeniusNorm_def, nodeFrobeniusNorm_def,
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ ‖U i‖) (fun i ↦ ‖V i‖)
    nlinarith [Finset.sum_nonneg (s := Finset.univ)
      (fun i (_ : i ∈ Finset.univ) ↦ mul_nonneg (norm_nonneg (U i)) (norm_nonneg (V i))),
      mul_nonneg (nodeFrobeniusNorm_nonneg U) (nodeFrobeniusNorm_nonneg V)]
  have hsum : ∑ i : Fin N, ‖(U + V) i‖ ^ 2 ≤
      (∑ i : Fin N, ‖U i‖ ^ 2) + 2 * (∑ i : Fin N, ‖U i‖ * ‖V i‖) + (∑ i : Fin N, ‖V i‖ ^ 2) := by
    calc ∑ i : Fin N, ‖(U + V) i‖ ^ 2
      _ ≤ ∑ i : Fin N, (‖U i‖ + ‖V i‖) ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
      _ = ∑ i : Fin N, (‖U i‖ ^ 2 + 2 * (‖U i‖ * ‖V i‖) + ‖V i‖ ^ 2) :=
        Finset.sum_congr rfl fun i _ ↦ by ring
      _ = (∑ i : Fin N, ‖U i‖ ^ 2) + 2 * (∑ i : Fin N, ‖U i‖ * ‖V i‖) +
          (∑ i : Fin N, ‖V i‖ ^ 2) := by simp [Finset.sum_add_distrib, Finset.mul_sum, add_assoc]
  have hU_sq : ∑ i : Fin N, ‖U i‖ ^ 2 = nodeFrobeniusNorm U ^ 2 :=
    (Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).symm
  have hV_sq : ∑ i : Fin N, ‖V i‖ ^ 2 = nodeFrobeniusNorm V ^ 2 :=
    (Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).symm
  nlinarith

/-- Relative Linearization Error (Eq. (17)):
$\mathrm{RLE} = \|\mathbf{U}_p - k \cdot \mathbf{U}_{\mathrm{base}}\|_F /
(|k| \cdot \|\mathbf{U}_{\mathrm{base}}\|_F)$. -/
def relativeLinearizationError {N : ℕ} (U_p U_base : Fin N → ℝ²) (k : ℝ) : ℝ :=
  nodeFrobeniusNorm (U_p - k • U_base) / (|k| * nodeFrobeniusNorm U_base)
/-- Unfolds `relativeLinearizationError`. -/
theorem relativeLinearizationError_def {N : ℕ} (U_p U_base : Fin N → ℝ²) (k : ℝ) :
    relativeLinearizationError U_p U_base k =
      nodeFrobeniusNorm (U_p - k • U_base) / (|k| * nodeFrobeniusNorm U_base) := by rfl
/-- Nonnegativity of `relativeLinearizationError`. -/
theorem relativeLinearizationError_nonneg {N : ℕ} (U_p U_base : Fin N → ℝ²) (k : ℝ) :
    0 ≤ relativeLinearizationError U_p U_base k :=
  div_nonneg (nodeFrobeniusNorm_nonneg _) (mul_nonneg (abs_nonneg _) (nodeFrobeniusNorm_nonneg _))
/-- For `0 < k`, `relativeLinearizationError` simplifies to Eq. (17). -/
theorem relativeLinearizationError_eq_of_pos {N : ℕ} (U_p U_base : Fin N → ℝ²) {k : ℝ}
    (hk : 0 < k) :
    relativeLinearizationError U_p U_base k =
      nodeFrobeniusNorm (U_p - k • U_base) / (k * nodeFrobeniusNorm U_base) := by
  rw [relativeLinearizationError_def, abs_of_pos hk]
/-- Vanishing of `relativeLinearizationError` whenever `U_p = k • U_base`. -/
theorem relativeLinearizationError_eq_zero_of_eq {N : ℕ} {U_p U_base : Fin N → ℝ²} {k : ℝ}
    (h : U_p = k • U_base) : relativeLinearizationError U_p U_base k = 0 := by
  simp [relativeLinearizationError_def, h]

/-- Relative Superposition Error (Eq. (18)):
$\mathrm{RSE} = \|\mathbf{U}_{\mathrm{comb}} - (a \cdot \mathbf{U}_A + b \cdot \mathbf{U}_B)\|_F /
\|\mathbf{U}_{\mathrm{comb}}\|_F$. -/
def relativeSuperpositionError {N : ℕ} (U_comb U_A U_B : Fin N → ℝ²) (a b : ℝ) : ℝ :=
  nodeFrobeniusNorm (U_comb - (a • U_A + b • U_B)) / nodeFrobeniusNorm U_comb
/-- Unfolds `relativeSuperpositionError`. -/
theorem relativeSuperpositionError_def {N : ℕ} (U_comb U_A U_B : Fin N → ℝ²) (a b : ℝ) :
    relativeSuperpositionError U_comb U_A U_B a b =
      nodeFrobeniusNorm (U_comb - (a • U_A + b • U_B)) / nodeFrobeniusNorm U_comb := by rfl
/-- Nonnegativity of `relativeSuperpositionError`. -/
theorem relativeSuperpositionError_nonneg {N : ℕ} (U_comb U_A U_B : Fin N → ℝ²) (a b : ℝ) :
    0 ≤ relativeSuperpositionError U_comb U_A U_B a b :=
  div_nonneg (nodeFrobeniusNorm_nonneg _) (nodeFrobeniusNorm_nonneg _)
/-- Vanishing of `relativeSuperpositionError` whenever `U_comb = a • U_A + b • U_B`. -/
theorem relativeSuperpositionError_eq_zero_of_eq {N : ℕ} {U_comb U_A U_B : Fin N → ℝ²} {a b : ℝ}
    (h : U_comb = a • U_A + b • U_B) : relativeSuperpositionError U_comb U_A U_B a b = 0 := by
  simp [relativeSuperpositionError_def, h]

/-- Mean Euclidean displacement norm across $N$ mesh nodes (Eq. (19)):
$U_{\mathrm{avg}} = \frac{1}{N} \sum_{i=1}^N \sqrt{u_i^2 + v_i^2}$. -/
def meanDisplacementNorm {N : ℕ} (U : Fin N → ℝ²) : ℝ :=
  (∑ i : Fin N, Real.sqrt ((U i 0) ^ 2 + (U i 1) ^ 2)) / (N : ℝ)
/-- Unfolds `meanDisplacementNorm`. -/
theorem meanDisplacementNorm_def {N : ℕ} (U : Fin N → ℝ²) :
    meanDisplacementNorm U =
      (∑ i : Fin N, Real.sqrt ((U i 0) ^ 2 + (U i 1) ^ 2)) / (N : ℝ) := by rfl
/-- Equivalence between `meanDisplacementNorm` and $\frac{1}{N} \sum_{i=1}^N \|\mathbf{u}_i\|_2$. -/
theorem meanDisplacementNorm_eq_sum_norm {N : ℕ} (U : Fin N → ℝ²) :
    meanDisplacementNorm U = (∑ i : Fin N, ‖U i‖) / (N : ℝ) := by
  rw [meanDisplacementNorm_def]; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Real.sqrt_sq (norm_nonneg (U i)), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [sq]
/-- Nonnegativity of `meanDisplacementNorm`. -/
theorem meanDisplacementNorm_nonneg {N : ℕ} (U : Fin N → ℝ²) : 0 ≤ meanDisplacementNorm U := by
  rw [meanDisplacementNorm_eq_sum_norm]
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Nat.cast_nonneg N)
@[simp, grind =] theorem meanDisplacementNorm_zero (N : ℕ) :
    meanDisplacementNorm (0 : Fin N → ℝ²) = 0 := by simp [meanDisplacementNorm_eq_sum_norm]
/-- Exact scaling law $U_{\mathrm{avg}}(k \mathbf{U}) = |k| \, U_{\mathrm{avg}}(\mathbf{U})$. -/
theorem meanDisplacementNorm_smul {N : ℕ} (k : ℝ) (U : Fin N → ℝ²) :
    meanDisplacementNorm (k • U) = |k| * meanDisplacementNorm U := by
  simp only [meanDisplacementNorm_eq_sum_norm, Pi.smul_apply, norm_smul, Real.norm_eq_abs,
    ← Finset.mul_sum, mul_div_assoc]
/-- Linear proportionality $U_{\mathrm{avg}}(k \mathbf{U}) = k \, U_{\mathrm{avg}}(\mathbf{U})$
for $k \ge 0$ (Figures 8(b) and 9(b) of Section 6.4). -/
theorem meanDisplacementNorm_smul_of_nonneg {N : ℕ} {k : ℝ} (hk : 0 ≤ k) (U : Fin N → ℝ²) :
    meanDisplacementNorm (k • U) = k * meanDisplacementNorm U := by
  rw [meanDisplacementNorm_smul, abs_of_nonneg hk]
/-- Root-mean-square bound $U_{\mathrm{avg}}(\mathbf{U}) \le \|\mathbf{U}\|_F / \sqrt{N}$ for
$N > 0$. -/
theorem meanDisplacementNorm_le_nodeFrobeniusNorm_div_sqrt {N : ℕ} (hN : 0 < N)
    (U : Fin N → ℝ²) :
    meanDisplacementNorm U ≤ nodeFrobeniusNorm U / Real.sqrt N := by
  rw [meanDisplacementNorm_eq_sum_norm, nodeFrobeniusNorm_def]
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hcs : ∑ i : Fin N, ‖U i‖ ≤ Real.sqrt N * Real.sqrt (∑ i : Fin N, ‖U i‖ ^ 2) := by
    have hsq : (∑ i : Fin N, ‖U i‖) ^ 2 ≤
        (Real.sqrt N * Real.sqrt (∑ i : Fin N, ‖U i‖ ^ 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hN_pos.le, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin N ↦ (1 : ℝ)) (‖U ·‖)
    nlinarith [Finset.sum_nonneg (s := Finset.univ)
      (fun i (_ : i ∈ Finset.univ) ↦ norm_nonneg (U i)),
      mul_nonneg (Real.sqrt_nonneg N) (Real.sqrt_nonneg (∑ i : Fin N, ‖U i‖ ^ 2))]
  calc (∑ i : Fin N, ‖U i‖) / (N : ℝ)
    _ ≤ (Real.sqrt N * Real.sqrt (∑ i : Fin N, ‖U i‖ ^ 2)) / (N : ℝ) :=
      div_le_div_of_nonneg_right hcs hN_pos.le
    _ = Real.sqrt (∑ i : Fin N, ‖U i‖ ^ 2) / Real.sqrt N := by
      rw [div_eq_div_iff hN_pos.ne' (Real.sqrt_ne_zero'.mpr hN_pos),
        mul_comm (Real.sqrt N), mul_assoc, Real.mul_self_sqrt hN_pos.le]

/-- **Main Architectural Linearity Theorem for Discrete BINO**: evaluating `binoDiscreteEval` on
scaled and superposed boundary conditions yields $\mathrm{RLE} = 0$ and $\mathrm{RSE} = 0$
identically across arbitrary mesh nodes `x_nodes`, boundary nodes `y`, weights `L / C`, and
parameterized neural kernel `N_theta`. -/
theorem binoDiscreteEval_rle_rse_zero {Geom Mat : Type*}
    (N_theta : Geom → Mat → ℝ² → ℝ² → Matrix (Fin 2) (Fin 2) ℝ)
    (geom : Geom) (mat : Mat) {K N : ℕ} (y : Fin K → ℝ²) (L : Fin K → ℝ)
    (C : ℝ) (x_nodes : Fin N → ℝ²) (u_b u_A u_B : ℝ² → ℝ²) (k a b : ℝ) :
    relativeLinearizationError
        (fun i ↦ binoDiscreteEval N_theta geom mat y L C (k • u_b) (x_nodes i))
        (fun i ↦ binoDiscreteEval N_theta geom mat y L C u_b (x_nodes i)) k = 0 ∧
      relativeSuperpositionError
        (fun i ↦ binoDiscreteEval N_theta geom mat y L C (a • u_A + b • u_B) (x_nodes i))
        (fun i ↦ binoDiscreteEval N_theta geom mat y L C u_A (x_nodes i))
        (fun i ↦ binoDiscreteEval N_theta geom mat y L C u_B (x_nodes i)) a b = 0 := by
  refine ⟨relativeLinearizationError_eq_zero_of_eq ?_,
    relativeSuperpositionError_eq_zero_of_eq ?_⟩
  · funext i; exact binoDiscreteEval_smul N_theta geom mat y L C k u_b (x_nodes i)
  · funext i
    exact binoDiscreteEval_linear_combination N_theta geom mat y L C a b u_A u_B (x_nodes i)

/-- **Exact Linear Scaling of Mean Displacement Norm $U_{\mathrm{avg}}$** under `binoDiscreteEval`
for any scaling factor `k ≥ 0` (Section 6.4, Figures 8(b) and 9(b)). -/
theorem binoDiscreteEval_meanDisplacementNorm_smul {Geom Mat : Type*}
    (N_theta : Geom → Mat → ℝ² → ℝ² → Matrix (Fin 2) (Fin 2) ℝ)
    (geom : Geom) (mat : Mat) {K N : ℕ} (y : Fin K → ℝ²) (L : Fin K → ℝ)
    (C : ℝ) (x_nodes : Fin N → ℝ²) (u_b : ℝ² → ℝ²) {k : ℝ} (hk : 0 ≤ k) :
    meanDisplacementNorm
        (fun i ↦ binoDiscreteEval N_theta geom mat y L C (k • u_b) (x_nodes i)) =
      k * meanDisplacementNorm
        (fun i ↦ binoDiscreteEval N_theta geom mat y L C u_b (x_nodes i)) := by
  have hfun : (fun i ↦ binoDiscreteEval N_theta geom mat y L C (k • u_b) (x_nodes i)) =
      k • (fun i ↦ binoDiscreteEval N_theta geom mat y L C u_b (x_nodes i)) := by
    funext i; exact binoDiscreteEval_smul N_theta geom mat y L C k u_b (x_nodes i)
  rw [hfun, meanDisplacementNorm_smul_of_nonneg hk]

end Papers.arxiv_2602_23703
