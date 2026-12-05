module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: David Krantz, Pritpal Matharu, and
Anna-Karin Tornberg, "Tolerance-driven close evaluation of the Stokes double layer potential on
axisymmetric surfaces", arXiv:2609.11778 (v1), https://arxiv.org/abs/2609.11778v1.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.Approximation.BernsteinEllipse
public import PaperLib.NumericalAnalysis.Quadrature.LagrangeInterpolation
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2609_11778.AzimuthalTSSQ
public import Papers.arxiv_2609_11778.LineErrorIndicators

/-!
# Adjoint SSQ Weights, Second Barycentric Interpolation, and Adaptive Polar Quadrature

Target-specific adjoint SSQ weight evaluation, Trefethen's second barycentric Lagrange
interpolation formula, and adaptive polar Gauss–Legendre panel quadrature in Krantz, Matharu, and
Tornberg (`arXiv:2609.11778v1`, Sections 4.3–4.4), proved under standard Lean axioms:

1. **Adjoint SSQ Weights and Second Barycentric Interpolation**: linear adjoint weight evaluation
   avoiding runtime coefficient formation, barycentric weights $\lambda_j$, Trefethen's second
   barycentric evaluator proved identically equal to `Lagrange.nodalReconstruct` (with off-node
   quotient and Chebyshev node specializations, including Chebyshev tabulation of
   `scaledFourierBasisIntegral`).
2. **Adaptive Polar Gauss–Legendre Quadrature**: affine-mapped panel Gauss–Legendre nodes, weights,
   and degree-$(2n+1)$ polynomial exactness, minimum initial refinement depth $d_{\min}$ with
   ceiling-logarithm agreement, initial resolution guarantee, and sharpness, combined polar panel
   error indicator, recursive adaptive panel bisection, length conservation, composite interval
   integral splitting, and global tolerance guarantee $\sum_m \eta(P_m) \le \epsilon$.

## Source correspondence

* `\label{ss:efficient_evaluation_azimuthal_ssq_weights}`, lines 1179–1215.
* `\label{ss:adaptiveGL}`, `\eqref{eq:adaptive_polar_rule}`, `\eqref{eq:dmin_heuristic}`,
  `\eqref{eq:polar_panel_indicator}`, lines 1216–1280.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Polynomial Interval

namespace Papers.arxiv_2609_11778

/-! ### 1. Adjoint SSQ weights and Trefethen's second barycentric interpolation formula -/

/-- Target-specific adjoint SSQ quadrature weights
$w_j^{\mathrm{adj}} = \sum_k (\mathcal{C}(e_j))_k B_k$ associated with a linear coefficient map
`coeffMap` and basis integrals `B`. -/
noncomputable def adjointSSQWeights {n : ℕ} {ι : Type*} [Fintype ι]
    (coeffMap : (Fin n → ℂ) →ₗ[ℂ] (ι → ℂ)) (B : ι → ℂ) (j : Fin n) : ℂ :=
  ∑ k : ι, coeffMap (Pi.single j 1) k * B k

theorem adjointSSQWeights_def {n : ℕ} {ι : Type*} [Fintype ι]
    (coeffMap : (Fin n → ℂ) →ₗ[ℂ] (ι → ℂ)) (B : ι → ℂ) :
    adjointSSQWeights coeffMap B = fun j ↦ ∑ k : ι, coeffMap (Pi.single j 1) k * B k := rfl

@[simp, grind =] theorem adjointSSQWeights_apply {n : ℕ} {ι : Type*} [Fintype ι]
    (coeffMap : (Fin n → ℂ) →ₗ[ℂ] (ι → ℂ)) (B : ι → ℂ) (j : Fin n) :
    adjointSSQWeights coeffMap B j = ∑ k : ι, coeffMap (Pi.single j 1) k * B k := rfl

/-- **Adjoint SSQ weight identity**: pairing `coeffMap samples` with `B` equals pairing
`adjointSSQWeights coeffMap B` directly with `samples`, avoiding explicit coefficient formation at
evaluation time. -/
theorem sum_coeffMap_mul_eq_sum_adjointSSQWeights {n : ℕ} {ι : Type*} [Fintype ι]
    (coeffMap : (Fin n → ℂ) →ₗ[ℂ] (ι → ℂ)) (B : ι → ℂ) (samples : Fin n → ℂ) :
    ∑ k : ι, coeffMap samples k * B k =
      ∑ j : Fin n, adjointSSQWeights coeffMap B j * samples j := by
  have hsamples : samples = ∑ j : Fin n, samples j • Pi.single j (1 : ℂ) := by
    ext i; simp [Pi.single_apply]
  conv_lhs => rw [hsamples, map_sum]
  simp_rw [Finset.sum_apply, LinearMap.map_smul, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [adjointSSQWeights_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Barycentric interpolation weight $\lambda_j = \bigl(\prod_{m \ne j} (\xi_j - \xi_m)\bigr)^{-1}$
for nodes `ξ : Fin (M + 1) → ℝ`. -/
noncomputable def barycentricWeight {M : ℕ} (ξ : Fin (M + 1) → ℝ) (j : Fin (M + 1)) : ℝ :=
  (∏ m ∈ Finset.univ.erase j, (ξ j - ξ m))⁻¹

theorem barycentricWeight_def {M : ℕ} (ξ : Fin (M + 1) → ℝ) :
    barycentricWeight ξ = fun j ↦ (∏ m ∈ Finset.univ.erase j, (ξ j - ξ m))⁻¹ := rfl

@[simp, grind =] theorem barycentricWeight_apply {M : ℕ} (ξ : Fin (M + 1) → ℝ) (j : Fin (M + 1)) :
    barycentricWeight ξ j = (∏ m ∈ Finset.univ.erase j, (ξ j - ξ m))⁻¹ := rfl

/-- Agreement of `barycentricWeight` with `Lagrange.nodalWeight Finset.univ ξ`. -/
theorem barycentricWeight_eq_nodalWeight {M : ℕ} (ξ : Fin (M + 1) → ℝ) (j : Fin (M + 1)) :
    barycentricWeight ξ j = Lagrange.nodalWeight Finset.univ ξ j := by
  rw [barycentricWeight_apply, Lagrange.nodalWeight_eq_eval_nodal_erase_inv, Lagrange.eval_nodal]

/-- Nonvanishing of `barycentricWeight ξ j` for pairwise distinct nodes `ξ`. -/
theorem barycentricWeight_ne_zero {M : ℕ} {ξ : Fin (M + 1) → ℝ} (hξ : Function.Injective ξ)
    (j : Fin (M + 1)) : barycentricWeight ξ j ≠ 0 := by
  rw [barycentricWeight_eq_nodalWeight]
  exact Lagrange.nodalWeight_ne_zero hξ.injOn (Finset.mem_univ j)

/-- Nonvanishing of the barycentric denominator $\sum_j \lambda_j / (t - \xi_j)$ away from nodes. -/
theorem sum_barycentricWeight_div_ne_zero {M : ℕ} {ξ : Fin (M + 1) → ℝ}
    (hξ : Function.Injective ξ) {t : ℝ} (ht : ∀ j : Fin (M + 1), t ≠ ξ j) :
    ∑ j : Fin (M + 1), barycentricWeight ξ j / (t - ξ j) ≠ 0 := by
  simpa only [barycentricWeight_eq_nodalWeight, div_eq_mul_inv] using
    Lagrange.sum_nodalWeight_mul_inv_sub_ne_zero hξ.injOn (fun j _ ↦ ht j) Finset.univ_nonempty

/-- Trefethen's second barycentric interpolation evaluator: returns `v j` when `t = ξ j`, and
otherwise evaluates
$\bigl(\sum_j \frac{\lambda_j}{t - \xi_j}\bigr)^{-1} \sum_j \frac{\lambda_j}{t - \xi_j} v_j$. -/
noncomputable def secondBarycentricEval {M : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (ξ : Fin (M + 1) → ℝ) (v : Fin (M + 1) → E) (t : ℝ) : E :=
  if h : ∃ j : Fin (M + 1), t = ξ j then v h.choose
  else
    (∑ j : Fin (M + 1), barycentricWeight ξ j / (t - ξ j))⁻¹ •
      ∑ j : Fin (M + 1), (barycentricWeight ξ j / (t - ξ j)) • v j

theorem secondBarycentricEval_def {M : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (ξ : Fin (M + 1) → ℝ) (v : Fin (M + 1) → E) (t : ℝ) :
    secondBarycentricEval ξ v t =
      if h : ∃ j : Fin (M + 1), t = ξ j then v h.choose
      else
        (∑ j : Fin (M + 1), barycentricWeight ξ j / (t - ξ j))⁻¹ •
          ∑ j : Fin (M + 1), (barycentricWeight ξ j / (t - ξ j)) • v j := rfl

/-- Exact nodal reproduction `secondBarycentricEval ξ v (ξ j) = v j` for injective nodes `ξ`. -/
theorem secondBarycentricEval_node {M : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {ξ : Fin (M + 1) → ℝ} (hξ : Function.Injective ξ) (v : Fin (M + 1) → E)
    (j : Fin (M + 1)) : secondBarycentricEval ξ v (ξ j) = v j := by
  rw [secondBarycentricEval_def]; split_ifs with h
  · exact congrArg v (hξ h.choose_spec.symm)
  · exact False.elim (h ⟨j, rfl⟩)

/-- Off-node quotient formula for scalar `secondBarycentricEval`. -/
theorem secondBarycentricEval_real_of_forall_ne {M : ℕ} (ξ : Fin (M + 1) → ℝ)
    (v : Fin (M + 1) → ℝ) {t : ℝ} (ht : ∀ j : Fin (M + 1), t ≠ ξ j) :
    secondBarycentricEval ξ v t =
      (∑ j : Fin (M + 1), (barycentricWeight ξ j / (t - ξ j)) * v j) /
        (∑ j : Fin (M + 1), barycentricWeight ξ j / (t - ξ j)) := by
  rw [secondBarycentricEval_def]; split_ifs with h
  · rcases h with ⟨j, hj⟩; exact False.elim (ht j hj)
  · simp only [smul_eq_mul, inv_mul_eq_div]

/-- **Trefethen's Second Barycentric Formula Theorem**: for any injective node family `ξ`,
`secondBarycentricEval ξ v` agrees identically with `Lagrange.nodalReconstruct ξ v` on `ℝ`. -/
theorem secondBarycentricEval_eq_nodalReconstruct {M : ℕ} {E : Type*} [AddCommMonoid E]
    [Module ℝ E] {ξ : Fin (M + 1) → ℝ} (hξ : Function.Injective ξ) (v : Fin (M + 1) → E)
    (t : ℝ) : secondBarycentricEval ξ v t = Lagrange.nodalReconstruct ξ v t := by
  rw [secondBarycentricEval_def]
  split_ifs with hex
  · conv_rhs => rw [hex.choose_spec, Lagrange.nodalReconstruct_node hξ]
  · rw [Lagrange.nodalReconstruct_apply]
    have ht : ∀ j : Fin (M + 1), t ≠ ξ j := fun j hj ↦ hex ⟨j, hj⟩
    have hbasis : ∀ j : Fin (M + 1), (Lagrange.basis Finset.univ ξ j).eval t =
        (Lagrange.nodal Finset.univ ξ).eval t * (barycentricWeight ξ j / (t - ξ j)) := fun j ↦ by
      rw [barycentricWeight_eq_nodalWeight, div_eq_mul_inv]
      exact Lagrange.eval_basis_not_at_node (Finset.mem_univ j) (ht j)
    have hsum_one : (Lagrange.nodal Finset.univ ξ).eval t *
        ∑ j : Fin (M + 1), barycentricWeight ξ j / (t - ξ j) = 1 := by
      rw [Finset.mul_sum, ← Finset.sum_congr rfl fun j _ ↦ hbasis j,
        ← Polynomial.eval_finsetSum, Lagrange.sum_basis hξ.injOn Finset.univ_nonempty,
        Polynomial.eval_one]
    have hinv : (∑ j : Fin (M + 1), barycentricWeight ξ j / (t - ξ j))⁻¹ =
        (Lagrange.nodal Finset.univ ξ).eval t := (eq_inv_of_mul_eq_one_left hsum_one).symm
    rw [hinv, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul, ← hbasis j]

/-- Off-node scalar quotient form of Trefethen's second barycentric formula equal to
`Lagrange.nodalReconstruct`. -/
theorem div_sum_barycentricWeight_eq_nodalReconstruct {M : ℕ} {ξ : Fin (M + 1) → ℝ}
    (hξ : Function.Injective ξ) (v : Fin (M + 1) → ℝ) {t : ℝ}
    (ht : ∀ j : Fin (M + 1), t ≠ ξ j) :
    (∑ j : Fin (M + 1), (barycentricWeight ξ j / (t - ξ j)) * v j) /
      (∑ j : Fin (M + 1), barycentricWeight ξ j / (t - ξ j)) =
        Lagrange.nodalReconstruct ξ v t := by
  rw [← secondBarycentricEval_real_of_forall_ne ξ v ht,
    secondBarycentricEval_eq_nodalReconstruct hξ]

/-- Specialization of `secondBarycentricEval_eq_nodalReconstruct` to Chebyshev zero nodes. -/
@[simp, grind =] theorem secondBarycentricEval_chebyshevZeroNode (M : ℕ) {E : Type*}
    [AddCommMonoid E] [Module ℝ E] (v : Fin (M + 1) → E) (t : ℝ) :
    secondBarycentricEval (Polynomial.Chebyshev.chebyshevZeroNode M) v t =
      Lagrange.nodalReconstruct (Polynomial.Chebyshev.chebyshevZeroNode M) v t :=
  secondBarycentricEval_eq_nodalReconstruct (Polynomial.Chebyshev.injective_chebyshevZeroNode M) v t

/-- Specialization of `secondBarycentricEval_eq_nodalReconstruct` to Clenshaw–Curtis nodes. -/
@[simp, grind =] theorem secondBarycentricEval_clenshawCurtisNode (M : ℕ) {E : Type*}
    [AddCommMonoid E] [Module ℝ E] (v : Fin (M + 1) → E) (t : ℝ) :
    secondBarycentricEval (Polynomial.Chebyshev.clenshawCurtisNode M) v t =
      Lagrange.nodalReconstruct (Polynomial.Chebyshev.clenshawCurtisNode M) v t :=
  secondBarycentricEval_eq_nodalReconstruct
    (Polynomial.Chebyshev.injective_clenshawCurtisNode M) v t

/-- Chebyshev zero-node barycentric interpolant mapped affinely onto any interval `[a, b]` (`a < b`)
agrees identically with `Lagrange.nodalReconstruct`. -/
theorem secondBarycentricEval_affineChebyshevZeroNode {a b : ℝ} (hab : a < b) (M : ℕ)
    {E : Type*} [AddCommMonoid E] [Module ℝ E] (f : ℝ → E) (t : ℝ) :
    let ξ : Fin (M + 1) → ℝ := fun j ↦
      (a + b + (b - a) * Polynomial.Chebyshev.chebyshevZeroNode M j) / 2
    secondBarycentricEval ξ (fun j ↦ f (ξ j)) t =
      Lagrange.nodalReconstruct ξ (fun j ↦ f (ξ j)) t := by
  intro ξ
  have hξ_inj : Function.Injective ξ := fun i j hij ↦ by
    dsimp only [ξ] at hij
    have hmul : (b - a) * Polynomial.Chebyshev.chebyshevZeroNode M i =
        (b - a) * Polynomial.Chebyshev.chebyshevZeroNode M j := by linarith
    exact Polynomial.Chebyshev.injective_chebyshevZeroNode M
      (mul_left_cancel₀ (sub_ne_zero.mpr hab.ne') hmul)
  exact secondBarycentricEval_eq_nodalReconstruct hξ_inj _ t

/-! ### 2. Adaptive polar Gauss–Legendre quadrature -/

/-- `(n + 1)`-point Gauss–Legendre node mapped affinely from `[-1, 1]` to `[a, b]`. -/
noncomputable def panelGaussLegendreNode (n : ℕ) (a b : ℝ) (j : Fin (n + 1)) : ℝ :=
  (a + b) / 2 + (b - a) / 2 * gaussLegendreIccNode n j

theorem panelGaussLegendreNode_def (n : ℕ) (a b : ℝ) :
    panelGaussLegendreNode n a b =
      fun j ↦ (a + b) / 2 + (b - a) / 2 * gaussLegendreIccNode n j := rfl

@[simp, grind =] theorem panelGaussLegendreNode_apply (n : ℕ) (a b : ℝ) (j : Fin (n + 1)) :
    panelGaussLegendreNode n a b j = (a + b) / 2 + (b - a) / 2 * gaussLegendreIccNode n j := rfl

/-- Every mapped panel Gauss–Legendre node lies strictly inside `(a, b)` when `a < b`. -/
theorem panelGaussLegendreNode_mem_Ioo (n : ℕ) {a b : ℝ} (hab : a < b) (j : Fin (n + 1)) :
    panelGaussLegendreNode n a b j ∈ Set.Ioo a b := by
  have hj := gaussLegendreIccNode_mem_Ioo n j
  rw [panelGaussLegendreNode_apply]; exact ⟨by nlinarith [hj.1], by nlinarith [hj.2]⟩

/-- `(n + 1)`-point Gauss–Legendre weight scaled to `[a, b]`. -/
noncomputable def panelGaussLegendreWeight (n : ℕ) (a b : ℝ) (j : Fin (n + 1)) : ℝ :=
  (b - a) / 2 * gaussLegendreIccWeight n j

theorem panelGaussLegendreWeight_def (n : ℕ) (a b : ℝ) :
    panelGaussLegendreWeight n a b = fun j ↦ (b - a) / 2 * gaussLegendreIccWeight n j := rfl

@[simp, grind =] theorem panelGaussLegendreWeight_apply (n : ℕ) (a b : ℝ) (j : Fin (n + 1)) :
    panelGaussLegendreWeight n a b j = (b - a) / 2 * gaussLegendreIccWeight n j := rfl

/-- The panel Gauss–Legendre weights on `[a, b]` sum to `b - a`. -/
theorem sum_panelGaussLegendreWeight (n : ℕ) (a b : ℝ) :
    ∑ j : Fin (n + 1), panelGaussLegendreWeight n a b j = b - a := by
  simp_rw [panelGaussLegendreWeight_apply, ← Finset.mul_sum]; rw [sum_gaussLegendreIccWeight]; ring

/-- `(n + 1)`-point Gauss–Legendre quadrature rule mapped to a polar panel `[a, b]`. -/
noncomputable def panelGaussLegendre (n : ℕ) (a b : ℝ) (f : ℝ → ℝ) : ℝ :=
  ∑ j : Fin (n + 1), panelGaussLegendreWeight n a b j * f (panelGaussLegendreNode n a b j)

theorem panelGaussLegendre_def (n : ℕ) (a b : ℝ) :
    panelGaussLegendre n a b = fun f ↦
      ∑ j : Fin (n + 1),
        panelGaussLegendreWeight n a b j * f (panelGaussLegendreNode n a b j) := rfl

@[simp, grind =] theorem panelGaussLegendre_apply (n : ℕ) (a b : ℝ) (f : ℝ → ℝ) :
    panelGaussLegendre n a b f =
      ∑ j : Fin (n + 1),
        panelGaussLegendreWeight n a b j * f (panelGaussLegendreNode n a b j) := rfl

/-- Agreement of `panelGaussLegendre` with `(Quadrature.gaussLegendreUnitRule n).evalInterval`. -/
theorem panelGaussLegendre_eq_evalInterval (n : ℕ) (a b : ℝ) (f : ℝ → ℝ) :
    panelGaussLegendre n a b f = (Quadrature.gaussLegendreUnitRule n).evalInterval a (b - a) f := by
  rw [panelGaussLegendre_apply, Quadrature.UnitRule.evalInterval_apply, smul_eq_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hnode : panelGaussLegendreNode n a b j =
      a + (b - a) * (Quadrature.gaussLegendreUnitRule n).nodes j := by
    rw [panelGaussLegendreNode_apply, gaussLegendreIccNode_def,
      Quadrature.gaussLegendreUnitRule_nodes]; ring
  rw [hnode, panelGaussLegendreWeight_apply, gaussLegendreIccWeight_def, smul_eq_mul]; ring

/-- **Panel Gauss–Legendre polynomial exactness**: `panelGaussLegendre n a b` integrates every
polynomial of degree at most `2 * n + 1` exactly on `a..b`. -/
theorem panelGaussLegendre_eval_poly (n : ℕ) (a b : ℝ) {p : ℝ[X]} (hp : p.natDegree ≤ 2 * n + 1) :
    panelGaussLegendre n a b (fun t ↦ p.eval t) = ∫ t in a..b, p.eval t := by
  rw [panelGaussLegendre_eq_evalInterval,
    (Quadrature.isExactOfDegree_gaussLegendreUnitRule n).evalInterval_poly a (b - a) hp,
    add_sub_cancel]

/-- Composite `(n + 1)`-point Gauss–Legendre rule summed across a list of polar panels. -/
noncomputable def compositePanelGaussLegendre (n : ℕ) (panels : List (ℝ × ℝ)) (f : ℝ → ℝ) : ℝ :=
  (panels.map fun P ↦ panelGaussLegendre n P.1 P.2 f).sum

theorem compositePanelGaussLegendre_def (n : ℕ) (panels : List (ℝ × ℝ)) (f : ℝ → ℝ) :
    compositePanelGaussLegendre n panels f =
      (panels.map fun P ↦ panelGaussLegendre n P.1 P.2 f).sum := rfl

@[simp, grind =] theorem compositePanelGaussLegendre_apply (n : ℕ) (panels : List (ℝ × ℝ))
    (f : ℝ → ℝ) :
    compositePanelGaussLegendre n panels f =
      (panels.map fun P ↦ panelGaussLegendre n P.1 P.2 f).sum := rfl

/-- Exactness of `compositePanelGaussLegendre` on polynomials of degree at most `2 * n + 1`. -/
theorem compositePanelGaussLegendre_eval_poly (n : ℕ) (panels : List (ℝ × ℝ)) {p : ℝ[X]}
    (hp : p.natDegree ≤ 2 * n + 1) :
    compositePanelGaussLegendre n panels (fun t ↦ p.eval t) =
      (panels.map fun P ↦ ∫ t in P.1..P.2, p.eval t).sum := by
  rw [compositePanelGaussLegendre_apply]; congr 1
  exact List.map_congr_left fun P _ ↦ panelGaussLegendre_eval_poly n P.1 P.2 hp

/-- Minimum initial polar refinement depth
$d_{\min} = \lceil \log_2(\lceil n_\theta / n_{\mathrm{GL}} \rceil) \rceil$. -/
def minRefinementDepth (nTheta nGL : ℕ) : ℕ :=
  Nat.clog 2 ((nTheta + nGL - 1) / nGL)

theorem minRefinementDepth_def (nTheta nGL : ℕ) :
    minRefinementDepth nTheta nGL = Nat.clog 2 ((nTheta + nGL - 1) / nGL) := rfl

@[simp, grind =] theorem minRefinementDepth_apply (nTheta nGL : ℕ) :
    minRefinementDepth nTheta nGL = Nat.clog 2 ((nTheta + nGL - 1) / nGL) := rfl

/-- Galois connection characterization of `minRefinementDepth`: for `1 ≤ nGL`,
`minRefinementDepth nTheta nGL ≤ k ↔ nTheta ≤ 2 ^ k * nGL`. -/
theorem minRefinementDepth_le_iff {nTheta nGL k : ℕ} (hnGL : 1 ≤ nGL) :
    minRefinementDepth nTheta nGL ≤ k ↔ nTheta ≤ 2 ^ k * nGL := by
  rw [minRefinementDepth_apply, Nat.clog_le_iff_le_pow (by decide : 1 < 2), ← Nat.lt_succ_iff,
    Nat.div_lt_iff_lt_mul (by omega : 0 < nGL), Nat.succ_mul]
  omega

/-- **Initial polar resolution guarantee**: for `1 ≤ nGL`,
`nTheta ≤ 2 ^ minRefinementDepth nTheta nGL * nGL`. -/
theorem le_two_pow_minRefinementDepth_mul (nTheta : ℕ) {nGL : ℕ} (hnGL : 1 ≤ nGL) :
    nTheta ≤ 2 ^ minRefinementDepth nTheta nGL * nGL :=
  (minRefinementDepth_le_iff hnGL).mp le_rfl

/-- **Sharpness / minimality of `minRefinementDepth`**: whenever `0 < minRefinementDepth nTheta nGL`
and `1 ≤ nGL`, `2 ^ (minRefinementDepth nTheta nGL - 1) * nGL < nTheta`. -/
theorem two_pow_pred_minRefinementDepth_mul_lt {nTheta nGL : ℕ}
    (hd : 0 < minRefinementDepth nTheta nGL) (hnGL : 1 ≤ nGL) :
    2 ^ (minRefinementDepth nTheta nGL - 1) * nGL < nTheta := by
  by_contra! hle
  have h := (minRefinementDepth_le_iff hnGL).mpr hle
  omega

/-- **Exact ceiling-logarithm formula for `minRefinementDepth`**: for `1 ≤ nTheta` and `1 ≤ nGL`,
`(minRefinementDepth nTheta nGL : ℤ) = max 0 ⌈Real.logb 2 (nTheta / nGL)⌉`. -/
theorem coe_minRefinementDepth_eq_max_ceil_logb {nTheta nGL : ℕ} (hnTheta : 1 ≤ nTheta)
    (hnGL : 1 ≤ nGL) :
    (minRefinementDepth nTheta nGL : ℤ) = max 0 ⌈Real.logb 2 ((nTheta : ℝ) / (nGL : ℝ))⌉ := by
  have hnTheta_pos : (0 : ℝ) < nTheta := Nat.cast_pos.mpr hnTheta
  have hnGL_pos : (0 : ℝ) < nGL := Nat.cast_pos.mpr hnGL
  have hiff : ∀ k : ℕ, max 0 ⌈Real.logb 2 ((nTheta : ℝ) / (nGL : ℝ))⌉ ≤ (k : ℤ) ↔
      minRefinementDepth nTheta nGL ≤ k := fun k ↦ by
    have hk_log : (k : ℝ) = Real.logb 2 ((2 : ℝ) ^ k) := by
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
    rw [max_le_iff, and_iff_right (Int.natCast_nonneg k), Int.ceil_le, Int.cast_natCast, hk_log,
      Real.logb_le_logb (by norm_num : (1 : ℝ) < 2) (div_pos hnTheta_pos hnGL_pos) (by positivity),
      div_le_iff₀ hnGL_pos, minRefinementDepth_le_iff hnGL]
    exact_mod_cast Iff.rfl
  refine le_antisymm ?_ ((hiff (minRefinementDepth nTheta nGL)).mpr le_rfl)
  let m : ℤ := max 0 ⌈Real.logb 2 ((nTheta : ℝ) / (nGL : ℝ))⌉
  have hm_eq : ((m.toNat : ℕ) : ℤ) = m := Int.toNat_of_nonneg (le_max_left _ _)
  have hle : minRefinementDepth nTheta nGL ≤ m.toNat := (hiff m.toNat).mp (by omega)
  have hcast : (minRefinementDepth nTheta nGL : ℤ) ≤ (m.toNat : ℤ) := Int.ofNat_le.mpr hle
  rwa [hm_eq] at hcast

/-- Agreement of `minRefinementDepth` with `Int.toNat ⌈Real.logb 2 (nTheta / nGL)⌉` for
`1 ≤ nTheta` and `1 ≤ nGL`. -/
theorem minRefinementDepth_eq_toNat_ceil_logb {nTheta nGL : ℕ} (hnTheta : 1 ≤ nTheta)
    (hnGL : 1 ≤ nGL) :
    minRefinementDepth nTheta nGL = (⌈Real.logb 2 ((nTheta : ℝ) / (nGL : ℝ))⌉).toNat := by
  have h := coe_minRefinementDepth_eq_max_ceil_logb hnTheta hnGL
  omega

/-- Combined polar panel quadrature error indicator
$\eta(P_m, \vec{x}) = C^{\mathrm{sq}} \eta^{\mathrm{sq}} + C^{\mathrm{sing}} \eta^{\mathrm{sing}}$.
-/
def polarPanelIndicator (cSq cSing ηSq ηSing : ℝ) : ℝ := cSq * ηSq + cSing * ηSing

theorem polarPanelIndicator_def (cSq cSing ηSq ηSing : ℝ) :
    polarPanelIndicator cSq cSing ηSq ηSing = cSq * ηSq + cSing * ηSing := rfl

@[simp, grind =] theorem polarPanelIndicator_apply (cSq cSing ηSq ηSing : ℝ) :
    polarPanelIndicator cSq cSing ηSq ηSing = cSq * ηSq + cSing * ηSing := rfl

theorem polarPanelIndicator_nonneg {cSq cSing ηSq ηSing : ℝ} (hcSq : 0 ≤ cSq) (hcSing : 0 ≤ cSing)
    (hηSq : 0 ≤ ηSq) (hηSing : 0 ≤ ηSing) :
    0 ≤ polarPanelIndicator cSq cSing ηSq ηSing := by
  rw [polarPanelIndicator_apply]; positivity

/-- Length-proportional polar panel acceptance predicate
$\eta([a, b]) \le \epsilon (b - a) / \pi$. -/
noncomputable def IsPanelAccepted (ind : ℝ → ℝ → ℝ) (a b ε : ℝ) : Prop :=
  ind a b ≤ ε * (b - a) / Real.pi

theorem isPanelAccepted_def (ind : ℝ → ℝ → ℝ) (a b ε : ℝ) :
    IsPanelAccepted ind a b ε = (ind a b ≤ ε * (b - a) / Real.pi) := rfl

@[simp, grind =] theorem isPanelAccepted_iff (ind : ℝ → ℝ → ℝ) (a b ε : ℝ) :
    IsPanelAccepted ind a b ε ↔ ind a b ≤ ε * (b - a) / Real.pi := Iff.rfl

noncomputable instance instDecidableIsPanelAccepted (ind : ℝ → ℝ → ℝ) (a b ε : ℝ) :
    Decidable (IsPanelAccepted ind a b ε) := Classical.propDecidable _

/-- Recursive adaptive polar panel bisection up to depth `maxDepth`: accepts `[a, b]` when
`IsPanelAccepted ind a b ε` holds or `maxDepth = 0`, and otherwise bisects at `(a + b) / 2`. -/
noncomputable def adaptivePolarPanels : ℕ → (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ → List (ℝ × ℝ)
  | 0, _, _, a, b => [(a, b)]
  | d + 1, ind, ε, a, b =>
    if IsPanelAccepted ind a b ε then [(a, b)]
    else
      adaptivePolarPanels d ind ε a ((a + b) / 2) ++ adaptivePolarPanels d ind ε ((a + b) / 2) b

@[simp, grind =] theorem adaptivePolarPanels_zero (ind : ℝ → ℝ → ℝ) (ε a b : ℝ) :
    adaptivePolarPanels 0 ind ε a b = [(a, b)] := rfl

theorem adaptivePolarPanels_succ (d : ℕ) (ind : ℝ → ℝ → ℝ) (ε a b : ℝ) :
    adaptivePolarPanels (d + 1) ind ε a b =
      if IsPanelAccepted ind a b ε then [(a, b)]
      else
        adaptivePolarPanels d ind ε a ((a + b) / 2) ++
          adaptivePolarPanels d ind ε ((a + b) / 2) b := rfl

/-- Every panel generated by `adaptivePolarPanels maxDepth ind ε a b` (`a ≤ b`) is ordered and
contained in `[a, b]`. -/
theorem mem_adaptivePolarPanels_bounds (maxDepth : ℕ) (ind : ℝ → ℝ → ℝ) (ε : ℝ) {a b : ℝ}
    (hab : a ≤ b) {P : ℝ × ℝ} (hP : P ∈ adaptivePolarPanels maxDepth ind ε a b) :
    a ≤ P.1 ∧ P.1 ≤ P.2 ∧ P.2 ≤ b := by
  induction maxDepth generalizing a b with
  | zero => rcases List.mem_singleton.mp hP with rfl; exact ⟨le_rfl, hab, le_rfl⟩
  | succ d ih =>
    rw [adaptivePolarPanels_succ] at hP
    split_ifs at hP with hacc
    · rcases List.mem_singleton.mp hP with rfl; exact ⟨le_rfl, hab, le_rfl⟩
    · rcases List.mem_append.mp hP with hleft | hright
      · rcases ih (by linarith : a ≤ (a + b) / 2) hleft with ⟨h1, h2, h3⟩
        exact ⟨h1, h2, by linarith⟩
      · rcases ih (by linarith : (a + b) / 2 ≤ b) hright with ⟨h1, h2, h3⟩
        exact ⟨by linarith, h2, h3⟩

/-- Nonnegativity of every panel length in `adaptivePolarPanels` when `a ≤ b`. -/
theorem panel_length_nonneg_of_mem_adaptivePolarPanels (maxDepth : ℕ) (ind : ℝ → ℝ → ℝ) (ε : ℝ)
    {a b : ℝ} (hab : a ≤ b) {P : ℝ × ℝ} (hP : P ∈ adaptivePolarPanels maxDepth ind ε a b) :
    0 ≤ P.2 - P.1 :=
  sub_nonneg.mpr (mem_adaptivePolarPanels_bounds maxDepth ind ε hab hP).2.1

/-- **Panel length conservation**: the lengths of `adaptivePolarPanels maxDepth ind ε a b` sum
identically to `b - a`. -/
theorem sum_length_adaptivePolarPanels (maxDepth : ℕ) (ind : ℝ → ℝ → ℝ) (ε a b : ℝ) :
    ((adaptivePolarPanels maxDepth ind ε a b).map fun P ↦ P.2 - P.1).sum = b - a := by
  induction maxDepth generalizing a b with
  | zero => simp
  | succ d ih =>
    rw [adaptivePolarPanels_succ]; split_ifs
    · simp
    · rw [List.map_append, List.sum_append, ih, ih]; ring

/-- On `[0, π]`, the panel lengths of `adaptivePolarPanels` sum to `Real.pi`. -/
@[simp, grind =] theorem sum_length_adaptivePolarPanels_zero_pi (maxDepth : ℕ)
    (ind : ℝ → ℝ → ℝ) (ε : ℝ) :
    ((adaptivePolarPanels maxDepth ind ε 0 Real.pi).map fun P ↦ P.2 - P.1).sum = Real.pi := by
  rw [sum_length_adaptivePolarPanels, sub_zero]

/-- **Composite interval integral splitting across `adaptivePolarPanels`**: for any continuous
`f` on `[a, b]` (`a ≤ b`), summing panel integrals over `adaptivePolarPanels` recovers
`∫ t in a..b, f t`. -/
theorem sum_integral_adaptivePolarPanels (maxDepth : ℕ) (ind : ℝ → ℝ → ℝ) (ε : ℝ) {a b : ℝ}
    (hab : a ≤ b) {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc a b)) :
    ((adaptivePolarPanels maxDepth ind ε a b).map fun P ↦ ∫ t in P.1..P.2, f t).sum =
      ∫ t in a..b, f t := by
  induction maxDepth generalizing a b with
  | zero => simp
  | succ d ih =>
    rw [adaptivePolarPanels_succ]; split_ifs
    · simp
    · have hmid_l : a ≤ (a + b) / 2 := by linarith
      have hmid_r : (a + b) / 2 ≤ b := by linarith
      have hf_l : ContinuousOn f (Set.Icc a ((a + b) / 2)) :=
        hf.mono (Set.Icc_subset_Icc_right hmid_r)
      have hf_r : ContinuousOn f (Set.Icc ((a + b) / 2) b) :=
        hf.mono (Set.Icc_subset_Icc_left hmid_l)
      rw [List.map_append, List.sum_append, ih hmid_l hf_l, ih hmid_r hf_r]
      exact intervalIntegral.integral_add_adjacent_intervals
        (hf_l.intervalIntegrable_of_Icc hmid_l) (hf_r.intervalIntegrable_of_Icc hmid_r)

/-- **Global tolerance guarantee (finite panel family)**: if `N` polar panels partition length
`Real.pi` and every panel satisfies `IsPanelAccepted ind (a m) (b m) ε`, then
`∑ m, ind (a m) (b m) ≤ ε`. -/
theorem sum_ind_le_of_isPanelAccepted {N : ℕ} {ind : ℝ → ℝ → ℝ} {a b : Fin N → ℝ} {ε : ℝ}
    (hlen : ∑ m : Fin N, (b m - a m) = Real.pi)
    (hacc : ∀ m : Fin N, IsPanelAccepted ind (a m) (b m) ε) :
    ∑ m : Fin N, ind (a m) (b m) ≤ ε := by
  calc ∑ m : Fin N, ind (a m) (b m)
      ≤ ∑ m : Fin N, ε * (b m - a m) / Real.pi := Finset.sum_le_sum fun m _ ↦ hacc m
    _ = (ε / Real.pi) * ∑ m : Fin N, (b m - a m) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ ↦ by ring
    _ = ε := by rw [hlen, div_mul_cancel₀ ε Real.pi_ne_zero]

/-- **Global tolerance guarantee (panel list)**: for any panel list partitioning `[0, π]` whose
panels all satisfy `IsPanelAccepted`, the summed panel indicator is at most `ε`. -/
theorem sum_ind_panels_le_of_isPanelAccepted {ind : ℝ → ℝ → ℝ} {panels : List (ℝ × ℝ)} {ε : ℝ}
    (hlen : (panels.map fun P ↦ P.2 - P.1).sum = Real.pi)
    (hacc : ∀ P ∈ panels, IsPanelAccepted ind P.1 P.2 ε) :
    (panels.map fun P ↦ ind P.1 P.2).sum ≤ ε := by
  have hle : (panels.map fun P ↦ ind P.1 P.2).sum ≤
      (panels.map fun P ↦ ε * (P.2 - P.1) / Real.pi).sum := by
    clear hlen; induction panels with
    | nil => simp
    | cons P Ps ih =>
      simp only [List.map_cons, List.sum_cons]
      exact add_le_add (hacc P List.mem_cons_self)
        (ih fun Q hQ ↦ hacc Q (List.mem_cons_of_mem P hQ))
  have hsum : (panels.map fun P ↦ ε * (P.2 - P.1) / Real.pi).sum =
      (ε / Real.pi) * (panels.map fun P ↦ P.2 - P.1).sum := by
    clear hlen hacc hle; induction panels with
    | nil => simp
    | cons P Ps ih => simp only [List.map_cons, List.sum_cons, ih]; ring
  calc (panels.map fun P ↦ ind P.1 P.2).sum
      ≤ (panels.map fun P ↦ ε * (P.2 - P.1) / Real.pi).sum := hle
    _ = (ε / Real.pi) * (panels.map fun P ↦ P.2 - P.1).sum := hsum
    _ = ε := by rw [hlen, div_mul_cancel₀ ε Real.pi_ne_zero]

/-- **Global tolerance guarantee for `adaptivePolarPanels` on `[0, π]`**: when every panel produced
by `adaptivePolarPanels maxDepth ind ε 0 Real.pi` is accepted, their combined error indicators sum
to at most `ε`. -/
theorem sum_ind_adaptivePolarPanels_le {maxDepth : ℕ} {ind : ℝ → ℝ → ℝ} {ε : ℝ}
    (hacc : ∀ P ∈ adaptivePolarPanels maxDepth ind ε 0 Real.pi, IsPanelAccepted ind P.1 P.2 ε) :
    ((adaptivePolarPanels maxDepth ind ε 0 Real.pi).map fun P ↦ ind P.1 P.2).sum ≤ ε :=
  sum_ind_panels_le_of_isPanelAccepted (sum_length_adaptivePolarPanels_zero_pi maxDepth ind ε) hacc

end Papers.arxiv_2609_11778
