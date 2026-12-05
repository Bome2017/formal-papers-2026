module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrian A. Yasintus, Xiaofeng Wu, "Adaptive
   Node Distribution via Probability Density Functions for Birkhoff Pseudospectral Trajectory
   Optimisation", arXiv:2610.12827, https://arxiv.org/abs/2610.12827. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.ChebyshevLobatto
public import PaperLib.NumericalAnalysis.Quadrature.GaussLobattoLebesgue
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2610_12827.AdaptiveMapping
public import Papers.arxiv_2610_12827.ClosestApproach

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Birkhoff Pseudospectral Transcription, Adaptive PDF Mapping, and Collision Avoidance Pipeline

This module formalizes the universal Birkhoff pseudospectral optimal control transcription, its
modification under nonlinear PDF/CDF time mapping, uniform convergence to the universal Birkhoff
transcription as $\sigma \to \infty$, the two-phase adaptive collision avoidance pipeline, and a
concrete three-dimensional inter-node keep-out violation benchmark from Yasintus and Wu
(`arXiv:2610.12827`).

## Main declarations

* `lglPhysicalNode`, `eval_nodal_legendre_lgl`, `lglWeight_eq`, `sum_lglWeights`,
  `hasDerivWithinAt_pos_comp_affineTime`, `hasDerivWithinAt_vel_comp_affineTime`: physical
  LGL nodes under affine time mapping, LGL polynomial root/weight formulas, and two-body chain rule.
* `birkhoffBasisFn`, `birkhoffMatrix`, `birkhoffMatrix_mulVec_poly_deriv`,
  `birkhoffMatrix_mulVec_collocationDiffMatrix`, `birkhoffMatrix_mul_collocationDiffMatrix`,
  `birkhoffMatrix_lgl_last`: Lagrange-integral Birkhoff basis and matrix $\mathbf{B}$, exact
  degree-$(N+1)$ polynomial integration, discrete PSIM-PSDM inversion
  $\mathbf{B}\mathbf{D} = \mathbf{I} - \mathbf{1}\mathbf{e}_0^\top$, and terminal-row LGL weights.
* `universalBirkhoffCost`, `stateMatrix`, `initStateMatrix`, `IsUniversalBirkhoffFeasible`:
  universal Birkhoff NLP cost, $(N+1)\times 6$ matrix equivalence, and fuel cost upper bounds.
* `adaptiveNormNode`, `adaptivePhysicalNode`, `integral_comp_adaptiveTimeMap_eq`,
  `fuelCost_eq_integral_adaptiveTimeMap`, `adaptiveDiagScale`, `adaptiveBirkhoffStateRhs`,
  `adaptiveBirkhoffCost`, `sum_gaussLobattoWeights_adaptive_eq_integral`: adaptive PDF-mapped
  nodes, integral pullbacks, matrix-scaled Birkhoff constraints, quadrature reproduction,
  uniform-PDF recovery, and $\sigma \to \infty$ convergence to universal Birkhoff.
* `HasDebrisConjunction`, `IsNodalKeepOutSafe`, `IsContinuousKeepOutSafe`,
  `IsAdaptiveBirkhoffKeepOutFeasible`, `replanFlightTime`, `peakNormalizedMean`,
  `selectPipelineTrajectory`, and the 3D keep-out violation benchmark
  (`benchmark_lgl_nodal_safe_yet_continuous_unsafe`,
  `benchmark_adaptive_clustering_reduces_violation`) with 3D NLP feasibility witnesses.

## Source correspondence

* Physical LGL grid, weights, two-body chain rule, Birkhoff matrix $\mathbf{B}$, and universal
  Birkhoff NLP: `main.tex`, Section 2.1, `\label{eq:affine}` and `\label{eq:opt_birkhoff}`
  (lines 207--239).
* Adaptive-PDF integral pullback, modified Birkhoff constraint, matrix diagonal scaling, modified
  fuel cost, and uniform-PDF recovery: `main.tex`, Section 2.3, `\label{eq:birkhoff constraint}`
  and `\label{eq:cost_new}` (lines 311--342).
* Two-phase collision avoidance replanning pipeline: `main.tex`, Section 2.4,
  `\label{algo:adaptive_birkhoff}` (Algorithm 1, lines 343--396).
* Inter-node keep-out violation contrast between standard LGL nodes and adaptive PDF clustering:
  `main.tex`, Section 3.1--3.2 (lines 464--582).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_12827

open Filter MeasureTheory Set
open scoped Matrix Polynomial RealInnerProductSpace Topology

/-! ### Physical LGL nodes, quadrature weights, and two-body chain rule -/

/-- Physical time of the $k$-th Legendre-Gauss-Lobatto collocation node under the affine time
mapping from $[-1, 1]$ to $[t_0, t_f]$. -/
noncomputable def lglPhysicalNode (t0 tf : ℝ) (N : ℕ) (k : Fin (N + 1)) : ℝ :=
  affineTime t0 tf (Quadrature.gaussLobattoNodes N k)

/-- Function-level unfolding of `lglPhysicalNode`. -/
theorem lglPhysicalNode_def (t0 tf : ℝ) (N : ℕ) :
    lglPhysicalNode t0 tf N = fun k ↦ affineTime t0 tf (Quadrature.gaussLobattoNodes N k) := rfl

/-- Pointwise evaluation of `lglPhysicalNode`. -/
@[grind =] theorem lglPhysicalNode_apply (t0 tf : ℝ) (N : ℕ) (k : Fin (N + 1)) :
    lglPhysicalNode t0 tf N k = affineTime t0 tf (Quadrature.gaussLobattoNodes N k) := rfl

/-- Initial LGL physical node equals $t_0$. -/
@[simp] theorem lglPhysicalNode_zero (t0 tf : ℝ) (N : ℕ) : lglPhysicalNode t0 tf N 0 = t0 := by
  rw [lglPhysicalNode_apply, Quadrature.gaussLobattoNodes_zero, affineTime_neg_one]

/-- Final LGL physical node equals $t_f$ whenever $1 \le N$. -/
@[simp] theorem lglPhysicalNode_last (t0 tf : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    lglPhysicalNode t0 tf N (Fin.last N) = tf := by
  rw [lglPhysicalNode_apply, Quadrature.gaussLobattoNodes_last hN, affineTime_one]

/-- For $1 \le N$ and $t_0 < t_f$, the LGL physical nodes are strictly increasing. -/
theorem strictMono_lglPhysicalNode {t0 tf : ℝ} {N : ℕ} (hN : 1 ≤ N) (ht : t0 < tf) :
    StrictMono (lglPhysicalNode t0 tf N) :=
  (strictMono_affineTime ht).comp (Quadrature.strictMono_gaussLobattoNodes hN)

/-- Every LGL physical node lies in $[t_0, t_f]$ whenever $t_0 \le t_f$. -/
theorem lglPhysicalNode_mem_Icc {t0 tf : ℝ} (ht : t0 ≤ tf) (N : ℕ) (k : Fin (N + 1)) :
    lglPhysicalNode t0 tf N k ∈ Set.Icc t0 tf :=
  mapsTo_affineTime_Icc ht (Quadrature.gaussLobattoNodes_mem_Icc N k)

/-- Every $(N + 1)$-point LGL node ($1 \le N$) is a root of $(1 - X^2) P_N'(X)$. -/
theorem eval_nodal_legendre_lgl {N : ℕ} (hN : 1 ≤ N) (k : Fin (N + 1)) :
    ((1 - Polynomial.X ^ 2) * (Polynomial.legendre N).derivative).eval
      (Quadrature.gaussLobattoNodes N k) = 0 :=
  Quadrature.eval_nodal_legendre_gaussLobattoNodes hN k

/-- Closed-form LGL quadrature weight formula
$w_k = \frac{2}{N(N + 1) [P_N(\tau_k)]^2}$ for $1 \le N$. -/
theorem lglWeight_eq {N : ℕ} (hN : 1 ≤ N) (k : Fin (N + 1)) :
    Quadrature.gaussLobattoWeights N k =
      2 / ((N : ℝ) * (N + 1) *
        ((Polynomial.legendre N).eval (Quadrature.gaussLobattoNodes N k)) ^ 2) :=
  Quadrature.gaussLobattoWeights_eq hN k

/-- The $(N + 1)$-point LGL quadrature weights on $[-1, 1]$ sum to $2$ whenever $1 \le N$. -/
theorem sum_lglWeights {N : ℕ} (hN : 1 ≤ N) :
    ∑ k : Fin (N + 1), Quadrature.gaussLobattoWeights N k = 2 := by
  have hdeg : (1 : ℝ[X]).natDegree ≤ 2 * N - 1 := by simp
  have hq := Quadrature.sum_gaussLobattoWeights_mul_eval hN hdeg
  simp only [Polynomial.eval_one, mul_one, intervalIntegral.integral_const, smul_eq_mul] at hq
  norm_num at hq
  exact hq

/-- Collocation-time chain rule for spacecraft position along an admissible flyby trajectory:
$\frac{\mathrm{d}}{\mathrm{d}\tau} \mathbf{r}(t(\tau)) =
\frac{t_f - t_0}{2} \mathbf{v}(t(\tau))$ within $[-1, 1]$. -/
theorem hasDerivWithinAt_pos_comp_affineTime
    {μ uMax t0 tf : ℝ} {rTarget : Vec3} {x : ℝ → SpacecraftState} {u : ℝ → Vec3}
    (hadm : IsAdmissibleFlybyTrajectory μ uMax t0 tf rTarget x u)
    {τ : ℝ} (hτ : τ ∈ Set.Icc (-1) 1) :
    HasDerivWithinAt (fun s ↦ (x (affineTime t0 tf s)).pos)
      (((tf - t0) / 2) • (x (affineTime t0 tf τ)).vel) (Set.Icc (-1) 1) τ :=
  (hadm.hasDerivWithinAt_pos (affineTime t0 tf τ)
    (mapsTo_affineTime_Icc hadm.time_le hτ)).scomp τ
    (hasDerivAt_affineTime t0 tf τ).hasDerivWithinAt (mapsTo_affineTime_Icc hadm.time_le)

/-- Collocation-time chain rule for spacecraft velocity along an admissible flyby trajectory:
$\frac{\mathrm{d}}{\mathrm{d}\tau} \mathbf{v}(t(\tau)) =
\frac{t_f - t_0}{2} \left(-\frac{\mu}{\|\mathbf{r}(t(\tau))\|^3}\mathbf{r}(t(\tau)) +
\mathbf{u}(t(\tau))\right)$ within $[-1, 1]$. -/
theorem hasDerivWithinAt_vel_comp_affineTime
    {μ uMax t0 tf : ℝ} {rTarget : Vec3} {x : ℝ → SpacecraftState} {u : ℝ → Vec3}
    (hadm : IsAdmissibleFlybyTrajectory μ uMax t0 tf rTarget x u)
    {τ : ℝ} (hτ : τ ∈ Set.Icc (-1) 1) :
    HasDerivWithinAt (fun s ↦ (x (affineTime t0 tf s)).vel)
      (((tf - t0) / 2) • twoBodyAccel μ (x (affineTime t0 tf τ)).pos (u (affineTime t0 tf τ)))
      (Set.Icc (-1) 1) τ :=
  (hadm.hasDerivWithinAt_vel (affineTime t0 tf τ)
    (mapsTo_affineTime_Icc hadm.time_le hτ)).scomp τ
    (hasDerivAt_affineTime t0 tf τ).hasDerivWithinAt (mapsTo_affineTime_Icc hadm.time_le)

/-! ### Universal Birkhoff basis functions, Birkhoff matrix, and PSIM-PSDM identity -/

/-- Birkhoff basis function $B_j(s) = \int_{\tau_0}^{s} \ell_j(u)\,\mathrm{d}u$ obtained by
integrating the $j$-th Lagrange interpolating basis polynomial from the initial node $\tau_0$. -/
noncomputable def birkhoffBasisFn {N : ℕ} (τ : Fin (N + 1) → ℝ) (j : Fin (N + 1)) (s : ℝ) : ℝ :=
  ∫ u in τ 0..s, (Lagrange.basis Finset.univ τ j).eval u

/-- Function-level unfolding of `birkhoffBasisFn`. -/
theorem birkhoffBasisFn_def {N : ℕ} (τ : Fin (N + 1) → ℝ) (j : Fin (N + 1)) :
    birkhoffBasisFn τ j = fun s ↦ ∫ u in τ 0..s, (Lagrange.basis Finset.univ τ j).eval u := rfl

/-- Pointwise evaluation of `birkhoffBasisFn`. -/
@[grind =] theorem birkhoffBasisFn_apply {N : ℕ} (τ : Fin (N + 1) → ℝ) (j : Fin (N + 1))
    (s : ℝ) : birkhoffBasisFn τ j s = ∫ u in τ 0..s, (Lagrange.basis Finset.univ τ j).eval u := rfl

/-- Every Birkhoff basis function vanishes at the initial node $\tau_0$. -/
@[simp] theorem birkhoffBasisFn_at_init {N : ℕ} (τ : Fin (N + 1) → ℝ) (j : Fin (N + 1)) :
    birkhoffBasisFn τ j (τ 0) = 0 := by simp [birkhoffBasisFn_apply]

/-- Derivative of `birkhoffBasisFn τ j` at any point $s \in \mathbb{R}$ equals $\ell_j(s)$. -/
theorem hasDerivAt_birkhoffBasisFn_eval {N : ℕ} (τ : Fin (N + 1) → ℝ) (j : Fin (N + 1))
    (s : ℝ) : HasDerivAt (birkhoffBasisFn τ j) ((Lagrange.basis Finset.univ τ j).eval s) s := by
  have hcont : Continuous (fun u ↦ (Lagrange.basis Finset.univ τ j).eval u) :=
    (Lagrange.basis Finset.univ τ j).continuous
  exact intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable (τ 0) s)
    (hcont.stronglyMeasurableAtFilter volume (𝓝 s)) hcont.continuousAt

/-- For injective collocation nodes $\tau$, the derivative of `birkhoffBasisFn τ j` at $\tau_i$
satisfies the Kronecker delta condition $\delta_{ij}$. -/
theorem hasDerivAt_birkhoffBasisFn {N : ℕ} {τ : Fin (N + 1) → ℝ} (hτ : Function.Injective τ)
    (i j : Fin (N + 1)) : HasDerivAt (birkhoffBasisFn τ j) (if i = j then 1 else 0) (τ i) := by
  refine (hasDerivAt_birkhoffBasisFn_eval τ j (τ i)).congr_deriv ?_
  by_cases hij : i = j
  · subst hij; simp [Lagrange.eval_basis_self hτ.injOn (Finset.mem_univ i)]
  · simp [hij, Lagrange.eval_basis_of_ne (Ne.symm hij) (Finset.mem_univ i)]

/-- Universal Birkhoff integration matrix $\mathbf{B}_{kj} = B_j(\tau_k)$ associated with nodes
$\tau : \mathrm{Fin}\,(N + 1) \to \mathbb{R}$. -/
noncomputable def birkhoffMatrix {N : ℕ} (τ : Fin (N + 1) → ℝ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ := Matrix.of fun k j ↦ birkhoffBasisFn τ j (τ k)

/-- Matrix-level unfolding of `birkhoffMatrix`. -/
theorem birkhoffMatrix_def {N : ℕ} (τ : Fin (N + 1) → ℝ) :
    birkhoffMatrix τ = Matrix.of fun k j ↦ birkhoffBasisFn τ j (τ k) := rfl

/-- Entrywise evaluation of `birkhoffMatrix`. -/
@[grind =] theorem birkhoffMatrix_apply {N : ℕ} (τ : Fin (N + 1) → ℝ) (k j : Fin (N + 1)) :
    birkhoffMatrix τ k j = birkhoffBasisFn τ j (τ k) := rfl

/-- Initial row of the Birkhoff integration matrix vanishes identically: $\mathbf{B}_{0j} = 0$. -/
@[simp] theorem birkhoffMatrix_zero_row {N : ℕ} (τ : Fin (N + 1) → ℝ) (j : Fin (N + 1)) :
    birkhoffMatrix τ 0 j = 0 := by simp [birkhoffMatrix_apply]

/-- Row-sum identity for the Birkhoff matrix: $(\mathbf{B} \mathbf{1})_k = \tau_k - \tau_0$
whenever the nodes $\tau$ are injective. -/
theorem birkhoffMatrix_mulVec_one {N : ℕ} {τ : Fin (N + 1) → ℝ} (hτ : Function.Injective τ)
    (k : Fin (N + 1)) : (birkhoffMatrix τ *ᵥ fun _ ↦ 1) k = τ k - τ 0 := by
  simp only [Matrix.mulVec, dotProduct, birkhoffMatrix_apply, birkhoffBasisFn_apply, mul_one]
  have hint : ∀ j ∈ (Finset.univ : Finset (Fin (N + 1))),
      IntervalIntegrable (fun u ↦ (Lagrange.basis Finset.univ τ j).eval u) volume (τ 0) (τ k) :=
    fun j _ ↦ (Lagrange.basis Finset.univ τ j).continuous.intervalIntegrable _ _
  rw [← intervalIntegral.integral_finsetSum hint]
  have hsum : ∀ u : ℝ, (∑ j : Fin (N + 1), (Lagrange.basis Finset.univ τ j).eval u) = 1 :=
    fun u ↦ by
      rw [← Polynomial.eval_finsetSum, Lagrange.sum_basis hτ.injOn Finset.univ_nonempty,
        Polynomial.eval_one]
  simp_rw [hsum, intervalIntegral.integral_const, smul_eq_mul, mul_one]

/-- Exact Birkhoff polynomial integration: for injective nodes $\tau$ and every polynomial
$p \in \mathbb{R}[X]$ of degree $\le N + 1$,
$p(\tau_k) = p(\tau_0) + \sum_{j=0}^N \mathbf{B}_{kj} p'(\tau_j)$. -/
theorem birkhoffMatrix_mulVec_poly_deriv {N : ℕ} {τ : Fin (N + 1) → ℝ} (hτ : Function.Injective τ)
    {p : ℝ[X]} (hp : p.degree ≤ ((N + 1 : ℕ) : WithBot ℕ)) (k : Fin (N + 1)) :
    p.eval (τ k) =
      p.eval (τ 0) + ∑ j : Fin (N + 1), birkhoffMatrix τ k j * p.derivative.eval (τ j) := by
  have hderiv_deg : p.derivative.degree < (Finset.univ : Finset (Fin (N + 1))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    rcases eq_or_ne p.derivative 0 with hd0 | hdne
    · rw [hd0, Polynomial.degree_zero]
      exact WithBot.bot_lt_coe (N + 1)
    · have hp_nat : p.natDegree ≤ N + 1 := Polynomial.natDegree_le_of_degree_le hp
      have hp_pos : 1 ≤ p.natDegree := by
        by_contra! hlt
        have hp0 : p.natDegree = 0 := by omega
        apply hdne
        rw [Polynomial.eq_C_of_natDegree_eq_zero hp0, Polynomial.derivative_C]
      have hd_nat : p.derivative.natDegree < N + 1 :=
        (Polynomial.natDegree_derivative_le p).trans_lt (by omega)
      rw [Polynomial.degree_eq_natDegree hdne]
      exact WithBot.coe_lt_coe.mpr hd_nat
  have hinterp :
      p.derivative =
        Lagrange.interpolate Finset.univ τ (fun j ↦ p.derivative.eval (τ j)) :=
    Lagrange.eq_interpolate hτ.injOn hderiv_deg
  have hftc : ∫ u in τ 0..τ k, p.derivative.eval u = p.eval (τ k) - p.eval (τ 0) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ p.hasDerivAt u)
      (p.derivative.continuous.intervalIntegrable _ _)
  have hsum_eval : ∀ u : ℝ,
      p.derivative.eval u =
        ∑ j : Fin (N + 1),
          p.derivative.eval (τ j) * (Lagrange.basis Finset.univ τ j).eval u := fun u ↦ by
    conv_lhs => rw [hinterp]
    simp [Lagrange.interpolate_apply, Polynomial.eval_finsetSum]
  have hint_term : ∀ j ∈ (Finset.univ : Finset (Fin (N + 1))),
      IntervalIntegrable
        (fun u ↦ p.derivative.eval (τ j) * (Lagrange.basis Finset.univ τ j).eval u)
        volume (τ 0) (τ k) :=
    fun j _ ↦
      (continuous_const.mul (Lagrange.basis Finset.univ τ j).continuous).intervalIntegrable _ _
  have hint_eq :
      ∫ u in τ 0..τ k, p.derivative.eval u =
        ∑ j : Fin (N + 1), birkhoffMatrix τ k j * p.derivative.eval (τ j) := by
    rw [intervalIntegral.integral_congr fun u _ ↦ hsum_eval u,
      intervalIntegral.integral_finsetSum hint_term]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [intervalIntegral.integral_const_mul, mul_comm, birkhoffMatrix_apply, birkhoffBasisFn_apply]
  linarith

/-- Discrete vector-level PSIM-PSDM inverse identity: for injective nodes $\tau$ and any nodal
value vector $v : \mathrm{Fin}\,(N + 1) \to \mathbb{R}$,
$(\mathbf{B} (\mathbf{D} v))_k = v_k - v_0$. -/
theorem birkhoffMatrix_mulVec_collocationDiffMatrix
    {N : ℕ} {τ : Fin (N + 1) → ℝ} (hτ : Function.Injective τ)
    (v : Fin (N + 1) → ℝ) (k : Fin (N + 1)) :
    (birkhoffMatrix τ *ᵥ (Lagrange.collocationDiffMatrix τ τ *ᵥ v)) k = v k - v 0 := by
  let p : ℝ[X] := Lagrange.interpolate Finset.univ τ v
  have hdeg : p.degree < ((N + 1 : ℕ) : WithBot ℕ) := by
    simpa only [Finset.card_univ, Fintype.card_fin] using
      Lagrange.degree_interpolate_lt (s := Finset.univ) (r := v) hτ.injOn
  have hp_eval : (fun i ↦ p.eval (τ i)) = v :=
    funext fun i ↦ Lagrange.eval_interpolate_at_node v hτ.injOn (Finset.mem_univ i)
  have hdiff : Lagrange.collocationDiffMatrix τ τ *ᵥ v = fun j ↦ p.derivative.eval (τ j) := by
    rw [← hp_eval]
    exact Lagrange.collocationDiffMatrix_mulVec_eval_poly hτ τ hdeg
  rw [hdiff, Matrix.mulVec]
  have hpoly := birkhoffMatrix_mulVec_poly_deriv hτ hdeg.le k
  have h0 : p.eval (τ 0) = v 0 := congrFun hp_eval 0
  have hk : p.eval (τ k) = v k := congrFun hp_eval k
  rw [h0, hk] at hpoly
  change ∑ j : Fin (N + 1), birkhoffMatrix τ k j * p.derivative.eval (τ j) = v k - v 0
  linarith

/-- Discrete matrix PSIM-PSDM inverse identity: for injective nodes $\tau$,
$\mathbf{B} \mathbf{D} = \mathbf{I} - \mathbf{1}\mathbf{e}_0^\top$. -/
theorem birkhoffMatrix_mul_collocationDiffMatrix
    {N : ℕ} {τ : Fin (N + 1) → ℝ} (hτ : Function.Injective τ) :
    birkhoffMatrix τ * Lagrange.collocationDiffMatrix τ τ =
      1 - Matrix.of fun _ j ↦ if j = 0 then 1 else 0 := by
  ext k j
  let ej : Fin (N + 1) → ℝ := fun i ↦ if i = j then 1 else 0
  have hcol := birkhoffMatrix_mulVec_collocationDiffMatrix hτ ej k
  have hlhs :
      ((birkhoffMatrix τ * Lagrange.collocationDiffMatrix τ τ) *ᵥ ej) k =
        (birkhoffMatrix τ * Lagrange.collocationDiffMatrix τ τ) k j := by
    simp only [Matrix.mulVec, dotProduct, ej, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [Matrix.mulVec_mulVec, hlhs] at hcol
  rw [Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply]
  dsimp only [ej] at hcol
  by_cases h0 : j = 0
  · subst h0; simpa using hcol
  · simp [hcol, Ne.symm h0, h0]

/-- On the $(N + 1)$-point LGL grid ($1 \le N$), the terminal row of the Birkhoff integration
matrix recovers the LGL quadrature weights: $\mathbf{B}_{Nj} = w_j$. -/
theorem birkhoffMatrix_lgl_last {N : ℕ} (hN : 1 ≤ N) (j : Fin (N + 1)) :
    birkhoffMatrix (Quadrature.gaussLobattoNodes N) (Fin.last N) j =
      Quadrature.gaussLobattoWeights N j := by
  let q : ℝ[X] := Lagrange.basis Finset.univ (Quadrature.gaussLobattoNodes N) j
  have hdeg_eq : q.natDegree = N := by
    have h := Lagrange.natDegree_basis
      (Quadrature.injective_gaussLobattoNodes N).injOn (Finset.mem_univ j)
    simpa [q] using h
  have hdeg : q.natDegree ≤ 2 * N - 1 := by omega
  have hquad := Quadrature.sum_gaussLobattoWeights_mul_eval hN hdeg
  have hsum :
      ∑ k : Fin (N + 1), Quadrature.gaussLobattoWeights N k *
          q.eval (Quadrature.gaussLobattoNodes N k) =
        Quadrature.gaussLobattoWeights N j := by
    rw [Finset.sum_eq_single j]
    · simp [q, Lagrange.eval_basis_self (Quadrature.injective_gaussLobattoNodes N).injOn
        (Finset.mem_univ j)]
    · intro k _ hkj
      simp [q, Lagrange.eval_basis_of_ne hkj.symm (Finset.mem_univ k)]
    · intro hj_mem
      exact absurd (Finset.mem_univ j) hj_mem
  rw [birkhoffMatrix_apply, birkhoffBasisFn_apply, Quadrature.gaussLobattoNodes_zero,
    Quadrature.gaussLobattoNodes_last hN]
  exact hquad.symm.trans hsum

/-! ### Universal Birkhoff transcribed NLP and state-matrix equivalence -/

/-- Universal Birkhoff discretized $L^1$ fuel objective
$J = \frac{t_f - t_0}{2} \sum_{k=0}^N w_k \|\mathbf{u}_k\|$. -/
noncomputable def universalBirkhoffCost (t0 tf : ℝ) (N : ℕ) (U : Fin (N + 1) → Vec3) : ℝ :=
  (tf - t0) / 2 * ∑ k : Fin (N + 1), Quadrature.gaussLobattoWeights N k * ‖U k‖

/-- Function-level unfolding of `universalBirkhoffCost`. -/
theorem universalBirkhoffCost_def (t0 tf : ℝ) (N : ℕ) (U : Fin (N + 1) → Vec3) :
    universalBirkhoffCost t0 tf N U =
      (tf - t0) / 2 * ∑ k : Fin (N + 1), Quadrature.gaussLobattoWeights N k * ‖U k‖ := rfl

/-- Evaluation unfolding of `universalBirkhoffCost`. -/
@[grind =] theorem universalBirkhoffCost_apply (t0 tf : ℝ) (N : ℕ) (U : Fin (N + 1) → Vec3) :
    universalBirkhoffCost t0 tf N U =
      (tf - t0) / 2 * ∑ k : Fin (N + 1), Quadrature.gaussLobattoWeights N k * ‖U k‖ := rfl

/-- Nonnegativity of `universalBirkhoffCost` for $1 \le N$ and $t_0 \le t_f$. -/
theorem universalBirkhoffCost_nonneg {t0 tf : ℝ} (ht : t0 ≤ tf) {N : ℕ} (hN : 1 ≤ N)
    (U : Fin (N + 1) → Vec3) : 0 ≤ universalBirkhoffCost t0 tf N U :=
  mul_nonneg (by linarith) (Finset.sum_nonneg fun k _ ↦
    mul_nonneg (Quadrature.gaussLobattoWeights_pos hN k).le (norm_nonneg (U k)))

/-- Universal Birkhoff fuel cost bound $J \le u_{\max} (t_f - t_0)$ when all discrete thrust
magnitudes satisfy $\|\mathbf{u}_k\| \le u_{\max}$. -/
theorem universalBirkhoffCost_le_uMax_mul {uMax t0 tf : ℝ} {N : ℕ} (hN : 1 ≤ N) (ht : t0 ≤ tf)
    {U : Fin (N + 1) → Vec3} (hU : ∀ k, ‖U k‖ ≤ uMax) :
    universalBirkhoffCost t0 tf N U ≤ uMax * (tf - t0) := by
  rw [universalBirkhoffCost_apply]
  have hsum :
      ∑ k : Fin (N + 1), Quadrature.gaussLobattoWeights N k * ‖U k‖ ≤
        ∑ k : Fin (N + 1), Quadrature.gaussLobattoWeights N k * uMax :=
    Finset.sum_le_sum fun k _ ↦
      mul_le_mul_of_nonneg_left (hU k) (Quadrature.gaussLobattoWeights_pos hN k).le
  rw [← Finset.sum_mul, sum_lglWeights hN] at hsum
  calc
    (tf - t0) / 2 * ∑ k : Fin (N + 1), Quadrature.gaussLobattoWeights N k * ‖U k‖
      ≤ (tf - t0) / 2 * (2 * uMax) := mul_le_mul_of_nonneg_left hsum (by linarith)
    _ = uMax * (tf - t0) := by ring

/-- Matrix $\mathbf{X} \in \mathbb{R}^{m \times 6}$ stacking six-dimensional spacecraft state rows
$[\mathbf{r}_k^\top, \mathbf{v}_k^\top]$. -/
noncomputable def stateMatrix {m : ℕ} (X : Fin m → SpacecraftState) : Matrix (Fin m) (Fin 6) ℝ :=
  Matrix.of fun k ↦ stateCoords (X k)

/-- Matrix-level unfolding of `stateMatrix`. -/
theorem stateMatrix_def {m : ℕ} (X : Fin m → SpacecraftState) :
    stateMatrix X = Matrix.of fun k ↦ stateCoords (X k) := rfl

/-- Entrywise evaluation of `stateMatrix`. -/
@[simp, grind =] theorem stateMatrix_apply {m : ℕ} (X : Fin m → SpacecraftState)
    (k : Fin m) (i : Fin 6) : stateMatrix X k i = stateCoords (X k) i := rfl

/-- Constant-row initial state matrix $\mathbf{1}\mathbf{x}_0^\top \in \mathbb{R}^{m \times 6}$
repeating the initial state $\mathbf{x}_0$ in every row. -/
noncomputable def initStateMatrix (m : ℕ) (x0 : SpacecraftState) : Matrix (Fin m) (Fin 6) ℝ :=
  Matrix.of fun _ ↦ stateCoords x0

/-- Matrix-level unfolding of `initStateMatrix`. -/
theorem initStateMatrix_def (m : ℕ) (x0 : SpacecraftState) :
    initStateMatrix m x0 = Matrix.of fun _ ↦ stateCoords x0 := rfl

/-- Entrywise evaluation of `initStateMatrix`. -/
@[simp, grind =] theorem initStateMatrix_apply (m : ℕ) (x0 : SpacecraftState)
    (k : Fin m) (i : Fin 6) : initStateMatrix m x0 k i = stateCoords x0 i := rfl

/-- General equivalence between row-wise Birkhoff integration constraints on `SpacecraftState`
and the $m \times 6$ matrix equation
$\mathbf{X} = \mathbf{1}\mathbf{x}_0^\top + c\,\mathbf{A}\mathbf{F}$. -/
theorem state_colloc_iff_stateMatrix {m : ℕ} (c : ℝ) (A : Matrix (Fin m) (Fin m) ℝ)
    (x0 : SpacecraftState) (X F : Fin m → SpacecraftState) :
    (∀ k : Fin m, X k = x0 + c • ∑ j : Fin m, A k j • F j) ↔
      stateMatrix X = initStateMatrix m x0 + c • (A * stateMatrix F) := by
  have hcoord : ∀ (k : Fin m) (i : Fin 6),
      stateCoords (x0 + c • ∑ j : Fin m, A k j • F j) i =
        (initStateMatrix m x0 + c • (A * stateMatrix F)) k i := fun k i ↦ by
    simp only [map_add, map_smul, map_sum, Finset.sum_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Matrix.add_apply, Matrix.smul_apply, initStateMatrix_apply, Matrix.mul_apply,
      stateMatrix_apply]
  constructor
  · intro h; ext k i; rw [stateMatrix_apply, h k, hcoord k i]
  · intro h k
    apply stateCoords.injective; funext i
    have hki := congrArg (fun M : Matrix (Fin m) (Fin 6) ℝ ↦ M k i) h
    rw [stateMatrix_apply, ← hcoord k i] at hki
    exact hki

/-- Feasibility conditions for the universal Birkhoff pseudospectral transcription of the
continuous-thrust two-body flyby problem: $N \ge 1$ intervals, forward horizon $t_0 \le t_f$,
nonzero nodal radii, Birkhoff integration defect constraints, terminal rendezvous position, and
nodal thrust bounds. -/
structure IsUniversalBirkhoffFeasible (μ uMax t0 tf : ℝ) (N : ℕ) (rTarget : Vec3)
    (X : Fin (N + 1) → SpacecraftState) (U : Fin (N + 1) → Vec3) : Prop where
  /-- At least one collocation interval ($1 \le N$). -/
  intervals_pos : 1 ≤ N
  /-- Forward time horizon $t_0 \le t_f$. -/
  time_le : t0 ≤ tf
  /-- Non-collision with the central body at every collocation node. -/
  pos_ne_zero : ∀ k, (X k).pos ≠ 0
  /-- Universal Birkhoff integral collocation constraint at every node. -/
  state_colloc :
    ∀ k, X k =
      X 0 + ((tf - t0) / 2) • ∑ j,
        birkhoffMatrix (Quadrature.gaussLobattoNodes N) k j • flybyDynamics μ (X j) (U j)
  /-- Terminal position matches the target position at node $N$. -/
  terminal_pos : (X (Fin.last N)).pos = rTarget
  /-- Discrete thrust magnitudes obey the bound $u_{\max}$ at every node. -/
  control_le : ∀ k, ‖U k‖ ≤ uMax

/-- Equivalence between the nodal vector form and the $(N + 1) \times 6$ matrix form of the
universal Birkhoff state collocation constraint. -/
theorem IsUniversalBirkhoffFeasible.stateMatrix_iff {μ : ℝ} {t0 tf : ℝ} {N : ℕ}
    {X : Fin (N + 1) → SpacecraftState} {U : Fin (N + 1) → Vec3} :
    (∀ k, X k =
      X 0 + ((tf - t0) / 2) • ∑ j,
        birkhoffMatrix (Quadrature.gaussLobattoNodes N) k j • flybyDynamics μ (X j) (U j)) ↔
      stateMatrix X =
        initStateMatrix (N + 1) (X 0) +
          ((tf - t0) / 2) •
            (birkhoffMatrix (Quadrature.gaussLobattoNodes N) *
              stateMatrix (fun j ↦ flybyDynamics μ (X j) (U j))) :=
  state_colloc_iff_stateMatrix ((tf - t0) / 2)
    (birkhoffMatrix (Quadrature.gaussLobattoNodes N)) (X 0) X
    (fun j ↦ flybyDynamics μ (X j) (U j))

/-- Matrix equation satisfied by any universal Birkhoff feasible state-control pair. -/
theorem IsUniversalBirkhoffFeasible.stateMatrix_eq
    {μ uMax t0 tf : ℝ} {N : ℕ} {rTarget : Vec3}
    {X : Fin (N + 1) → SpacecraftState} {U : Fin (N + 1) → Vec3}
    (h : IsUniversalBirkhoffFeasible μ uMax t0 tf N rTarget X U) :
    stateMatrix X =
      initStateMatrix (N + 1) (X 0) +
        ((tf - t0) / 2) •
          (birkhoffMatrix (Quadrature.gaussLobattoNodes N) *
            stateMatrix (fun j ↦ flybyDynamics μ (X j) (U j))) :=
  IsUniversalBirkhoffFeasible.stateMatrix_iff.mp h.state_colloc

/-- Any universal Birkhoff feasible control sequence has nonnegative fuel cost. -/
theorem IsUniversalBirkhoffFeasible.cost_nonneg
    {μ uMax t0 tf : ℝ} {N : ℕ} {rTarget : Vec3}
    {X : Fin (N + 1) → SpacecraftState} {U : Fin (N + 1) → Vec3}
    (h : IsUniversalBirkhoffFeasible μ uMax t0 tf N rTarget X U) :
    0 ≤ universalBirkhoffCost t0 tf N U :=
  universalBirkhoffCost_nonneg h.time_le h.intervals_pos U

/-- Fuel cost upper bound along any universal Birkhoff feasible trajectory:
$J \le u_{\max}(t_f - t_0)$. -/
theorem IsUniversalBirkhoffFeasible.cost_le_uMax_mul
    {μ uMax t0 tf : ℝ} {N : ℕ} {rTarget : Vec3}
    {X : Fin (N + 1) → SpacecraftState} {U : Fin (N + 1) → Vec3}
    (h : IsUniversalBirkhoffFeasible μ uMax t0 tf N rTarget X U) :
    universalBirkhoffCost t0 tf N U ≤ uMax * (tf - t0) :=
  universalBirkhoffCost_le_uMax_mul h.intervals_pos h.time_le h.control_le

/-! ### Adaptive Birkhoff nodes, integral pullback, and PDF-scaled constraints -/

/-- Normalized adaptive time coordinate
$t_{\mathrm{norm},j} = F_X^{-1}\!\left(\frac{\tau_j + 1}{2}\right) \in [0, 1]$ at the $j$-th
LGL node. -/
noncomputable def adaptiveNormNode (f : ℝ → ℝ) (N : ℕ) (j : Fin (N + 1)) : ℝ :=
  invClusteringCdf f (tauNorm (Quadrature.gaussLobattoNodes N j))

/-- Function-level unfolding of `adaptiveNormNode`. -/
theorem adaptiveNormNode_def (f : ℝ → ℝ) (N : ℕ) :
    adaptiveNormNode f N =
      fun j ↦ invClusteringCdf f (tauNorm (Quadrature.gaussLobattoNodes N j)) := rfl

/-- Pointwise evaluation of `adaptiveNormNode`. -/
@[grind =] theorem adaptiveNormNode_apply (f : ℝ → ℝ) (N : ℕ) (j : Fin (N + 1)) :
    adaptiveNormNode f N j = invClusteringCdf f (tauNorm (Quadrature.gaussLobattoNodes N j)) := rfl

/-- Initial normalized adaptive node equals $0$. -/
@[simp] theorem adaptiveNormNode_zero {f : ℝ → ℝ} [hf : IsPosClusteringPdf f] (N : ℕ) :
    adaptiveNormNode f N 0 = 0 := by
  rw [adaptiveNormNode_apply, Quadrature.gaussLobattoNodes_zero, tauNorm_neg_one,
    invClusteringCdf_zero]

/-- Final normalized adaptive node equals $1$ whenever $1 \le N$. -/
@[simp] theorem adaptiveNormNode_last {f : ℝ → ℝ} [hf : IsPosClusteringPdf f] {N : ℕ}
    (hN : 1 ≤ N) : adaptiveNormNode f N (Fin.last N) = 1 := by
  rw [adaptiveNormNode_apply, Quadrature.gaussLobattoNodes_last hN, tauNorm_one,
    invClusteringCdf_one]

/-- Every normalized adaptive node lies in $[0, 1]$ under a positive clustering PDF. -/
theorem adaptiveNormNode_mem_Icc {f : ℝ → ℝ} (hf : IsPosClusteringPdf f) (N : ℕ)
    (j : Fin (N + 1)) : adaptiveNormNode f N j ∈ Set.Icc 0 1 :=
  invClusteringCdf_mem_Icc (@IsPosClusteringPdf.toIsClusteringPdf _ hf)
    (mapsTo_tauNorm_Icc (Quadrature.gaussLobattoNodes_mem_Icc N j))

/-- Physical time of the $j$-th adaptive collocation node under the nonlinear PDF/CDF mapping
$t_j = \phi(\tau_j) = t_f F_X^{-1}((\tau_j + 1)/2)$. -/
noncomputable def adaptivePhysicalNode (f : ℝ → ℝ) (tf : ℝ) (N : ℕ) (j : Fin (N + 1)) : ℝ :=
  adaptiveTimeMap f tf (Quadrature.gaussLobattoNodes N j)

/-- Function-level unfolding of `adaptivePhysicalNode`. -/
theorem adaptivePhysicalNode_def (f : ℝ → ℝ) (tf : ℝ) (N : ℕ) :
    adaptivePhysicalNode f tf N =
      fun j ↦ adaptiveTimeMap f tf (Quadrature.gaussLobattoNodes N j) := rfl

/-- Pointwise evaluation of `adaptivePhysicalNode`. -/
@[grind =] theorem adaptivePhysicalNode_apply (f : ℝ → ℝ) (tf : ℝ) (N : ℕ) (j : Fin (N + 1)) :
    adaptivePhysicalNode f tf N j = adaptiveTimeMap f tf (Quadrature.gaussLobattoNodes N j) := rfl

/-- Initial adaptive physical node equals $0$. -/
@[simp] theorem adaptivePhysicalNode_zero {f : ℝ → ℝ} [hf : IsPosClusteringPdf f] (tf : ℝ)
    (N : ℕ) : adaptivePhysicalNode f tf N 0 = 0 := by
  rw [adaptivePhysicalNode_apply, Quadrature.gaussLobattoNodes_zero, adaptiveTimeMap_neg_one]

/-- Final adaptive physical node equals $t_f$ whenever $1 \le N$. -/
@[simp] theorem adaptivePhysicalNode_last {f : ℝ → ℝ} [hf : IsPosClusteringPdf f] (tf : ℝ)
    {N : ℕ} (hN : 1 ≤ N) : adaptivePhysicalNode f tf N (Fin.last N) = tf := by
  rw [adaptivePhysicalNode_apply, Quadrature.gaussLobattoNodes_last hN, adaptiveTimeMap_one]

/-- Under a strictly positive clustering PDF and $t_f > 0$, the adaptive physical nodes ($1 \le N$)
are strictly increasing. -/
theorem strictMono_adaptivePhysicalNode {f : ℝ → ℝ} (hf : IsPosClusteringPdf f) {tf : ℝ}
    (htf : 0 < tf) {N : ℕ} (hN : 1 ≤ N) : StrictMono (adaptivePhysicalNode f tf N) :=
  fun i j hij ↦ strictMonoOn_adaptiveTimeMap hf htf (Quadrature.gaussLobattoNodes_mem_Icc N i)
    (Quadrature.gaussLobattoNodes_mem_Icc N j) (Quadrature.strictMono_gaussLobattoNodes hN hij)

/-- Every adaptive physical node lies in $[0, t_f]$ whenever $t_f \ge 0$. -/
theorem adaptivePhysicalNode_mem_Icc {f : ℝ → ℝ} (hf : IsPosClusteringPdf f) {tf : ℝ}
    (htf : 0 ≤ tf) (N : ℕ) (j : Fin (N + 1)) :
    adaptivePhysicalNode f tf N j ∈ Set.Icc 0 tf :=
  mapsTo_adaptiveTimeMap_Icc hf htf (Quadrature.gaussLobattoNodes_mem_Icc N j)

/-- Continuous integral pullback under the adaptive time mapping $\phi$:
$\int_0^{\phi(\tau_k)} g(t)\,\mathrm{d}t = \int_{-1}^{\tau_k} g(\phi(\tau))\phi'(\tau)\,
\mathrm{d}\tau$. -/
theorem integral_comp_adaptiveTimeMap_eq_jacobian {f : ℝ → ℝ} (hf : IsPosClusteringPdf f)
    {tf : ℝ} (htf : 0 ≤ tf) {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc 0 tf)) {τk : ℝ}
    (hτk : τk ∈ Set.Icc (-1) 1) :
    ∫ t in (0 : ℝ)..adaptiveTimeMap f tf τk, g t =
      ∫ τ in (-1 : ℝ)..τk, g (adaptiveTimeMap f tf τ) * adaptiveTimeJacobian f tf τ := by
  rcases eq_or_lt_of_le htf with rfl | htf_pos
  · have hzero : adaptiveTimeMap f 0 τk = 0 := by simp [adaptiveTimeMap_apply]
    simp [hzero, adaptiveTimeJacobian_apply]
  · let L : ℝ → ℝ := fun τ ↦ ∫ t in (0 : ℝ)..adaptiveTimeMap f tf τ, g t
    let h : ℝ → ℝ := fun τ ↦ g (adaptiveTimeMap f tf τ) * adaptiveTimeJacobian f tf τ
    let R : ℝ → ℝ := fun τ ↦ ∫ s in (-1 : ℝ)..τ, h s
    have hL_init : L (-1) = 0 := by
      simp [L, @adaptiveTimeMap_neg_one _ hf tf]
    have hR_init : R (-1) = 0 := by
      simp [R]
    have hmaps := mapsTo_adaptiveTimeMap_Icc hf htf
    have hcont_h : ContinuousOn h (Set.Icc (-1) 1) :=
      (hg.comp (continuousOn_adaptiveTimeMap hf tf) hmaps).mul
        (continuousOn_adaptiveTimeJacobian hf tf)
    have hderiv_diff : ∀ τ ∈ Set.Icc (-1 : ℝ) 1,
        HasDerivWithinAt (fun s ↦ L s - R s) 0 (Set.Icc (-1) 1) τ := by
      intro τ hτ
      have hu : adaptiveTimeMap f tf τ ∈ Set.Icc 0 tf := hmaps hτ
      have hG_int : IntervalIntegrable g volume 0 (adaptiveTimeMap f tf τ) :=
        (hg.mono (Set.uIcc_subset_Icc ⟨le_rfl, htf⟩ hu)).intervalIntegrable
      have hG_deriv :
          HasDerivWithinAt (fun u ↦ ∫ t in (0 : ℝ)..u, g t)
            (g (adaptiveTimeMap f tf τ)) (Set.Icc 0 tf) (adaptiveTimeMap f tf τ) := by
        have hfact : Fact (adaptiveTimeMap f tf τ ∈ Set.Icc 0 tf) := ⟨hu⟩
        exact intervalIntegral.integral_hasDerivWithinAt_right hG_int
          (hg.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc _) (hg _ hu)
      have hL_deriv : HasDerivWithinAt L (h τ) (Set.Icc (-1) 1) τ :=
        hG_deriv.comp τ (hasDerivWithinAt_adaptiveTimeMap hf tf hτ) hmaps
      have hR_int : IntervalIntegrable h volume (-1) τ :=
        (hcont_h.mono (Set.uIcc_subset_Icc ⟨le_rfl, by norm_num⟩ hτ)).intervalIntegrable
      have hR_deriv : HasDerivWithinAt R (h τ) (Set.Icc (-1) 1) τ := by
        have hfact : Fact (τ ∈ Set.Icc (-1 : ℝ) 1) := ⟨hτ⟩
        exact intervalIntegral.integral_hasDerivWithinAt_right hR_int
          (hcont_h.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc τ) (hcont_h τ hτ)
      simpa only [sub_self] using hL_deriv.fun_sub hR_deriv
    have hlip := (convex_Icc (-1 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (C := 0) hderiv_diff (fun _ _ ↦ by simp) ⟨le_rfl, by norm_num⟩ hτk
    rw [zero_mul, norm_le_zero_iff, sub_eq_zero, hL_init, hR_init, sub_zero, sub_eq_zero] at hlip
    exact hlip

/-- Continuous state-dynamics integral pullback under the adaptive PDF/CDF mapping:
$\int_0^{\phi(\tau_k)} g(t)\,\mathrm{d}t =
t_f \int_{-1}^{\tau_k} g(\phi(\tau)) \frac{1}{2 f_X(t_{\mathrm{norm}}(\tau))}\,\mathrm{d}\tau$. -/
theorem integral_comp_adaptiveTimeMap_eq {f : ℝ → ℝ} (hf : IsPosClusteringPdf f) {tf : ℝ}
    (htf : 0 ≤ tf) {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc 0 tf)) {τk : ℝ}
    (hτk : τk ∈ Set.Icc (-1) 1) :
    ∫ t in (0 : ℝ)..adaptiveTimeMap f tf τk, g t =
      tf * ∫ τ in (-1 : ℝ)..τk,
        g (adaptiveTimeMap f tf τ) * (1 / (2 * f (invClusteringCdf f (tauNorm τ)))) := by
  rw [integral_comp_adaptiveTimeMap_eq_jacobian hf htf hg hτk,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun τ _ ↦ ?_
  rw [adaptiveTimeJacobian_apply]
  ring

/-- Continuous fuel-cost integral pullback under the adaptive PDF/CDF mapping:
$J = \int_0^{t_f} \|\mathbf{u}(t)\|\,\mathrm{d}t =
\int_{-1}^{1} \|\mathbf{u}(\phi(\tau))\|\,\phi'(\tau)\,\mathrm{d}\tau$. -/
theorem fuelCost_eq_integral_adaptiveTimeMap {f : ℝ → ℝ} (hf : IsPosClusteringPdf f) {tf : ℝ}
    (htf : 0 ≤ tf) {u : ℝ → Vec3} (hu : ContinuousOn u (Set.Icc 0 tf)) :
    fuelCost 0 tf u =
      ∫ τ in (-1 : ℝ)..1, ‖u (adaptiveTimeMap f tf τ)‖ * adaptiveTimeJacobian f tf τ := by
  rw [fuelCost_def]
  have hnorm : ContinuousOn (fun t ↦ ‖u t‖) (Set.Icc 0 tf) := hu.norm
  have h := integral_comp_adaptiveTimeMap_eq_jacobian hf htf hnorm ⟨by norm_num, le_rfl⟩
  rwa [@adaptiveTimeMap_one _ hf tf] at h

/-- Diagonal scaling entry $\frac{1}{2 f_X(t_{\mathrm{norm}, j})}$ modifying the Birkhoff matrix
under the adaptive PDF transformation. -/
noncomputable def adaptiveDiagScale (f : ℝ → ℝ) (N : ℕ) (j : Fin (N + 1)) : ℝ :=
  1 / (2 * f (adaptiveNormNode f N j))

/-- Function-level unfolding of `adaptiveDiagScale`. -/
theorem adaptiveDiagScale_def (f : ℝ → ℝ) (N : ℕ) :
    adaptiveDiagScale f N = fun j ↦ 1 / (2 * f (adaptiveNormNode f N j)) := rfl

/-- Pointwise evaluation of `adaptiveDiagScale`. -/
@[grind =] theorem adaptiveDiagScale_apply (f : ℝ → ℝ) (N : ℕ) (j : Fin (N + 1)) :
    adaptiveDiagScale f N j = 1 / (2 * f (adaptiveNormNode f N j)) := rfl

/-- Strict positivity of every adaptive diagonal scaling factor under `IsPosClusteringPdf f`. -/
theorem adaptiveDiagScale_pos {f : ℝ → ℝ} (hf : IsPosClusteringPdf f) (N : ℕ)
    (j : Fin (N + 1)) : 0 < adaptiveDiagScale f N j :=
  div_pos one_pos (mul_pos two_pos (hf.pos _ (adaptiveNormNode_mem_Icc hf N j)))

/-- Modified Birkhoff state collocation right-hand side under adaptive PDF node placement:
$\mathbf{x}_0 + t_f \sum_{j=0}^N \mathbf{B}_{kj} \frac{1}{2 f_X(t_{\mathrm{norm}, j})}
\mathbf{F}_j$. -/
noncomputable def adaptiveBirkhoffStateRhs (f : ℝ → ℝ) (tf : ℝ) {N : ℕ}
    (x0 : SpacecraftState) (F : Fin (N + 1) → SpacecraftState) (k : Fin (N + 1)) :
    SpacecraftState :=
  x0 + tf • ∑ j : Fin (N + 1),
    (birkhoffMatrix (Quadrature.gaussLobattoNodes N) k j * adaptiveDiagScale f N j) • F j

/-- Function-level unfolding of `adaptiveBirkhoffStateRhs`. -/
theorem adaptiveBirkhoffStateRhs_def (f : ℝ → ℝ) (tf : ℝ) {N : ℕ} (x0 : SpacecraftState)
    (F : Fin (N + 1) → SpacecraftState) : adaptiveBirkhoffStateRhs f tf x0 F = fun k ↦
      x0 + tf • ∑ j : Fin (N + 1),
        (birkhoffMatrix (Quadrature.gaussLobattoNodes N) k j * adaptiveDiagScale f N j) • F j := rfl

/-- Pointwise evaluation of `adaptiveBirkhoffStateRhs`. -/
@[grind =] theorem adaptiveBirkhoffStateRhs_apply (f : ℝ → ℝ) (tf : ℝ) {N : ℕ}
    (x0 : SpacecraftState) (F : Fin (N + 1) → SpacecraftState) (k : Fin (N + 1)) :
    adaptiveBirkhoffStateRhs f tf x0 F k = x0 + tf • ∑ j : Fin (N + 1),
      (birkhoffMatrix (Quadrature.gaussLobattoNodes N) k j * adaptiveDiagScale f N j) • F j := rfl

/-- Modified fuel-efficiency objective under adaptive PDF node placement:
$J = \sum_{k=0}^N w_k \|\mathbf{u}(t_k)\| \frac{t_f}{2 f_X(t_{\mathrm{norm}, k})}$. -/
noncomputable def adaptiveBirkhoffCost (f : ℝ → ℝ) (tf : ℝ) (N : ℕ)
    (U : Fin (N + 1) → Vec3) : ℝ :=
  ∑ k : Fin (N + 1),
    Quadrature.gaussLobattoWeights N k * ‖U k‖ * (tf / (2 * f (adaptiveNormNode f N k)))

/-- Function-level unfolding of `adaptiveBirkhoffCost`. -/
theorem adaptiveBirkhoffCost_def (f : ℝ → ℝ) (tf : ℝ) (N : ℕ) (U : Fin (N + 1) → Vec3) :
    adaptiveBirkhoffCost f tf N U = ∑ k : Fin (N + 1),
      Quadrature.gaussLobattoWeights N k * ‖U k‖ * (tf / (2 * f (adaptiveNormNode f N k))) := rfl

/-- Pointwise evaluation of `adaptiveBirkhoffCost`. -/
@[grind =] theorem adaptiveBirkhoffCost_apply (f : ℝ → ℝ) (tf : ℝ) (N : ℕ)
    (U : Fin (N + 1) → Vec3) : adaptiveBirkhoffCost f tf N U = ∑ k : Fin (N + 1),
      Quadrature.gaussLobattoWeights N k * ‖U k‖ * (tf / (2 * f (adaptiveNormNode f N k))) := rfl

/-- Equivalence between the nodal adaptive Birkhoff state constraints and the matrix equation
$\mathbf{X} = \mathbf{1}\mathbf{X}_0^\top + t_f \mathbf{B} \mathrm{diag}\!\left(
\frac{1}{2 f_X(t_{\mathrm{norm}})}\right)\mathbf{F}$. -/
theorem adaptiveBirkhoffStateRhs_iff_stateMatrix {f : ℝ → ℝ} {tf : ℝ} {N : ℕ}
    {X F : Fin (N + 1) → SpacecraftState} :
    (∀ k, X k = adaptiveBirkhoffStateRhs f tf (X 0) F k) ↔
      stateMatrix X =
        initStateMatrix (N + 1) (X 0) +
          tf • (birkhoffMatrix (Quadrature.gaussLobattoNodes N) *
            Matrix.diagonal (adaptiveDiagScale f N) * stateMatrix F) := by
  have hdiag :
      birkhoffMatrix (Quadrature.gaussLobattoNodes N) * Matrix.diagonal (adaptiveDiagScale f N) =
        Matrix.of fun k j ↦
          birkhoffMatrix (Quadrature.gaussLobattoNodes N) k j * adaptiveDiagScale f N j := by
    ext k j; rw [Matrix.mul_diagonal, Matrix.of_apply]
  rw [hdiag]
  exact state_colloc_iff_stateMatrix tf
    (Matrix.of fun k j ↦
      birkhoffMatrix (Quadrature.gaussLobattoNodes N) k j * adaptiveDiagScale f N j)
    (X 0) X F

/-- Nonnegativity of `adaptiveBirkhoffCost` under a strictly positive clustering PDF, $t_f \ge 0$,
and $1 \le N$. -/
theorem adaptiveBirkhoffCost_nonneg {f : ℝ → ℝ} (hf : IsPosClusteringPdf f) {tf : ℝ}
    (htf : 0 ≤ tf) {N : ℕ} (hN : 1 ≤ N) (U : Fin (N + 1) → Vec3) :
    0 ≤ adaptiveBirkhoffCost f tf N U := by
  rw [adaptiveBirkhoffCost_apply]
  refine Finset.sum_nonneg fun k _ ↦ mul_nonneg
    (mul_nonneg (Quadrature.gaussLobattoWeights_pos hN k).le (norm_nonneg (U k)))
    (div_nonneg htf (mul_pos two_pos (hf.pos _ (adaptiveNormNode_mem_Icc hf N k))).le)

/-- Exact adaptive LGL quadrature reproduction: whenever $g(\phi(\tau)) \phi'(\tau)$ agrees on
$[-1, 1]$ with a polynomial $q$ of degree at most $2N - 1$ ($1 \le N$), the weighted adaptive
LGL quadrature equals $\int_0^{t_f} g(t)\,\mathrm{d}t$ exactly. -/
theorem sum_gaussLobattoWeights_adaptive_eq_integral {f : ℝ → ℝ} (hf : IsPosClusteringPdf f)
    {tf : ℝ} (htf : 0 ≤ tf) {N : ℕ} (hN : 1 ≤ N) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc 0 tf)) {q : ℝ[X]}
    (hq : q.degree ≤ ((2 * N - 1 : ℕ) : WithBot ℕ))
    (heq : ∀ τ ∈ Set.Icc (-1) 1,
      g (adaptiveTimeMap f tf τ) * adaptiveTimeJacobian f tf τ = q.eval τ) :
    ∑ k : Fin (N + 1),
        Quadrature.gaussLobattoWeights N k * g (adaptivePhysicalNode f tf N k) *
          (tf / (2 * f (adaptiveNormNode f N k))) =
      ∫ t in (0 : ℝ)..tf, g t := by
  have hq_nat : q.natDegree ≤ 2 * N - 1 := Polynomial.natDegree_le_of_degree_le hq
  have hsum :
      ∑ k : Fin (N + 1),
          Quadrature.gaussLobattoWeights N k * g (adaptivePhysicalNode f tf N k) *
            (tf / (2 * f (adaptiveNormNode f N k))) =
        ∑ k : Fin (N + 1),
          Quadrature.gaussLobattoWeights N k * q.eval (Quadrature.gaussLobattoNodes N k) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk_eq := heq (Quadrature.gaussLobattoNodes N k) (Quadrature.gaussLobattoNodes_mem_Icc N k)
    rw [← hk_eq, adaptivePhysicalNode_apply, adaptiveTimeJacobian_apply, adaptiveNormNode_apply,
      mul_assoc]
  rw [hsum, Quadrature.sum_gaussLobattoWeights_mul_eval hN hq_nat]
  have hint_eq :
      ∫ x in (-1 : ℝ)..1, q.eval x =
        ∫ τ in (-1 : ℝ)..1, g (adaptiveTimeMap f tf τ) * adaptiveTimeJacobian f tf τ := by
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hτ
    exact (heq τ hτ).symm
  rw [hint_eq]
  have hpull := integral_comp_adaptiveTimeMap_eq_jacobian hf htf hg ⟨by norm_num, le_rfl⟩
  rw [@adaptiveTimeMap_one _ hf tf] at hpull
  exact hpull.symm

/-- For the uniform density $f \equiv 1$, the adaptive physical nodes reduce identically to the
standard affine LGL physical nodes on $[0, t_f]$. -/
theorem adaptivePhysicalNode_const_one (tf : ℝ) (N : ℕ) :
    adaptivePhysicalNode (fun _ ↦ 1) tf N = lglPhysicalNode 0 tf N := by
  funext j
  rw [adaptivePhysicalNode_apply, lglPhysicalNode_apply]
  exact adaptiveTimeMap_const_one tf (Quadrature.gaussLobattoNodes_mem_Icc N j)

/-- For the uniform density $f \equiv 1$, the adaptive Birkhoff cost reduces identically to the
universal Birkhoff cost on $[0, t_f]$. -/
theorem adaptiveBirkhoffCost_const_one (tf : ℝ) (N : ℕ) (U : Fin (N + 1) → Vec3) :
    adaptiveBirkhoffCost (fun _ ↦ 1) tf N U = universalBirkhoffCost 0 tf N U := by
  rw [adaptiveBirkhoffCost_apply, universalBirkhoffCost_apply, sub_zero]
  simp only [mul_one, ← Finset.sum_mul]; ring

/-- For the uniform density $f \equiv 1$, the adaptive Birkhoff state right-hand side reduces
identically to the universal Birkhoff state right-hand side on $[0, t_f]$. -/
theorem adaptiveBirkhoffStateRhs_const_one (tf : ℝ) {N : ℕ} (x0 : SpacecraftState)
    (F : Fin (N + 1) → SpacecraftState) (k : Fin (N + 1)) :
    adaptiveBirkhoffStateRhs (fun _ ↦ 1) tf x0 F k =
      x0 + (tf / 2) • ∑ j : Fin (N + 1),
        birkhoffMatrix (Quadrature.gaussLobattoNodes N) k j • F j := by
  rw [adaptiveBirkhoffStateRhs_apply]
  congr 1
  have hsum : ∑ j : Fin (N + 1), (birkhoffMatrix (Quadrature.gaussLobattoNodes N) k j *
        adaptiveDiagScale (fun _ ↦ 1) N j) • F j =
      (1 / 2 : ℝ) • ∑ j : Fin (N + 1),
        birkhoffMatrix (Quadrature.gaussLobattoNodes N) k j • F j := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [adaptiveDiagScale_apply, mul_one, mul_comm, smul_smul]
  rw [hsum, smul_smul, mul_one_div]

/-- Convergence of adaptive physical nodes driven by `truncatedGaussianPdf μ σ` to standard
affine LGL nodes on $[0, t_f]$ as $\sigma \to \infty$. -/
theorem tendsto_adaptivePhysicalNode_truncatedGaussianPdf (μ tf : ℝ) (N : ℕ) (j : Fin (N + 1)) :
    Tendsto (fun σ ↦ adaptivePhysicalNode (truncatedGaussianPdf μ σ) tf N j)
      atTop (𝓝 (lglPhysicalNode 0 tf N j)) :=
  (tendstoUniformlyOn_adaptiveTimeMap_truncatedGaussianPdf μ tf).tendsto_at
    (Quadrature.gaussLobattoNodes_mem_Icc N j)

/-- Convergence of adaptive physical nodes driven by `floorBlendedPdf ε (truncatedGaussianPdf μ σ)`
to standard affine LGL nodes on $[0, t_f]$ as $\sigma \to \infty$ ($\varepsilon \in (0, 1)$). -/
theorem tendsto_adaptivePhysicalNode_floorBlendedPdf (μ tf : ℝ) {ε : ℝ}
    (hε : ε ∈ Set.Ioo 0 1) (N : ℕ) (j : Fin (N + 1)) :
    Tendsto (fun σ ↦ adaptivePhysicalNode (floorBlendedPdf ε (truncatedGaussianPdf μ σ)) tf N j)
      atTop (𝓝 (lglPhysicalNode 0 tf N j)) :=
  (tendstoUniformlyOn_adaptiveTimeMap_floorBlendedPdf μ tf hε).tendsto_at
    (Quadrature.gaussLobattoNodes_mem_Icc N j)

private lemma tendsto_finset_sum_univ {α ι M : Type*} {p : Filter α}
    [AddCommMonoid M] [TopologicalSpace M] [ContinuousAdd M] [Fintype ι]
    (f : ι → α → M) (g : ι → M) (hf : ∀ i : ι, Tendsto (f i) p (𝓝 (g i))) :
    Tendsto (fun x ↦ ∑ i : ι, f i x) p (𝓝 (∑ i : ι, g i)) := by
  classical
  have h : ∀ s : Finset ι, Tendsto (fun x ↦ ∑ i ∈ s, f i x) p (𝓝 (∑ i ∈ s, g i)) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => exact tendsto_const_nhds
    | insert a s ha ih => simp only [Finset.sum_insert ha]; exact (hf a).add ih
  exact h Finset.univ

private lemma adaptiveBirkhoffCost_eq_sum_jacobian (f : ℝ → ℝ) (tf : ℝ) (N : ℕ)
    (U : Fin (N + 1) → Vec3) : adaptiveBirkhoffCost f tf N U = ∑ k : Fin (N + 1),
      Quadrature.gaussLobattoWeights N k * ‖U k‖ *
        adaptiveTimeJacobian f tf (Quadrature.gaussLobattoNodes N k) := rfl

private lemma universalBirkhoffCost_zero_eq_sum (tf : ℝ) (N : ℕ) (U : Fin (N + 1) → Vec3) :
    universalBirkhoffCost 0 tf N U =
      ∑ k : Fin (N + 1), Quadrature.gaussLobattoWeights N k * ‖U k‖ * (tf / 2) := by
  rw [universalBirkhoffCost_apply, sub_zero, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Convergence of `adaptiveBirkhoffCost` driven by `truncatedGaussianPdf μ σ` to
`universalBirkhoffCost 0 tf N U` as $\sigma \to \infty$. -/
theorem tendsto_adaptiveBirkhoffCost_truncatedGaussianPdf (μ tf : ℝ) (N : ℕ)
    (U : Fin (N + 1) → Vec3) :
    Tendsto (fun σ ↦ adaptiveBirkhoffCost (truncatedGaussianPdf μ σ) tf N U)
      atTop (𝓝 (universalBirkhoffCost 0 tf N U)) := by
  simp_rw [adaptiveBirkhoffCost_eq_sum_jacobian, universalBirkhoffCost_zero_eq_sum]
  exact tendsto_finset_sum_univ _ _ fun k ↦ tendsto_const_nhds.mul
    ((tendstoUniformlyOn_adaptiveTimeJacobian_truncatedGaussianPdf μ tf).tendsto_at
      (Quadrature.gaussLobattoNodes_mem_Icc N k))

/-- Convergence of `adaptiveBirkhoffCost` driven by `floorBlendedPdf ε (truncatedGaussianPdf μ σ)`
to `universalBirkhoffCost 0 tf N U` as $\sigma \to \infty$ ($\varepsilon \in (0, 1)$). -/
theorem tendsto_adaptiveBirkhoffCost_floorBlendedPdf (μ tf : ℝ) {ε : ℝ}
    (hε : ε ∈ Set.Ioo 0 1) (N : ℕ) (U : Fin (N + 1) → Vec3) :
    Tendsto
      (fun σ ↦ adaptiveBirkhoffCost (floorBlendedPdf ε (truncatedGaussianPdf μ σ)) tf N U)
      atTop (𝓝 (universalBirkhoffCost 0 tf N U)) := by
  simp_rw [adaptiveBirkhoffCost_eq_sum_jacobian, universalBirkhoffCost_zero_eq_sum]
  exact tendsto_finset_sum_univ _ _ fun k ↦ tendsto_const_nhds.mul
    ((tendstoUniformlyOn_adaptiveTimeJacobian_floorBlendedPdf μ tf hε).tendsto_at
      (Quadrature.gaussLobattoNodes_mem_Icc N k))

private lemma stateCoords_adaptiveBirkhoffStateRhs_eq (f : ℝ → ℝ) (tf : ℝ) {N : ℕ}
    (x0 : SpacecraftState) (F : Fin (N + 1) → SpacecraftState) (k : Fin (N + 1)) (i : Fin 6) :
    stateCoords (adaptiveBirkhoffStateRhs f tf x0 F k) i =
      stateCoords x0 i + ∑ j : Fin (N + 1),
        (birkhoffMatrix (Quadrature.gaussLobattoNodes N) k j * stateCoords (F j) i) *
          adaptiveTimeJacobian f tf (Quadrature.gaussLobattoNodes N j) := by
  rw [adaptiveBirkhoffStateRhs_apply]
  simp only [map_add, map_smul, map_sum, Finset.sum_apply, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Finset.mul_sum, adaptiveDiagScale_apply, adaptiveTimeJacobian_apply,
    adaptiveNormNode_apply]
  congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma stateCoords_universalBirkhoffStateRhs_eq (tf : ℝ) {N : ℕ} (x0 : SpacecraftState)
    (F : Fin (N + 1) → SpacecraftState) (k : Fin (N + 1)) (i : Fin 6) :
    stateCoords (x0 + (tf / 2) •
        ∑ j : Fin (N + 1), birkhoffMatrix (Quadrature.gaussLobattoNodes N) k j • F j) i =
      stateCoords x0 i + ∑ j : Fin (N + 1),
        (birkhoffMatrix (Quadrature.gaussLobattoNodes N) k j * stateCoords (F j) i) * (tf / 2) := by
  simp only [map_add, map_smul, map_sum, Finset.sum_apply, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Coordinatewise convergence of the adaptive Birkhoff state constraint right-hand side driven by
`truncatedGaussianPdf μ σ` to the universal Birkhoff state constraint right-hand side as
$\sigma \to \infty$. -/
theorem tendsto_adaptiveBirkhoffStateRhs_truncatedGaussianPdf (μ tf : ℝ) {N : ℕ}
    (x0 : SpacecraftState) (F : Fin (N + 1) → SpacecraftState) (k : Fin (N + 1)) (i : Fin 6) :
    Tendsto
      (fun σ ↦ stateCoords (adaptiveBirkhoffStateRhs (truncatedGaussianPdf μ σ) tf x0 F k) i)
      atTop
      (𝓝 (stateCoords (x0 + (tf / 2) •
        ∑ j : Fin (N + 1), birkhoffMatrix (Quadrature.gaussLobattoNodes N) k j • F j) i)) := by
  simp_rw [stateCoords_adaptiveBirkhoffStateRhs_eq, stateCoords_universalBirkhoffStateRhs_eq]
  exact tendsto_const_nhds.add (tendsto_finset_sum_univ _ _ fun j ↦ tendsto_const_nhds.mul
    ((tendstoUniformlyOn_adaptiveTimeJacobian_truncatedGaussianPdf μ tf).tendsto_at
      (Quadrature.gaussLobattoNodes_mem_Icc N j)))

/-- Coordinatewise convergence of the adaptive Birkhoff state constraint right-hand side driven by
`floorBlendedPdf ε (truncatedGaussianPdf μ σ)` to the universal Birkhoff state constraint
right-hand side as $\sigma \to \infty$ ($\varepsilon \in (0, 1)$). -/
theorem tendsto_adaptiveBirkhoffStateRhs_floorBlendedPdf (μ tf : ℝ) {ε : ℝ}
    (hε : ε ∈ Set.Ioo 0 1) {N : ℕ} (x0 : SpacecraftState) (F : Fin (N + 1) → SpacecraftState)
    (k : Fin (N + 1)) (i : Fin 6) :
    Tendsto
      (fun σ ↦ stateCoords (adaptiveBirkhoffStateRhs
        (floorBlendedPdf ε (truncatedGaussianPdf μ σ)) tf x0 F k) i)
      atTop
      (𝓝 (stateCoords (x0 + (tf / 2) •
        ∑ j : Fin (N + 1), birkhoffMatrix (Quadrature.gaussLobattoNodes N) k j • F j) i)) := by
  simp_rw [stateCoords_adaptiveBirkhoffStateRhs_eq, stateCoords_universalBirkhoffStateRhs_eq]
  exact tendsto_const_nhds.add (tendsto_finset_sum_univ _ _ fun j ↦ tendsto_const_nhds.mul
    ((tendstoUniformlyOn_adaptiveTimeJacobian_floorBlendedPdf μ tf hε).tendsto_at
      (Quadrature.gaussLobattoNodes_mem_Icc N j)))

/-! ### Collision avoidance pipeline and keep-out feasibility -/

/-- Conjunction detection predicate: there exists a time $t \in [t_0, t_f]$ at which the
spacecraft-debris separation $\|\mathbf{r}(t) - \mathbf{r}_{\mathrm{deb}}(t)\|$ falls within the
detection threshold $\rho_{\mathrm{det}}$. -/
def HasDebrisConjunction (ρDet t0 tf : ℝ) (r rDeb : ℝ → Vec3) : Prop :=
  ∃ t ∈ Set.Icc t0 tf, ‖r t - rDeb t‖ ≤ ρDet

/-- Unfolding characterization of `HasDebrisConjunction`. -/
@[grind =] theorem hasDebrisConjunction_iff (ρDet t0 tf : ℝ) (r rDeb : ℝ → Vec3) :
    HasDebrisConjunction ρDet t0 tf r rDeb ↔ ∃ t ∈ Set.Icc t0 tf, ‖r t - rDeb t‖ ≤ ρDet := Iff.rfl

/-- Discrete nodal keep-out constraint: $\|\mathbf{R}_k - \mathbf{r}_{\mathrm{deb}}(t_k)\| \ge
\rho_{\mathrm{KO}}$ at every collocation node $k$. -/
def IsNodalKeepOutSafe (ρKO : ℝ) {M : ℕ} (nodes : Fin M → ℝ) (R : Fin M → Vec3)
    (rDeb : ℝ → Vec3) : Prop := ∀ k : Fin M, ρKO ≤ ‖R k - rDeb (nodes k)‖

/-- Unfolding characterization of `IsNodalKeepOutSafe`. -/
@[simp, grind =] theorem isNodalKeepOutSafe_iff (ρKO : ℝ) {M : ℕ} (nodes : Fin M → ℝ)
    (R : Fin M → Vec3) (rDeb : ℝ → Vec3) :
    IsNodalKeepOutSafe ρKO nodes R rDeb ↔ ∀ k : Fin M, ρKO ≤ ‖R k - rDeb (nodes k)‖ := Iff.rfl

/-- Continuous-time keep-out constraint: $\|\mathbf{r}(t) - \mathbf{r}_{\mathrm{deb}}(t)\| \ge
\rho_{\mathrm{KO}}$ for every $t \in [t_0, t_f]$. -/
def IsContinuousKeepOutSafe (ρKO t0 tf : ℝ) (r rDeb : ℝ → Vec3) : Prop :=
  ∀ t ∈ Set.Icc t0 tf, ρKO ≤ ‖r t - rDeb t‖

/-- Unfolding characterization of `IsContinuousKeepOutSafe`. -/
@[grind =] theorem isContinuousKeepOutSafe_iff (ρKO t0 tf : ℝ) (r rDeb : ℝ → Vec3) :
    IsContinuousKeepOutSafe ρKO t0 tf r rDeb ↔ ∀ t ∈ Set.Icc t0 tf, ρKO ≤ ‖r t - rDeb t‖ := Iff.rfl

/-- Continuous keep-out safety implies discrete nodal keep-out safety along any grid contained in
$[t_0, t_f]$. -/
theorem IsContinuousKeepOutSafe.isNodalKeepOutSafe {ρKO t0 tf : ℝ} {r rDeb : ℝ → Vec3}
    (hsafe : IsContinuousKeepOutSafe ρKO t0 tf r rDeb) {M : ℕ} {nodes : Fin M → ℝ}
    (hnodes : ∀ k, nodes k ∈ Set.Icc t0 tf) :
    IsNodalKeepOutSafe ρKO nodes (fun k ↦ r (nodes k)) rDeb :=
  fun k ↦ hsafe (nodes k) (hnodes k)

/-- Feasibility conditions for the adaptive PDF-mapped Birkhoff collision avoidance NLP: a positive
clustering PDF `f`, $1 \le N$ intervals, $t_f \ge 0$, initial state match `X 0 = xInit`, nonzero
nodal radii, adaptive Birkhoff state collocation constraints, terminal rendezvous position, nodal
thrust bounds, and nodal keep-out clearance. -/
structure IsAdaptiveBirkhoffKeepOutFeasible (f : ℝ → ℝ) (μ uMax ρKO tf : ℝ) (N : ℕ)
    (xInit : SpacecraftState) (rTarget : Vec3) (rDeb : ℝ → Vec3)
    (X : Fin (N + 1) → SpacecraftState) (U : Fin (N + 1) → Vec3) : Prop where
  /-- Density `f` is a continuous, strictly positive, unit-normalized PDF on $[0, 1]$. -/
  pdf_pos : IsPosClusteringPdf f
  /-- At least one collocation interval ($1 \le N$). -/
  intervals_pos : 1 ≤ N
  /-- Nonnegative replanning horizon $0 \le t_f$. -/
  time_nonneg : 0 ≤ tf
  /-- Initial state constraint $\mathbf{X}_0 = \mathbf{x}_{\mathrm{init}}$. -/
  init_state : X 0 = xInit
  /-- Non-collision with the central body at every collocation node. -/
  pos_ne_zero : ∀ k, (X k).pos ≠ 0
  /-- Modified adaptive Birkhoff state collocation constraints. -/
  state_colloc :
    ∀ k, X k = adaptiveBirkhoffStateRhs f tf (X 0) (fun j ↦ flybyDynamics μ (X j) (U j)) k
  /-- Terminal position matches the target position at node $N$. -/
  terminal_pos : (X (Fin.last N)).pos = rTarget
  /-- Discrete thrust magnitudes obey the bound $u_{\max}$ at every node. -/
  control_le : ∀ k, ‖U k‖ ≤ uMax
  /-- Discrete nodal keep-out constraint at the adaptive physical nodes. -/
  keep_out : IsNodalKeepOutSafe ρKO (adaptivePhysicalNode f tf N) (fun k ↦ (X k).pos) rDeb

/-- Flat-PDF equivalence for the initial replanning stage: adaptive Birkhoff keep-out feasibility
with uniform density $f \equiv 1$ is equivalent to matching `xInit`, universal Birkhoff
feasibility on $[0, t_f]$, and nodal keep-out clearance at the standard LGL physical nodes. -/
theorem isAdaptiveBirkhoffKeepOutFeasible_const_one_iff
    {μ uMax ρKO tf : ℝ} {N : ℕ} {xInit : SpacecraftState} {rTarget : Vec3} {rDeb : ℝ → Vec3}
    {X : Fin (N + 1) → SpacecraftState} {U : Fin (N + 1) → Vec3} :
    IsAdaptiveBirkhoffKeepOutFeasible (fun _ ↦ 1) μ uMax ρKO tf N xInit rTarget rDeb X U ↔
      X 0 = xInit ∧
        IsUniversalBirkhoffFeasible μ uMax 0 tf N rTarget X U ∧
        IsNodalKeepOutSafe ρKO (lglPhysicalNode 0 tf N) (fun k ↦ (X k).pos) rDeb := by
  constructor
  · intro h
    refine ⟨h.init_state, ⟨h.intervals_pos, h.time_nonneg, h.pos_ne_zero, fun k ↦ ?_,
        h.terminal_pos, h.control_le⟩,
      by simpa only [adaptivePhysicalNode_const_one] using h.keep_out⟩
    rw [sub_zero, ← adaptiveBirkhoffStateRhs_const_one]
    exact h.state_colloc k
  · rintro ⟨hinit, huniv, hko⟩
    refine ⟨isPosClusteringPdf_const_one, huniv.intervals_pos, huniv.time_le, hinit,
      huniv.pos_ne_zero, fun k ↦ ?_, huniv.terminal_pos, huniv.control_le,
      by simpa only [adaptivePhysicalNode_const_one] using hko⟩
    rw [adaptiveBirkhoffStateRhs_const_one]
    have hk := huniv.state_colloc k
    rwa [sub_zero] at hk

/-- Remaining replanning time of flight $t_{\mathrm{replan}} = t^* - t_{\mathrm{det}}$ from
debris detection time $t_{\mathrm{det}}$ to the nominal rendezvous time $t^*$. -/
def replanFlightTime (tStar tDet : ℝ) : ℝ := tStar - tDet

/-- Unfolding of `replanFlightTime`. -/
@[simp, grind =] theorem replanFlightTime_apply (tStar tDet : ℝ) :
    replanFlightTime tStar tDet = tStar - tDet := rfl

/-- Normalized peak-thrust mean parameter $\mu_{\mathrm{PDF}} = t_{\mathrm{peak}} / t^*$. -/
noncomputable def peakNormalizedMean (tPeak tStar : ℝ) : ℝ := tPeak / tStar

/-- Unfolding of `peakNormalizedMean`. -/
@[simp, grind =] theorem peakNormalizedMean_apply (tPeak tStar : ℝ) :
    peakNormalizedMean tPeak tStar = tPeak / tStar := rfl

/-- Whenever debris detection precedes nominal rendezvous ($t_{\mathrm{det}} < t^*$), the
replanning flight time is strictly positive. -/
theorem replanFlightTime_pos {tStar tDet : ℝ} (ht : tDet < tStar) :
    0 < replanFlightTime tStar tDet := sub_pos.mpr ht

/-- Whenever $0 \le t_{\mathrm{det}} < t^*$ and $t_{\mathrm{peak}} \in [0, t^*]$, the normalized
peak-thrust mean $\mu_{\mathrm{PDF}} = t_{\mathrm{peak}} / t^*$ lies in $[0, 1]$. -/
theorem peakNormalizedMean_mem_Icc {tPeak tStar tDet : ℝ} (hdet : 0 ≤ tDet) (ht : tDet < tStar)
    (hpeak : tPeak ∈ Set.Icc 0 tStar) : peakNormalizedMean tPeak tStar ∈ Set.Icc 0 1 := by
  have hstar : 0 < tStar := lt_of_le_of_lt hdet ht
  exact ⟨div_nonneg hpeak.1 hstar.le, (div_le_one hstar).mpr hpeak.2⟩

/-- Validity of the adaptive truncated Gaussian clustering PDF centered at the normalized
peak-thrust time $t_{\mathrm{peak}} / t^*$ for $\sigma > 0$. -/
theorem isPosClusteringPdf_replan_truncatedGaussianPdf (tPeak tStar : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    IsPosClusteringPdf (truncatedGaussianPdf (peakNormalizedMean tPeak tStar) σ) :=
  isPosClusteringPdf_truncatedGaussianPdf _ hσ

/-- Validity of the $\varepsilon$-floor blended truncated Gaussian clustering PDF centered at
$t_{\mathrm{peak}} / t^*$ for $\sigma > 0$ and $\varepsilon \in (0, 1)$. -/
theorem isPosClusteringPdf_replan_floorBlendedPdf (tPeak tStar : ℝ) {σ ε : ℝ} (hσ : 0 < σ)
    (hε : ε ∈ Set.Ioo 0 1) :
    IsPosClusteringPdf
      (floorBlendedPdf ε (truncatedGaussianPdf (peakNormalizedMean tPeak tStar) σ)) :=
  isPosClusteringPdf_floorBlendedPdf
    (@IsPosClusteringPdf.toIsClusteringPdf _ (isPosClusteringPdf_truncatedGaussianPdf _ hσ)) hε

/-- Two-phase collision avoidance pipeline selector: branches to the replanned trajectory `xReplan`
when a conjunction with debris `rDeb` occurs on $[t_0, t_f]$ within detection range
$\rho_{\mathrm{det}}$, and retains the nominal trajectory `xNom` otherwise. -/
noncomputable def selectPipelineTrajectory (ρDet t0 tf : ℝ) (rDeb : ℝ → Vec3)
    (xNom xReplan : ℝ → SpacecraftState) : ℝ → SpacecraftState := by
  classical
  exact if HasDebrisConjunction ρDet t0 tf (fun t ↦ (xNom t).pos) rDeb then xReplan else xNom

/-- When a debris conjunction occurs, `selectPipelineTrajectory` returns `xReplan`. -/
theorem selectPipelineTrajectory_of_conjunction {ρDet t0 tf : ℝ} {rDeb : ℝ → Vec3}
    {xNom xReplan : ℝ → SpacecraftState}
    (hconj : HasDebrisConjunction ρDet t0 tf (fun t ↦ (xNom t).pos) rDeb) :
    selectPipelineTrajectory ρDet t0 tf rDeb xNom xReplan = xReplan := by
  classical
  unfold selectPipelineTrajectory; split_ifs; rfl

/-- When no debris conjunction occurs, `selectPipelineTrajectory` retains `xNom`. -/
theorem selectPipelineTrajectory_of_not_conjunction {ρDet t0 tf : ℝ} {rDeb : ℝ → Vec3}
    {xNom xReplan : ℝ → SpacecraftState}
    (hno : ¬ HasDebrisConjunction ρDet t0 tf (fun t ↦ (xNom t).pos) rDeb) :
    selectPipelineTrajectory ρDet t0 tf rDeb xNom xReplan = xNom := by
  classical
  unfold selectPipelineTrajectory; split_ifs; rfl

/-- When no conjunction occurs within $\rho_{\mathrm{det}}$ and $\rho_{\mathrm{KO}} \le
\rho_{\mathrm{det}}$, the selected nominal trajectory satisfies continuous keep-out safety with
radius $\rho_{\mathrm{KO}}$. -/
theorem isContinuousKeepOutSafe_selectPipelineTrajectory_of_not_conjunction
    {ρKO ρDet t0 tf : ℝ} {rDeb : ℝ → Vec3} {xNom xReplan : ℝ → SpacecraftState}
    (hno : ¬ HasDebrisConjunction ρDet t0 tf (fun t ↦ (xNom t).pos) rDeb)
    (hρ : ρKO ≤ ρDet) :
    IsContinuousKeepOutSafe ρKO t0 tf
      (fun t ↦ (selectPipelineTrajectory ρDet t0 tf rDeb xNom xReplan t).pos) rDeb := by
  rw [selectPipelineTrajectory_of_not_conjunction hno]
  intro t ht
  by_contra! hlt
  exact hno ⟨t, ht, hlt.le.trans hρ⟩

/-- When a conjunction occurs and the replanned trajectory satisfies continuous keep-out safety, the
pipeline selector returns a continuous keep-out safe trajectory. -/
theorem isContinuousKeepOutSafe_selectPipelineTrajectory_of_conjunction
    {ρKO ρDet t0 tf : ℝ} {rDeb : ℝ → Vec3} {xNom xReplan : ℝ → SpacecraftState}
    (hconj : HasDebrisConjunction ρDet t0 tf (fun t ↦ (xNom t).pos) rDeb)
    (hreplan : IsContinuousKeepOutSafe ρKO t0 tf (fun t ↦ (xReplan t).pos) rDeb) :
    IsContinuousKeepOutSafe ρKO t0 tf
      (fun t ↦ (selectPipelineTrajectory ρDet t0 tf rDeb xNom xReplan t).pos) rDeb := by
  rwa [selectPipelineTrajectory_of_conjunction hconj]

/-- Overall continuous keep-out safety guarantee for the two-phase pipeline selector: if
$\rho_{\mathrm{KO}} \le \rho_{\mathrm{det}}$ and any triggered replan is continuous keep-out
safe, then the selected trajectory is continuous keep-out safe on $[t_0, t_f]$. -/
theorem isContinuousKeepOutSafe_selectPipelineTrajectory
    {ρKO ρDet t0 tf : ℝ} {rDeb : ℝ → Vec3} {xNom xReplan : ℝ → SpacecraftState}
    (hρ : ρKO ≤ ρDet)
    (hreplan : HasDebrisConjunction ρDet t0 tf (fun t ↦ (xNom t).pos) rDeb →
      IsContinuousKeepOutSafe ρKO t0 tf (fun t ↦ (xReplan t).pos) rDeb) :
    IsContinuousKeepOutSafe ρKO t0 tf
      (fun t ↦ (selectPipelineTrajectory ρDet t0 tf rDeb xNom xReplan t).pos) rDeb := by
  by_cases hconj : HasDebrisConjunction ρDet t0 tf (fun t ↦ (xNom t).pos) rDeb
  · exact isContinuousKeepOutSafe_selectPipelineTrajectory_of_conjunction hconj (hreplan hconj)
  · exact isContinuousKeepOutSafe_selectPipelineTrajectory_of_not_conjunction hconj hρ

/-! ### Concrete 3D inter-node keep-out violation benchmark and feasible NLP witnesses -/

/-- Exact 3-point LGL collocation nodes on $[-1, 1]$: `![-1, 0, 1]`. -/
theorem gaussLobattoNodes_two_eq : Quadrature.gaussLobattoNodes 2 = ![-1, 0, 1] := by
  funext k
  fin_cases k
  · simp
  · have hroot := Quadrature.eval_derivative_legendre_gaussLobattoNodes
      (p := 2) (by omega) (j := 1) (by decide) (by decide)
    have hderiv2 : (Polynomial.legendre 2).derivative = Polynomial.C 3 * Polynomial.X := by
      rw [Polynomial.legendre_two, Polynomial.derivative_sub, Polynomial.derivative_C_mul,
        Polynomial.derivative_X_sq, Polynomial.derivative_C, sub_zero, ← mul_assoc,
        ← Polynomial.C_mul]
      congr 1; norm_num
    rw [hderiv2, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] at hroot
    have h0 : Quadrature.gaussLobattoNodes 2 1 = 0 :=
      (mul_eq_zero.mp hroot).resolve_left (by norm_num)
    simpa using h0
  · change Quadrature.gaussLobattoNodes 2 (Fin.last 2) = 1
    exact Quadrature.gaussLobattoNodes_last (by omega)

/-- Physical 3-point LGL nodes on $[0, 4]$: `![0, 2, 4]`. -/
theorem lglPhysicalNode_two_zero_four : lglPhysicalNode 0 4 2 = ![0, 2, 4] := by
  funext k
  rw [lglPhysicalNode_apply, gaussLobattoNodes_two_eq]
  fin_cases k <;> norm_num [affineTime_apply]

/-- Relative position vector $(192, 192, 96)\,\mathrm{km}$ at closest approach
($\|\mathbf{r}_{\mathrm{crit}}\| = 288\,\mathrm{km} < 300\,\mathrm{km}$). -/
noncomputable def benchmarkCritRelPos : Vec3 := WithLp.toLp 2 ![192, 192, 96]

/-- Relative velocity vector $(56, -28, -56)\,\mathrm{km/s}$ orthogonal to `benchmarkCritRelPos`
($\|\mathbf{v}_{\mathrm{crit}}\| = 84\,\mathrm{km/s}$). -/
noncomputable def benchmarkCritRelVel : Vec3 := WithLp.toLp 2 ![56, -28, -56]

/-- Three-dimensional moving debris position trajectory on $[0, 4]$. -/
noncomputable def benchmarkDebrisPos (t : ℝ) : Vec3 :=
  WithLp.toLp 2 ![500 + 10 * t, -200 + 5 * t, 100 - 3 * t]

/-- Three-dimensional spacecraft position trajectory generating a straight-line relative encounter
with $d(1) = 288\,\mathrm{km}$ and keep-out boundary contact $d(0) = d(2) = 300\,\mathrm{km}$. -/
noncomputable def benchmarkSpacecraftPos (t : ℝ) : Vec3 :=
  benchmarkDebrisPos t + benchmarkCritRelPos + (t - 1) • benchmarkCritRelVel

/-- Explicit strictly positive linear clustering PDF $f(s) = \frac{3}{2} - s$ on $[0, 1]$ that
concentrates collocation mass toward the early encounter window around $t = 1$. -/
noncomputable def benchmarkClusterPdf (s : ℝ) : ℝ := 3 / 2 - s

private lemma benchmarkCrit_orth : ⟪benchmarkCritRelPos, benchmarkCritRelVel⟫ = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  simp only [benchmarkCritRelPos, benchmarkCritRelVel, star_trivial, PiLp.toLp_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  norm_num

private lemma norm_benchmarkCritRelPos : ‖benchmarkCritRelPos‖ = 288 := by
  have hsq : ‖benchmarkCritRelPos‖ ^ 2 = (288 : ℝ) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    simp only [benchmarkCritRelPos, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two]
    norm_num
  nlinarith [norm_nonneg benchmarkCritRelPos]

private lemma norm_benchmarkCritRelVel : ‖benchmarkCritRelVel‖ = 84 := by
  have hsq : ‖benchmarkCritRelVel‖ ^ 2 = (84 : ℝ) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    simp only [benchmarkCritRelVel, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two]
    norm_num
  nlinarith [norm_nonneg benchmarkCritRelVel]

private lemma benchmark_relPos_sq (t : ℝ) :
    ‖benchmarkSpacecraftPos t - benchmarkDebrisPos t‖ ^ 2 =
      (288 : ℝ) ^ 2 + (84 : ℝ) ^ 2 * (t - 1) ^ 2 := by
  have hsub : benchmarkSpacecraftPos t - benchmarkDebrisPos t =
      benchmarkCritRelPos + (t - 1) • benchmarkCritRelVel := by
    simp [benchmarkSpacecraftPos, add_assoc]
  rw [hsub, norm_straightLineRelPos_sq benchmarkCrit_orth 1 t,
    norm_benchmarkCritRelPos, norm_benchmarkCritRelVel]

private lemma clusteringCdf_benchmarkClusterPdf (b : ℝ) :
    clusteringCdf benchmarkClusterPdf b = 3 / 2 * b - b ^ 2 / 2 := by
  rw [clusteringCdf_apply]
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) b,
      HasDerivAt (fun t : ℝ ↦ 3 / 2 * t - t ^ 2 / 2) (benchmarkClusterPdf x) x := fun x _ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ 3 / 2 * t) (3 / 2) x := by
      simpa using (hasDerivAt_id x).const_mul (3 / 2 : ℝ)
    have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) x x := by
      convert ((hasDerivAt_pow 2 x).div_const 2) using 1; ring
    simpa [benchmarkClusterPdf] using h1.fun_sub h2
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by unfold benchmarkClusterPdf; fun_prop : Continuous benchmarkClusterPdf).intervalIntegrable
      0 b)
  norm_num at hint
  exact hint

/-- `benchmarkClusterPdf` is a continuous, strictly positive, unit-normalized clustering PDF on
$[0, 1]$. -/
theorem isPosClusteringPdf_benchmarkClusterPdf : IsPosClusteringPdf benchmarkClusterPdf where
  continuousOn := by unfold benchmarkClusterPdf; fun_prop
  pos s hs := by unfold benchmarkClusterPdf; linarith [hs.2]
  integral_eq_one := by rw [← clusteringCdf_apply, clusteringCdf_benchmarkClusterPdf]; norm_num

/-- Concrete 3D inter-node keep-out violation witness on $[0, 4]$ with $\rho_{\mathrm{KO}} = 300$:
at all three standard LGL nodes $t \in \{0, 2, 4\}$, the spacecraft clears the keep-out sphere
($d(t_k) \ge 300$), yet at the interior closest approach $t = 1 \in [0, 4]$ the separation drops
to $288 < 300$, violating continuous-time keep-out safety. -/
theorem benchmark_lgl_nodal_safe_yet_continuous_unsafe :
    IsNodalKeepOutSafe 300 (lglPhysicalNode 0 4 2)
        (fun k ↦ benchmarkSpacecraftPos (lglPhysicalNode 0 4 2 k)) benchmarkDebrisPos ∧
      (1 : ℝ) ∈ Set.Icc 0 4 ∧
      ‖benchmarkSpacecraftPos 1 - benchmarkDebrisPos 1‖ = 288 ∧
      ‖benchmarkSpacecraftPos 1 - benchmarkDebrisPos 1‖ < 300 ∧
      ¬ IsContinuousKeepOutSafe 300 0 4 benchmarkSpacecraftPos benchmarkDebrisPos := by
  have hnodal : IsNodalKeepOutSafe 300 (lglPhysicalNode 0 4 2)
      (fun k ↦ benchmarkSpacecraftPos (lglPhysicalNode 0 4 2 k)) benchmarkDebrisPos := fun k ↦ by
    rw [lglPhysicalNode_two_zero_four]
    have hsq_ge : (300 : ℝ) ^ 2 ≤
        ‖benchmarkSpacecraftPos (![0, 2, 4] k) - benchmarkDebrisPos (![0, 2, 4] k)‖ ^ 2 := by
      rw [benchmark_relPos_sq]; fin_cases k <;> norm_num
    exact le_of_sq_le_sq hsq_ge (norm_nonneg _)
  have hcrit_mem : (1 : ℝ) ∈ Set.Icc 0 4 := ⟨by norm_num, by norm_num⟩
  have hcrit_eq : ‖benchmarkSpacecraftPos 1 - benchmarkDebrisPos 1‖ = 288 := by
    have hsq := benchmark_relPos_sq 1; norm_num at hsq
    nlinarith [norm_nonneg (benchmarkSpacecraftPos 1 - benchmarkDebrisPos 1)]
  exact ⟨hnodal, hcrit_mem, hcrit_eq, by linarith, fun hs ↦ by linarith [hs 1 hcrit_mem]⟩

/-- Concrete adaptive clustering reduction benchmark: replacing the uniform density on $[0, 4]$
($N = 2$) with `benchmarkClusterPdf` strictly decreases the temporal distance $\mathrm{sep}(2)$
to $t_{\mathrm{critical}} = 1$, and strictly reduces both `exactKeepOutViolation` and
`predictedKeepOutViolation`. -/
theorem benchmark_adaptive_clustering_reduces_violation :
    temporalSep (lglPhysicalNode 0 4 2) 1 = 1 ∧
      0 < temporalSep (adaptivePhysicalNode benchmarkClusterPdf 4 2) 1 ∧
      temporalSep (adaptivePhysicalNode benchmarkClusterPdf 4 2) 1 <
        temporalSep (lglPhysicalNode 0 4 2) 1 ∧
      exactKeepOutViolation 300 84 (temporalSep (adaptivePhysicalNode benchmarkClusterPdf 4 2) 1) <
        exactKeepOutViolation 300 84 (temporalSep (lglPhysicalNode 0 4 2) 1) ∧
      predictedKeepOutViolation 300 84
          (temporalSep (adaptivePhysicalNode benchmarkClusterPdf 4 2) 1) <
        predictedKeepOutViolation 300 84 (temporalSep (lglPhysicalNode 0 4 2) 1) := by
  have hlgl_sep : temporalSep (lglPhysicalNode 0 4 2) 1 = 1 := by
    refine le_antisymm
      (by simpa [lglPhysicalNode_two_zero_four] using temporalSep_le (lglPhysicalNode 0 4 2) 1 0)
      (Finset.le_inf' Finset.univ_nonempty _ fun k _ ↦ by
        rw [lglPhysicalNode_two_zero_four]; fin_cases k <;> norm_num)
  have hpdf := isPosClusteringPdf_benchmarkClusterPdf
  have hclust : IsClusteringPdf benchmarkClusterPdf := @IsPosClusteringPdf.toIsClusteringPdf _ hpdf
  have hinv_lo : (1 / 4 : ℝ) < invClusteringCdf benchmarkClusterPdf (1 / 2) := by
    have h := strictMonoOn_invClusteringCdf hclust
      (⟨by norm_num, by norm_num⟩ : (11 / 32 : ℝ) ∈ Set.Icc 0 1)
      (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Set.Icc 0 1) (by norm_num)
    have hcdf : clusteringCdf benchmarkClusterPdf (1 / 4) = 11 / 32 := by
      rw [clusteringCdf_benchmarkClusterPdf]; norm_num
    rwa [← hcdf, invClusteringCdf_clusteringCdf hpdf ⟨by norm_num, by norm_num⟩] at h
  have hinv_hi : invClusteringCdf benchmarkClusterPdf (1 / 2) < (1 / 2 : ℝ) := by
    have h := strictMonoOn_invClusteringCdf hclust
      (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Set.Icc 0 1)
      (⟨by norm_num, by norm_num⟩ : (5 / 8 : ℝ) ∈ Set.Icc 0 1) (by norm_num)
    have hcdf : clusteringCdf benchmarkClusterPdf (1 / 2) = 5 / 8 := by
      rw [clusteringCdf_benchmarkClusterPdf]; norm_num
    rwa [← hcdf, invClusteringCdf_clusteringCdf hpdf ⟨by norm_num, by norm_num⟩] at h
  have hnode0 : adaptivePhysicalNode benchmarkClusterPdf 4 2 0 = 0 :=
    @adaptivePhysicalNode_zero _ hpdf 4 2
  have hnode2 : adaptivePhysicalNode benchmarkClusterPdf 4 2 2 = 4 := by
    change adaptivePhysicalNode benchmarkClusterPdf 4 2 (Fin.last 2) = 4
    exact @adaptivePhysicalNode_last _ hpdf 4 2 (by omega)
  have hnode1_eq : adaptivePhysicalNode benchmarkClusterPdf 4 2 1 =
      4 * invClusteringCdf benchmarkClusterPdf (1 / 2) := by
    have h1 : Quadrature.gaussLobattoNodes 2 1 = 0 := by rw [gaussLobattoNodes_two_eq]; rfl
    rw [adaptivePhysicalNode_apply, adaptiveTimeMap_apply, h1, tauNorm_apply]; norm_num
  have hnode1_lo : 1 < adaptivePhysicalNode benchmarkClusterPdf 4 2 1 := by rw [hnode1_eq]; linarith
  have hnode1_hi : adaptivePhysicalNode benchmarkClusterPdf 4 2 1 < 2 := by rw [hnode1_eq]; linarith
  have hadapt_sep : temporalSep (adaptivePhysicalNode benchmarkClusterPdf 4 2) 1 =
      adaptivePhysicalNode benchmarkClusterPdf 4 2 1 - 1 := by
    refine le_antisymm ?_ (Finset.le_inf' Finset.univ_nonempty _ fun k _ ↦ ?_)
    · simpa [abs_of_pos (sub_pos.mpr hnode1_lo)] using
        temporalSep_le (adaptivePhysicalNode benchmarkClusterPdf 4 2) 1 1
    · fin_cases k
      · change adaptivePhysicalNode benchmarkClusterPdf 4 2 1 - 1 ≤
          |adaptivePhysicalNode benchmarkClusterPdf 4 2 0 - 1|
        rw [hnode0]; norm_num; linarith
      · exact le_abs_self _
      · change adaptivePhysicalNode benchmarkClusterPdf 4 2 1 - 1 ≤
          |adaptivePhysicalNode benchmarkClusterPdf 4 2 2 - 1|
        rw [hnode2]; norm_num; linarith
  have hsep_pos : 0 < temporalSep (adaptivePhysicalNode benchmarkClusterPdf 4 2) 1 := by
    rw [hadapt_sep]; linarith
  have hsep_lt : temporalSep (adaptivePhysicalNode benchmarkClusterPdf 4 2) 1 <
      temporalSep (lglPhysicalNode 0 4 2) 1 := by rw [hadapt_sep, hlgl_sep]; linarith
  have hviol := exactMinSep_strictAnti_and_keepOutViolation_strictMono
    (ρKO := 300) (vPerp := 84) (s1 := temporalSep (adaptivePhysicalNode benchmarkClusterPdf 4 2) 1)
    (s2 := temporalSep (lglPhysicalNode 0 4 2) 1)
    (by norm_num) (by norm_num) hsep_pos.le hsep_lt (by rw [hlgl_sep]; norm_num)
  exact ⟨hlgl_sep, hsep_pos, hsep_lt, hviol.2.1, hviol.2.2⟩

private lemma leo_pos_ne_zero (s : ℝ) :
    WithLp.toLp 2 ![7000, 0, 0] + (2 * (s + 1)) • WithLp.toLp 2 ![0, 8, 1] ≠ (0 : Vec3) := by
  intro hk
  have hk0 : (WithLp.toLp 2 ![7000, 0, 0] +
      (2 * (s + 1)) • WithLp.toLp 2 ![0, 8, 1] : Vec3) 0 = 0 := by rw [hk]; rfl
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero] at hk0
  norm_num at hk0

private lemma leo_keep_out_safe {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 4) (s : ℝ) :
    (300 : ℝ) ≤
      ‖WithLp.toLp 2 ![7000, 0, 0] + (2 * (s + 1)) • WithLp.toLp 2 ![0, 8, 1] -
        benchmarkDebrisPos t‖ := by
  have hcoord :
      (6000 : ℝ) ≤ (WithLp.toLp 2 ![7000, 0, 0] + (2 * (s + 1)) • WithLp.toLp 2 ![0, 8, 1] -
        benchmarkDebrisPos t : Vec3) 0 := by
    simp only [benchmarkDebrisPos, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero]
    linarith [ht.1, ht.2]
  have habs :
      |(WithLp.toLp 2 ![7000, 0, 0] + (2 * (s + 1)) • WithLp.toLp 2 ![0, 8, 1] -
        benchmarkDebrisPos t : Vec3) 0| ≤
      ‖WithLp.toLp 2 ![7000, 0, 0] + (2 * (s + 1)) • WithLp.toLp 2 ![0, 8, 1] -
        benchmarkDebrisPos t‖ := by
    simpa only [Real.norm_eq_abs] using
      PiLp.norm_apply_le (WithLp.toLp 2 ![7000, 0, 0] +
        (2 * (s + 1)) • WithLp.toLp 2 ![0, 8, 1] - benchmarkDebrisPos t : Vec3) 0
  linarith [le_abs_self ((WithLp.toLp 2 ![7000, 0, 0] +
    (2 * (s + 1)) • WithLp.toLp 2 ![0, 8, 1] - benchmarkDebrisPos t : Vec3) 0)]

private lemma sum_spacecraftState {ι : Type*} (s : Finset ι) (g : ι → SpacecraftState) :
    ∑ j ∈ s, g j = ⟨∑ j ∈ s, (g j).pos, ∑ j ∈ s, (g j).vel⟩ := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => simp only [Finset.sum_insert ha, ih]; ext1 <;> simp

private lemma vec3_sum_apply {ι : Type*} (s : Finset ι) (g : ι → Vec3) (i : Fin 3) :
    (∑ j ∈ s, g j) i = ∑ j ∈ s, g j i := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => simp only [Finset.sum_insert ha, PiLp.add_apply, ih]

/-- Non-degenerate 3D feasibility witness for both `IsUniversalBirkhoffFeasible` and
`IsAdaptiveBirkhoffKeepOutFeasible` ($N = 2$, $t_f = 4$, realistic LEO gravitational parameter
$\mu = 398600\,\mathrm{km}^3/\mathrm{s}^2$, nonzero 3D positions/velocities, and clustered
density `benchmarkClusterPdf`). -/
theorem exists_nondegenerate_3d_birkhoff_keepOut_feasible :
    ∃ (uMax : ℝ) (X : Fin 3 → SpacecraftState) (U : Fin 3 → Vec3),
      IsUniversalBirkhoffFeasible 398600 uMax 0 4 2 (X 2).pos X U ∧
      IsAdaptiveBirkhoffKeepOutFeasible (fun _ ↦ 1) 398600 uMax 300 4 2 (X 0) (X 2).pos
        benchmarkDebrisPos X U ∧
      ∃ (uMax' : ℝ) (X' : Fin 3 → SpacecraftState) (U' : Fin 3 → Vec3),
        IsAdaptiveBirkhoffKeepOutFeasible benchmarkClusterPdf 398600 uMax' 300 4 2 (X' 0)
          (X' 2).pos benchmarkDebrisPos X' U' := by
  let τ : Fin 3 → ℝ := Quadrature.gaussLobattoNodes 2
  have hτ_inj : Function.Injective τ := Quadrature.injective_gaussLobattoNodes 2
  let r0 : Vec3 := WithLp.toLp 2 ![7000, 0, 0]
  let v0 : Vec3 := WithLp.toLp 2 ![0, 8, 1]
  let rFun : ℝ → Vec3 := fun s ↦ r0 + (2 * (s + 1)) • v0
  let X : Fin 3 → SpacecraftState := fun k ↦ ⟨rFun (τ k), v0⟩
  let U : Fin 3 → Vec3 := fun k ↦ (398600 / ‖(X k).pos‖ ^ 3) • (X k).pos
  let uMax : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun k : Fin 3 ↦ ‖U k‖)
  have hdyn_univ : ∀ j : Fin 3, flybyDynamics 398600 (X j) (U j) = ⟨v0, 0⟩ := fun j ↦ by
    ext1
    · rfl
    · ext i
      simp only [flybyDynamics_vel, twoBodyAccel_apply, U, PiLp.smul_apply, smul_eq_mul,
        PiLp.zero_apply]
      ring
  have hcolloc_univ : ∀ k : Fin 3,
      X k = X 0 + (((4 : ℝ) - 0) / 2) • ∑ j : Fin 3,
        birkhoffMatrix τ k j • flybyDynamics 398600 (X j) (U j) := fun k ↦ by
    simp_rw [hdyn_univ]
    have hrow := birkhoffMatrix_mulVec_one hτ_inj k
    simp only [Matrix.mulVec, dotProduct, mul_one] at hrow
    have hsum : ∑ j : Fin 3, birkhoffMatrix τ k j • (⟨v0, 0⟩ : SpacecraftState) =
        (∑ j : Fin 3, birkhoffMatrix τ k j) • (⟨v0, 0⟩ : SpacecraftState) := Finset.sum_smul.symm
    rw [hsum, hrow]
    ext1
    · simp only [X, rFun, spacecraftState_add_pos, spacecraftState_smul_pos]; module
    · simp [X, spacecraftState_add_vel, spacecraftState_smul_vel]
  have huniv : IsUniversalBirkhoffFeasible 398600 uMax 0 4 2 (X 2).pos X U :=
    ⟨by omega, by norm_num, fun k ↦ leo_pos_ne_zero (τ k), hcolloc_univ, rfl,
      fun k ↦ Finset.le_sup' (fun j : Fin 3 ↦ ‖U j‖) (Finset.mem_univ k)⟩
  have hconst1 : IsAdaptiveBirkhoffKeepOutFeasible (fun _ ↦ 1) 398600 uMax 300 4 2 (X 0)
      (X 2).pos benchmarkDebrisPos X U :=
    isAdaptiveBirkhoffKeepOutFeasible_const_one_iff.mpr ⟨rfl, huniv, fun k ↦
      leo_keep_out_safe (lglPhysicalNode_mem_Icc (by norm_num : (0 : ℝ) ≤ 4) 2 k) (τ k)⟩
  let hpdf := isPosClusteringPdf_benchmarkClusterPdf
  let w : Fin 3 → ℝ := fun j ↦ benchmarkClusterPdf (adaptiveNormNode benchmarkClusterPdf 2 j)
  let X' : Fin 3 → SpacecraftState := fun k ↦ ⟨rFun (τ k), w k • v0⟩
  let gVel : Fin 3 → ℝ[X] := fun i ↦ Lagrange.interpolate Finset.univ τ (fun j ↦ (X' j).vel i)
  let vDeriv : Fin 3 → Vec3 := fun j ↦
    WithLp.toLp 2 fun i : Fin 3 ↦ (gVel i).derivative.eval (τ j)
  let U' : Fin 3 → Vec3 := fun j ↦
    (w j / 2) • vDeriv j + (398600 / ‖(X' j).pos‖ ^ 3) • (X' j).pos
  let uMax' : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun k : Fin 3 ↦ ‖U' k‖)
  have hdyn_adapt : ∀ j : Fin 3,
      flybyDynamics 398600 (X' j) (U' j) = ⟨w j • v0, (w j / 2) • vDeriv j⟩ := fun j ↦ by
    ext1
    · rfl
    · ext i
      simp only [flybyDynamics_vel, twoBodyAccel_apply, U', PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul]
      ring
  have hcolloc_adapt : ∀ k : Fin 3,
      X' k = adaptiveBirkhoffStateRhs benchmarkClusterPdf 4 (X' 0)
        (fun j ↦ flybyDynamics 398600 (X' j) (U' j)) k := fun k ↦ by
    rw [adaptiveBirkhoffStateRhs_apply, Finset.smul_sum, sum_spacecraftState]
    have hcoeff_pos : ∀ j : Fin 3,
        (4 : ℝ) * (birkhoffMatrix (Quadrature.gaussLobattoNodes 2) k j *
          adaptiveDiagScale benchmarkClusterPdf 2 j) * w j =
          2 * birkhoffMatrix (Quadrature.gaussLobattoNodes 2) k j := fun j ↦ by
      have hfne : w j ≠ 0 := (hpdf.pos _ (adaptiveNormNode_mem_Icc hpdf 2 j)).ne'
      rw [adaptiveDiagScale_apply]; change 4 * (_ * (1 / (2 * w j))) * w j = _
      field_simp [hfne]; ring
    have hcoeff_vel : ∀ j : Fin 3,
        (4 : ℝ) * (birkhoffMatrix (Quadrature.gaussLobattoNodes 2) k j *
          adaptiveDiagScale benchmarkClusterPdf 2 j) * (w j / 2) =
          birkhoffMatrix (Quadrature.gaussLobattoNodes 2) k j := fun j ↦ by
      have hfne : w j ≠ 0 := (hpdf.pos _ (adaptiveNormNode_mem_Icc hpdf 2 j)).ne'
      rw [adaptiveDiagScale_apply]; change 4 * (_ * (1 / (2 * w j))) * (w j / 2) = _
      field_simp [hfne]; ring
    ext1
    · simp only [spacecraftState_add_pos, spacecraftState_smul_pos, hdyn_adapt, smul_smul]
      have hsum :
          ∑ j : Fin 3, (4 * (birkhoffMatrix (Quadrature.gaussLobattoNodes 2) k j *
              adaptiveDiagScale benchmarkClusterPdf 2 j) * w j) • v0 =
            (2 * ∑ j : Fin 3, birkhoffMatrix τ k j) • v0 := by
        rw [Finset.mul_sum, Finset.sum_smul]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [hcoeff_pos j]
      have hrow := birkhoffMatrix_mulVec_one hτ_inj k
      simp only [Matrix.mulVec, dotProduct, mul_one] at hrow
      rw [hsum, hrow]; dsimp only [X', rFun]; module
    · ext i
      simp only [spacecraftState_add_vel, spacecraftState_smul_vel, hdyn_adapt, smul_smul,
        PiLp.add_apply, vec3_sum_apply, PiLp.smul_apply, smul_eq_mul]
      have hsum :
          ∑ j : Fin 3, 4 * (birkhoffMatrix (Quadrature.gaussLobattoNodes 2) k j *
              adaptiveDiagScale benchmarkClusterPdf 2 j) * (w j / 2) * (vDeriv j) i =
            ∑ j : Fin 3, birkhoffMatrix τ k j * (gVel i).derivative.eval (τ j) :=
        Finset.sum_congr rfl fun j _ ↦ by rw [hcoeff_vel j]
      rw [hsum]
      have hdeg : (gVel i).degree ≤ ((2 + 1 : ℕ) : WithBot ℕ) := by
        have hlt := Lagrange.degree_interpolate_lt (s := Finset.univ)
          (r := fun j ↦ (X' j).vel i) hτ_inj.injOn
        simp only [Finset.card_univ, Fintype.card_fin] at hlt; exact hlt.le
      have hpoly := birkhoffMatrix_mulVec_poly_deriv hτ_inj hdeg k
      rw [Lagrange.eval_interpolate_at_node _ hτ_inj.injOn (Finset.mem_univ k),
        Lagrange.eval_interpolate_at_node _ hτ_inj.injOn (Finset.mem_univ 0)] at hpoly
      exact hpoly
  have hadapt : IsAdaptiveBirkhoffKeepOutFeasible benchmarkClusterPdf 398600 uMax' 300 4 2
      (X' 0) (X' 2).pos benchmarkDebrisPos X' U' :=
    ⟨hpdf, by omega, by norm_num, rfl, fun k ↦ leo_pos_ne_zero (τ k), hcolloc_adapt, rfl,
      fun k ↦ Finset.le_sup' (fun j : Fin 3 ↦ ‖U' j‖) (Finset.mem_univ k),
      fun k ↦ leo_keep_out_safe
        (adaptivePhysicalNode_mem_Icc hpdf (by norm_num : (0 : ℝ) ≤ 4) 2 k) (τ k)⟩
  exact ⟨uMax, X, U, huniv, hconst1, uMax', X', U', hadapt⟩

end Papers.arxiv_2610_12827
