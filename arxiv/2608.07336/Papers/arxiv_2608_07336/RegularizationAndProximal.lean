module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Bemporad, Tatiana Tatarenko,
   "Solving Monotone Linear-Quadratic Generalized Nash Equilibrium Problems via Quadratic
   Programming", arXiv:2608.07336 (v1), https://arxiv.org/abs/2608.07336v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Variational.InfimalConvolution
public import PaperLib.Optimization.FirstOrder.GulerProximal
public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2608_07336.QPReformulation

/-!
# QP Regularization and Accelerated Proximal-Point Iterations (`arXiv:2608.07336v1`)

Formalization in Lean under standard Lean axioms of Sections 4.1 and 4.2 of Alberto Bemporad and
Tatiana Tatarenko, *Solving Monotone Linear-Quadratic Generalized Nash Equilibrium Problems via
Quadratic Programming* (`arXiv:2608.07336v1`, `main.tex`,
lines 345–492).

## Main declarations

In `namespace Papers.arxiv_2608_07336`:
- Section 4.1 (`QP Regularization`): `regPrimalDualQPObj`, `regPrimalDualQPPackedObj`,
  `regPrimalDualQPPackedObj_packPrimalDual`, `regPrimalDualQPPackedObj_comb_add_norm_sq_le`,
  `strictConvexOn_regPrimalDualQPPackedObj`, `existsUnique_isMinOn_regPrimalDualQP`,
  `regPrimalDualSol`, `regPrimalX`, `regDualLam`, `regDualNu`, `regComplGap`,
  `prop_eps_gne_eq_of_isMinOn`, `isBigO_regComplGap_nhdsWithin_zero`, `prop_eps_gne_eq`.
- Remark 4.2 (`Minimum-Norm Tikhonov Selection`): `primalDualOptimalSet`,
  `mem_primalDualOptimalSet_iff_isJointKKT`, `isClosed_primalDualOptimalSet`,
  `convex_primalDualOptimalSet`, `minNormJointKKT`, `isJointKKT_minNormJointKKT`,
  `isVGNE_fst_minNormJointKKT`, `tendsto_regPrimalDualSol_minNormJointKKT`,
  `tendsto_regPrimalX_minNormJointKKT`, `exists_regPrimalX_limit_ne_minNorm_isVGNE`.
- Section 4.2 (`Accelerated Proximal-Point QP Iterations`): `primalDualNonsmoothObj`,
  `isMinOn_univ_primalDualNonsmoothProx_iff`, `IsPrimalDualNonsmoothAPPSeq`,
  `isPrimalDualNonsmoothAPPSeq_iff_isGulerProxSeq`, `primalDualGulerSeq`,
  `primalDualGulerExtrap`, `primalDualGulerX`, `primalDualGulerConstSeq`,
  `primalDualGulerConstX`, `isAppGNE_of_isGulerProxSeq_sum_sqrt`,
  `isAppGNE_primalDualGulerX_sum_sqrt`, `prop_acc_pp_of_isGulerProxSeq`, `prop_acc_pp`,
  `exists_nonPotential_reg_and_accPP_rates`.

## Source correspondence

Anchored to `main.tex` (lines 345–492):
- `\label{eq:QP_r}`, `\label{eq:eps}`
  (lines 351–399): `regPrimalDualQPObj`..`prop_eps_gne_eq`.
- Remark 4.2 (lines 400–402): `primalDualOptimalSet`..`exists_regPrimalX_limit_ne_minNorm_isVGNE`.
- `\label{sec:proximal-point}`,
  `\label{prop:AccPP}` (lines 406–492): `primalDualNonsmoothObj`..`prop_acc_pp`,
  `exists_nonPotential_reg_and_accPP_rates`.

## Formalization Notes

In Remark 4.2 (`main.tex`, line 401), the final clause states that
since $(x(\rho), \lambda(\rho), \nu(\rho)) \to (x^\star_{\min}, \lambda^\star_{\min},
\nu^\star_{\min})$ as $\rho \to 0^+$ where $(x^\star_{\min}, \lambda^\star_{\min},
\nu^\star_{\min})$ is the minimum-Euclidean-norm optimal primal-dual solution of `(eq:QP)`, *"in
particular, $x(\rho)$ converges to the minimum-norm v-GNE of `(eq:QPi)` among the game's possibly
infinitely many equilibria."* Minimizing the joint primal-dual norm
$\sqrt{\|x\|_2^2 + \|\lambda\|_2^2 + \|\nu\|_2^2}$ over joint KKT triples does not in general
minimize the primal norm $\|x\|_2$ over v-GNEs because the KKT multipliers $(\lambda, \nu)$ can
depend affinely on $x$. On a 2-player monotone LQ-GNEP with symmetric player Hessians and compact
nonempty polyhedral shared constraint set $[-1, 1] \times \{0\}$
(`exists_regPrimalX_limit_ne_minNorm_isVGNE`), $0$ is the unique minimum-norm v-GNE among
infinitely many v-GNEs, whereas $x(\rho) = (-1/2, 0)$ for every $\rho > 0$ and therefore converges
as $\rho \to 0^+$ to $(-1/2, 0) \neq 0$. The joint primal-dual convergence to `minNormJointKKT` and
the fact that its primal component is a v-GNE are proved in
`tendsto_regPrimalDualSol_minNormJointKKT`, `tendsto_regPrimalX_minNormJointKKT`, and
`isVGNE_fst_minNormJointKKT`.
-/

public section

open Filter Matrix Set
open scoped InnerProductSpace BigOperators Topology

namespace Papers.arxiv_2608_07336

open GameTheory Optimization

/-! ### 1. Tikhonov-Regularized Primal-Dual QP -/

section QPRegularization
variable {ι : Type*} [Fintype ι] {ν : ι → Type*} [∀ i, Fintype (ν i)]
  {μ κ : Type*} [Fintype μ] [Fintype κ]

private lemma norm_packPrimalDual_sq_eq (x : EuclideanSpace ℝ (Σ k, ν k)) (lam : μ → ℝ)
    (nu : κ → ℝ) : ‖packPrimalDual x lam nu‖ ^ 2 = ‖x‖ ^ 2 + lam ⬝ᵥ lam + nu ⬝ᵥ nu := by
  rw [← real_inner_self_eq_norm_sq, inner_packPrimalDual, real_inner_self_eq_norm_sq]

private lemma norm_comb_sq_add_mul_sub_sq {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℝ H] {a c : ℝ} (hac : a + c = 1) (z₁ z₂ : H) :
    ‖a • z₁ + c • z₂‖ ^ 2 + a * c * ‖z₁ - z₂‖ ^ 2 = a * ‖z₁‖ ^ 2 + c * ‖z₂‖ ^ 2 := by
  have hc : c = 1 - a := by linarith
  subst hc
  have hcomb : a • z₁ + (1 - a) • z₂ = z₂ + a • (z₁ - z₂) := by module
  rw [hcomb, norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hsub := norm_sub_sq_real z₁ z₂
  have hcomm : inner ℝ z₂ (z₁ - z₂) = inner ℝ z₁ z₂ - ‖z₂‖ ^ 2 := by
    rw [inner_sub_right, real_inner_comm z₂ z₁, real_inner_self_eq_norm_sq]
  rw [hcomm]; linear_combination a * hsub

section ObjDefs
variable (F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ) (f : (Σ k, ν k) → ℝ) (b : μ → ℝ) (e : κ → ℝ)
  (ρ : ℝ)

/-- Tikhonov-regularized primal-dual quadratic objective
$x^\top F_s x + f^\top x + b^\top \lambda + e^\top \nu + \frac{\rho}{2}(\|x\|_2^2 + \|\lambda\|_2^2
+ \|\nu\|_2^2)$. -/
noncomputable def regPrimalDualQPObj (x : EuclideanSpace ℝ (Σ k, ν k)) (lam : μ → ℝ)
    (nu : κ → ℝ) : ℝ :=
  primalDualQPObj F f b e x lam nu + (ρ / 2) * (‖x‖ ^ 2 + lam ⬝ᵥ lam + nu ⬝ᵥ nu)
theorem regPrimalDualQPObj_def : regPrimalDualQPObj F f b e ρ = fun x lam nu ↦
    primalDualQPObj F f b e x lam nu + (ρ / 2) * (‖x‖ ^ 2 + lam ⬝ᵥ lam + nu ⬝ᵥ nu) := by rfl
@[grind =] theorem regPrimalDualQPObj_apply (x : EuclideanSpace ℝ (Σ k, ν k)) (lam : μ → ℝ)
    (nu : κ → ℝ) : regPrimalDualQPObj F f b e ρ x lam nu =
      primalDualQPObj F f b e x lam nu + (ρ / 2) * (‖x‖ ^ 2 + lam ⬝ᵥ lam + nu ⬝ᵥ nu) := by rfl

/-- Packed Tikhonov-regularized primal-dual QP objective
`primalDualQPPackedObj F f b e z + (ρ / 2) * ‖z‖ ^ 2`. -/
noncomputable def regPrimalDualQPPackedObj (z : EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ)) : ℝ :=
  primalDualQPPackedObj F f b e z + (ρ / 2) * ‖z‖ ^ 2
theorem regPrimalDualQPPackedObj_def : regPrimalDualQPPackedObj F f b e ρ =
    fun z ↦ primalDualQPPackedObj F f b e z + (ρ / 2) * ‖z‖ ^ 2 := by rfl
@[grind =] theorem regPrimalDualQPPackedObj_apply (z : EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ)) :
    regPrimalDualQPPackedObj F f b e ρ z =
      primalDualQPPackedObj F f b e z + (ρ / 2) * ‖z‖ ^ 2 := by rfl

/-- Exact agreement of `regPrimalDualQPPackedObj` on `packPrimalDual x lam nu` with
`regPrimalDualQPObj`. -/
@[simp, grind =] theorem regPrimalDualQPPackedObj_packPrimalDual
    (x : EuclideanSpace ℝ (Σ k, ν k)) (lam : μ → ℝ) (nu : κ → ℝ) :
    regPrimalDualQPPackedObj F f b e ρ (packPrimalDual x lam nu) =
      regPrimalDualQPObj F f b e ρ x lam nu := by
  rw [regPrimalDualQPPackedObj_apply, primalDualQPPackedObj_packPrimalDual,
    norm_packPrimalDual_sq_eq, regPrimalDualQPObj_apply]

/-- Unpacked expression for `regPrimalDualQPPackedObj` at any packed vector `z`. -/
theorem regPrimalDualQPPackedObj_eq_unpackPrimalDual (z : EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ)) :
    regPrimalDualQPPackedObj F f b e ρ z =
      regPrimalDualQPObj F f b e ρ (unpackPrimalDual z).1 (unpackPrimalDual z).2.1
        (unpackPrimalDual z).2.2 := by
  conv_lhs => rw [← packPrimalDual_unpackPrimalDual z]
  exact regPrimalDualQPPackedObj_packPrimalDual F f b e ρ _ _ _
end ObjDefs

/-- Under `IsMonotonePseudograd F f`, `regPrimalDualQPPackedObj F f b e ρ` satisfies the quadratic
strong-convexity inequality with parameter `ρ` on `Set.univ`. -/
theorem regPrimalDualQPPackedObj_comb_add_norm_sq_le {F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ}
    {f : (Σ k, ν k) → ℝ} (hmon : IsMonotonePseudograd F f) (b : μ → ℝ) (e : κ → ℝ) (ρ : ℝ)
    (z₁ z₂ : EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ)) {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hac : a + c = 1) :
    regPrimalDualQPPackedObj F f b e ρ (a • z₁ + c • z₂) + (ρ / 2) * (a * c) * ‖z₁ - z₂‖ ^ 2 ≤
      a * regPrimalDualQPPackedObj F f b e ρ z₁ + c * regPrimalDualQPPackedObj F f b e ρ z₂ := by
  have hconv := (convexOn_primalDualQPPackedObj hmon b e).2 (mem_univ z₁) (mem_univ z₂) ha hc hac
  dsimp only [smul_eq_mul] at hconv
  have hnorm := congrArg ((ρ / 2) * ·) (norm_comb_sq_add_mul_sub_sq hac z₁ z₂)
  simp only [regPrimalDualQPPackedObj_apply]; linarith

/-- For `0 < ρ` and `IsMonotonePseudograd F f`, `regPrimalDualQPPackedObj F f b e ρ` is strictly
convex on `Set.univ`. -/
theorem strictConvexOn_regPrimalDualQPPackedObj_univ {F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ}
    {f : (Σ k, ν k) → ℝ} (hmon : IsMonotonePseudograd F f) (b : μ → ℝ) (e : κ → ℝ) {ρ : ℝ}
    (hρ : 0 < ρ) : StrictConvexOn ℝ Set.univ (regPrimalDualQPPackedObj F f b e ρ) := by
  refine ⟨convex_univ, fun z₁ _ z₂ _ hne a c ha hc hac ↦ ?_⟩
  have hstrong := regPrimalDualQPPackedObj_comb_add_norm_sq_le hmon b e ρ z₁ z₂ ha.le hc.le hac
  have hpos : 0 < (ρ / 2) * (a * c) * ‖z₁ - z₂‖ ^ 2 :=
    mul_pos (mul_pos (half_pos hρ) (mul_pos ha hc)) (sq_pos_of_pos (norm_sub_pos_iff.mpr hne))
  dsimp only [smul_eq_mul]; linarith

/-- For `0 < ρ` and `IsMonotonePseudograd F f`, `regPrimalDualQPPackedObj F f b e ρ` is strictly
convex on `primalDualQPFeasibleSet F f A b E e`. -/
theorem strictConvexOn_regPrimalDualQPPackedObj {F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ}
    {f : (Σ k, ν k) → ℝ} (hmon : IsMonotonePseudograd F f) (A : Matrix μ (Σ k, ν k) ℝ)
    (b : μ → ℝ) (E : Matrix κ (Σ k, ν k) ℝ) (e : κ → ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    StrictConvexOn ℝ (primalDualQPFeasibleSet F f A b E e)
      (regPrimalDualQPPackedObj F f b e ρ) :=
  (strictConvexOn_regPrimalDualQPPackedObj_univ hmon b e hρ).subset (subset_univ _)
    (convex_primalDualQPFeasibleSet F f A b E e)

section SolDefs
variable (F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ) (f : (Σ k, ν k) → ℝ)
  (A : Matrix μ (Σ k, ν k) ℝ) (b : μ → ℝ) (E : Matrix κ (Σ k, ν k) ℝ) (e : κ → ℝ) (ρ : ℝ)

/-- Canonical packed Tikhonov regularizer `z(ρ)` of the primal-dual QP. -/
noncomputable def regPrimalDualSol : EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ) :=
  tikhonovRegPoint (primalDualQPFeasibleSet F f A b E e) (primalDualQPPackedObj F f b e) ρ
theorem regPrimalDualSol_def : regPrimalDualSol F f A b E e ρ =
    tikhonovRegPoint (primalDualQPFeasibleSet F f A b E e) (primalDualQPPackedObj F f b e) ρ :=
  by rfl

/-- Primal strategy component $x(\rho)$ of `regPrimalDualSol F f A b E e ρ`. -/
noncomputable def regPrimalX : EuclideanSpace ℝ (Σ k, ν k) :=
  (unpackPrimalDual (regPrimalDualSol F f A b E e ρ)).1
theorem regPrimalX_def :
    regPrimalX F f A b E e ρ = (unpackPrimalDual (regPrimalDualSol F f A b E e ρ)).1 := by rfl

/-- Inequality multiplier component $\lambda(\rho)$ of `regPrimalDualSol F f A b E e ρ`. -/
noncomputable def regDualLam : μ → ℝ :=
  (unpackPrimalDual (regPrimalDualSol F f A b E e ρ)).2.1
theorem regDualLam_def :
    regDualLam F f A b E e ρ = (unpackPrimalDual (regPrimalDualSol F f A b E e ρ)).2.1 := by rfl

/-- Equality multiplier component $\nu(\rho)$ of `regPrimalDualSol F f A b E e ρ`. -/
noncomputable def regDualNu : κ → ℝ :=
  (unpackPrimalDual (regPrimalDualSol F f A b E e ρ)).2.2
theorem regDualNu_def :
    regDualNu F f A b E e ρ = (unpackPrimalDual (regPrimalDualSol F f A b E e ρ)).2.2 := by rfl

/-- Repacking `(regPrimalX, regDualLam, regDualNu)` recovers `regPrimalDualSol`. -/
@[simp, grind =] theorem packPrimalDual_regPrimalDualSol :
    packPrimalDual (regPrimalX F f A b E e ρ) (regDualLam F f A b E e ρ)
      (regDualNu F f A b E e ρ) = regPrimalDualSol F f A b E e ρ :=
  packPrimalDual_unpackPrimalDual _

/-- A posteriori complementarity suboptimality $\varepsilon(\rho) = \lambda(\rho)^\top (b - A
x(\rho))$ of the Tikhonov-regularized primal-dual solution. -/
noncomputable def regComplGap : ℝ :=
  regDualLam F f A b E e ρ ⬝ᵥ (b - A *ᵥ (regPrimalX F f A b E e ρ).ofLp)
theorem regComplGap_def : regComplGap F f A b E e ρ =
    regDualLam F f A b E e ρ ⬝ᵥ (b - A *ᵥ (regPrimalX F f A b E e ρ).ofLp) := by rfl
end SolDefs

section RegProperties
variable {F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ} {f : (Σ k, ν k) → ℝ}
  {A : Matrix μ (Σ k, ν k) ℝ} {b : μ → ℝ} {E : Matrix κ (Σ k, ν k) ℝ} {e : κ → ℝ}

/-- Existence and uniqueness of the optimal primal-dual solution of the regularized QP whenever
`0 < ρ`, `IsMonotonePseudograd F f`, and `primalDualQPFeasibleSet F f A b E e` is nonempty. -/
theorem existsUnique_isMinOn_regPrimalDualQP (hmon : IsMonotonePseudograd F f)
    (hne : (primalDualQPFeasibleSet F f A b E e).Nonempty) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃! zRho, zRho ∈ primalDualQPFeasibleSet F f A b E e ∧
      IsMinOn (regPrimalDualQPPackedObj F f b e ρ)
        (primalDualQPFeasibleSet F f A b E e) zRho := by
  have hex := existsUnique_isMinOn_prox_of_bddBelow
    (isClosed_primalDualQPFeasibleSet F f A b E e) hne
    (continuous_primalDualQPPackedObj F f b e).continuousOn
    ((convexOn_primalDualQPPackedObj hmon b e).subset (subset_univ _)
      (convex_primalDualQPFeasibleSet F f A b E e))
    (bddBelow_primalDualQPPackedObj F f A b E e) (one_div_pos.mpr hρ) 0
  simpa only [isMinOn_tikhonov_iff_prox, ← regPrimalDualQPPackedObj_def] using hex

/-- Feasibility and optimality of `regPrimalDualSol` whenever `0 < ρ`, `IsMonotonePseudograd F f`,
and `primalDualQPFeasibleSet F f A b E e` is nonempty. -/
theorem isPrimalDualQPFeasible_and_isMinOn_regPrimalDualSol (hmon : IsMonotonePseudograd F f)
    (hne : (primalDualQPFeasibleSet F f A b E e).Nonempty) {ρ : ℝ} (hρ : 0 < ρ) :
    IsPrimalDualQPFeasible F f A b E e (regPrimalX F f A b E e ρ)
        (regDualLam F f A b E e ρ) (regDualNu F f A b E e ρ) ∧
      IsMinOn (regPrimalDualQPPackedObj F f b e ρ) (primalDualQPFeasibleSet F f A b E e)
        (regPrimalDualSol F f A b E e ρ) := by
  obtain ⟨z, ⟨hzC, hzMin⟩, -⟩ := existsUnique_isMinOn_regPrimalDualQP hmon hne hρ
  have hex : ∃ w ∈ primalDualQPFeasibleSet F f A b E e,
      IsMinOn (fun u ↦ primalDualQPPackedObj F f b e u + (1 / (2 * (1 / ρ))) * ‖u - 0‖ ^ 2)
        (primalDualQPFeasibleSet F f A b E e) w :=
    ⟨z, hzC, isMinOn_tikhonov_iff_prox.mpr hzMin⟩
  have hmem : regPrimalDualSol F f A b E e ρ ∈ primalDualQPFeasibleSet F f A b E e := by
    rw [regPrimalDualSol_def, tikhonovRegPoint_def]; exact proxSetStep_mem hex
  have hmin : IsMinOn (regPrimalDualQPPackedObj F f b e ρ) (primalDualQPFeasibleSet F f A b E e)
      (regPrimalDualSol F f A b E e ρ) := by
    rw [regPrimalDualQPPackedObj_def, regPrimalDualSol_def, tikhonovRegPoint_def]
    exact isMinOn_tikhonov_iff_prox.mp (isMinOn_proxSetStep hex)
  have hfeas : IsPrimalDualQPFeasible F f A b E e (regPrimalX F f A b E e ρ)
      (regDualLam F f A b E e ρ) (regDualNu F f A b E e ρ) := by
    rw [regPrimalX_def, regDualLam_def, regDualNu_def]
    exact mem_primalDualQPFeasibleSet_iff.mp hmem
  exact ⟨hfeas, hmin⟩

/-- Uniqueness characterization: any feasible minimizer `(xRho, lamRho, nuRho)` of
`regPrimalDualQPPackedObj` for `0 < ρ` under `IsMonotonePseudograd F f` equals
`(regPrimalX, regDualLam, regDualNu)`. -/
theorem eq_regPrimalDualSol_of_isMinOn (hmon : IsMonotonePseudograd F f) {ρ : ℝ} (hρ : 0 < ρ)
    {xRho : EuclideanSpace ℝ (Σ k, ν k)} {lamRho : μ → ℝ} {nuRho : κ → ℝ}
    (hfeas : IsPrimalDualQPFeasible F f A b E e xRho lamRho nuRho)
    (hmin : IsMinOn (regPrimalDualQPPackedObj F f b e ρ) (primalDualQPFeasibleSet F f A b E e)
      (packPrimalDual xRho lamRho nuRho)) :
    packPrimalDual xRho lamRho nuRho = regPrimalDualSol F f A b E e ρ ∧
      xRho = regPrimalX F f A b E e ρ ∧ lamRho = regDualLam F f A b E e ρ ∧
      nuRho = regDualNu F f A b E e ρ := by
  have heq : packPrimalDual xRho lamRho nuRho = regPrimalDualSol F f A b E e ρ := by
    rw [regPrimalDualSol_def]
    exact eq_tikhonovRegPoint_of_isMinOn
      ((convexOn_primalDualQPPackedObj hmon b e).subset (subset_univ _)
        (convex_primalDualQPFeasibleSet F f A b E e))
      hρ (packPrimalDual_mem_primalDualQPFeasibleSet_iff.mpr hfeas) hmin
  have hunpack := congrArg unpackPrimalDual heq
  rw [unpackPrimalDual_packPrimalDual] at hunpack
  exact ⟨heq, congrArg Prod.fst hunpack, congrArg (Prod.fst ∘ Prod.snd) hunpack,
    congrArg (Prod.snd ∘ Prod.snd) hunpack⟩

/-- Complementarity-gap identity, tightened primal-dual norm bound, and suboptimality estimate at
any feasible minimizer `(xRho, lamRho, nuRho)` of `regPrimalDualQPPackedObj` relative to a joint
KKT triple `(xStar, lamStar, nuStar)`. -/
theorem regPrimalDualQP_complSlack_and_bounds_of_isMinOn
    {xStar : EuclideanSpace ℝ (Σ k, ν k)} {lamStar : μ → ℝ} {nuStar : κ → ℝ}
    (hkkt : IsJointKKT F f A b E e xStar lamStar nuStar) {ρ : ℝ} (hρ : 0 < ρ)
    {xRho : EuclideanSpace ℝ (Σ k, ν k)} {lamRho : μ → ℝ} {nuRho : κ → ℝ}
    (hfeas : IsPrimalDualQPFeasible F f A b E e xRho lamRho nuRho)
    (hmin : IsMinOn (regPrimalDualQPPackedObj F f b e ρ) (primalDualQPFeasibleSet F f A b E e)
      (packPrimalDual xRho lamRho nuRho)) :
    xRho ∈ sharedConstraintSet A b E e ∧
      lamRho ⬝ᵥ (b - A *ᵥ xRho.ofLp) = primalDualQPObj F f b e xRho lamRho nuRho ∧
      0 ≤ lamRho ⬝ᵥ (b - A *ᵥ xRho.ofLp) ∧
      lamRho ⬝ᵥ (b - A *ᵥ xRho.ofLp) +
          (ρ / 2) * (‖xRho‖ ^ 2 + lamRho ⬝ᵥ lamRho + nuRho ⬝ᵥ nuRho) ≤
        (ρ / 2) * (‖xStar‖ ^ 2 + lamStar ⬝ᵥ lamStar + nuStar ⬝ᵥ nuStar) ∧
      lamRho ⬝ᵥ (b - A *ᵥ xRho.ofLp) ≤
        (ρ / 2) * (‖xStar‖ ^ 2 + lamStar ⬝ᵥ lamStar + nuStar ⬝ᵥ nuStar) := by
  obtain ⟨hfeasStar, hzeroStar⟩ :=
    (isJointKKT_iff_isPrimalDualQPFeasible_and_obj_eq_zero F f A b E e xStar lamStar nuStar).mp
      hkkt
  have heps : lamRho ⬝ᵥ (b - A *ᵥ xRho.ofLp) = primalDualQPObj F f b e xRho lamRho nuRho :=
    (primalDualQPObj_eq_complSlack hfeas).symm
  have hnn : 0 ≤ lamRho ⬝ᵥ (b - A *ᵥ xRho.ofLp) := by
    rw [heps]; exact primalDualQPObj_nonneg_of_feasible hfeas
  have hopt : regPrimalDualQPPackedObj F f b e ρ (packPrimalDual xRho lamRho nuRho) ≤
      regPrimalDualQPPackedObj F f b e ρ (packPrimalDual xStar lamStar nuStar) :=
    hmin (packPrimalDual_mem_primalDualQPFeasibleSet_iff.mpr hfeasStar)
  rw [regPrimalDualQPPackedObj_packPrimalDual, regPrimalDualQPPackedObj_packPrimalDual,
    regPrimalDualQPObj_apply, regPrimalDualQPObj_apply, ← heps, hzeroStar, zero_add] at hopt
  have hnorm_nn : 0 ≤ (ρ / 2) * (‖xRho‖ ^ 2 + lamRho ⬝ᵥ lamRho + nuRho ⬝ᵥ nuRho) := by
    refine mul_nonneg (by positivity) (add_nonneg (add_nonneg (sq_nonneg _) ?_) ?_) <;>
      exact Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  exact ⟨hfeas.mem_sharedConstraintSet, heps, hnn, hopt, by linarith⟩

/-- Complementarity-gap bounds on `regComplGap F f A b E e ρ` under `IsMonotonePseudograd F f` and
existence of a joint KKT triple `(xStar, lamStar, nuStar)`. -/
theorem regComplGap_bounds_of_isJointKKT (hmon : IsMonotonePseudograd F f)
    {xStar : EuclideanSpace ℝ (Σ k, ν k)} {lamStar : μ → ℝ} {nuStar : κ → ℝ}
    (hkkt : IsJointKKT F f A b E e xStar lamStar nuStar) {ρ : ℝ} (hρ : 0 < ρ) :
    regPrimalX F f A b E e ρ ∈ sharedConstraintSet A b E e ∧
      regComplGap F f A b E e ρ =
        primalDualQPObj F f b e (regPrimalX F f A b E e ρ) (regDualLam F f A b E e ρ)
          (regDualNu F f A b E e ρ) ∧
      0 ≤ regComplGap F f A b E e ρ ∧
      regComplGap F f A b E e ρ +
          (ρ / 2) * (‖regPrimalX F f A b E e ρ‖ ^ 2 +
            regDualLam F f A b E e ρ ⬝ᵥ regDualLam F f A b E e ρ +
            regDualNu F f A b E e ρ ⬝ᵥ regDualNu F f A b E e ρ) ≤
        (ρ / 2) * (‖xStar‖ ^ 2 + lamStar ⬝ᵥ lamStar + nuStar ⬝ᵥ nuStar) ∧
      regComplGap F f A b E e ρ ≤
        (ρ / 2) * (‖xStar‖ ^ 2 + lamStar ⬝ᵥ lamStar + nuStar ⬝ᵥ nuStar) := by
  have hne : (primalDualQPFeasibleSet F f A b E e).Nonempty :=
    ⟨packPrimalDual xStar lamStar nuStar, packPrimalDual_mem_primalDualQPFeasibleSet_iff.mpr
      ((isJointKKT_iff_isPrimalDualQPFeasible_and_obj_eq_zero F f A b E e xStar lamStar nuStar).mp
        hkkt).1⟩
  obtain ⟨hfeas, hmin⟩ := isPrimalDualQPFeasible_and_isMinOn_regPrimalDualSol hmon hne hρ
  rw [← packPrimalDual_regPrimalDualSol] at hmin
  simpa only [← regComplGap_def] using
    regPrimalDualQP_complSlack_and_bounds_of_isMinOn hkkt hρ hfeas hmin

/-- Asymptotic $\mathcal{O}(\rho)$ rate as $\rho \to 0^+$ for `regComplGap F f A b E e`. -/
theorem isBigO_regComplGap_nhdsWithin_zero (hmon : IsMonotonePseudograd F f)
    {xStar : EuclideanSpace ℝ (Σ k, ν k)} {lamStar : μ → ℝ} {nuStar : κ → ℝ}
    (hkkt : IsJointKKT F f A b E e xStar lamStar nuStar) :
    Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0)) (regComplGap F f A b E e) id := by
  refine Asymptotics.IsBigO.of_bound
    ((1 / 2 : ℝ) * (‖xStar‖ ^ 2 + lamStar ⬝ᵥ lamStar + nuStar ⬝ᵥ nuStar)) ?_
  filter_upwards [self_mem_nhdsWithin] with ρ hρ
  have hρ_pos : 0 < ρ := hρ
  obtain ⟨-, -, hnn, -, hbound⟩ := regComplGap_bounds_of_isJointKKT hmon hkkt hρ_pos
  rw [Real.norm_of_nonneg hnn, id_eq, Real.norm_of_nonneg hρ_pos.le]; linarith

/-- Convergence $\varepsilon(\rho) \to 0$ as $\rho \to 0^+$ for `regComplGap F f A b E e`. -/
theorem tendsto_regComplGap_nhdsWithin_zero (hmon : IsMonotonePseudograd F f)
    {xStar : EuclideanSpace ℝ (Σ k, ν k)} {lamStar : μ → ℝ} {nuStar : κ → ℝ}
    (hkkt : IsJointKKT F f A b E e xStar lamStar nuStar) :
    Filter.Tendsto (regComplGap F f A b E e) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
  have hlim : Filter.Tendsto (fun ρ : ℝ ↦ (ρ / 2) *
      (‖xStar‖ ^ 2 + lamStar ⬝ᵥ lamStar + nuStar ⬝ᵥ nuStar))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
    have h0 : Filter.Tendsto (fun ρ : ℝ ↦ ρ) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds continuous_id.continuousAt
    simpa using (h0.div_const 2).mul_const (‖xStar‖ ^ 2 + lamStar ⬝ᵥ lamStar + nuStar ⬝ᵥ nuStar)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_ <;>
    filter_upwards [self_mem_nhdsWithin] with ρ hρ
  · exact (regComplGap_bounds_of_isJointKKT hmon hkkt hρ).2.2.1
  · exact (regComplGap_bounds_of_isJointKKT hmon hkkt hρ).2.2.2.2
end RegProperties

section RegGameCertification
variable {Q : ∀ _ : ι, Matrix (Σ k, ν k) (Σ k, ν k) ℝ} {c : ∀ _ : ι, (Σ k, ν k) → ℝ}
  {A : Matrix μ (Σ k, ν k) ℝ} {b : μ → ℝ} {E : Matrix κ (Σ k, ν k) ℝ} {e : κ → ℝ}

/-- Approximate-GNE certification for any feasible minimizer `(xRho, lamRho, nuRho)` of the
regularized primal-dual QP. -/
theorem prop_eps_gne_eq_of_isMinOn (hQ : ∀ i, (Q i).IsSymm)
    (hmon : IsMonotonePseudograd (pseudogradMat Q) (pseudogradVec c))
    {xStar : EuclideanSpace ℝ (Σ k, ν k)} {lamStar : μ → ℝ} {nuStar : κ → ℝ}
    (hkkt : IsJointKKT (pseudogradMat Q) (pseudogradVec c) A b E e xStar lamStar nuStar)
    {ρ : ℝ} (hρ : 0 < ρ) {xRho : EuclideanSpace ℝ (Σ k, ν k)} {lamRho : μ → ℝ} {nuRho : κ → ℝ}
    (hfeas : IsPrimalDualQPFeasible (pseudogradMat Q) (pseudogradVec c) A b E e xRho lamRho nuRho)
    (hmin : IsMinOn (regPrimalDualQPPackedObj (pseudogradMat Q) (pseudogradVec c) b e ρ)
      (primalDualQPFeasibleSet (pseudogradMat Q) (pseudogradVec c) A b E e)
      (packPrimalDual xRho lamRho nuRho)) :
    xRho ∈ sharedConstraintSet A b E e ∧
      lamRho ⬝ᵥ (b - A *ᵥ xRho.ofLp) =
        primalDualQPObj (pseudogradMat Q) (pseudogradVec c) b e xRho lamRho nuRho ∧
      0 ≤ lamRho ⬝ᵥ (b - A *ᵥ xRho.ofLp) ∧
      lamRho ⬝ᵥ (b - A *ᵥ xRho.ofLp) +
          (ρ / 2) * (‖xRho‖ ^ 2 + lamRho ⬝ᵥ lamRho + nuRho ⬝ᵥ nuRho) ≤
        (ρ / 2) * (‖xStar‖ ^ 2 + lamStar ⬝ᵥ lamStar + nuStar ⬝ᵥ nuStar) ∧
      lamRho ⬝ᵥ (b - A *ᵥ xRho.ofLp) ≤
        (ρ / 2) * (‖xStar‖ ^ 2 + lamStar ⬝ᵥ lamStar + nuStar ⬝ᵥ nuStar) ∧
      IsAppGNE Q c A b E e (lamRho ⬝ᵥ (b - A *ᵥ xRho.ofLp)) xRho ∧
      IsAppGNE Q c A b E e
        ((ρ / 2) * (‖xStar‖ ^ 2 + lamStar ⬝ᵥ lamStar + nuStar ⬝ᵥ nuStar)) xRho := by
  obtain ⟨hx, heps, hnn, htight, hbound⟩ :=
    regPrimalDualQP_complSlack_and_bounds_of_isMinOn hkkt hρ hfeas hmin
  have happ := isAppGNE_of_primalDualQP_le hQ hmon hfeas heps.symm.le
  exact ⟨hx, heps, hnn, htight, hbound, happ, happ.mono hbound⟩

/-- **Regularized primal-dual QP approximate-GNE certification**: for `0 < ρ`, symmetric player
Hessians, monotone pseudogradient, and any joint KKT triple `(xStar, lamStar, nuStar)`, the unique
solution `(regPrimalX, regDualLam, regDualNu)` of the regularized primal-dual QP satisfies primal
feasibility, the complementarity-slackness identity, the tightened norm-plus-gap bound, the
$\frac{\rho}{2}(\|x^\star\|_2^2 + \|\lambda^\star\|_2^2 + \|\nu^\star\|_2^2)$ bound,
$\varepsilon(\rho)$-appGNE certification, and $\varepsilon(\rho) = \mathcal{O}(\rho)$ as
$\rho \to 0^+$. -/
theorem prop_eps_gne_eq (hQ : ∀ i, (Q i).IsSymm)
    (hmon : IsMonotonePseudograd (pseudogradMat Q) (pseudogradVec c))
    {xStar : EuclideanSpace ℝ (Σ k, ν k)} {lamStar : μ → ℝ} {nuStar : κ → ℝ}
    (hkkt : IsJointKKT (pseudogradMat Q) (pseudogradVec c) A b E e xStar lamStar nuStar)
    {ρ : ℝ} (hρ : 0 < ρ) :
    let F := pseudogradMat Q; let f := pseudogradVec c
    regPrimalX F f A b E e ρ ∈ sharedConstraintSet A b E e ∧
      regComplGap F f A b E e ρ =
        primalDualQPObj F f b e (regPrimalX F f A b E e ρ) (regDualLam F f A b E e ρ)
          (regDualNu F f A b E e ρ) ∧
      0 ≤ regComplGap F f A b E e ρ ∧
      regComplGap F f A b E e ρ +
          (ρ / 2) * (‖regPrimalX F f A b E e ρ‖ ^ 2 +
            regDualLam F f A b E e ρ ⬝ᵥ regDualLam F f A b E e ρ +
            regDualNu F f A b E e ρ ⬝ᵥ regDualNu F f A b E e ρ) ≤
        (ρ / 2) * (‖xStar‖ ^ 2 + lamStar ⬝ᵥ lamStar + nuStar ⬝ᵥ nuStar) ∧
      regComplGap F f A b E e ρ ≤
        (ρ / 2) * (‖xStar‖ ^ 2 + lamStar ⬝ᵥ lamStar + nuStar ⬝ᵥ nuStar) ∧
      IsAppGNE Q c A b E e (regComplGap F f A b E e ρ) (regPrimalX F f A b E e ρ) ∧
      IsAppGNE Q c A b E e ((ρ / 2) * (‖xStar‖ ^ 2 + lamStar ⬝ᵥ lamStar + nuStar ⬝ᵥ nuStar))
        (regPrimalX F f A b E e ρ) ∧
      Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0)) (regComplGap F f A b E e) id := by
  dsimp only
  have hne : (primalDualQPFeasibleSet (pseudogradMat Q) (pseudogradVec c) A b E e).Nonempty :=
    ⟨packPrimalDual xStar lamStar nuStar, packPrimalDual_mem_primalDualQPFeasibleSet_iff.mpr
      ((isJointKKT_iff_isPrimalDualQPFeasible_and_obj_eq_zero _ _ A b E e xStar lamStar nuStar).mp
        hkkt).1⟩
  obtain ⟨hfeas, hmin⟩ := isPrimalDualQPFeasible_and_isMinOn_regPrimalDualSol hmon hne hρ
  rw [← packPrimalDual_regPrimalDualSol] at hmin
  obtain ⟨hx, heps, hnn, htight, hbound, happ, happ_bound⟩ :=
    prop_eps_gne_eq_of_isMinOn hQ hmon hkkt hρ hfeas hmin
  simp only [← regComplGap_def] at heps hnn htight hbound happ
  exact ⟨hx, heps, hnn, htight, hbound, happ, happ_bound,
    isBigO_regComplGap_nhdsWithin_zero hmon hkkt⟩
end RegGameCertification

end QPRegularization

/-! ### 2. Minimum-Norm Tikhonov Selection and Source Discrepancy Counterexample -/

section MinimumNormSelection
variable {ι : Type*} [Fintype ι] {ν : ι → Type*} [∀ i, Fintype (ν i)]
  {μ κ : Type*} [Fintype μ] [Fintype κ]

/-- Optimal solution set of the unregularized primal-dual QP. -/
def primalDualOptimalSet (F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ) (f : (Σ k, ν k) → ℝ)
    (A : Matrix μ (Σ k, ν k) ℝ) (b : μ → ℝ) (E : Matrix κ (Σ k, ν k) ℝ) (e : κ → ℝ) :
    Set (EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ)) :=
  {z ∈ primalDualQPFeasibleSet F f A b E e |
    IsMinOn (primalDualQPPackedObj F f b e) (primalDualQPFeasibleSet F f A b E e) z}
theorem primalDualOptimalSet_def (F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ) (f : (Σ k, ν k) → ℝ)
    (A : Matrix μ (Σ k, ν k) ℝ) (b : μ → ℝ) (E : Matrix κ (Σ k, ν k) ℝ) (e : κ → ℝ) :
    primalDualOptimalSet F f A b E e = {z ∈ primalDualQPFeasibleSet F f A b E e |
      IsMinOn (primalDualQPPackedObj F f b e) (primalDualQPFeasibleSet F f A b E e) z} := by rfl

/-- Closedness of `primalDualOptimalSet F f A b E e`. -/
theorem isClosed_primalDualOptimalSet (F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ) (f : (Σ k, ν k) → ℝ)
    (A : Matrix μ (Σ k, ν k) ℝ) (b : μ → ℝ) (E : Matrix κ (Σ k, ν k) ℝ) (e : κ → ℝ) :
    IsClosed (primalDualOptimalSet F f A b E e) :=
  isClosed_setOf_isMinOn (isClosed_primalDualQPFeasibleSet F f A b E e)
    (continuous_primalDualQPPackedObj F f b e).continuousOn

/-- Convexity of `primalDualOptimalSet F f A b E e` under `IsMonotonePseudograd F f`. -/
theorem convex_primalDualOptimalSet {F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ} {f : (Σ k, ν k) → ℝ}
    (hmon : IsMonotonePseudograd F f) (A : Matrix μ (Σ k, ν k) ℝ) (b : μ → ℝ)
    (E : Matrix κ (Σ k, ν k) ℝ) (e : κ → ℝ) : Convex ℝ (primalDualOptimalSet F f A b E e) :=
  convex_setOf_isMinOn ((convexOn_primalDualQPPackedObj hmon b e).subset (subset_univ _)
    (convex_primalDualQPFeasibleSet F f A b E e))

section OptimalSetAPIs
variable {F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ} {f : (Σ k, ν k) → ℝ}
  {A : Matrix μ (Σ k, ν k) ℝ} {b : μ → ℝ} {E : Matrix κ (Σ k, ν k) ℝ} {e : κ → ℝ}

@[simp, grind =] theorem mem_primalDualOptimalSet_iff
    {z : EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ)} :
    z ∈ primalDualOptimalSet F f A b E e ↔
      z ∈ primalDualQPFeasibleSet F f A b E e ∧
        IsMinOn (primalDualQPPackedObj F f b e) (primalDualQPFeasibleSet F f A b E e) z := by rfl

/-- Under `IsMonotonePseudograd F f`, `primalDualOptimalSet` coincides with packed `IsJointKKT`. -/
theorem mem_primalDualOptimalSet_iff_isJointKKT (hmon : IsMonotonePseudograd F f)
    (z : EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ)) :
    z ∈ primalDualOptimalSet F f A b E e ↔
      IsJointKKT F f A b E e (unpackPrimalDual z).1 (unpackPrimalDual z).2.1
        (unpackPrimalDual z).2.2 := by
  rw [mem_primalDualOptimalSet_iff, mem_primalDualQPFeasibleSet_iff]
  conv_lhs => rw [← packPrimalDual_unpackPrimalDual z]
  rw [unpackPrimalDual_packPrimalDual]
  exact isMinOn_primalDualQP_iff_isJointKKT hmon A b E e _ _ _

/-- Packed specialization of `mem_primalDualOptimalSet_iff_isJointKKT`. -/
theorem packPrimalDual_mem_primalDualOptimalSet_iff_isJointKKT (hmon : IsMonotonePseudograd F f)
    (x : EuclideanSpace ℝ (Σ k, ν k)) (lam : μ → ℝ) (nu : κ → ℝ) :
    packPrimalDual x lam nu ∈ primalDualOptimalSet F f A b E e ↔
      IsJointKKT F f A b E e x lam nu := by
  rw [mem_primalDualOptimalSet_iff_isJointKKT hmon, unpackPrimalDual_packPrimalDual]

/-- Unique minimum-Euclidean-norm optimal primal-dual solution
$(x^\star_{\min}, \lambda^\star_{\min}, \nu^\star_{\min})$ of the unregularized QP. -/
noncomputable def minNormJointKKT (hmon : IsMonotonePseudograd F f)
    (hneS : (primalDualOptimalSet F f A b E e).Nonempty) :
    EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ) :=
  hilbertProjection (primalDualOptimalSet F f A b E e) hneS
    (isClosed_primalDualOptimalSet F f A b E e).isComplete
    (convex_primalDualOptimalSet hmon A b E e) 0
theorem minNormJointKKT_def (hmon : IsMonotonePseudograd F f)
    (hneS : (primalDualOptimalSet F f A b E e).Nonempty) :
    minNormJointKKT hmon hneS = hilbertProjection (primalDualOptimalSet F f A b E e) hneS
      (isClosed_primalDualOptimalSet F f A b E e).isComplete
      (convex_primalDualOptimalSet hmon A b E e) 0 := by rfl

/-- Membership of `minNormJointKKT hmon hneS` in `primalDualOptimalSet`. -/
theorem minNormJointKKT_mem (hmon : IsMonotonePseudograd F f)
    (hneS : (primalDualOptimalSet F f A b E e).Nonempty) :
    minNormJointKKT hmon hneS ∈ primalDualOptimalSet F f A b E e :=
  hilbertProjection_mem (primalDualOptimalSet F f A b E e) hneS
    (isClosed_primalDualOptimalSet F f A b E e).isComplete
    (convex_primalDualOptimalSet hmon A b E e) 0

/-- The unpacked components of `minNormJointKKT hmon hneS` form a joint KKT triple. -/
theorem isJointKKT_minNormJointKKT (hmon : IsMonotonePseudograd F f)
    (hneS : (primalDualOptimalSet F f A b E e).Nonempty) :
    IsJointKKT F f A b E e (unpackPrimalDual (minNormJointKKT hmon hneS)).1
      (unpackPrimalDual (minNormJointKKT hmon hneS)).2.1
      (unpackPrimalDual (minNormJointKKT hmon hneS)).2.2 :=
  (mem_primalDualOptimalSet_iff_isJointKKT hmon _).mp (minNormJointKKT_mem hmon hneS)

/-- The primal component `(unpackPrimalDual (minNormJointKKT hmon hneS)).1` is a v-GNE. -/
theorem isVGNE_fst_minNormJointKKT (hmon : IsMonotonePseudograd F f)
    (hneS : (primalDualOptimalSet F f A b E e).Nonempty) :
    IsVGNE F f A b E e (unpackPrimalDual (minNormJointKKT hmon hneS)).1 :=
  (isVGNE_iff_exists_isJointKKT F f A b E e _).mpr ⟨_, _, isJointKKT_minNormJointKKT hmon hneS⟩

/-- Strict minimum joint Euclidean norm property of `minNormJointKKT hmon hneS` among all joint
KKT triples. -/
theorem norm_minNormJointKKT_le_and_lt (hmon : IsMonotonePseudograd F f)
    (hneS : (primalDualOptimalSet F f A b E e).Nonempty)
    {xStar : EuclideanSpace ℝ (Σ k, ν k)} {lamStar : μ → ℝ} {nuStar : κ → ℝ}
    (hkkt : IsJointKKT F f A b E e xStar lamStar nuStar) :
    ‖minNormJointKKT hmon hneS‖ ≤ ‖packPrimalDual xStar lamStar nuStar‖ ∧
      (packPrimalDual xStar lamStar nuStar ≠ minNormJointKKT hmon hneS →
        ‖minNormJointKKT hmon hneS‖ < ‖packPrimalDual xStar lamStar nuStar‖) := by
  have hz := (packPrimalDual_mem_primalDualOptimalSet_iff_isJointKKT hmon xStar lamStar nuStar).mpr
    hkkt
  exact ⟨norm_hilbertProjection_zero_le hneS (isClosed_primalDualOptimalSet F f A b E e).isComplete
      (convex_primalDualOptimalSet hmon A b E e) hz,
    fun hne_z ↦ norm_hilbertProjection_zero_lt_of_ne hneS
      (isClosed_primalDualOptimalSet F f A b E e).isComplete
      (convex_primalDualOptimalSet hmon A b E e) hz hne_z⟩

/-- **Tikhonov convergence of `regPrimalDualSol`**: as $\rho \to 0^+$, the regularized primal-dual
solution converges to `minNormJointKKT hmon hneS`. -/
theorem tendsto_regPrimalDualSol_minNormJointKKT (hmon : IsMonotonePseudograd F f)
    (hneS : (primalDualOptimalSet F f A b E e).Nonempty) :
    Filter.Tendsto (regPrimalDualSol F f A b E e) (nhdsWithin 0 (Set.Ioi 0))
      (𝓝 (minNormJointKKT hmon hneS)) :=
  tendsto_tikhonovRegPoint_minNorm (isClosed_primalDualQPFeasibleSet F f A b E e)
    (continuous_primalDualQPPackedObj F f b e).continuousOn
    ((convexOn_primalDualQPPackedObj hmon b e).subset (subset_univ _)
      (convex_primalDualQPFeasibleSet F f A b E e))
    hneS

/-- **Tikhonov convergence of `regPrimalX`**: as $\rho \to 0^+$, the regularized primal strategy
$x(\rho)$ converges to `(unpackPrimalDual (minNormJointKKT hmon hneS)).1`. -/
theorem tendsto_regPrimalX_minNormJointKKT (hmon : IsMonotonePseudograd F f)
    (hneS : (primalDualOptimalSet F f A b E e).Nonempty) :
    Filter.Tendsto (regPrimalX F f A b E e) (nhdsWithin 0 (Set.Ioi 0))
      (𝓝 (unpackPrimalDual (minNormJointKKT hmon hneS)).1) := by
  have hcont : Continuous
      (fun z : EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ) ↦ (unpackPrimalDual z).1) := by
    have hfn : (fun z : EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ) ↦ (unpackPrimalDual z).1) =
        WithLp.toLp 2 ∘ fun z p ↦ z.ofLp (Sum.inl p) := by
      ext z p; simp [unpackPrimalDual_def]
    rw [hfn]
    exact (PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun p ↦ PiLp.continuous_apply 2 _ (Sum.inl p))
  exact hcont.continuousAt.tendsto.comp (tendsto_regPrimalDualSol_minNormJointKKT hmon hneS)
end OptimalSetAPIs

end MinimumNormSelection

section MinimumNormCounterexample

private def ceQ : Fin 2 → Matrix (Σ _ : Fin 2, Fin 1) (Σ _ : Fin 2, Fin 1) ℝ
  | 0 => Matrix.of fun p q ↦ if p.1 = q.1 then 0 else 1
  | 1 => Matrix.of fun p q ↦ if p.1 = q.1 then 0 else -1
private def ceC : Fin 2 → (Σ _ : Fin 2, Fin 1) → ℝ
  | 0 => fun _ ↦ 0
  | 1 => fun p ↦ if p.1 = 0 then 0 else -1
private def ceA : Matrix (Fin 2) (Σ _ : Fin 2, Fin 1) ℝ :=
  Matrix.of fun j p ↦ if p.1 = 0 then (if j = 0 then 1 else -1) else 0
private def ceB : Fin 2 → ℝ := fun _ ↦ 1
private def ceE : Matrix (Fin 1) (Σ _ : Fin 2, Fin 1) ℝ :=
  Matrix.of fun _ p ↦ if p.1 = 0 then 0 else 1
private def ceE0 : Fin 1 → ℝ := fun _ ↦ 0

private lemma ce_sum_sigma (g : (Σ _ : Fin 2, Fin 1) → ℝ) :
    (∑ p : Σ _ : Fin 2, Fin 1, g p) = g ⟨0, 0⟩ + g ⟨1, 0⟩ := by
  rw [Fintype.sum_sigma, Fin.sum_univ_two, Fin.sum_univ_one, Fin.sum_univ_one]

/-- **Counterexample to primal minimum-norm selection**: there exists a 2-player monotone LQ-GNEP
with symmetric player Hessians and a compact nonempty polyhedral shared constraint set admitting
infinitely many v-GNEs such that `0` is the unique minimum-norm v-GNE, yet for every `0 < ρ` the
regularized primal solution `regPrimalX` equals `xLim = (-1/2, 0) ≠ 0` and hence converges as
`ρ → 0⁺` to `xLim` rather than `0`. -/
theorem exists_regPrimalX_limit_ne_minNorm_isVGNE :
    ∃ (Q : Fin 2 → Matrix (Σ _ : Fin 2, Fin 1) (Σ _ : Fin 2, Fin 1) ℝ)
      (c : Fin 2 → (Σ _ : Fin 2, Fin 1) → ℝ)
      (A : Matrix (Fin 2) (Σ _ : Fin 2, Fin 1) ℝ) (b : Fin 2 → ℝ)
      (E : Matrix (Fin 1) (Σ _ : Fin 2, Fin 1) ℝ) (e : Fin 1 → ℝ)
      (xLim : EuclideanSpace ℝ (Σ _ : Fin 2, Fin 1)),
      let F := pseudogradMat Q; let f := pseudogradVec c
      (∀ i, (Q i).IsSymm) ∧ IsMonotonePseudograd F f ∧
      (sharedConstraintSet A b E e).Nonempty ∧ IsCompact (sharedConstraintSet A b E e) ∧
      (primalDualOptimalSet F f A b E e).Nonempty ∧ Set.Infinite {x | IsVGNE F f A b E e x} ∧
      IsVGNE F f A b E e 0 ∧
      (∀ x, IsVGNE F f A b E e x → x ≠ 0 → ‖(0 : EuclideanSpace ℝ (Σ _ : Fin 2, Fin 1))‖ < ‖x‖) ∧
      (∀ ρ : ℝ, 0 < ρ → regPrimalX F f A b E e ρ = xLim) ∧
      Filter.Tendsto (regPrimalX F f A b E e) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 xLim) ∧
      IsVGNE F f A b E e xLim ∧ xLim ≠ 0 ∧
      ‖(0 : EuclideanSpace ℝ (Σ _ : Fin 2, Fin 1))‖ < ‖xLim‖ := by
  let xLim : EuclideanSpace ℝ (Σ _ : Fin 2, Fin 1) :=
    WithLp.toLp 2 fun p ↦ if p.1 = 0 then -(1 / 2 : ℝ) else 0
  let nuLim : Fin 1 → ℝ := fun _ ↦ (1 / 2 : ℝ)
  have h10 : ((1 : Fin 2) = 0) = False := by decide
  have h01 : ((0 : Fin 2) = 1) = False := by decide
  have hQ : ∀ i, (ceQ i).IsSymm := fun i ↦ by fin_cases i <;> ext p q <;> simp [ceQ, eq_comm]
  have hmon : IsMonotonePseudograd (pseudogradMat ceQ) (pseudogradVec ceC) := by
    rw [isMonotonePseudograd_iff_dotProduct_nonneg]; intro v
    simp only [dotProduct, mulVec, ce_sum_sigma, pseudogradMat_apply, ceQ, Matrix.of_apply,
      h10, h01, ↓reduceIte]; linarith
  have hmem_iff : ∀ x : EuclideanSpace ℝ (Σ _ : Fin 2, Fin 1),
      x ∈ sharedConstraintSet ceA ceB ceE ceE0 ↔
        x.ofLp ⟨0, 0⟩ ≤ 1 ∧ -x.ofLp ⟨0, 0⟩ ≤ 1 ∧ x.ofLp ⟨1, 0⟩ = 0 := fun x ↦ by
    rw [mem_sharedConstraintSet_iff]; constructor
    · rintro ⟨hA, hE⟩
      have hA0 := hA 0; have hA1 := hA 1; have hE0 := congrFun hE 0
      simp only [ceA, ceB, ceE, ceE0, mulVec, dotProduct, ce_sum_sigma, Matrix.of_apply,
        h10, ↓reduceIte] at hA0 hA1 hE0
      exact ⟨by linarith, by linarith, by linarith⟩
    · rintro ⟨hx0_hi, hx0_lo, hx1⟩
      refine ⟨fun j ↦ ?_, funext fun r ↦ ?_⟩
      · fin_cases j <;> simp [ceA, ceB, mulVec, dotProduct, ce_sum_sigma, h10] <;> linarith
      · fin_cases r; simp [ceE, ceE0, mulVec, dotProduct, ce_sum_sigma, h10, hx1]
  have h0_mem : (0 : EuclideanSpace ℝ (Σ _ : Fin 2, Fin 1)) ∈
      sharedConstraintSet ceA ceB ceE ceE0 := (hmem_iff 0).mpr ⟨by norm_num, by norm_num, rfl⟩
  have hcomp : IsCompact (sharedConstraintSet ceA ceB ceE ceE0) := by
    refine Metric.isCompact_of_isClosed_isBounded (isClosed_sharedConstraintSet _ _ _ _)
      (isBounded_iff_forall_norm_le.mpr ⟨1, fun x hx ↦ ?_⟩)
    obtain ⟨hhi, hlo, hx1⟩ := (hmem_iff x).mp hx
    have hsq : ‖x‖ ^ 2 ≤ 1 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
        dotProduct, ce_sum_sigma, hx1]; nlinarith
    nlinarith [norm_nonneg x]
  have hvgne_all : ∀ x ∈ sharedConstraintSet ceA ceB ceE ceE0,
      IsVGNE (pseudogradMat ceQ) (pseudogradVec ceC) ceA ceB ceE ceE0 x := fun x hx ↦ by
    rw [isVGNE_iff]; refine ⟨hx, fun y hy ↦ ?_⟩
    obtain ⟨-, -, hx1⟩ := (hmem_iff x).mp hx; obtain ⟨-, -, hy1⟩ := (hmem_iff y).mp hy
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, ce_sum_sigma]
    simp only [WithLp.ofLp_sub, ofLp_pseudogradient, Pi.sub_apply, Pi.add_apply, mulVec,
      dotProduct, ce_sum_sigma, pseudogradMat_apply, pseudogradVec_apply, ceQ, ceC,
      Matrix.of_apply, h10, h01, ↓reduceIte, hx1, hy1]; norm_num
  have hinf : Set.Infinite
      {x | IsVGNE (pseudogradMat ceQ) (pseudogradVec ceC) ceA ceB ceE ceE0 x} := by
    let emb : ℕ → EuclideanSpace ℝ (Σ _ : Fin 2, Fin 1) := fun n ↦
      WithLp.toLp 2 fun p ↦ if p.1 = 0 then 1 / ((n : ℝ) + 2) else 0
    have hinj : Function.Injective emb := fun m n hmn ↦ by
      have hval : (emb m).ofLp ⟨0, 0⟩ = (emb n).ofLp ⟨0, 0⟩ :=
        congrArg (fun x ↦ x.ofLp ⟨0, 0⟩) hmn
      simp only [emb, ↓reduceIte] at hval
      have hm2 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
      have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      exact Nat.cast_injective (R := ℝ) (by field_simp [hm2.ne', hn2.ne'] at hval; linarith)
    refine Set.infinite_of_injective_forall_mem hinj fun n ↦ hvgne_all (emb n) ?_
    rw [hmem_iff]; simp only [emb, h10, ↓reduceIte, and_true]
    have hn2 : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    exact ⟨div_le_one_of_le₀ (by linarith) (by positivity), by
      linarith [show (0 : ℝ) ≤ 1 / ((n : ℝ) + 2) by positivity]⟩
  have hkkt_lim : IsJointKKT (pseudogradMat ceQ) (pseudogradVec ceC) ceA ceB ceE ceE0 xLim 0
      nuLim := by
    rw [isJointKKT_iff]
    refine ⟨?_, funext fun r ↦ ?_, fun j ↦ ?_, fun _ ↦ le_rfl, by simp⟩
    · ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;>
        norm_num [xLim, nuLim, ceQ, ceC, ceA, ceE, mulVec, dotProduct, ce_sum_sigma, h10]
    · fin_cases r; simp [xLim, ceE, ceE0, mulVec, dotProduct, ce_sum_sigma, h10]
    · fin_cases j <;> simp [xLim, ceA, ceB, mulVec, dotProduct, ce_sum_sigma, h10] <;> norm_num
  have hneS : (primalDualOptimalSet (pseudogradMat ceQ) (pseudogradVec ceC)
      ceA ceB ceE ceE0).Nonempty :=
    ⟨packPrimalDual xLim 0 nuLim,
      (packPrimalDual_mem_primalDualOptimalSet_iff_isJointKKT hmon xLim 0 nuLim).mpr hkkt_lim⟩
  obtain ⟨hfeas_lim, hzero_lim⟩ :=
    (isJointKKT_iff_isPrimalDualQPFeasible_and_obj_eq_zero _ _ _ _ _ _ xLim 0 nuLim).mp hkkt_lim
  have hmin_rho : ∀ ρ : ℝ, 0 < ρ →
      IsMinOn (regPrimalDualQPPackedObj (pseudogradMat ceQ) (pseudogradVec ceC) ceB ceE0 ρ)
        (primalDualQPFeasibleSet (pseudogradMat ceQ) (pseudogradVec ceC) ceA ceB ceE ceE0)
        (packPrimalDual xLim 0 nuLim) := fun ρ hρ z hz ↦ by
    rw [← packPrimalDual_unpackPrimalDual z]
    set x := (unpackPrimalDual z).1; set lam := (unpackPrimalDual z).2.1
    set nu := (unpackPrimalDual z).2.2
    have hfeas_z : IsPrimalDualQPFeasible (pseudogradMat ceQ) (pseudogradVec ceC)
        ceA ceB ceE ceE0 x lam nu := mem_primalDualQPFeasibleSet_iff.mp hz
    have hfeas_z' := isPrimalDualQPFeasible_iff.mp hfeas_z
    have heq_x1 : x.ofLp ⟨1, 0⟩ = 0 := by
      have hE0 := congrFun hfeas_z'.2.1 0
      simp only [ceE, ceE0, mulVec, dotProduct, ce_sum_sigma, Matrix.of_apply, h10,
        ↓reduceIte] at hE0; linarith
    have hstat0 := congrFun hfeas_z'.1 ⟨0, 0⟩; have hstat1 := congrFun hfeas_z'.1 ⟨1, 0⟩
    simp only [Pi.add_apply, Pi.zero_apply, mulVec, dotProduct, ce_sum_sigma, Fin.sum_univ_two,
      Fin.sum_univ_one, pseudogradMat_apply, pseudogradVec_apply, transpose_apply, ceQ, ceC, ceA,
      ceE, Matrix.of_apply, h10, h01, ↓reduceIte, heq_x1] at hstat0 hstat1
    have hlam_eq : lam 1 = lam 0 := by linarith
    have hnu_eq : nu 0 = x.ofLp ⟨0, 0⟩ + 1 := by linarith
    have hlam0_nn : 0 ≤ lam 0 := hfeas_z'.2.2.2 0
    have hobj_z : primalDualQPObj (pseudogradMat ceQ) (pseudogradVec ceC) ceB ceE0 x lam nu =
        2 * lam 0 := by
      rw [primalDualQPObj_eq_complSlack hfeas_z, dotProduct, Fin.sum_univ_two]
      simp only [Pi.sub_apply, ceB, ceA, mulVec, dotProduct, ce_sum_sigma, Matrix.of_apply,
        h10, ↓reduceIte, hlam_eq]; ring
    have hnorm_x : ‖x‖ ^ 2 = x.ofLp ⟨0, 0⟩ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
        dotProduct, ce_sum_sigma, heq_x1]; ring
    have hnorm_lim : ‖xLim‖ ^ 2 + (0 : Fin 2 → ℝ) ⬝ᵥ 0 + nuLim ⬝ᵥ nuLim = 1 / 2 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
        dotProduct, ce_sum_sigma, zero_dotProduct, dotProduct, Fin.sum_univ_one]
      simp only [xLim, nuLim, h10, ↓reduceIte]; norm_num
    change regPrimalDualQPPackedObj _ _ _ _ ρ (packPrimalDual xLim 0 nuLim) ≤
      regPrimalDualQPPackedObj _ _ _ _ ρ (packPrimalDual x lam nu)
    rw [regPrimalDualQPPackedObj_packPrimalDual, regPrimalDualQPPackedObj_packPrimalDual,
      regPrimalDualQPObj_apply, regPrimalDualQPObj_apply, hzero_lim, hnorm_lim, hobj_z, hnorm_x,
      dotProduct, Fin.sum_univ_two, dotProduct, Fin.sum_univ_one, hlam_eq, hnu_eq]
    nlinarith [sq_nonneg (x.ofLp ⟨0, 0⟩ + 1 / 2), sq_nonneg (lam 0)]
  have hreg_eq : ∀ ρ : ℝ, 0 < ρ →
      regPrimalX (pseudogradMat ceQ) (pseudogradVec ceC) ceA ceB ceE ceE0 ρ = xLim :=
    fun ρ hρ ↦ (eq_regPrimalDualSol_of_isMinOn hmon hρ hfeas_lim (hmin_rho ρ hρ)).2.1.symm
  have htendsto : Filter.Tendsto
      (regPrimalX (pseudogradMat ceQ) (pseudogradVec ceC) ceA ceB ceE ceE0)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 xLim) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [self_mem_nhdsWithin] with ρ hρ; exact (hreg_eq ρ hρ).symm)
  have hxLim_ne : xLim ≠ 0 := fun h0 ↦ by
    have hc := congrArg (fun v ↦ v.ofLp ⟨0, 0⟩) h0; simp [xLim] at hc
  exact ⟨ceQ, ceC, ceA, ceB, ceE, ceE0, xLim, hQ, hmon, ⟨0, h0_mem⟩, hcomp, hneS, hinf,
    hvgne_all 0 h0_mem, fun x _ hxne ↦ by simpa using norm_pos_iff.mpr hxne,
    hreg_eq, htendsto, hvgne_all xLim hfeas_lim.mem_sharedConstraintSet, hxLim_ne,
    by simpa using norm_pos_iff.mpr hxLim_ne⟩

end MinimumNormCounterexample

/-! ### 3. Nonsmooth Reformulation and Accelerated Proximal-Point QP Iterations -/

section AcceleratedProximalPoint
variable {ι : Type*} [Fintype ι] {ν : ι → Type*} [∀ i, Fintype (ν i)]
  {μ κ : Type*} [Fintype μ] [Fintype κ]

/-- Unpacked squared-distance decomposition
$\|z - y\|_2^2 = \|x - \bar{x}\|_2^2 + \|\lambda - \bar{\lambda}\|_2^2 + \|\nu - \bar{\nu}\|_2^2$
matching the proximal QP subproblem objective. -/
theorem norm_sub_sq_unpackPrimalDual (z y : EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ)) :
    ‖z - y‖ ^ 2 = ‖(unpackPrimalDual z).1 - (unpackPrimalDual y).1‖ ^ 2 +
      ((unpackPrimalDual z).2.1 - (unpackPrimalDual y).2.1) ⬝ᵥ
        ((unpackPrimalDual z).2.1 - (unpackPrimalDual y).2.1) +
      ((unpackPrimalDual z).2.2 - (unpackPrimalDual y).2.2) ⬝ᵥ
        ((unpackPrimalDual z).2.2 - (unpackPrimalDual y).2.2) := by
  have hsub : z - y = packPrimalDual ((unpackPrimalDual z).1 - (unpackPrimalDual y).1)
      ((unpackPrimalDual z).2.1 - (unpackPrimalDual y).2.1)
      ((unpackPrimalDual z).2.2 - (unpackPrimalDual y).2.2) := by
    ext (p | j | r) <;> simp [unpackPrimalDual_def]
  rw [hsub, norm_packPrimalDual_sq_eq]

section NonsmoothDefs
variable (F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ) (f : (Σ k, ν k) → ℝ)
  (A : Matrix μ (Σ k, ν k) ℝ) (b : μ → ℝ) (E : Matrix κ (Σ k, ν k) ℝ) (e : κ → ℝ)

/-- Extended-real nonsmooth primal-dual QP objective
$\Psi(z) = x^\top F_s x + f^\top x + b^\top \lambda + e^\top \nu + \mathcal{I}(z)$. -/
noncomputable def primalDualNonsmoothObj
    (z : EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ)) : EReal :=
  (primalDualQPPackedObj F f b e z : EReal) +
    TauCeti.erealIndicator (primalDualQPFeasibleSet F f A b E e) z
theorem primalDualNonsmoothObj_def : primalDualNonsmoothObj F f A b E e = fun z ↦
    (primalDualQPPackedObj F f b e z : EReal) +
      TauCeti.erealIndicator (primalDualQPFeasibleSet F f A b E e) z := by rfl
@[simp, grind =] theorem primalDualNonsmoothObj_apply
    (z : EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ)) :
    primalDualNonsmoothObj F f A b E e z = (primalDualQPPackedObj F f b e z : EReal) +
      TauCeti.erealIndicator (primalDualQPFeasibleSet F f A b E e) z := by rfl

/-- Trajectory predicate for Güler's accelerated proximal-point method formulated directly on the
unconstrained extended-real objective `primalDualNonsmoothObj`. -/
def IsPrimalDualNonsmoothAPPSeq (γ θ : ℕ → ℝ)
    (z y : ℕ → EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ)) : Prop :=
  θ 0 = 1 ∧ (∀ k, 0 < γ k) ∧ (∀ k, θ k ∈ Ioc 0 1) ∧
    (∀ k, θ (k + 1) ^ 2 / γ (k + 1) ≤ (1 - θ (k + 1)) * (θ k ^ 2 / γ k)) ∧
    IsMinOn (fun w ↦ primalDualNonsmoothObj F f A b E e w +
      (((1 / (2 * γ 0)) * ‖w - z 0‖ ^ 2 : ℝ) : EReal)) Set.univ (z 1) ∧
    ∀ k ≥ 1, y k = z k + (θ k * (1 / θ (k - 1) - 1)) • (z k - z (k - 1)) ∧
      IsMinOn (fun w ↦ primalDualNonsmoothObj F f A b E e w +
        (((1 / (2 * γ k)) * ‖w - y k‖ ^ 2 : ℝ) : EReal)) Set.univ (z (k + 1))
theorem isPrimalDualNonsmoothAPPSeq_def (γ θ : ℕ → ℝ)
    (z y : ℕ → EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ)) :
    IsPrimalDualNonsmoothAPPSeq F f A b E e γ θ z y =
      (θ 0 = 1 ∧ (∀ k, 0 < γ k) ∧ (∀ k, θ k ∈ Ioc 0 1) ∧
        (∀ k, θ (k + 1) ^ 2 / γ (k + 1) ≤ (1 - θ (k + 1)) * (θ k ^ 2 / γ k)) ∧
        IsMinOn (fun w ↦ primalDualNonsmoothObj F f A b E e w +
          (((1 / (2 * γ 0)) * ‖w - z 0‖ ^ 2 : ℝ) : EReal)) Set.univ (z 1) ∧
        ∀ k ≥ 1, y k = z k + (θ k * (1 / θ (k - 1) - 1)) • (z k - z (k - 1)) ∧
          IsMinOn (fun w ↦ primalDualNonsmoothObj F f A b E e w +
            (((1 / (2 * γ k)) * ‖w - y k‖ ^ 2 : ℝ) : EReal)) Set.univ (z (k + 1))) := by rfl

/-- Constructive packed primal-dual Güler accelerated proximal-point iterate sequence `z_k`. -/
noncomputable def primalDualGulerSeq (γ : ℕ → ℝ)
    (z₀ : EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ)) (k : ℕ) :
    EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ) :=
  gulerProxSeq (primalDualQPFeasibleSet F f A b E e) (primalDualQPPackedObj F f b e) γ z₀ k
theorem primalDualGulerSeq_def (γ : ℕ → ℝ) (z₀ : EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ)) :
    primalDualGulerSeq F f A b E e γ z₀ =
      gulerProxSeq (primalDualQPFeasibleSet F f A b E e) (primalDualQPPackedObj F f b e) γ z₀ :=
  by rfl
@[simp, grind =] theorem primalDualGulerSeq_zero (γ : ℕ → ℝ)
    (z₀ : EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ)) :
    primalDualGulerSeq F f A b E e γ z₀ 0 = z₀ := by
  rw [primalDualGulerSeq_def, gulerProxSeq_zero]

/-- Constructive extrapolated center sequence `y_k` for `primalDualGulerSeq`. -/
noncomputable def primalDualGulerExtrap (γ : ℕ → ℝ)
    (z₀ : EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ)) (k : ℕ) :
    EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ) :=
  gulerProxExtrap (primalDualQPFeasibleSet F f A b E e) (primalDualQPPackedObj F f b e) γ z₀ k
theorem primalDualGulerExtrap_def (γ : ℕ → ℝ) (z₀ : EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ)) :
    primalDualGulerExtrap F f A b E e γ z₀ =
      gulerProxExtrap (primalDualQPFeasibleSet F f A b E e)
        (primalDualQPPackedObj F f b e) γ z₀ := by rfl

/-- Primal strategy iterate $x_k$ extracted from `primalDualGulerSeq`. -/
noncomputable def primalDualGulerX (γ : ℕ → ℝ)
    (z₀ : EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ)) (k : ℕ) : EuclideanSpace ℝ (Σ k, ν k) :=
  (unpackPrimalDual (primalDualGulerSeq F f A b E e γ z₀ k)).1
theorem primalDualGulerX_def (γ : ℕ → ℝ) (z₀ : EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ)) (k : ℕ) :
    primalDualGulerX F f A b E e γ z₀ k =
      (unpackPrimalDual (primalDualGulerSeq F f A b E e γ z₀ k)).1 := by rfl

/-- Constant-step packed Güler APP iterate sequence (`γ_j ≡ γ`). -/
noncomputable def primalDualGulerConstSeq (γ : ℝ)
    (z₀ : EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ)) (k : ℕ) :
    EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ) :=
  primalDualGulerSeq F f A b E e (fun _ ↦ γ) z₀ k
theorem primalDualGulerConstSeq_def (γ : ℝ) (z₀ : EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ)) :
    primalDualGulerConstSeq F f A b E e γ z₀ = primalDualGulerSeq F f A b E e (fun _ ↦ γ) z₀ :=
  by rfl

/-- Constant-step primal Güler APP iterate sequence $x_k$ (`γ_j ≡ γ`). -/
noncomputable def primalDualGulerConstX (γ : ℝ)
    (z₀ : EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ)) (k : ℕ) : EuclideanSpace ℝ (Σ k, ν k) :=
  primalDualGulerX F f A b E e (fun _ ↦ γ) z₀ k
theorem primalDualGulerConstX_def (γ : ℝ) (z₀ : EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ)) :
    primalDualGulerConstX F f A b E e γ z₀ = primalDualGulerX F f A b E e (fun _ ↦ γ) z₀ :=
  by rfl
end NonsmoothDefs

section NonsmoothProperties
variable {F : Matrix (Σ k, ν k) (Σ k, ν k) ℝ} {f : (Σ k, ν k) → ℝ}
  {A : Matrix μ (Σ k, ν k) ℝ} {b : μ → ℝ} {E : Matrix κ (Σ k, ν k) ℝ} {e : κ → ℝ}

/-- On `primalDualQPFeasibleSet`, `primalDualNonsmoothObj` evaluates to `primalDualQPPackedObj`. -/
theorem primalDualNonsmoothObj_of_mem {z : EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ)}
    (hz : z ∈ primalDualQPFeasibleSet F f A b E e) :
    primalDualNonsmoothObj F f A b E e z = (primalDualQPPackedObj F f b e z : EReal) := by
  rw [primalDualNonsmoothObj_apply, TauCeti.erealIndicator_of_mem hz, add_zero]

/-- Outside `primalDualQPFeasibleSet`, `primalDualNonsmoothObj` evaluates to `⊤`. -/
theorem primalDualNonsmoothObj_of_notMem {z : EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ)}
    (hz : z ∉ primalDualQPFeasibleSet F f A b E e) :
    primalDualNonsmoothObj F f A b E e z = ⊤ := by
  rw [primalDualNonsmoothObj_apply, TauCeti.erealIndicator_of_notMem hz,
    EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]

/-- Piecewise characterization of `primalDualNonsmoothObj`. -/
theorem primalDualNonsmoothObj_eq_ite (z : EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ)) :
    primalDualNonsmoothObj F f A b E e z =
      by classical exact if z ∈ primalDualQPFeasibleSet F f A b E e
        then (primalDualQPPackedObj F f b e z : EReal) else ⊤ := by
  classical split_ifs with hz
  · exact primalDualNonsmoothObj_of_mem hz
  · exact primalDualNonsmoothObj_of_notMem hz

/-- At any joint KKT triple `(xStar, lamStar, nuStar)`, `primalDualNonsmoothObj` equals `0`. -/
theorem primalDualNonsmoothObj_eq_zero_of_isJointKKT
    {xStar : EuclideanSpace ℝ (Σ k, ν k)} {lamStar : μ → ℝ} {nuStar : κ → ℝ}
    (hkkt : IsJointKKT F f A b E e xStar lamStar nuStar) :
    primalDualNonsmoothObj F f A b E e (packPrimalDual xStar lamStar nuStar) = 0 := by
  obtain ⟨hfeas, hzero⟩ :=
    (isJointKKT_iff_isPrimalDualQPFeasible_and_obj_eq_zero F f A b E e xStar lamStar nuStar).mp
      hkkt
  rw [primalDualNonsmoothObj_of_mem (packPrimalDual_mem_primalDualQPFeasibleSet_iff.mpr hfeas),
    primalDualQPPackedObj_packPrimalDual, hzero, EReal.coe_zero]

/-- On a nonempty feasible set, unconstrained `EReal` minimization of
`z ↦ primalDualNonsmoothObj F f A b E e z + (1 / (2 * γ)) * ‖z - y‖ ^ 2` on `Set.univ` is
equivalent to constrained minimization of the smooth quadratic objective on
`primalDualQPFeasibleSet F f A b E e`. -/
theorem isMinOn_univ_primalDualNonsmoothProx_iff
    (hne : (primalDualQPFeasibleSet F f A b E e).Nonempty) (γ : ℝ)
    (y zPlus : EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ)) :
    IsMinOn (fun z ↦ primalDualNonsmoothObj F f A b E e z +
        (((1 / (2 * γ)) * ‖z - y‖ ^ 2 : ℝ) : EReal)) Set.univ zPlus ↔
      zPlus ∈ primalDualQPFeasibleSet F f A b E e ∧
        IsMinOn (fun z ↦ primalDualQPPackedObj F f b e z + (1 / (2 * γ)) * ‖z - y‖ ^ 2)
          (primalDualQPFeasibleSet F f A b E e) zPlus := by
  constructor
  · intro hmin
    have hzPlus : zPlus ∈ primalDualQPFeasibleSet F f A b E e := by
      by_contra hz_not; rcases hne with ⟨w, hw⟩
      have hle : primalDualNonsmoothObj F f A b E e zPlus +
          (((1 / (2 * γ)) * ‖zPlus - y‖ ^ 2 : ℝ) : EReal) ≤
        primalDualNonsmoothObj F f A b E e w +
          (((1 / (2 * γ)) * ‖w - y‖ ^ 2 : ℝ) : EReal) := hmin (mem_univ w)
      rw [primalDualNonsmoothObj_of_notMem hz_not,
        EReal.top_add_of_ne_bot (EReal.coe_ne_bot _), primalDualNonsmoothObj_of_mem hw,
        ← EReal.coe_add] at hle
      exact not_le_of_gt (EReal.coe_lt_top _) hle
    refine ⟨hzPlus, fun u hu ↦ ?_⟩
    have hle : primalDualNonsmoothObj F f A b E e zPlus +
        (((1 / (2 * γ)) * ‖zPlus - y‖ ^ 2 : ℝ) : EReal) ≤
      primalDualNonsmoothObj F f A b E e u +
        (((1 / (2 * γ)) * ‖u - y‖ ^ 2 : ℝ) : EReal) := hmin (mem_univ u)
    rwa [primalDualNonsmoothObj_of_mem hzPlus, primalDualNonsmoothObj_of_mem hu,
      ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hle
  · rintro ⟨hzPlus, hmin⟩ u _
    change primalDualNonsmoothObj F f A b E e zPlus +
        (((1 / (2 * γ)) * ‖zPlus - y‖ ^ 2 : ℝ) : EReal) ≤
      primalDualNonsmoothObj F f A b E e u + (((1 / (2 * γ)) * ‖u - y‖ ^ 2 : ℝ) : EReal)
    by_cases hu : u ∈ primalDualQPFeasibleSet F f A b E e
    · rw [primalDualNonsmoothObj_of_mem hzPlus, primalDualNonsmoothObj_of_mem hu,
        ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]; exact hmin hu
    · rw [primalDualNonsmoothObj_of_notMem hu, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
      exact le_top

/-- Exact equivalence between `IsPrimalDualNonsmoothAPPSeq` and `Optimization.IsGulerProxSeq` on
`primalDualQPFeasibleSet F f A b E e` whenever the feasible set is nonempty. -/
theorem isPrimalDualNonsmoothAPPSeq_iff_isGulerProxSeq
    (hne : (primalDualQPFeasibleSet F f A b E e).Nonempty) {γ θ : ℕ → ℝ}
    {z y : ℕ → EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ)} :
    IsPrimalDualNonsmoothAPPSeq F f A b E e γ θ z y ↔
      IsGulerProxSeq (primalDualQPFeasibleSet F f A b E e) (primalDualQPPackedObj F f b e)
        γ θ z y := by
  rw [isPrimalDualNonsmoothAPPSeq_def, isGulerProxSeq_iff,
    isMinOn_univ_primalDualNonsmoothProx_iff hne]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun k _ ↦
      and_congr_right fun _ ↦ isMinOn_univ_primalDualNonsmoothProx_iff hne (γ k) (y k) (z (k + 1))

/-- Realization of `Optimization.IsGulerProxSeq` and `IsPrimalDualNonsmoothAPPSeq` by
`primalDualGulerSeq` and `primalDualGulerExtrap`. -/
theorem isGulerProxSeq_primalDualGulerSeq (hmon : IsMonotonePseudograd F f)
    (hne : (primalDualQPFeasibleSet F f A b E e).Nonempty) {γ : ℕ → ℝ} (hγ : ∀ k, 0 < γ k)
    (z₀ : EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ)) :
    IsGulerProxSeq (primalDualQPFeasibleSet F f A b E e) (primalDualQPPackedObj F f b e)
        γ (gulerThetaSeq γ) (primalDualGulerSeq F f A b E e γ z₀)
        (primalDualGulerExtrap F f A b E e γ z₀) ∧
      IsPrimalDualNonsmoothAPPSeq F f A b E e γ (gulerThetaSeq γ)
        (primalDualGulerSeq F f A b E e γ z₀) (primalDualGulerExtrap F f A b E e γ z₀) := by
  have hg : IsGulerProxSeq (primalDualQPFeasibleSet F f A b E e) (primalDualQPPackedObj F f b e)
      γ (gulerThetaSeq γ) (primalDualGulerSeq F f A b E e γ z₀)
      (primalDualGulerExtrap F f A b E e γ z₀) := by
    rw [primalDualGulerSeq_def, primalDualGulerExtrap_def]
    exact isGulerProxSeq_gulerProxSeq (isClosed_primalDualQPFeasibleSet F f A b E e) hne
      (continuous_primalDualQPPackedObj F f b e).continuousOn
      ((convexOn_primalDualQPPackedObj hmon b e).subset (subset_univ _)
        (convex_primalDualQPFeasibleSet F f A b E e))
      (bddBelow_primalDualQPPackedObj F f A b E e) hγ z₀
  exact ⟨hg, (isPrimalDualNonsmoothAPPSeq_iff_isGulerProxSeq hne).mpr hg⟩

/-- Variable-step Güler objective decay
`primalDualQPPackedObj F f b e (z k) ≤ 2 * ‖z 0 - zStar‖ ^ 2 / (∑ j ∈ range k, √(γ j)) ^ 2`
along any `IsGulerProxSeq` trajectory relative to a joint KKT triple `(xStar, lamStar, nuStar)`. -/
theorem primalDualQPPackedObj_le_of_isGulerProxSeq_sum_sqrt (hmon : IsMonotonePseudograd F f)
    {xStar : EuclideanSpace ℝ (Σ k, ν k)} {lamStar : μ → ℝ} {nuStar : κ → ℝ}
    (hkkt : IsJointKKT F f A b E e xStar lamStar nuStar) {γ : ℕ → ℝ}
    {z y : ℕ → EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ)}
    (hg : IsGulerProxSeq (primalDualQPFeasibleSet F f A b E e) (primalDualQPPackedObj F f b e)
      γ (gulerThetaSeq γ) z y)
    {k : ℕ} (hk : 1 ≤ k) :
    z k ∈ primalDualQPFeasibleSet F f A b E e ∧
      0 ≤ primalDualQPPackedObj F f b e (z k) ∧
      primalDualQPPackedObj F f b e (z k) ≤
        2 * ‖z 0 - packPrimalDual xStar lamStar nuStar‖ ^ 2 /
          (∑ j ∈ Finset.range k, Real.sqrt (γ j)) ^ 2 := by
  obtain ⟨hfeasStar, hzeroStar⟩ :=
    (isJointKKT_iff_isPrimalDualQPFeasible_and_obj_eq_zero F f A b E e xStar lamStar nuStar).mp
      hkkt
  have hzk : z k ∈ primalDualQPFeasibleSet F f A b E e := hg.mem_of_one_le hk
  have hsub := guler_prox_sub_le_sum_sqrt
    ((convexOn_primalDualQPPackedObj hmon b e).subset (subset_univ _)
      (convex_primalDualQPFeasibleSet F f A b E e))
    hg hk (packPrimalDual_mem_primalDualQPFeasibleSet_iff.mpr hfeasStar)
  rw [primalDualQPPackedObj_packPrimalDual, hzeroStar, sub_zero] at hsub
  exact ⟨hzk, (primalDualQPPackedObj_def F f b e (z k)).symm ▸
    primalDualQPObj_nonneg_of_feasible (mem_primalDualQPFeasibleSet_iff.mp hzk), hsub⟩
end NonsmoothProperties

section APPRates
variable {Q : ∀ _ : ι, Matrix (Σ k, ν k) (Σ k, ν k) ℝ} {c : ∀ _ : ι, (Σ k, ν k) → ℝ}
  {A : Matrix μ (Σ k, ν k) ℝ} {b : μ → ℝ} {E : Matrix κ (Σ k, ν k) ℝ} {e : κ → ℝ}

/-- Variable-step Güler $\mathcal{O}(1 / (\sum_{j=0}^{k-1} \sqrt{\gamma_j})^2)$ approximate-GNE
certification along any `IsGulerProxSeq` trajectory. -/
theorem isAppGNE_of_isGulerProxSeq_sum_sqrt (hQ : ∀ i, (Q i).IsSymm)
    (hmon : IsMonotonePseudograd (pseudogradMat Q) (pseudogradVec c))
    {xStar : EuclideanSpace ℝ (Σ k, ν k)} {lamStar : μ → ℝ} {nuStar : κ → ℝ}
    (hkkt : IsJointKKT (pseudogradMat Q) (pseudogradVec c) A b E e xStar lamStar nuStar)
    {γ : ℕ → ℝ} {z y : ℕ → EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ)}
    (hg : IsGulerProxSeq
      (primalDualQPFeasibleSet (pseudogradMat Q) (pseudogradVec c) A b E e)
      (primalDualQPPackedObj (pseudogradMat Q) (pseudogradVec c) b e) γ (gulerThetaSeq γ) z y)
    {k : ℕ} (hk : 1 ≤ k) :
    (unpackPrimalDual (z k)).1 ∈ sharedConstraintSet A b E e ∧
      IsAppGNE Q c A b E e
        (primalDualQPPackedObj (pseudogradMat Q) (pseudogradVec c) b e (z k))
        (unpackPrimalDual (z k)).1 ∧
      IsAppGNE Q c A b E e
        (2 * ‖z 0 - packPrimalDual xStar lamStar nuStar‖ ^ 2 /
          (∑ j ∈ Finset.range k, Real.sqrt (γ j)) ^ 2)
        (unpackPrimalDual (z k)).1 := by
  obtain ⟨hzk, -, hbound⟩ := primalDualQPPackedObj_le_of_isGulerProxSeq_sum_sqrt hmon hkkt hg hk
  have hfeas : IsPrimalDualQPFeasible (pseudogradMat Q) (pseudogradVec c) A b E e
      (unpackPrimalDual (z k)).1 (unpackPrimalDual (z k)).2.1 (unpackPrimalDual (z k)).2.2 :=
    mem_primalDualQPFeasibleSet_iff.mp hzk
  have happ := isAppGNE_of_primalDualQP_le hQ hmon hfeas
    (le_of_eq (primalDualQPPackedObj_def _ _ _ _ (z k)).symm)
  exact ⟨hfeas.mem_sharedConstraintSet, happ, happ.mono hbound⟩

/-- Variable-step Güler rate and approximate-GNE certification for `primalDualGulerSeq` and
`primalDualGulerX`. -/
theorem isAppGNE_primalDualGulerX_sum_sqrt (hQ : ∀ i, (Q i).IsSymm)
    (hmon : IsMonotonePseudograd (pseudogradMat Q) (pseudogradVec c))
    {xStar : EuclideanSpace ℝ (Σ k, ν k)} {lamStar : μ → ℝ} {nuStar : κ → ℝ}
    (hkkt : IsJointKKT (pseudogradMat Q) (pseudogradVec c) A b E e xStar lamStar nuStar)
    {γ : ℕ → ℝ} (hγ : ∀ j, 0 < γ j)
    (z₀ : EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ)) {k : ℕ} (hk : 1 ≤ k) :
    let F := pseudogradMat Q; let f := pseudogradVec c
    primalDualGulerX F f A b E e γ z₀ k ∈ sharedConstraintSet A b E e ∧
      primalDualQPPackedObj F f b e (primalDualGulerSeq F f A b E e γ z₀ k) ≤
        2 * ‖z₀ - packPrimalDual xStar lamStar nuStar‖ ^ 2 /
          (∑ j ∈ Finset.range k, Real.sqrt (γ j)) ^ 2 ∧
      IsAppGNE Q c A b E e
        (2 * ‖z₀ - packPrimalDual xStar lamStar nuStar‖ ^ 2 /
          (∑ j ∈ Finset.range k, Real.sqrt (γ j)) ^ 2)
        (primalDualGulerX F f A b E e γ z₀ k) := by
  dsimp only
  have hne : (primalDualQPFeasibleSet (pseudogradMat Q) (pseudogradVec c) A b E e).Nonempty :=
    ⟨packPrimalDual xStar lamStar nuStar, packPrimalDual_mem_primalDualQPFeasibleSet_iff.mpr
      ((isJointKKT_iff_isPrimalDualQPFeasible_and_obj_eq_zero _ _ A b E e xStar lamStar nuStar).mp
        hkkt).1⟩
  have hg := (isGulerProxSeq_primalDualGulerSeq hmon hne hγ z₀).1
  obtain ⟨-, -, hbound⟩ := primalDualQPPackedObj_le_of_isGulerProxSeq_sum_sqrt hmon hkkt hg hk
  obtain ⟨hmem, -, happ⟩ := isAppGNE_of_isGulerProxSeq_sum_sqrt hQ hmon hkkt hg hk
  rw [primalDualGulerSeq_zero] at hbound happ; rw [← primalDualGulerX_def] at hmem happ
  exact ⟨hmem, hbound, happ⟩

/-- **Constant-step accelerated proximal-point QP rate (trajectory form)**: along any
`IsGulerProxSeq` with constant proximal parameter `γ > 0`, the primal iterates belong to
`sharedConstraintSet`, satisfy `IsAppGNE` with parameter
`2 * ‖z 0 - packPrimalDual xStar lamStar nuStar‖ ^ 2 / (γ * k ^ 2)` for all `k ≥ 1`, and admit an
explicit nonnegative $\mathcal{O}(1 / k^2)$ suboptimality sequence. -/
theorem prop_acc_pp_of_isGulerProxSeq (hQ : ∀ i, (Q i).IsSymm)
    (hmon : IsMonotonePseudograd (pseudogradMat Q) (pseudogradVec c))
    {xStar : EuclideanSpace ℝ (Σ k, ν k)} {lamStar : μ → ℝ} {nuStar : κ → ℝ}
    (hkkt : IsJointKKT (pseudogradMat Q) (pseudogradVec c) A b E e xStar lamStar nuStar)
    {γ : ℝ} (hγ : 0 < γ) {z y : ℕ → EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ)}
    (hg : IsGulerProxSeq
      (primalDualQPFeasibleSet (pseudogradMat Q) (pseudogradVec c) A b E e)
      (primalDualQPPackedObj (pseudogradMat Q) (pseudogradVec c) b e)
      (fun _ ↦ γ) (gulerThetaSeq (fun _ ↦ γ)) z y) :
    (∀ k ≥ 1,
      (unpackPrimalDual (z k)).1 ∈ sharedConstraintSet A b E e ∧
      0 ≤ primalDualQPPackedObj (pseudogradMat Q) (pseudogradVec c) b e (z k) ∧
      primalDualQPPackedObj (pseudogradMat Q) (pseudogradVec c) b e (z k) ≤
        2 * ‖z 0 - packPrimalDual xStar lamStar nuStar‖ ^ 2 / (γ * (k : ℝ) ^ 2) ∧
      IsAppGNE Q c A b E e
        (2 * ‖z 0 - packPrimalDual xStar lamStar nuStar‖ ^ 2 / (γ * (k : ℝ) ^ 2))
        (unpackPrimalDual (z k)).1) ∧
    (∃ ε : ℕ → ℝ,
      (∀ k ≥ 1, 0 ≤ ε k ∧ IsAppGNE Q c A b E e (ε k) (unpackPrimalDual (z k)).1) ∧
      Asymptotics.IsBigO Filter.atTop ε (fun k : ℕ ↦ 1 / (k : ℝ) ^ 2)) := by
  have hstep : ∀ k ≥ 1,
      (unpackPrimalDual (z k)).1 ∈ sharedConstraintSet A b E e ∧
      0 ≤ primalDualQPPackedObj (pseudogradMat Q) (pseudogradVec c) b e (z k) ∧
      primalDualQPPackedObj (pseudogradMat Q) (pseudogradVec c) b e (z k) ≤
        2 * ‖z 0 - packPrimalDual xStar lamStar nuStar‖ ^ 2 / (γ * (k : ℝ) ^ 2) ∧
      IsAppGNE Q c A b E e
        (2 * ‖z 0 - packPrimalDual xStar lamStar nuStar‖ ^ 2 / (γ * (k : ℝ) ^ 2))
        (unpackPrimalDual (z k)).1 := fun k hk ↦ by
    have hden : (∑ _j ∈ Finset.range k, Real.sqrt γ) ^ 2 = γ * (k : ℝ) ^ 2 := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_pow, Real.sq_sqrt hγ.le]; ring
    obtain ⟨-, hnn, hbound⟩ := primalDualQPPackedObj_le_of_isGulerProxSeq_sum_sqrt hmon hkkt hg hk
    obtain ⟨hmem, -, happ⟩ := isAppGNE_of_isGulerProxSeq_sum_sqrt hQ hmon hkkt hg hk
    rw [hden] at hbound happ; exact ⟨hmem, hnn, hbound, happ⟩
  refine ⟨hstep, ⟨fun k ↦ primalDualQPPackedObj (pseudogradMat Q) (pseudogradVec c) b e (z k),
    fun k hk ↦ ⟨(hstep k hk).2.1,
      (isAppGNE_of_isGulerProxSeq_sum_sqrt hQ hmon hkkt hg hk).2.1⟩, ?_⟩⟩
  refine Asymptotics.IsBigO.of_bound
    (2 * ‖z 0 - packPrimalDual xStar lamStar nuStar‖ ^ 2 / γ) ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with k hk
  obtain ⟨-, hnn, hbound, -⟩ := hstep k hk
  have hk_nn : 0 ≤ 1 / (k : ℝ) ^ 2 := by positivity
  rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg hk_nn]
  calc primalDualQPPackedObj (pseudogradMat Q) (pseudogradVec c) b e (z k)
      ≤ 2 * ‖z 0 - packPrimalDual xStar lamStar nuStar‖ ^ 2 / (γ * (k : ℝ) ^ 2) := hbound
    _ = (2 * ‖z 0 - packPrimalDual xStar lamStar nuStar‖ ^ 2 / γ) * (1 / (k : ℝ) ^ 2) := by ring

/-- **Accelerated proximal-point QP approximate-GNE rate**: for constant proximal parameter
`γ > 0`, symmetric player Hessians, monotone pseudogradient, and any joint KKT triple
`(xStar, lamStar, nuStar)`, every iterate `primalDualGulerConstX ... γ z₀ k` (`k ≥ 1`) lies in
`sharedConstraintSet`, satisfies `IsAppGNE` with parameter
`2 * ‖z₀ - packPrimalDual xStar lamStar nuStar‖ ^ 2 / (γ * k ^ 2)`, and is an
$\mathcal{O}(1 / k^2)$-appGNE. -/
theorem prop_acc_pp (hQ : ∀ i, (Q i).IsSymm)
    (hmon : IsMonotonePseudograd (pseudogradMat Q) (pseudogradVec c))
    {xStar : EuclideanSpace ℝ (Σ k, ν k)} {lamStar : μ → ℝ} {nuStar : κ → ℝ}
    (hkkt : IsJointKKT (pseudogradMat Q) (pseudogradVec c) A b E e xStar lamStar nuStar)
    {γ : ℝ} (hγ : 0 < γ) (z₀ : EuclideanSpace ℝ ((Σ k, ν k) ⊕ μ ⊕ κ)) :
    let F := pseudogradMat Q; let f := pseudogradVec c
    (∀ k ≥ 1,
      primalDualGulerConstX F f A b E e γ z₀ k ∈ sharedConstraintSet A b E e ∧
      0 ≤ primalDualQPPackedObj F f b e (primalDualGulerConstSeq F f A b E e γ z₀ k) ∧
      primalDualQPPackedObj F f b e (primalDualGulerConstSeq F f A b E e γ z₀ k) ≤
        2 * ‖z₀ - packPrimalDual xStar lamStar nuStar‖ ^ 2 / (γ * (k : ℝ) ^ 2) ∧
      IsAppGNE Q c A b E e
        (2 * ‖z₀ - packPrimalDual xStar lamStar nuStar‖ ^ 2 / (γ * (k : ℝ) ^ 2))
        (primalDualGulerConstX F f A b E e γ z₀ k)) ∧
    (∃ ε : ℕ → ℝ,
      (∀ k ≥ 1, 0 ≤ ε k ∧
        IsAppGNE Q c A b E e (ε k) (primalDualGulerConstX F f A b E e γ z₀ k)) ∧
      Asymptotics.IsBigO Filter.atTop ε (fun k : ℕ ↦ 1 / (k : ℝ) ^ 2)) := by
  dsimp only
  have hne : (primalDualQPFeasibleSet (pseudogradMat Q) (pseudogradVec c) A b E e).Nonempty :=
    ⟨packPrimalDual xStar lamStar nuStar, packPrimalDual_mem_primalDualQPFeasibleSet_iff.mpr
      ((isJointKKT_iff_isPrimalDualQPFeasible_and_obj_eq_zero _ _ A b E e xStar lamStar nuStar).mp
        hkkt).1⟩
  have hg := (isGulerProxSeq_primalDualGulerSeq hmon hne (fun _ ↦ hγ) z₀).1
  obtain ⟨hstep, ε, hε, hbigO⟩ := prop_acc_pp_of_isGulerProxSeq hQ hmon hkkt hγ hg
  rw [primalDualGulerSeq_zero] at hstep
  refine ⟨fun k hk ↦ ?_, ⟨ε, fun k hk ↦ ?_, hbigO⟩⟩
  · simpa only [primalDualGulerConstX_def, primalDualGulerX_def,
      primalDualGulerConstSeq_def] using hstep k hk
  · simpa only [primalDualGulerConstX_def, primalDualGulerX_def] using hε k hk
end APPRates

end AcceleratedProximalPoint

/-! ### 4. Joint Non-Potential Two-Player Benchmark -/

/-- Non-vacuous non-potential coupled two-player benchmark (`ι = Fin 2`, `ν _ = Fin 1`)
instantiating both Tikhonov QP regularization (`O(ρ)`) and constant-step Güler accelerated
proximal-point iterations (`O(1 / k ^ 2)`) simultaneously. -/
theorem exists_nonPotential_reg_and_accPP_rates :
    ∃ (Q : Fin 2 → Matrix (Σ _ : Fin 2, Fin 1) (Σ _ : Fin 2, Fin 1) ℝ)
      (c : Fin 2 → (Σ _ : Fin 2, Fin 1) → ℝ)
      (A : Matrix (Fin 1) (Σ _ : Fin 2, Fin 1) ℝ) (b : Fin 1 → ℝ)
      (E : Matrix (Fin 0) (Σ _ : Fin 2, Fin 1) ℝ) (e : Fin 0 → ℝ)
      (xStar : EuclideanSpace ℝ (Σ _ : Fin 2, Fin 1)) (lamStar : Fin 1 → ℝ) (nuStar : Fin 0 → ℝ),
      let F := pseudogradMat Q; let f := pseudogradVec c
      (∀ i, (Q i).IsSymm) ∧ pseudogradMat Q ≠ Matrix.symPart (pseudogradMat Q) ∧
      IsMonotonePseudograd F f ∧ IsJointKKT F f A b E e xStar lamStar nuStar ∧
      (∀ ρ : ℝ, 0 < ρ →
        regComplGap F f A b E e ρ ≤
          (ρ / 2) * (‖xStar‖ ^ 2 + lamStar ⬝ᵥ lamStar + nuStar ⬝ᵥ nuStar) ∧
        IsAppGNE Q c A b E e (regComplGap F f A b E e ρ) (regPrimalX F f A b E e ρ)) ∧
      Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0)) (regComplGap F f A b E e) id ∧
      ∃ ε : ℕ → ℝ,
        (∀ k ≥ 1, 0 ≤ ε k ∧
          IsAppGNE Q c A b E e (ε k) (primalDualGulerConstX F f A b E e 1 0 k)) ∧
        Asymptotics.IsBigO Filter.atTop ε (fun k : ℕ ↦ 1 / (k : ℝ) ^ 2) := by
  obtain ⟨Q, c, A, b, E, e, xStar, _, lamStar, nuStar, hQ, hnonpot, hmon, hkkt, -, -, -, -⟩ :=
    exists_isGNE_not_isVGNE_nonPotential
  refine ⟨Q, c, A, b, E, e, xStar, lamStar, nuStar, hQ, hnonpot, hmon, hkkt,
    fun ρ hρ ↦ ?_, isBigO_regComplGap_nhdsWithin_zero hmon hkkt,
    (prop_acc_pp hQ hmon hkkt one_pos 0).2⟩
  have hp := prop_eps_gne_eq hQ hmon hkkt hρ
  exact ⟨hp.2.2.2.2.1, hp.2.2.2.2.2.1⟩

end Papers.arxiv_2608_07336
