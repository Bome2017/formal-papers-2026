module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jasur Matrasulov, Jambul Yusupov, Matthias
   Ehrhardt, "Transparent Boundary Conditions for the Heat Equation on Metric Graphs",
   arXiv:2608.12937 (v1), https://arxiv.org/abs/2608.12937v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_12937.StarGraphTBC
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-!
# Crank–Nicolson Star-Graph Discretization, Flux Balance, and Errata Witnesses

Formalizes the Crank–Nicolson (CN) finite-difference discretization, discrete vertex coupling,
discrete energy uniqueness, partial/integrated vertex heat fluxes, and backflow rate from
Section 4 of Matrasulov, Yusupov, and Ehrhardt (`arXiv:2608.12937v1`), together with compiling
counterexamples for the three source-equation discrepancies documented in
`README.md#formalization-notes`.

## Main declarations

- `parabolicMeshRatio` / `SatisfiesCrankNicolsonStep` / `SatisfiesCrankNicolsonTridiag` /
  `crankNicolsonStep_iff_tridiag`: localized parabolic mesh ratio $\lambda_j = \kappa_j^2 \Delta t
  / (\Delta x)^2$ and algebraic equivalence between the CN finite-difference equation
  (`\eqref{CN}`) and its tridiagonal form (`\eqref{CN_matrix}`).
- `SatisfiesDiscreteContinuity` / `SatisfiesDiscreteKirchhoff` /
  `starGraph_crankNicolson_step_unique`: discrete vertex coupling (`\eqref{discrete_continuity}`,
  `\eqref{discrete_kirchhoff}`) and discrete $L^2$ energy identity proving uniqueness
  (nonsingularity) of each coupled star-graph CN time step.
- `partialHeatFlux` / `integratedVertexFlux` / `inwardVertexFlux` / `backflowRate` /
  `integratedVertexFlux_kirchhoff_balance`: instantaneous and time-integrated Kirchhoff flux
  balance at the junction (`\eqref{rrate}`, lines 584–613).
- `erratum_laplace_dtn_sign_counterexample` / `erratum_time_tbc_sign_counterexample` /
  `erratum_gaussian_amplitude_counterexample`: compiling counterexamples verifying the sign
  and normalization discrepancies in Eqs. (`\eqref{eq27}`), (`\eqref{eq:tbc27}`), and Eq. (3).

## Source correspondence

- `main.tex`, Section 4, Eqs. (`\eqref{CN}`,
  `\eqref{CN_matrix}`, `\eqref{discrete_kirchhoff}`, `\eqref{discrete_continuity}`,
  `\eqref{rrate}`, lines 453–613).
-/

@[expose] public section

namespace Papers.arxiv_2608_12937

open MeasureTheory Finset Filter Topology

/-- Localized parabolic mesh ratio $\lambda_j = \kappa_j^2 \Delta t / (\Delta x)^2$
(Section 4, line 466). -/
noncomputable def parabolicMeshRatio (κ Δx Δt : ℝ) : ℝ :=
  κ ^ 2 * Δt / Δx ^ 2

theorem parabolicMeshRatio_def (κ Δx Δt : ℝ) :
    parabolicMeshRatio κ Δx Δt = κ ^ 2 * Δt / Δx ^ 2 :=
  rfl

/-- Crank–Nicolson finite-difference time step at interior spatial index $i \ge 1$
(`\eqref{CN}`, lines 454–457):
$$\frac{u_i^{n+1} - u_i^n}{\Delta t}
= \frac{\kappa^2}{2(\Delta x)^2}\bigl[(u_{i+1}^{n+1} - 2u_i^{n+1} + u_{i-1}^{n+1})
+ (u_{i+1}^n - 2u_i^n + u_{i-1}^n)\bigr].$$ -/
def SatisfiesCrankNicolsonStep (κ Δx Δt : ℝ) (uCurr uNext : ℕ → ℝ) (i : ℕ) : Prop :=
  (uNext i - uCurr i) / Δt =
    (κ ^ 2 / (2 * Δx ^ 2)) *
      ((uNext (i + 1) - 2 * uNext i + uNext (i - 1)) +
       (uCurr (i + 1) - 2 * uCurr i + uCurr (i - 1)))

/-- Tridiagonal linear-system form of the Crank–Nicolson step (`\eqref{CN_matrix}`,
lines 471–475):
$$-\frac{\lambda}{2} u_{i-1}^{n+1} + (1 + \lambda) u_i^{n+1} - \frac{\lambda}{2} u_{i+1}^{n+1}
= \frac{\lambda}{2} u_{i-1}^n + (1 - \lambda) u_i^n + \frac{\lambda}{2} u_{i+1}^n.$$ -/
def SatisfiesCrankNicolsonTridiag (lam : ℝ) (uCurr uNext : ℕ → ℝ) (i : ℕ) : Prop :=
  -(lam / 2) * uNext (i - 1) + (1 + lam) * uNext i - (lam / 2) * uNext (i + 1) =
    (lam / 2) * uCurr (i - 1) + (1 - lam) * uCurr i + (lam / 2) * uCurr (i + 1)

/-- Algebraic equivalence between the Crank–Nicolson difference step (`\eqref{CN}`) and its
tridiagonal system (`\eqref{CN_matrix}`) for any nonzero step sizes $\Delta x \ne 0$ and
$\Delta t \ne 0$. -/
theorem crankNicolsonStep_iff_tridiag {κ Δx Δt : ℝ} (hΔx : Δx ≠ 0) (hΔt : Δt ≠ 0)
    (uCurr uNext : ℕ → ℝ) (i : ℕ) :
    SatisfiesCrankNicolsonStep κ Δx Δt uCurr uNext i ↔
      SatisfiesCrankNicolsonTridiag (parabolicMeshRatio κ Δx Δt) uCurr uNext i := by
  rw [SatisfiesCrankNicolsonStep, SatisfiesCrankNicolsonTridiag, parabolicMeshRatio_def]
  constructor
  · intro h
    have hmul := congrArg (fun r ↦ Δt * r) h
    field_simp [hΔx, hΔt] at hmul ⊢
    linarith
  · intro h
    field_simp [hΔx, hΔt] at h ⊢
    linarith

/-- Discrete vertex temperature continuity on the 0-based spatial grid $\{0, \dots, J\}$
where $x_J = 0$ on bond $0$ and $x_0 = 0$ on bonds $1, 2$ (`\eqref{discrete_continuity}`,
line 503): $u_{0, J} = u_{1, 0} = u_{2, 0}$. -/
def SatisfiesDiscreteContinuity (J : ℕ) (u : Fin 3 → ℕ → ℝ) : Prop :=
  u 0 J = u 1 0 ∧ u 0 J = u 2 0

/-- Discrete one-sided Kirchhoff flux balance at the central vertex (`\eqref{discrete_kirchhoff}`,
lines 494–498):
$$\kappa_1^2 \frac{u_{1, J} - u_{1, J-1}}{\Delta x}
- \kappa_2^2 \frac{u_{2, 1} - u_{2, 0}}{\Delta x}
- \kappa_3^2 \frac{u_{3, 1} - u_{3, 0}}{\Delta x} = 0.$$ -/
def SatisfiesDiscreteKirchhoff (κ : Fin 3 → ℝ) (Δx : ℝ) (J : ℕ) (u : Fin 3 → ℕ → ℝ) : Prop :=
  (κ 0) ^ 2 * ((u 0 J - u 0 (J - 1)) / Δx) -
    (κ 1) ^ 2 * ((u 1 1 - u 1 0) / Δx) -
    (κ 2) ^ 2 * ((u 2 1 - u 2 0) / Δx) = 0

private lemma discrete_sbp_branch (J : ℕ) (hJ : 1 ≤ J) (v : ℕ → ℝ) :
    (∑ i ∈ Finset.Icc 1 (J - 1), v i * (2 * v i - v (i - 1) - v (i + 1))) =
      (∑ i ∈ Finset.range J, (v (i + 1) - v i) ^ 2) +
        v 0 * (v 1 - v 0) - v J * (v J - v (J - 1)) := by
  induction J, hJ using Nat.le_induction with
  | base =>
    simp
    ring
  | succ k hk ih =>
    have hk_sub : k + 1 - 1 = k := Nat.add_sub_cancel k 1
    rw [hk_sub]
    have hIcc : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hk_not_mem : k ∉ Finset.Icc 1 (k - 1) := by
      simp only [Finset.mem_Icc]
      omega
    rw [hIcc, Finset.sum_insert hk_not_mem, ih, Finset.sum_range_succ]
    ring

/-- Discrete $L^2$ energy identity for the coupled homogeneous star-graph Crank–Nicolson
operator: if $u$ satisfies the homogeneous tridiagonal interior equations on all three bonds,
homogeneous outer Dirichlet boundary conditions $u_{0,0} = u_{1,J} = u_{2,J} = 0$, discrete
vertex continuity, and discrete Kirchhoff flux balance, then
$$\sum_{j=0}^2 \sum_{i=1}^{J-1} u_{j,i}^2 +
\frac{\Delta t}{2(\Delta x)^2} \sum_{j=0}^2 \kappa_j^2 \sum_{i=0}^{J-1} (u_{j,i+1} - u_{j,i})^2
= 0.$$ -/
theorem starGraph_discrete_energy_identity {κ : Fin 3 → ℝ} {Δx Δt : ℝ}
    (hΔx : Δx ≠ 0) {J : ℕ} (hJ : 1 ≤ J) {u : Fin 3 → ℕ → ℝ}
    (hint : ∀ (j : Fin 3) (i : ℕ), i ∈ Finset.Icc 1 (J - 1) →
      SatisfiesCrankNicolsonTridiag (parabolicMeshRatio (κ j) Δx Δt) (fun _ ↦ 0) (u j) i)
    (houter : u 0 0 = 0 ∧ u 1 J = 0 ∧ u 2 J = 0)
    (hcont : SatisfiesDiscreteContinuity J u)
    (hkirch : SatisfiesDiscreteKirchhoff κ Δx J u) :
    (∑ j : Fin 3, ∑ i ∈ Finset.Icc 1 (J - 1), (u j i) ^ 2) +
      (Δt / (2 * Δx ^ 2)) *
        (∑ j : Fin 3, (κ j) ^ 2 * ∑ i ∈ Finset.range J, (u j (i + 1) - u j i) ^ 2) = 0 := by
  have hbranch : ∀ j : Fin 3,
      (∑ i ∈ Finset.Icc 1 (J - 1), (u j i) ^ 2) +
        (Δt / (2 * Δx ^ 2)) * (κ j) ^ 2 *
          ((∑ i ∈ Finset.range J, (u j (i + 1) - u j i) ^ 2) +
            u j 0 * (u j 1 - u j 0) - u j J * (u j J - u j (J - 1))) = 0 := by
    intro j
    rw [← discrete_sbp_branch J hJ (u j), Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi_eq := hint j i hi
    rw [SatisfiesCrankNicolsonTridiag, parabolicMeshRatio_def] at hi_eq
    simp only [mul_zero, add_zero] at hi_eq
    have hmul := congrArg (fun r ↦ u j i * r) hi_eq
    rw [mul_zero] at hmul
    convert hmul using 1
    field_simp [hΔx]
    ring
  have hsum := hbranch 0
  have hsum1 := hbranch 1
  have hsum2 := hbranch 2
  have hkirch_num : (κ 0) ^ 2 * (u 0 J - u 0 (J - 1)) -
      (κ 1) ^ 2 * (u 1 1 - u 1 0) - (κ 2) ^ 2 * (u 2 1 - u 2 0) = 0 := by
    rw [SatisfiesDiscreteKirchhoff] at hkirch
    field_simp [hΔx] at hkirch
    linarith
  rcases houter with ⟨hb0, hb1, hb2⟩
  rcases hcont with ⟨hc1, hc2⟩
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  rw [hb0, zero_mul, add_zero] at hsum
  rw [hb1, zero_mul, sub_zero, ← hc1] at hsum1
  rw [hb2, zero_mul, sub_zero, ← hc2] at hsum2
  have htot :
      ((∑ i ∈ Finset.Icc 1 (J - 1), (u 0 i) ^ 2) +
        (Δt / (2 * Δx ^ 2)) * (κ 0) ^ 2 *
          ((∑ i ∈ Finset.range J, (u 0 (i + 1) - u 0 i) ^ 2) -
            u 0 J * (u 0 J - u 0 (J - 1)))) +
      ((∑ i ∈ Finset.Icc 1 (J - 1), (u 1 i) ^ 2) +
        (Δt / (2 * Δx ^ 2)) * (κ 1) ^ 2 *
          ((∑ i ∈ Finset.range J, (u 1 (i + 1) - u 1 i) ^ 2) +
            u 0 J * (u 1 1 - u 0 J))) +
      ((∑ i ∈ Finset.Icc 1 (J - 1), (u 2 i) ^ 2) +
        (Δt / (2 * Δx ^ 2)) * (κ 2) ^ 2 *
          ((∑ i ∈ Finset.range J, (u 2 (i + 1) - u 2 i) ^ 2) +
            u 0 J * (u 2 1 - u 0 J))) = 0 := by
    linarith
  have hvertex_cancel :
      (Δt / (2 * Δx ^ 2)) * u 0 J *
        ((κ 0) ^ 2 * (u 0 J - u 0 (J - 1)) -
          (κ 1) ^ 2 * (u 1 1 - u 0 J) - (κ 2) ^ 2 * (u 2 1 - u 0 J)) = 0 := by
    have hk' : (κ 0) ^ 2 * (u 0 J - u 0 (J - 1)) -
        (κ 1) ^ 2 * (u 1 1 - u 0 J) - (κ 2) ^ 2 * (u 2 1 - u 0 J) = 0 := by
      rw [← hc1, ← hc2] at hkirch_num
      exact hkirch_num
    rw [hk', mul_zero]
  linarith

/-- Uniqueness (nonsingularity) of the coupled star-graph Crank–Nicolson linear system
(Section 4, lines 489–506): for $\Delta x \ne 0$, $\Delta t > 0$, $\kappa_j \ne 0$, and $J \ge 1$,
any two next-step states `uNext₁` and `uNext₂` satisfying the coupled Crank–Nicolson step from
the same state `uCurr` and the same outer Dirichlet boundary values coincide at every grid node
$0 \le i \le J$ on all three bonds. -/
theorem starGraph_crankNicolson_step_unique {κ : Fin 3 → ℝ} (hκ : ∀ j : Fin 3, κ j ≠ 0)
    {Δx Δt : ℝ} (hΔx : Δx ≠ 0) (hΔt : 0 < Δt) {J : ℕ} (hJ : 1 ≤ J)
    {uCurr uNext₁ uNext₂ : Fin 3 → ℕ → ℝ}
    (hint₁ : ∀ (j : Fin 3) (i : ℕ), i ∈ Finset.Icc 1 (J - 1) →
      SatisfiesCrankNicolsonStep (κ j) Δx Δt (uCurr j) (uNext₁ j) i)
    (hint₂ : ∀ (j : Fin 3) (i : ℕ), i ∈ Finset.Icc 1 (J - 1) →
      SatisfiesCrankNicolsonStep (κ j) Δx Δt (uCurr j) (uNext₂ j) i)
    (houter : uNext₁ 0 0 = uNext₂ 0 0 ∧ uNext₁ 1 J = uNext₂ 1 J ∧ uNext₁ 2 J = uNext₂ 2 J)
    (hcont₁ : SatisfiesDiscreteContinuity J uNext₁)
    (hcont₂ : SatisfiesDiscreteContinuity J uNext₂)
    (hkirch₁ : SatisfiesDiscreteKirchhoff κ Δx J uNext₁)
    (hkirch₂ : SatisfiesDiscreteKirchhoff κ Δx J uNext₂) :
    ∀ (j : Fin 3) (i : ℕ), i ≤ J → uNext₁ j i = uNext₂ j i := by
  set w : Fin 3 → ℕ → ℝ := fun j i ↦ uNext₁ j i - uNext₂ j i
  have hw_int : ∀ (j : Fin 3) (i : ℕ), i ∈ Finset.Icc 1 (J - 1) →
      SatisfiesCrankNicolsonTridiag (parabolicMeshRatio (κ j) Δx Δt) (fun _ ↦ 0) (w j) i := by
    intro j i hi
    have h1 := (crankNicolsonStep_iff_tridiag hΔx hΔt.ne' (uCurr j) (uNext₁ j) i).mp (hint₁ j i hi)
    have h2 := (crankNicolsonStep_iff_tridiag hΔx hΔt.ne' (uCurr j) (uNext₂ j) i).mp (hint₂ j i hi)
    rw [SatisfiesCrankNicolsonTridiag] at h1 h2 ⊢
    dsimp [w]
    linarith
  have hw_outer : w 0 0 = 0 ∧ w 1 J = 0 ∧ w 2 J = 0 := by
    rcases houter with ⟨h0, h1, h2⟩
    exact ⟨sub_eq_zero.mpr h0, sub_eq_zero.mpr h1, sub_eq_zero.mpr h2⟩
  have hw_cont : SatisfiesDiscreteContinuity J w := by
    rcases hcont₁ with ⟨c1, c2⟩
    rcases hcont₂ with ⟨d1, d2⟩
    exact ⟨by dsimp [w]; linarith, by dsimp [w]; linarith⟩
  have hw_kirch : SatisfiesDiscreteKirchhoff κ Δx J w := by
    rw [SatisfiesDiscreteKirchhoff] at hkirch₁ hkirch₂ ⊢
    dsimp [w]
    ring_nf at hkirch₁ hkirch₂ ⊢
    linarith
  have henergy := starGraph_discrete_energy_identity hΔx hJ hw_int hw_outer hw_cont hw_kirch
  have hnonneg₁ : 0 ≤ ∑ j : Fin 3, ∑ i ∈ Finset.Icc 1 (J - 1), (w j i) ^ 2 :=
    Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hnonneg₂ : 0 ≤ (Δt / (2 * Δx ^ 2)) *
      (∑ j : Fin 3, (κ j) ^ 2 * ∑ i ∈ Finset.range J, (w j (i + 1) - w j i) ^ 2) := by
    have hcoeff : 0 ≤ Δt / (2 * Δx ^ 2) := by positivity
    refine mul_nonneg hcoeff (Finset.sum_nonneg fun j _ ↦ ?_)
    exact mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
  have hdiff_zero :
      (Δt / (2 * Δx ^ 2)) *
        (∑ j : Fin 3, (κ j) ^ 2 * ∑ i ∈ Finset.range J, (w j (i + 1) - w j i) ^ 2) = 0 := by
    linarith
  have hcoeff_pos : 0 < Δt / (2 * Δx ^ 2) := by positivity
  have hsum_j_zero :
      ∑ j : Fin 3, (κ j) ^ 2 * ∑ i ∈ Finset.range J, (w j (i + 1) - w j i) ^ 2 = 0 :=
    (mul_eq_zero.mp hdiff_zero).resolve_left hcoeff_pos.ne'
  have hstep_eq : ∀ (j : Fin 3) (i : ℕ), i < J → w j (i + 1) = w j i := by
    intro j i hi
    have hj_term : (κ j) ^ 2 * ∑ m ∈ Finset.range J, (w j (m + 1) - w j m) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun m _ ↦
        mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun k _ ↦ sq_nonneg _))).mp
        hsum_j_zero j (Finset.mem_univ j)
    have hκj_sq_ne : (κ j) ^ 2 ≠ 0 := pow_ne_zero 2 (hκ j)
    have hrange_zero : ∑ m ∈ Finset.range J, (w j (m + 1) - w j m) ^ 2 = 0 :=
      (mul_eq_zero.mp hj_term).resolve_left hκj_sq_ne
    have hsq_zero : (w j (i + 1) - w j i) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun m _ ↦ sq_nonneg _)).mp
        hrange_zero i (Finset.mem_range.mpr hi)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq_zero)
  have hconst_branch : ∀ (j : Fin 3) (i : ℕ), i ≤ J → w j i = w j 0 := by
    intro j i hi
    induction i with
    | zero => rfl
    | succ m ihm =>
      rw [hstep_eq j m (Nat.lt_of_succ_le hi), ihm (Nat.le_of_succ_le hi)]
  have hw0_zero : w 0 0 = 0 := hw_outer.1
  have hw0J_zero : w 0 J = 0 := (hconst_branch 0 J le_rfl).trans hw0_zero
  have hw10_zero : w 1 0 = 0 := hw_cont.1.symm.trans hw0J_zero
  have hw20_zero : w 2 0 = 0 := hw_cont.2.symm.trans hw0J_zero
  intro j i hi
  have hwji : w j i = 0 := by
    rw [hconst_branch j i hi]
    fin_cases j
    · exact hw0_zero
    · exact hw10_zero
    · exact hw20_zero
  exact sub_eq_zero.mp hwji

/-- Partial heat flux $q_j(x_j, t) = -\kappa_j^2 \frac{\partial u_j}{\partial x_j}(x_j, t)$
(Eq. (25), line 593). -/
noncomputable def partialHeatFlux (κ : ℝ) (ux : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  -(κ ^ 2) * ux x t

/-- Time-integrated vertex heat flux $Q_j(t) = \int_0^t q_j(0, \tau)\,d\tau$ (line 589). -/
noncomputable def integratedVertexFlux (κ : ℝ) (ux₀ : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ τ in Set.Ioc (0 : ℝ) t, -(κ ^ 2) * ux₀ τ

/-- Outward-normal signed vertex flux on bond $j \in \{0, 1, 2\}$:
$+\kappa_1^2 \partial_x u_1(0, t)$ on $b_1 \sim (-\infty, 0]$ (`j = 0`) and
$-\kappa_{2,3}^2 \partial_x u_{2,3}(0, t)$ on $b_{2,3} \sim [0, +\infty)$ (`j = 1, 2`). -/
noncomputable def inwardVertexFlux (κ : Fin 3 → ℝ) (ux₀ : Fin 3 → ℝ → ℝ)
    (j : Fin 3) (t : ℝ) : ℝ :=
  if j = 0 then (κ 0) ^ 2 * ux₀ 0 t else -((κ j) ^ 2 * ux₀ j t)

/-- Backflow rate $R = Q_1 / (Q_1 + Q_2 + Q_3)$ (`\eqref{rrate}`, line 585). -/
noncomputable def backflowRate (Q : Fin 3 → ℝ) : ℝ :=
  Q 0 / (Q 0 + Q 1 + Q 2)

/-- Kirchhoff's flux rule (`\eqref{eq:kirchhoff}`) is equivalent to incoming-versus-outgoing
partial heat flux balance $q_1(0, t) = q_2(0, t) + q_3(0, t)$ unconditionally, regardless of
whether the diffusivity sum rule $\kappa_1 = \kappa_2 + \kappa_3$ holds (lines 608–613). -/
theorem kirchhoff_iff_partialHeatFlux_balance (κ : Fin 3 → ℝ) (ux₀ : Fin 3 → ℝ → ℝ) (t : ℝ) :
    SatisfiesKirchhoffRule κ ux₀ t ↔
      partialHeatFlux (κ 0) (fun _ τ ↦ ux₀ 0 τ) 0 t =
        partialHeatFlux (κ 1) (fun _ τ ↦ ux₀ 1 τ) 0 t +
        partialHeatFlux (κ 2) (fun _ τ ↦ ux₀ 2 τ) 0 t := by
  simp only [SatisfiesKirchhoffRule_iff, partialHeatFlux]
  constructor <;> intro h <;> linarith

/-- Kirchhoff's flux rule (`\eqref{eq:kirchhoff}`) is equivalent to vanishing total outward
vertex flux $q_1^{\mathrm{out}}(0, t) + q_2^{\mathrm{out}}(0, t) + q_3^{\mathrm{out}}(0, t) = 0$
(Figure 6, lines 608–613). -/
theorem kirchhoff_iff_inwardVertexFlux_sum_zero (κ : Fin 3 → ℝ) (ux₀ : Fin 3 → ℝ → ℝ) (t : ℝ) :
    SatisfiesKirchhoffRule κ ux₀ t ↔
      inwardVertexFlux κ ux₀ 0 t + inwardVertexFlux κ ux₀ 1 t + inwardVertexFlux κ ux₀ 2 t = 0 := by
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  simp only [SatisfiesKirchhoffRule_iff, inwardVertexFlux, ↓reduceIte, h10, h20]
  constructor <;> intro h <;> linarith

/-- Time-integrated Kirchhoff flux conservation: if `SatisfiesKirchhoffRule κ ux₀ τ` holds for
all $\tau \in (0, t]$ and each vertex flux is integrable on $(0, t]$, then
$Q_1(t) = Q_2(t) + Q_3(t)$ holds unconditionally without assuming the sum rule. -/
theorem integratedVertexFlux_kirchhoff_balance (κ : Fin 3 → ℝ) (ux₀ : Fin 3 → ℝ → ℝ) (t : ℝ)
    (hkirch : ∀ τ ∈ Set.Ioc (0 : ℝ) t, SatisfiesKirchhoffRule κ ux₀ τ)
    (hint₁ : IntegrableOn (fun τ ↦ -((κ 1) ^ 2) * ux₀ 1 τ) (Set.Ioc 0 t))
    (hint₂ : IntegrableOn (fun τ ↦ -((κ 2) ^ 2) * ux₀ 2 τ) (Set.Ioc 0 t)) :
    integratedVertexFlux (κ 0) (ux₀ 0) t =
      integratedVertexFlux (κ 1) (ux₀ 1) t + integratedVertexFlux (κ 2) (ux₀ 2) t := by
  simp only [integratedVertexFlux]
  rw [← integral_add hint₁ hint₂]
  refine setIntegral_congr_fun measurableSet_Ioc fun τ hτ ↦ ?_
  have hk := (SatisfiesKirchhoffRule_iff κ ux₀ τ).mp (hkirch τ hτ)
  linarith

/-- Under uniform flux orientation $Q_1 = Q_2 + Q_3$ with $Q_1 \ne 0$, the ratio
$Q_1 / (Q_1 + Q_2 + Q_3)$ evaluates identically to $1/2$. -/
theorem backflowRate_eq_half_of_balance {Q : Fin 3 → ℝ} (hbal : Q 0 = Q 1 + Q 2) (hQ₀ : Q 0 ≠ 0) :
    backflowRate Q = 1 / 2 := by
  rw [backflowRate]
  have hden : Q 0 + Q 1 + Q 2 = 2 * Q 0 := by linarith
  rw [hden]
  field_simp [hQ₀]

/-- Counterexample witness for `README.md#formalization-notes` Item 1 (`\eqref{eq27}`, line 406):
for positive
diffusivities $\kappa = (2, 1, 1)$, $s = 1$, and decaying exterior profiles $\tilde{u}_{1,2}(x, 1)
= e^{-x}$ satisfying continuity $\tilde{u}_{1,2}(0, 1) = 1$ and Kirchhoff's rule at $x = 0$,
the exact incoming derivative is $\partial_x \tilde{u}_0(0, 1) = -1/2 \ne +1/2$. -/
theorem erratum_laplace_dtn_sign_counterexample :
    ∃ (κ : Fin 3 → ℝ) (s : ℝ) (uHat : Fin 3 → ℝ → ℝ → ℝ) (uHat₁X₀ : ℝ),
      (∀ j : Fin 3, 0 < κ j) ∧
      0 < s ∧
      (∀ j ∈ ({1, 2} : Finset (Fin 3)),
        ContinuousWithinAt (fun x ↦ uHat j x s) (Set.Ici 0) 0 ∧
        IsExteriorLaplaceODE (κ j) s (fun x ↦ uHat j x s) ∧
        Tendsto (fun x ↦ uHat j x s) atTop (nhds 0) ∧
        uHat j 0 s = uHat 0 0 s) ∧
      ((κ 0) ^ 2 * uHat₁X₀ =
        (κ 1) ^ 2 * derivWithin (fun x ↦ uHat 1 x s) (Set.Ici 0) 0 +
        (κ 2) ^ 2 * derivWithin (fun x ↦ uHat 2 x s) (Set.Ici 0) 0) ∧
      uHat₁X₀ = -(1 / 2 : ℝ) ∧
      uHat₁X₀ ≠ ((κ 1 + κ 2) / (κ 0) ^ 2) * Real.sqrt s * uHat 0 0 s := by
  refine ⟨![2, 1, 1], 1, fun j x s ↦ if j = 0 then 1 else exteriorLaplaceProfile 1 s 1 x,
    -(1 / 2 : ℝ), ?_, zero_lt_one, ?_, ?_, rfl, ?_⟩
  · intro j
    fin_cases j <;> norm_num
  · intro j hj
    fin_cases hj
    · refine ⟨?_, ?_, ?_, ?_⟩
      · simpa using (exteriorLaplaceProfile_hasDerivAt 1 1 1 0).continuousAt.continuousWithinAt
      · simpa using exteriorLaplaceProfile_satisfies_ode zero_lt_one zero_lt_one 1
      · simpa using exteriorLaplaceProfile_tendsto_zero zero_lt_one zero_lt_one 1
      · simp
    · refine ⟨?_, ?_, ?_, ?_⟩
      · simpa using (exteriorLaplaceProfile_hasDerivAt 1 1 1 0).continuousAt.continuousWithinAt
      · simpa using exteriorLaplaceProfile_satisfies_ode zero_lt_one zero_lt_one 1
      · simpa using exteriorLaplaceProfile_tendsto_zero zero_lt_one zero_lt_one 1
      · simp
  · have hd : derivWithin (fun x ↦ exteriorLaplaceProfile 1 1 1 x) (Set.Ici 0) 0 = -1 := by
      rw [(exteriorLaplaceProfile_hasDerivAt 1 1 1 0).hasDerivWithinAt.derivWithin
        (uniqueDiffWithinAt_Ici 0)]
      simp
    have h10 : (1 : Fin 3) ≠ 0 := by decide
    have h20 : (2 : Fin 3) ≠ 0 := by decide
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, h10, h20, ↓reduceIte, hd]
    norm_num
  · norm_num

/-- Counterexample witness for `README.md#formalization-notes` Item 2 (`\eqref{eq:tbc27}`, line
413): for positive
diffusivities $\kappa = (2, 1, 1)$ and boundary rate $g'(\tau) = 1$ at $t = 1$, the exact
star-graph incoming TBC flux is negative (`-(1 / Real.sqrt Real.pi)`), disagreeing with the
positive-sign formula printed in Eq. (`\eqref{eq:tbc27}`). -/
theorem erratum_time_tbc_sign_counterexample :
    ∃ (κ : Fin 3 → ℝ) (g' : ℝ → ℝ) (t : ℝ),
      (∀ j : Fin 3, 0 < κ j) ∧
      0 < t ∧
      starGraphIncomingTBCFlux κ g' t = -(1 / Real.sqrt Real.pi) ∧
      starGraphIncomingTBCFlux κ g' t ≠
        ((κ 1 + κ 2) / ((κ 0) ^ 2 * Real.sqrt Real.pi)) *
          ∫ τ in Set.Ioc (0 : ℝ) t, (t - τ) ^ (-(1 / 2 : ℝ)) * g' τ := by
  refine ⟨![2, 1, 1], fun _ ↦ 1, 1, ?_, zero_lt_one, ?_⟩
  · intro j
    fin_cases j <;> norm_num
  · have hint : (∫ τ in Set.Ioc (0 : ℝ) 1, (1 - τ) ^ (-(1 / 2 : ℝ)) * (1 : ℝ)) = 2 := by
      simp only [mul_one]
      have hsub : (∫ τ in Set.Ioc (0 : ℝ) 1, (1 - τ) ^ (-(1 / 2 : ℝ))) =
          ∫ u in (0 : ℝ)..1, u ^ (-(1 / 2 : ℝ)) := by
        rw [← intervalIntegral.integral_of_le zero_le_one]
        have hcomp := intervalIntegral.integral_comp_sub_left
          (fun u : ℝ ↦ u ^ (-(1 / 2 : ℝ))) (1 : ℝ) (a := 0) (b := 1)
        simpa using hcomp
      rw [hsub, integral_rpow (Or.inl (by norm_num))]
      norm_num
    rw [starGraphIncomingTBCFlux_def]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, hint]
    have hsqrt_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    refine ⟨?_, ?_⟩
    · field_simp [hsqrt_ne]
      norm_num
    · intro h
      field_simp [hsqrt_ne] at h
      linarith

/-- Counterexample witness for `README.md#formalization-notes` Item 3 (Eq. (3), line 203): for
$u_0 = 1$, $\sigma = 1$,
$x_0 = 0$, $x = 0$, $t = 0$, Eq. (3) (`gaussianHeatKernel 0 1 κ 0 0`) evaluates to
$(\sqrt{2\pi})^{-1} \ne 1 = \mathrm{gaussianInitial}\ 1\ 0\ 1\ 0$. -/
theorem erratum_gaussian_amplitude_counterexample (κ : ℝ) :
    gaussianHeatKernel 0 1 κ 0 0 ≠ gaussianInitial 1 0 1 0 := by
  rw [gaussianHeatKernel_zero 0 zero_lt_one κ 0, gaussianInitial_def, gaussianInitial_def]
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    neg_zero, Real.exp_zero, mul_one, one_mul, one_div]
  intro h
  have hsq := congrArg (fun r ↦ r ^ 2) h
  rw [inv_pow, Real.sq_sqrt (by positivity), one_pow] at hsq
  have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  have hne : (2 * Real.pi)⁻¹ ≠ 1 := by
    have hgt : 1 < 2 * Real.pi := by linarith
    exact inv_ne_one.mpr hgt.ne'
  exact hne hsq

end Papers.arxiv_2608_12937
