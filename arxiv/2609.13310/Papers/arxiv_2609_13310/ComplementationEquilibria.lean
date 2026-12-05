module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edward A. Turner, Francisco Crespo, Nolbert
   Morales, Santiago F. Elena, Josep Sardanyes, "Polymerase-mediated quasispecies dynamics:
   bifurcations, complementation, and robustness of τ-tipping", arXiv:2609.13310 (v1),
   https://arxiv.org/abs/2609.13310. Original paper copyright (c) 2026 Edward A. Turner,
   Francisco Crespo, Nolbert Morales, Santiago F. Elena, Josep Sardanyes, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2609_13310.Defs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Equilibria and Bifurcations of the Reduced DVG Complementation Model

This module formalizes the reduction from the four-variable full model ($k_1 = 0$, $p_1 = 0$) to
the three-variable defective viral genome (DVG) complementation model, the extinction equilibrium
$\mathbf{x}_1^* = (0, 0, 0)$ and its uniqueness on $\tilde{\mathcal{D}}$ for
$\gamma \le (2 - \mu)^{-1}$, the coexistence equilibria $\mathbf{x}_2^*$ and $\mathbf{x}_3^*$,
the three-equilibrium classification on $\tilde{\mathcal{D}}$, Proposition 6 with Appendix B
bounds, and Figure 6a/6b non-vacuity benchmarks under
standard Lean axioms, from Edward A. Turner, Francisco Crespo, Nolbert Morales, Santiago F. Elena,
and Josep Sardanyés, *Polymerase-mediated quasispecies dynamics: bifurcations, complementation,
and robustness of $\tau$-tipping* (`arXiv:2609.13310v1`).

## Main declarations

- `Papers.arxiv_2609_13310.fullModelRHS_embedCompToFull`,
  `Papers.arxiv_2609_13310.fullVectorField_embedCompToFull`,
  `Papers.arxiv_2609_13310.isCompDDESolution_iff_embedCompToFull`,
  `Papers.arxiv_2609_13310.isCompODESolution_iff_embedCompToFull`: full-to-complementation
  reduction ($k_1 = 0$, $p_1 = 0$ or $r_1 = 0$).
- `Papers.arxiv_2609_13310.compEq1`, `Papers.arxiv_2609_13310.compEq23Disc`,
  `Papers.arxiv_2609_13310.compEq2`, `Papers.arxiv_2609_13310.compEq3`,
  `Papers.arxiv_2609_13310.compEq23Disc_eq_appendixB`: equilibria and discriminant identity.
- `Papers.arxiv_2609_13310.compVectorField_compEq1_eq_zero`,
  `Papers.arxiv_2609_13310.compVectorField_compEq2_eq_zero`,
  `Papers.arxiv_2609_13310.compVectorField_compEq3_eq_zero`,
  `Papers.arxiv_2609_13310.eq_compEq1_of_gamma_le_threshold`,
  `Papers.arxiv_2609_13310.eq_compEq1_or_compEq2_or_compEq3_of_mem_compDomain`: verification,
  uniqueness for $\gamma \le (2 - \mu)^{-1}$, and classification in $\tilde{\mathcal{D}}$.
- `Papers.arxiv_2609_13310.compEpsThreshold`,
  `Papers.arxiv_2609_13310.prop6_compEq2_and_compEq3_mem_compDomain`,
  `Papers.arxiv_2609_13310.compEq2_bounds_of_prop6`,
  `Papers.arxiv_2609_13310.compEq3_bounds_of_prop6`, `Papers.arxiv_2609_13310.fig6a_unique`,
  `Papers.arxiv_2609_13310.fig6b_admissible`: Proposition 6, Appendix B bounds, and Figure 6.

## Source correspondence

- Section 2.2 (`\label{eq:DIviruses}`, `Turner_et_al_JMB.tex` L159–169), Section 3.3
  (`\label{sec:complementation}`, L800–818), Figure 6 (`\label{fig:1}`, L850), Proposition 6
  (`\label{prop:x1yx22}`, L853–858), Appendix B (L1227–1326): all results above.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2609_13310

/-! ### Reduction from the four-variable full model ($k_1 = 0$, $p_1 = 0$) -/

/-- When $k_1 = 0$ and the product $r_1 p_{1,\mathrm{lag}} = 0$, the four-variable delayed
right-hand side preserves the $p_1 = 0$ subspace and reduces to `compModelRHS`. -/
theorem fullModelRHS_embedCompToFull_of_mul_eq_zero (r₀ r₁ μ γ k₀ ε εₚ : ℝ)
    (x : Fin 3 → ℝ) (p₀_lag p₁_lag : ℝ) (h : r₁ * p₁_lag = 0) :
    fullModelRHS r₀ r₁ μ γ k₀ 0 ε εₚ (embedCompToFull x) p₀_lag p₁_lag =
      embedCompToFull (compModelRHS r₀ μ γ k₀ ε εₚ x p₀_lag) := by
  apply ext_state4 <;>
    simp only [fullModelRHS_zero, fullModelRHS_one, fullModelRHS_two, fullModelRHS_three,
      compModelRHS_zero, compModelRHS_one, compModelRHS_two,
      embedCompToFull_zero, embedCompToFull_one, embedCompToFull_two, embedCompToFull_three] <;>
    (try rw [h]) <;> ring

/-- With $k_1 = 0$ and zero delayed mutant polymerase $p_{1,\mathrm{lag}} = 0$, the four-variable
delayed right-hand side reduces on `embedCompToFull x` to `compModelRHS`, independently of
$r_1$. -/
theorem fullModelRHS_embedCompToFull (r₀ r₁ μ γ k₀ ε εₚ : ℝ) (x : Fin 3 → ℝ) (p₀_lag : ℝ) :
    fullModelRHS r₀ r₁ μ γ k₀ 0 ε εₚ (embedCompToFull x) p₀_lag 0 =
      embedCompToFull (compModelRHS r₀ μ γ k₀ ε εₚ x p₀_lag) :=
  fullModelRHS_embedCompToFull_of_mul_eq_zero r₀ r₁ μ γ k₀ ε εₚ x p₀_lag 0 (mul_zero r₁)

/-- With $k_1 = 0$ and $r_1 = 0$, the four-variable delayed right-hand side reduces on
`embedCompToFull x` to `compModelRHS`, independently of $p_{1,\mathrm{lag}}$. -/
theorem fullModelRHS_embedCompToFull_of_r1_zero (r₀ μ γ k₀ ε εₚ : ℝ)
    (x : Fin 3 → ℝ) (p₀_lag p₁_lag : ℝ) :
    fullModelRHS r₀ 0 μ γ k₀ 0 ε εₚ (embedCompToFull x) p₀_lag p₁_lag =
      embedCompToFull (compModelRHS r₀ μ γ k₀ ε εₚ x p₀_lag) :=
  fullModelRHS_embedCompToFull_of_mul_eq_zero r₀ 0 μ γ k₀ ε εₚ x p₀_lag p₁_lag (zero_mul p₁_lag)

/-- On the subspace $p_1 = 0$ with $k_1 = 0$, the non-delayed four-variable vector field equals the
embedded three-variable complementation vector field for every $r_1 \in \mathbb{R}$. -/
theorem fullVectorField_embedCompToFull (r₀ r₁ μ γ k₀ ε εₚ : ℝ) (x : Fin 3 → ℝ) :
    fullVectorField r₀ r₁ μ γ k₀ 0 ε εₚ (embedCompToFull x) =
      embedCompToFull (compVectorField r₀ μ γ k₀ ε εₚ x) := by
  rw [fullVectorField_def, compVectorField_def, embedCompToFull_two, embedCompToFull_three]
  exact fullModelRHS_embedCompToFull r₀ r₁ μ γ k₀ ε εₚ x (x 2)

/-- A trajectory $\mathbf{x} : \mathbb{R} \to \mathbb{R}^3$ solves the three-variable delayed
complementation system on $S$ if and only if its embedding $t \mapsto (x_0(t), x_1(t), p_0(t), 0)$
solves the four-variable delayed system with $k_1 = 0$ on $S$, for any $r_1$ and $\tau_1$. -/
theorem isCompDDESolution_iff_embedCompToFull (r₀ r₁ μ γ k₀ ε εₚ τ τ₁ : ℝ)
    (x : ℝ → Fin 3 → ℝ) (S : Set ℝ) :
    IsCompDDESolution r₀ μ γ k₀ ε εₚ τ x S ↔
      IsFullDDESolution r₀ r₁ μ γ k₀ 0 ε εₚ τ τ₁ (fun t ↦ embedCompToFull (x t)) S := by
  rw [isCompDDESolution_def, isFullDDESolution_def]
  refine ⟨fun h t ht i ↦ ?_, fun h t ht i ↦ ?_⟩
  · have hc := congrFun (fullModelRHS_embedCompToFull r₀ r₁ μ γ k₀ ε εₚ (x t) (x (t - τ) 2)) i
    rw [embedCompToFull_two, embedCompToFull_three, hc]
    fin_cases i
    · simpa [embedCompToFull_zero] using h t ht 0
    · simpa [embedCompToFull_one] using h t ht 1
    · simpa [embedCompToFull_two] using h t ht 2
    · simpa [embedCompToFull_three] using hasDerivWithinAt_const t S (0 : ℝ)
  · have hi := h t ht i.castSucc
    have hc := congrFun
      (fullModelRHS_embedCompToFull r₀ r₁ μ γ k₀ ε εₚ (x t) (x (t - τ) 2)) i.castSucc
    rw [embedCompToFull_two, embedCompToFull_three, hc] at hi
    fin_cases i <;> simpa [embedCompToFull_zero, embedCompToFull_one, embedCompToFull_two] using hi

/-- A trajectory $\mathbf{x} : \mathbb{R} \to \mathbb{R}^3$ solves the non-delayed
three-variable complementation ODE on $S$ if and only if its embedding into $\mathbb{R}^4$ solves
the non-delayed four-variable system with $k_1 = 0$ on $S$. -/
theorem isCompODESolution_iff_embedCompToFull (r₀ r₁ μ γ k₀ ε εₚ : ℝ)
    (x : ℝ → Fin 3 → ℝ) (S : Set ℝ) :
    IsCompODESolution r₀ μ γ k₀ ε εₚ x S ↔
      IsFullODESolution r₀ r₁ μ γ k₀ 0 ε εₚ (fun t ↦ embedCompToFull (x t)) S := by
  simpa only [← isCompDDESolution_zero_iff, ← isFullDDESolution_zero_zero_iff] using
    isCompDDESolution_iff_embedCompToFull r₀ r₁ μ γ k₀ ε εₚ 0 0 x S

/-- A constant trajectory solves the delayed complementation system on any time set with at least
one point of unique differentiability if and only if its state annihilates `compVectorField`,
independently of the delay $\tau$. -/
theorem isCompDDESolution_const_iff (r₀ μ γ k₀ ε εₚ τ : ℝ) (x : Fin 3 → ℝ)
    {S : Set ℝ} (hS : ∃ t ∈ S, UniqueDiffWithinAt ℝ S t) :
    IsCompDDESolution r₀ μ γ k₀ ε εₚ τ (fun _ : ℝ ↦ x) S ↔
      compVectorField r₀ μ γ k₀ ε εₚ x = 0 := by
  rw [isCompDDESolution_def]
  refine ⟨fun h ↦ ?_, fun hx t _ i ↦ ?_⟩
  · obtain ⟨t, ht, hUt⟩ := hS; ext i
    have h1 : HasDerivWithinAt (fun _ : ℝ ↦ x i)
        (compVectorField r₀ μ γ k₀ ε εₚ x i) S t := by
      simpa [compVectorField_def] using h t ht i
    exact (h1.derivWithin hUt).symm.trans ((hasDerivWithinAt_const t S (x i)).derivWithin hUt)
  · rw [show compModelRHS r₀ μ γ k₀ ε εₚ x (x 2) i = 0 by
      simpa [compVectorField_def] using congrArg (fun z : Fin 3 → ℝ ↦ z i) hx]
    exact hasDerivWithinAt_const t S (x i)

/-! ### Extinction equilibrium $\mathbf{x}_1^*$ and uniqueness for $\gamma \le (2 - \mu)^{-1}$ -/

/-- The extinction equilibrium $\mathbf{x}_1^* = (0, 0, 0)$ of the reduced DVG complementation
model. -/
def compEq1 : Fin 3 → ℝ := mkState3 0 0 0

theorem compEq1_def : compEq1 = mkState3 0 0 0 := by rfl

@[simp, grind =] lemma compEq1_zero : compEq1 0 = 0 := by simp [compEq1_def]
@[simp, grind =] lemma compEq1_one : compEq1 1 = 0 := by simp [compEq1_def]
@[simp, grind =] lemma compEq1_two : compEq1 2 = 0 := by simp [compEq1_def]

/-- Every coordinate of the extinction equilibrium $\mathbf{x}_1^* = (0, 0, 0)$ vanishes. -/
theorem compEq1_apply (i : Fin 3) : compEq1 i = 0 := by fin_cases i <;> simp

/-- The extinction equilibrium $\mathbf{x}_1^* = (0, 0, 0)$ lies in $\tilde{\mathcal{D}}$. -/
theorem compEq1_mem_compDomain : compEq1 ∈ compDomain := by rw [mem_compDomain_iff]; norm_num

/-- The extinction equilibrium $\mathbf{x}_1^*$ annihilates `compVectorField` for all
parameters. -/
@[simp, grind =]
theorem compVectorField_compEq1_eq_zero (r₀ μ γ k₀ ε εₚ : ℝ) :
    compVectorField r₀ μ γ k₀ ε εₚ compEq1 = 0 := by
  apply ext_state3 <;> simp [compVectorField_zero, compVectorField_one, compVectorField_two]

/-- The extinction equilibrium $\mathbf{x}_1^*$ with zero delayed polymerase annihilates
`compModelRHS`. -/
@[simp, grind =]
theorem compModelRHS_compEq1_eq_zero (r₀ μ γ k₀ ε εₚ : ℝ) :
    compModelRHS r₀ μ γ k₀ ε εₚ compEq1 0 = 0 := by
  simpa [compVectorField_def] using compVectorField_compEq1_eq_zero r₀ μ γ k₀ ε εₚ

private lemma gamma_le_inv_two_sub_mu_iff {μ γ : ℝ} (hμ₁ : μ < 1) :
    γ ≤ (2 - μ)⁻¹ ↔ 0 ≤ 1 + γ * (μ - 2) := by
  rw [← one_div, le_div_iff₀ (by linarith : 0 < 2 - μ)]
  constructor <;> intro h <;> linarith

private lemma mu_lt_two_sub_inv_gamma_iff {μ γ : ℝ} (hγ₀ : 0 < γ) :
    μ < 2 - 1 / γ ↔ 1 + γ * (μ - 2) < 0 := by
  have hdiv : γ * (2 - 1 / γ) = 2 * γ - 1 := by field_simp [hγ₀.ne']
  exact ⟨fun h ↦ by have := mul_lt_mul_of_pos_left h hγ₀; linarith,
    fun h ↦ lt_of_mul_lt_mul_left (by linarith) hγ₀.le⟩

private lemma comp_linear_of_x0_ne_zero {r₀ μ γ k₀ ε : ℝ} {x : Fin 3 → ℝ}
    (hε : 0 < ε) (hx0 : x 0 ≠ 0) (hF : compVectorField r₀ μ γ k₀ ε ε x = 0) :
    γ * μ * x 0 + (1 + γ * (μ - 2)) * x 1 = 0 := by
  have hF0 := congrFun hF 0; have hF1 := congrFun hF 1
  simp only [compVectorField_zero, compVectorField_one, Pi.zero_apply] at hF0 hF1
  have hRX : r₀ * x 2 * (1 - μ) * γ * (1 - x 0 - x 1) = ε := by
    linarith [(mul_eq_zero.mp (show x 0 * (r₀ * x 2 * (1 - μ) * γ * (1 - x 0 - x 1) - ε) = 0 by
      linarith [hF0])).resolve_left hx0]
  refine (mul_eq_zero.mp ?_).resolve_left hε.ne'
  linear_combination -(μ * γ * x 0 + (1 - γ) * x 1) * hRX + (1 - μ) * γ * hF1

private lemma eq_compEq1_of_x0_eq_zero {r₀ μ γ k₀ ε : ℝ} {x : Fin 3 → ℝ} (hε : 0 < ε)
    (hx0 : x 0 = 0) (hF : compVectorField r₀ μ γ k₀ ε ε x = 0) : x = compEq1 := by
  have hF1 := congrFun hF 1; have hF2 := congrFun hF 2
  simp only [compVectorField_one, compVectorField_two, Pi.zero_apply, hx0, mul_zero,
    zero_mul] at hF1 hF2
  have hx2 : x 2 = 0 := (mul_eq_zero.mp (by linarith : ε * x 2 = 0)).resolve_left hε.ne'
  rw [hx2, mul_zero, zero_mul] at hF1
  have hx1 : x 1 = 0 := (mul_eq_zero.mp (by linarith : ε * x 1 = 0)).resolve_left hε.ne'
  exact ext_state3 (by simpa using hx0) (by simpa using hx1) (by simpa using hx2)

/-- Uniqueness of the extinction equilibrium $\mathbf{x}_1^* = (0, 0, 0)$ in $\tilde{\mathcal{D}}$
whenever $\gamma \le (2 - \mu)^{-1}$. -/
theorem eq_compEq1_of_gamma_le_threshold (r₀ k₀ : ℝ) {μ γ ε : ℝ} (hε : 0 < ε)
    (hμ₀ : 0 < μ) (hμ₁ : μ < 1) (hγ₀ : 0 < γ) (hγ_le : γ ≤ (2 - μ)⁻¹)
    {x : Fin 3 → ℝ} (hx : x ∈ compDomain) (hF : compVectorField r₀ μ γ k₀ ε ε x = 0) :
    x = compEq1 := by
  by_cases hx0 : x 0 = 0
  · exact eq_compEq1_of_x0_eq_zero hε hx0 hF
  · exfalso
    rcases (mem_compDomain_iff x).mp hx with ⟨hx0_nn, hx1_nn, _, _, _⟩
    have hlin := comp_linear_of_x0_ne_zero hε hx0 hF
    linarith [mul_pos (mul_pos hγ₀ hμ₀) (lt_of_le_of_ne hx0_nn (Ne.symm hx0)),
      mul_nonneg ((gamma_le_inv_two_sub_mu_iff hμ₁).mp hγ_le) hx1_nn]

/-! ### Coexistence equilibria $\mathbf{x}_2^*$, $\mathbf{x}_3^*$ and discriminant identity -/

/-- Common quadratic discriminant
$(k_0 (\gamma(\mu - 2) + 1)(\gamma(\mu - 1) r_0 + \varepsilon))^2 +
4 \gamma r_0 \varepsilon^2 (2\gamma - 1)(1 - \mu) k_0 (\gamma(\mu - 2) + 1)$
appearing inside $\mathfrak{c}$ in Eq. `\eqref{eq:equilCom}`. -/
def compEq23Disc (r₀ μ γ k₀ ε : ℝ) : ℝ :=
  (k₀ * (γ * (μ - 2) + 1) * (γ * (μ - 1) * r₀ + ε)) ^ 2 +
    4 * γ * r₀ * ε ^ 2 * (2 * γ - 1) * (1 - μ) * k₀ * (γ * (μ - 2) + 1)

theorem compEq23Disc_def (r₀ μ γ k₀ ε : ℝ) : compEq23Disc r₀ μ γ k₀ ε =
    (k₀ * (γ * (μ - 2) + 1) * (γ * (μ - 1) * r₀ + ε)) ^ 2 +
      4 * γ * r₀ * ε ^ 2 * (2 * γ - 1) * (1 - μ) * k₀ * (γ * (μ - 2) + 1) := by rfl

/-- Appendix B polynomial expansion of `compEq23Disc` (`Turner_et_al_JMB.tex` line 1231) in terms
of $\alpha = k_0 (1 + \gamma(\mu - 2))$ and $\Delta = \gamma (1 - \mu)$. -/
theorem compEq23Disc_eq_appendixB (r₀ μ γ k₀ ε : ℝ) :
    let α := k₀ * (1 + γ * (μ - 2))
    let Δ := γ * (1 - μ)
    compEq23Disc r₀ μ γ k₀ ε =
      α * (α - 4 * r₀ * (1 - 2 * γ) * Δ) * ε ^ 2 -
        2 * α ^ 2 * Δ * r₀ * ε + α ^ 2 * Δ ^ 2 * r₀ ^ 2 := by
  rw [compEq23Disc_def]; ring

private noncomputable def compBranch (r₀ μ γ k₀ ε s : ℝ) : Fin 3 → ℝ :=
  let dx := s + k₀ * (γ * (μ - 2) + 1) * (γ * (μ - 1) * r₀ + ε)
  mkState3 ((-2 * ε ^ 2 * (γ * (μ - 2) + 1)) / dx) ((2 * γ * μ * ε ^ 2) / dx)
    ((-2 * k₀ * ε * (γ * (μ - 2) + 1)) / (s + k₀ * (γ * (μ - 2) + 1) * (γ * (μ - 1) * r₀ - ε)))

/-- Upper-branch coexistence equilibrium $\mathbf{x}_2^*$ from Eq. `\eqref{eq:equilCom}`. -/
noncomputable def compEq2 (r₀ μ γ k₀ ε : ℝ) : Fin 3 → ℝ :=
  compBranch r₀ μ γ k₀ ε (Real.sqrt (compEq23Disc r₀ μ γ k₀ ε))

theorem compEq2_def (r₀ μ γ k₀ ε : ℝ) : compEq2 r₀ μ γ k₀ ε = mkState3
    ((-2 * ε ^ 2 * (γ * (μ - 2) + 1)) / (Real.sqrt (compEq23Disc r₀ μ γ k₀ ε) +
      k₀ * (γ * (μ - 2) + 1) * (γ * (μ - 1) * r₀ + ε)))
    ((2 * γ * μ * ε ^ 2) / (Real.sqrt (compEq23Disc r₀ μ γ k₀ ε) +
      k₀ * (γ * (μ - 2) + 1) * (γ * (μ - 1) * r₀ + ε)))
    ((-2 * k₀ * ε * (γ * (μ - 2) + 1)) / (Real.sqrt (compEq23Disc r₀ μ γ k₀ ε) +
      k₀ * (γ * (μ - 2) + 1) * (γ * (μ - 1) * r₀ - ε))) := by rfl

@[simp, grind =] lemma compEq2_zero (r₀ μ γ k₀ ε : ℝ) : compEq2 r₀ μ γ k₀ ε 0 =
    (-2 * ε ^ 2 * (γ * (μ - 2) + 1)) / (Real.sqrt (compEq23Disc r₀ μ γ k₀ ε) +
      k₀ * (γ * (μ - 2) + 1) * (γ * (μ - 1) * r₀ + ε)) := by simp [compEq2_def]
@[simp, grind =] lemma compEq2_one (r₀ μ γ k₀ ε : ℝ) : compEq2 r₀ μ γ k₀ ε 1 =
    (2 * γ * μ * ε ^ 2) / (Real.sqrt (compEq23Disc r₀ μ γ k₀ ε) +
      k₀ * (γ * (μ - 2) + 1) * (γ * (μ - 1) * r₀ + ε)) := by simp [compEq2_def]
@[simp, grind =] lemma compEq2_two (r₀ μ γ k₀ ε : ℝ) : compEq2 r₀ μ γ k₀ ε 2 =
    (-2 * k₀ * ε * (γ * (μ - 2) + 1)) / (Real.sqrt (compEq23Disc r₀ μ γ k₀ ε) +
      k₀ * (γ * (μ - 2) + 1) * (γ * (μ - 1) * r₀ - ε)) := by simp [compEq2_def]

/-- Lower-branch coexistence equilibrium $\mathbf{x}_3^*$ from Eq. `\eqref{eq:equilCom}`. -/
noncomputable def compEq3 (r₀ μ γ k₀ ε : ℝ) : Fin 3 → ℝ :=
  compBranch r₀ μ γ k₀ ε (-Real.sqrt (compEq23Disc r₀ μ γ k₀ ε))

theorem compEq3_def (r₀ μ γ k₀ ε : ℝ) : compEq3 r₀ μ γ k₀ ε = mkState3
    ((2 * ε ^ 2 * (γ * (μ - 2) + 1)) / (Real.sqrt (compEq23Disc r₀ μ γ k₀ ε) -
      k₀ * (γ * (μ - 2) + 1) * (γ * (μ - 1) * r₀ + ε)))
    ((-2 * γ * μ * ε ^ 2) / (Real.sqrt (compEq23Disc r₀ μ γ k₀ ε) -
      k₀ * (γ * (μ - 2) + 1) * (γ * (μ - 1) * r₀ + ε)))
    ((2 * k₀ * ε * (γ * (μ - 2) + 1)) / (Real.sqrt (compEq23Disc r₀ μ γ k₀ ε) -
      k₀ * (γ * (μ - 2) + 1) * (γ * (μ - 1) * r₀ - ε))) := by
  apply ext_state3 <;>
    · simp only [compEq3, compBranch, mkState3_zero, mkState3_one, mkState3_two]
      rw [← neg_div_neg_eq]; congr 1 <;> ring

@[simp, grind =] lemma compEq3_zero (r₀ μ γ k₀ ε : ℝ) : compEq3 r₀ μ γ k₀ ε 0 =
    (2 * ε ^ 2 * (γ * (μ - 2) + 1)) / (Real.sqrt (compEq23Disc r₀ μ γ k₀ ε) -
      k₀ * (γ * (μ - 2) + 1) * (γ * (μ - 1) * r₀ + ε)) := by simp [compEq3_def]
@[simp, grind =] lemma compEq3_one (r₀ μ γ k₀ ε : ℝ) : compEq3 r₀ μ γ k₀ ε 1 =
    (-2 * γ * μ * ε ^ 2) / (Real.sqrt (compEq23Disc r₀ μ γ k₀ ε) -
      k₀ * (γ * (μ - 2) + 1) * (γ * (μ - 1) * r₀ + ε)) := by simp [compEq3_def]
@[simp, grind =] lemma compEq3_two (r₀ μ γ k₀ ε : ℝ) : compEq3 r₀ μ γ k₀ ε 2 =
    (2 * k₀ * ε * (γ * (μ - 2) + 1)) / (Real.sqrt (compEq23Disc r₀ μ γ k₀ ε) -
      k₀ * (γ * (μ - 2) + 1) * (γ * (μ - 1) * r₀ - ε)) := by simp [compEq3_def]

private lemma comp_regime_signs {μ γ k₀ : ℝ} (hk₀ : 0 < k₀) (hμ₀ : 0 < μ)
    (hμ₁ : μ < 1) (hγ₀ : 0 < γ) (hμγ : μ < 2 - 1 / γ) :
    1 / 2 < γ ∧ 1 + γ * (μ - 2) < 0 ∧ k₀ * (1 + γ * (μ - 2)) < 0 ∧ 0 < γ * (1 - μ) ∧
      0 < 2 * γ - 1 := by
  have h1γμ : 1 + γ * (μ - 2) < 0 := (mu_lt_two_sub_inv_gamma_iff hγ₀).mp hμγ
  have h1γ : 1 < 2 * γ := (div_lt_iff₀ hγ₀).mp (by linarith [lt_trans hμ₀ hμγ])
  exact ⟨by linarith, h1γμ, mul_neg_of_pos_of_neg hk₀ h1γμ,
    mul_pos hγ₀ (sub_pos.mpr hμ₁), by linarith⟩

private lemma compBranch_denoms_ne_zero {r₀ μ γ k₀ ε s : ℝ} (hr₀ : 0 < r₀) (hk₀ : 0 < k₀)
    (hε : 0 < ε) (hμ₀ : 0 < μ) (hμ₁ : μ < 1) (hγ₀ : 0 < γ) (hμγ : μ < 2 - 1 / γ)
    (hs : s ^ 2 = compEq23Disc r₀ μ γ k₀ ε) :
    s + k₀ * (γ * (μ - 2) + 1) * (γ * (μ - 1) * r₀ + ε) ≠ 0 ∧
      s + k₀ * (γ * (μ - 2) + 1) * (γ * (μ - 1) * r₀ - ε) ≠ 0 := by
  rcases comp_regime_signs hk₀ hμ₀ hμ₁ hγ₀ hμγ with ⟨_, _, hα_neg, hΔ_pos, h2γ_pos⟩
  set α := k₀ * (1 + γ * (μ - 2)); set Δ := γ * (1 - μ)
  set S := α * (ε - Δ * r₀); set T := α * (-ε - Δ * r₀)
  have hαp : 0 < -α := neg_pos.mpr hα_neg
  have hSS : (s + S) * (S - s) = 4 * (-α) * Δ * r₀ * ε ^ 2 * (2 * γ - 1) := by
    rw [show (s + S) * (S - s) = S ^ 2 - s ^ 2 by ring, hs, compEq23Disc_def]; dsimp [α, Δ, S]; ring
  have hTT : (s + T) * (T - s) = 4 * (-α) * Δ * r₀ * ε * (-α + (2 * γ - 1) * ε) := by
    rw [show (s + T) * (T - s) = T ^ 2 - s ^ 2 by ring, hs, compEq23Disc_def]; dsimp [α, Δ, T]; ring
  rw [show k₀ * (γ * (μ - 2) + 1) * (γ * (μ - 1) * r₀ + ε) = S by dsimp [α, Δ, S]; ring,
    show k₀ * (γ * (μ - 2) + 1) * (γ * (μ - 1) * r₀ - ε) = T by dsimp [α, Δ, T]; ring]
  exact ⟨left_ne_zero_of_mul (by rw [hSS]; positivity),
    left_ne_zero_of_mul (by rw [hTT]; positivity)⟩

private lemma compBranch_linear {r₀ μ γ k₀ ε s : ℝ} :
    γ * μ * compBranch r₀ μ γ k₀ ε s 0 + (1 + γ * (μ - 2)) * compBranch r₀ μ γ k₀ ε s 1 = 0 := by
  simp only [compBranch, mkState3_zero, mkState3_one]
  rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_zero_iff]; left; ring

private lemma compBranch_sum_x {r₀ μ γ k₀ ε s : ℝ} :
    compBranch r₀ μ γ k₀ ε s 0 + compBranch r₀ μ γ k₀ ε s 1 =
      (2 * ε ^ 2 * (2 * γ - 1)) / (s + k₀ * (γ * (μ - 2) + 1) * (γ * (μ - 1) * r₀ + ε)) := by
  simp only [compBranch, mkState3_zero, mkState3_one]; rw [← add_div]; congr 1; ring

private lemma compVectorField_compBranch_eq_zero {r₀ μ γ k₀ ε s : ℝ}
    (hr₀ : 0 < r₀) (hk₀ : 0 < k₀) (hε : 0 < ε) (hμ₀ : 0 < μ) (hμ₁ : μ < 1)
    (hγ₀ : 0 < γ) (hμγ : μ < 2 - 1 / γ) (hs : s ^ 2 = compEq23Disc r₀ μ γ k₀ ε) :
    compVectorField r₀ μ γ k₀ ε ε (compBranch r₀ μ γ k₀ ε s) = 0 := by
  rcases compBranch_denoms_ne_zero hr₀ hk₀ hε hμ₀ hμ₁ hγ₀ hμγ hs with ⟨hDx_ne, hDp_ne⟩
  set Dx := s + k₀ * (γ * (μ - 2) + 1) * (γ * (μ - 1) * r₀ + ε)
  set Dp := s + k₀ * (γ * (μ - 2) + 1) * (γ * (μ - 1) * r₀ - ε)
  have hDp_eq : Dp = Dx - 2 * k₀ * ε * (γ * (μ - 2) + 1) := by dsimp [Dx, Dp]; ring
  have hb0 : compBranch r₀ μ γ k₀ ε s 0 = (-2 * ε ^ 2 * (γ * (μ - 2) + 1)) / Dx := by
    simp only [compBranch, mkState3_zero]; rfl
  have hb2 : compBranch r₀ μ γ k₀ ε s 2 = (-2 * k₀ * ε * (γ * (μ - 2) + 1)) / Dp := by
    simp only [compBranch, mkState3_two]; rfl
  have h1p : 1 - compBranch r₀ μ γ k₀ ε s 2 = Dx / Dp := by
    rw [hb2, one_sub_div hDp_ne, hDp_eq]; congr 1; ring
  have hsum : compBranch r₀ μ γ k₀ ε s 0 + compBranch r₀ μ γ k₀ ε s 1 =
      (2 * ε ^ 2 * (2 * γ - 1)) / Dx := compBranch_sum_x
  have hRX : r₀ * compBranch r₀ μ γ k₀ ε s 2 * (1 - μ) * γ *
      (1 - compBranch r₀ μ γ k₀ ε s 0 - compBranch r₀ μ γ k₀ ε s 1) = ε := by
    rw [show 1 - compBranch r₀ μ γ k₀ ε s 0 - compBranch r₀ μ γ k₀ ε s 1 =
      1 - (compBranch r₀ μ γ k₀ ε s 0 + compBranch r₀ μ γ k₀ ε s 1) by ring,
      hsum, hb2, one_sub_div hDx_ne]
    field_simp [hDp_ne, hDx_ne]; rw [hDp_eq]
    have hs' : (Dx - k₀ * (γ * (μ - 2) + 1) * (γ * (μ - 1) * r₀ + ε)) ^ 2 =
        compEq23Disc r₀ μ γ k₀ ε := by simpa [Dx] using hs
    rw [compEq23Disc_def] at hs'; linear_combination -hs'
  have hlin : γ * μ * compBranch r₀ μ γ k₀ ε s 0 +
      (1 + γ * (μ - 2)) * compBranch r₀ μ γ k₀ ε s 1 = 0 := compBranch_linear
  apply ext_state3
  · simp only [compVectorField_zero, Pi.zero_apply]
    linear_combination compBranch r₀ μ γ k₀ ε s 0 * hRX
  · simp only [compVectorField_one, Pi.zero_apply]
    refine (mul_eq_zero.mp ?_).resolve_left (mul_ne_zero (sub_ne_zero.mpr hμ₁.ne') hγ₀.ne')
    linear_combination (μ * γ * compBranch r₀ μ γ k₀ ε s 0 +
      (1 - γ) * compBranch r₀ μ γ k₀ ε s 1) * hRX + ε * hlin
  · simp only [compVectorField_two, Pi.zero_apply]; rw [h1p, hb0, hb2]
    field_simp [hDx_ne, hDp_ne]; ring

/-- Whenever $r_0, k_0, \varepsilon > 0$, $\mu \in (0, 1)$, $\gamma > 0$, $\mu < 2 - 1/\gamma$,
and `0 ≤ compEq23Disc r₀ μ γ k₀ ε`, the upper-branch coexistence equilibrium $\mathbf{x}_2^*$
annihilates `compVectorField r₀ μ γ k₀ ε ε`. -/
theorem compVectorField_compEq2_eq_zero {r₀ μ γ k₀ ε : ℝ} (hr₀ : 0 < r₀) (hk₀ : 0 < k₀)
    (hε : 0 < ε) (hμ₀ : 0 < μ) (hμ₁ : μ < 1) (hγ₀ : 0 < γ) (hμγ : μ < 2 - 1 / γ)
    (hdisc : 0 ≤ compEq23Disc r₀ μ γ k₀ ε) :
    compVectorField r₀ μ γ k₀ ε ε (compEq2 r₀ μ γ k₀ ε) = 0 :=
  compVectorField_compBranch_eq_zero hr₀ hk₀ hε hμ₀ hμ₁ hγ₀ hμγ (Real.sq_sqrt hdisc)

/-- Whenever $r_0, k_0, \varepsilon > 0$, $\mu \in (0, 1)$, $\gamma > 0$, $\mu < 2 - 1/\gamma$,
and `0 ≤ compEq23Disc r₀ μ γ k₀ ε`, the lower-branch coexistence equilibrium $\mathbf{x}_3^*$
annihilates `compVectorField r₀ μ γ k₀ ε ε`. -/
theorem compVectorField_compEq3_eq_zero {r₀ μ γ k₀ ε : ℝ} (hr₀ : 0 < r₀) (hk₀ : 0 < k₀)
    (hε : 0 < ε) (hμ₀ : 0 < μ) (hμ₁ : μ < 1) (hγ₀ : 0 < γ) (hμγ : μ < 2 - 1 / γ)
    (hdisc : 0 ≤ compEq23Disc r₀ μ γ k₀ ε) :
    compVectorField r₀ μ γ k₀ ε ε (compEq3 r₀ μ γ k₀ ε) = 0 :=
  compVectorField_compBranch_eq_zero hr₀ hk₀ hε hμ₀ hμ₁ hγ₀ hμγ
    (by rw [neg_sq, Real.sq_sqrt hdisc])

/-- Whenever the discriminant is strictly positive in the coexistence regime, the two coexistence
equilibria $\mathbf{x}_2^*$ and $\mathbf{x}_3^*$ are distinct. -/
theorem compEq2_ne_compEq3 {r₀ μ γ k₀ ε : ℝ} (hr₀ : 0 < r₀) (hk₀ : 0 < k₀)
    (hε : 0 < ε) (hμ₀ : 0 < μ) (hμ₁ : μ < 1) (hγ₀ : 0 < γ) (hμγ : μ < 2 - 1 / γ)
    (hdisc : 0 < compEq23Disc r₀ μ γ k₀ ε) :
    compEq2 r₀ μ γ k₀ ε ≠ compEq3 r₀ μ γ k₀ ε := by
  intro heq
  have h0 := congrArg (fun z : Fin 3 → ℝ ↦ z 0) heq
  simp only [compEq2, compEq3, compBranch, mkState3_zero] at h0
  rcases comp_regime_signs hk₀ hμ₀ hμ₁ hγ₀ hμγ with ⟨_, h1γμ_neg, _, _, _⟩
  have hDx2 := (compBranch_denoms_ne_zero hr₀ hk₀ hε hμ₀ hμ₁ hγ₀ hμγ (Real.sq_sqrt hdisc.le)).1
  have hDx3 := (compBranch_denoms_ne_zero hr₀ hk₀ hε hμ₀ hμ₁ hγ₀ hμγ
    (by rw [neg_sq, Real.sq_sqrt hdisc.le])).1
  have hnum_ne : -2 * ε ^ 2 * (γ * (μ - 2) + 1) ≠ 0 := by
    rw [show -2 * ε ^ 2 * (γ * (μ - 2) + 1) = 2 * ε ^ 2 * (-(1 + γ * (μ - 2))) by ring]
    exact mul_ne_zero (by positivity) (neg_pos.mpr h1γμ_neg).ne'
  have hdiff : Real.sqrt (compEq23Disc r₀ μ γ k₀ ε) = 0 := by
    linarith [(mul_eq_zero.mp (by
      linear_combination (div_eq_div_iff hDx2 hDx3).mp h0 : (-2 * ε ^ 2 * (γ * (μ - 2) + 1)) *
        (-2 * Real.sqrt (compEq23Disc r₀ μ γ k₀ ε)) = 0)).resolve_left hnum_ne]
  exact (Real.sqrt_pos.mpr hdisc).ne' hdiff

/-! ### Complete three-equilibrium classification inside $\tilde{\mathcal{D}}$ -/

private lemma eq_of_eq_sum_x_of_comp {r₀ μ γ k₀ ε : ℝ} {x y : Fin 3 → ℝ}
    (hk₀ : 0 < k₀) (hε : 0 < ε) (hγ : 1 / 2 < γ) (hx0 : 0 ≤ x 0)
    (hlin_x : γ * μ * x 0 + (1 + γ * (μ - 2)) * x 1 = 0)
    (hlin_y : γ * μ * y 0 + (1 + γ * (μ - 2)) * y 1 = 0) (hsum : x 0 + x 1 = y 0 + y 1)
    (hFx : compVectorField r₀ μ γ k₀ ε ε x = 0) (hFy : compVectorField r₀ μ γ k₀ ε ε y = 0) :
    x = y := by
  have hx1_eq : x 1 = y 1 := by
    linarith [(mul_eq_zero.mp (by linear_combination hlin_y - hlin_x + γ * μ * hsum :
      (2 * γ - 1) * (x 1 - y 1) = 0)).resolve_left (by linarith)]
  have hx0_eq : x 0 = y 0 := by linarith
  have hFx2 := congrFun hFx 2; have hFy2 := congrFun hFy 2
  simp only [compVectorField_two, Pi.zero_apply] at hFx2 hFy2
  rw [← hx0_eq] at hFy2
  have hx2_eq : x 2 = y 2 := by
    linarith [(mul_eq_zero.mp (by linear_combination hFy2 - hFx2 :
      (k₀ * x 0 + ε) * (x 2 - y 2) = 0)).resolve_left (by positivity : 0 < k₀ * x 0 + ε).ne']
  exact ext_state3 hx0_eq hx1_eq hx2_eq

/-- Complete three-equilibrium classification inside $\tilde{\mathcal{D}}$: for any
$r_0, k_0, \varepsilon > 0$, $\mu \in (0, 1)$, and $\gamma > 0$ (no $\gamma < 1$ cap is needed),
every equilibrium $\mathbf{x} \in \tilde{\mathcal{D}}$ of `compVectorField r₀ μ γ k₀ ε ε` equals
either $\mathbf{x}_1^*$, or one of $\mathbf{x}_2^*, \mathbf{x}_3^*$ with $\mu < 2 - 1/\gamma$
and `0 ≤ compEq23Disc r₀ μ γ k₀ ε`. -/
theorem eq_compEq1_or_compEq2_or_compEq3_of_mem_compDomain {r₀ μ γ k₀ ε : ℝ}
    (hr₀ : 0 < r₀) (hk₀ : 0 < k₀) (hε : 0 < ε) (hμ₀ : 0 < μ) (hμ₁ : μ < 1)
    (hγ₀ : 0 < γ) {x : Fin 3 → ℝ} (hx : x ∈ compDomain)
    (hF : compVectorField r₀ μ γ k₀ ε ε x = 0) :
    x = compEq1 ∨ (μ < 2 - 1 / γ ∧ 0 ≤ compEq23Disc r₀ μ γ k₀ ε ∧
      (x = compEq2 r₀ μ γ k₀ ε ∨ x = compEq3 r₀ μ γ k₀ ε)) := by
  by_cases hx0 : x 0 = 0
  · exact Or.inl (eq_compEq1_of_x0_eq_zero hε hx0 hF)
  · right
    rcases (mem_compDomain_iff x).mp hx with ⟨hx0_nn, hx1_nn, _, _, _⟩
    have hx0_pos : 0 < x 0 := lt_of_le_of_ne hx0_nn (Ne.symm hx0)
    have hlin := comp_linear_of_x0_ne_zero hε hx0 hF
    have hμγ : μ < 2 - 1 / γ := (mu_lt_two_sub_inv_gamma_iff hγ₀).mpr (by
      by_contra hge; push Not at hge
      linarith [mul_pos (mul_pos hγ₀ hμ₀) hx0_pos, mul_nonneg hge hx1_nn])
    rcases comp_regime_signs hk₀ hμ₀ hμ₁ hγ₀ hμγ with ⟨hγ_half, _⟩
    set α := k₀ * (1 + γ * (μ - 2)); set Δ := γ * (1 - μ)
    set u := x 0 + x 1; set K := k₀ * x 0 + ε
    set S := k₀ * (γ * (μ - 2) + 1) * (γ * (μ - 1) * r₀ + ε)
    have hx0_u : (2 * γ - 1) * (k₀ * x 0) = -α * u := by dsimp [α, u]; linear_combination k₀ * hlin
    have hF0 := congrFun hF 0; have hF2 := congrFun hF 2
    simp only [compVectorField_zero, compVectorField_two, Pi.zero_apply] at hF0 hF2
    have hRX : r₀ * Δ * x 2 * (1 - u) = ε := by
      have h0 := (mul_eq_zero.mp (show x 0 * (r₀ * x 2 * (1 - μ) * γ * (1 - x 0 - x 1) - ε) = 0 by
        linarith [hF0])).resolve_left hx0
      dsimp [Δ, u]; linarith
    have hquad : α * Δ * r₀ * u ^ 2 + S * u - (2 * γ - 1) * ε ^ 2 = 0 := by
      have hmul := congrArg (fun t ↦ (2 * γ - 1) * K * t) hRX
      rw [show (2 * γ - 1) * K * (r₀ * Δ * x 2 * (1 - u)) =
          r₀ * Δ * ((2 * γ - 1) * (K * x 2)) * (1 - u) by ring,
        show K * x 2 = k₀ * x 0 by dsimp [K]; linarith, hx0_u,
        show (2 * γ - 1) * K = -α * u + (2 * γ - 1) * ε by dsimp [K]; linear_combination hx0_u]
        at hmul
      dsimp [α, Δ, S] at hmul ⊢; linarith
    have hsq : (2 * (2 * γ - 1) * ε ^ 2 - S * u) ^ 2 = u ^ 2 * compEq23Disc r₀ μ γ k₀ ε := by
      rw [compEq23Disc_def]; dsimp [α, Δ, S] at hquad ⊢
      linear_combination -4 * (2 * γ - 1) * ε ^ 2 * hquad
    have hdisc : 0 ≤ compEq23Disc r₀ μ γ k₀ ε := by
      by_contra hlt; push Not at hlt
      linarith [sq_nonneg (2 * (2 * γ - 1) * ε ^ 2 - S * u), mul_neg_of_pos_of_neg
        (sq_pos_of_pos (show 0 < u by dsimp [u]; linarith only [hx0_pos, hx1_nn])) hlt]
    refine ⟨hμγ, hdisc, ?_⟩
    have hstep (s : ℝ) (hs : 2 * (2 * γ - 1) * ε ^ 2 - S * u = u * s)
        (hsq_s : s ^ 2 = compEq23Disc r₀ μ γ k₀ ε) : x = compBranch r₀ μ γ k₀ ε s := by
      have hden := (compBranch_denoms_ne_zero hr₀ hk₀ hε hμ₀ hμ₁ hγ₀ hμγ hsq_s).1
      refine eq_of_eq_sum_x_of_comp hk₀ hε hγ_half hx0_nn hlin compBranch_linear ?_ hF
        (compVectorField_compBranch_eq_zero hr₀ hk₀ hε hμ₀ hμ₁ hγ₀ hμγ hsq_s)
      rw [compBranch_sum_x]; change u = 2 * ε ^ 2 * (2 * γ - 1) / (s + S)
      rw [eq_div_iff hden]; linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show (2 * (2 * γ - 1) * ε ^ 2 - S * u) ^ 2 =
        (u * Real.sqrt (compEq23Disc r₀ μ γ k₀ ε)) ^ 2 by rw [hsq, mul_pow, Real.sq_sqrt hdisc])
      with hpos | hneg
    · exact Or.inl (hstep _ hpos (Real.sq_sqrt hdisc))
    · exact Or.inr (hstep _ (by linarith) (by rw [neg_sq, Real.sq_sqrt hdisc]))

/-! ### Proposition 6 and Appendix B coordinate bounds -/

/-- Critical genome degradation threshold of Proposition 6 (`\label{prop:x1yx22}`,
`Turner_et_al_JMB.tex` line 856) ensuring real and biologically admissible coexistence equilibria
$\mathbf{x}_2^*$ and $\mathbf{x}_3^*$ in $\tilde{\mathcal{D}}$. -/
noncomputable def compEpsThreshold (r₀ μ γ k₀ : ℝ) : ℝ :=
  (-γ * (1 - μ) * k₀ * (1 - 2 * γ + γ * μ) * r₀) /
    (-k₀ * (1 - 2 * γ + γ * μ) +
      2 * Real.sqrt ((1 - 2 * γ) * γ * r₀ * (1 - μ) * k₀ * (1 - 2 * γ + γ * μ)))

theorem compEpsThreshold_def (r₀ μ γ k₀ : ℝ) : compEpsThreshold r₀ μ γ k₀ =
    (-γ * (1 - μ) * k₀ * (1 - 2 * γ + γ * μ) * r₀) /
      (-k₀ * (1 - 2 * γ + γ * μ) +
        2 * Real.sqrt ((1 - 2 * γ) * γ * r₀ * (1 - μ) * k₀ * (1 - 2 * γ + γ * μ))) := by rfl

private lemma comp_disc_and_eps_lt_of_prop6 {r₀ μ γ k₀ ε : ℝ} (hr₀ : 0 < r₀) (hk₀ : 0 < k₀)
    (hε : 0 < ε) (hμ₀ : 0 < μ) (hμ₁ : μ < 1) (hγ₀ : 0 < γ) (hμγ : μ < 2 - 1 / γ)
    (hε_le : ε ≤ compEpsThreshold r₀ μ γ k₀) :
    ε < γ * (1 - μ) * r₀ ∧ 0 ≤ compEq23Disc r₀ μ γ k₀ ε := by
  rcases comp_regime_signs hk₀ hμ₀ hμ₁ hγ₀ hμγ with ⟨_, _, hα_neg, hΔ_pos, h2γ_pos⟩
  set α := k₀ * (1 + γ * (μ - 2)); set Δ := γ * (1 - μ)
  set R := (1 - 2 * γ) * γ * r₀ * (1 - μ) * k₀ * (1 - 2 * γ + γ * μ)
  have hαp : 0 < -α := neg_pos.mpr hα_neg
  have hR_eq : R = (-α) * Δ * r₀ * (2 * γ - 1) := by dsimp [R, α, Δ]; ring
  have hR_pos : 0 < R := by rw [hR_eq]; positivity
  have hden : 0 < -k₀ * (1 - 2 * γ + γ * μ) + 2 * Real.sqrt R := by
    dsimp [α] at hαp; linarith [Real.sqrt_pos.mpr hR_pos]
  have hmul := (le_div_iff₀ hden).mp (by simpa [compEpsThreshold_def] using hε_le)
  have h2_bound : 2 * ε * Real.sqrt R ≤ α * (ε - Δ * r₀) := by
    have : α * (ε - Δ * r₀) = (-k₀ * (1 - 2 * γ + γ * μ)) * (-ε) +
        (-γ * (1 - μ) * k₀ * (1 - 2 * γ + γ * μ) * r₀) := by dsimp [α, Δ]; ring
    linarith
  have hS_pos : 0 < α * (ε - Δ * r₀) := by
    linarith [show 0 < 2 * ε * Real.sqrt R by positivity [Real.sqrt_pos.mpr hR_pos]]
  have hsq : 4 * ε ^ 2 * R ≤ (α * (ε - Δ * r₀)) ^ 2 := by
    have hpow := pow_le_pow_left₀ (by positivity) h2_bound 2
    rw [mul_pow, mul_pow, Real.sq_sqrt hR_pos.le] at hpow; linarith
  rw [hR_eq] at hsq
  exact ⟨by have := neg_of_mul_pos_right hS_pos hα_neg.le; linarith,
    by rw [compEq23Disc_def]; dsimp [α, Δ] at hsq; linarith⟩

private lemma compBranch_strict_bounds {r₀ μ γ k₀ ε : ℝ} (hr₀ : 0 < r₀) (hk₀ : 0 < k₀)
    (hε : 0 < ε) (hμ₀ : 0 < μ) (hμ₁ : μ < 1) (hγ₀ : 0 < γ) (hμγ : μ < 2 - 1 / γ)
    (hε_lt : ε < γ * (1 - μ) * r₀) (hdisc : 0 ≤ compEq23Disc r₀ μ γ k₀ ε) :
    (0 < compEq2 r₀ μ γ k₀ ε 0 ∧ compEq2 r₀ μ γ k₀ ε 0 < 1 / 2 ∧
      0 < compEq2 r₀ μ γ k₀ ε 1 ∧ compEq2 r₀ μ γ k₀ ε 1 < 1 / 2 ∧
      0 < compEq2 r₀ μ γ k₀ ε 2 ∧ compEq2 r₀ μ γ k₀ ε 2 < 1 ∧
      compEq2 r₀ μ γ k₀ ε 0 + compEq2 r₀ μ γ k₀ ε 1 < 1) ∧
    (0 < compEq3 r₀ μ γ k₀ ε 0 ∧ compEq3 r₀ μ γ k₀ ε 0 < 1 ∧
      0 < compEq3 r₀ μ γ k₀ ε 1 ∧ compEq3 r₀ μ γ k₀ ε 1 < 1 ∧
      0 < compEq3 r₀ μ γ k₀ ε 2 ∧ compEq3 r₀ μ γ k₀ ε 2 < 1 ∧
      compEq3 r₀ μ γ k₀ ε 0 + compEq3 r₀ μ γ k₀ ε 1 < 1) := by
  rcases comp_regime_signs hk₀ hμ₀ hμ₁ hγ₀ hμγ with ⟨_, h1γμ_neg, hα_neg, hΔ_pos, h2γ_pos⟩
  set α := k₀ * (1 + γ * (μ - 2)); set Δ := γ * (1 - μ)
  set S := (-α) * (Δ * r₀ - ε); set T := (-α) * (Δ * r₀ + ε)
  set c := Real.sqrt (compEq23Disc r₀ μ γ k₀ ε)
  have hαp : 0 < -α := neg_pos.mpr hα_neg
  have hS_pos : 0 < S := mul_pos hαp (sub_pos.mpr hε_lt)
  have hc_nn : 0 ≤ c := Real.sqrt_nonneg _
  have hc_sq : c ^ 2 = S ^ 2 - 4 * (-α) * Δ * r₀ * ε ^ 2 * (2 * γ - 1) := by
    dsimp [c]; rw [Real.sq_sqrt hdisc, compEq23Disc_def]; dsimp [α, Δ, S]; ring
  have hc_lt_S : c < S := by
    rw [← Real.sqrt_sq hS_pos.le]; refine Real.sqrt_lt_sqrt hdisc ?_
    have : 0 < 4 * (-α) * Δ * r₀ * ε ^ 2 * (2 * γ - 1) := by positivity
    linarith [hc_sq, Real.sq_sqrt hdisc]
  have hSp_pos : 0 < S + c := add_pos_of_pos_of_nonneg hS_pos hc_nn
  have hSm_pos : 0 < S - c := sub_pos.mpr hc_lt_S
  have hTS_pos : 0 < T - S := by rw [show T - S = 2 * (-α) * ε by dsimp [T, S]; ring]; positivity
  have hTp_pos : 0 < T + c := by linarith only [hS_pos, hTS_pos, hc_nn]
  have hTm_pos : 0 < T - c := by linarith only [hc_lt_S, hTS_pos]
  have hSS : (S + c) * (S - c) = 4 * (-α) * Δ * r₀ * ε ^ 2 * (2 * γ - 1) := by
    rw [show (S + c) * (S - c) = S ^ 2 - c ^ 2 by ring, hc_sq]; ring
  have hS_eq : k₀ * (γ * (μ - 2) + 1) * (γ * (μ - 1) * r₀ + ε) = S := by dsimp [α, Δ, S]; ring
  have hT_eq : k₀ * (γ * (μ - 2) + 1) * (γ * (μ - 1) * r₀ - ε) = T := by dsimp [α, Δ, T]; ring
  have hnum0_pos : 0 < -2 * ε ^ 2 * (γ * (μ - 2) + 1) := by
    rw [show -2 * ε ^ 2 * (γ * (μ - 2) + 1) = 2 * ε ^ 2 * (-(1 + γ * (μ - 2))) by ring]
    exact mul_pos (by positivity) (neg_pos.mpr h1γμ_neg)
  have hnum2_eq : -2 * k₀ * ε * (γ * (μ - 2) + 1) = T - S := by dsimp [T, S, α]; ring
  have hb0 (s : ℝ) :
      compBranch r₀ μ γ k₀ ε s 0 = (-2 * ε ^ 2 * (γ * (μ - 2) + 1)) / (S + s) := by
    simp only [compBranch, mkState3_zero, hS_eq, add_comm s S]
  have hb1 (s : ℝ) : compBranch r₀ μ γ k₀ ε s 1 = (2 * γ * μ * ε ^ 2) / (S + s) := by
    simp only [compBranch, mkState3_one, hS_eq, add_comm s S]
  have hb2 (s : ℝ) : compBranch r₀ μ γ k₀ ε s 2 = (T - S) / (T + s) := by
    simp only [compBranch, mkState3_two, hT_eq, hnum2_eq, add_comm s T]
  have hS_lt_prod : S < (-α) * (Δ * r₀) := mul_lt_mul_of_pos_left (sub_lt_self _ hε) hαp
  have hS_lt_k : S < k₀ * (2 * γ - 1) * Δ * r₀ := by
    have hα_lt : -α < k₀ * (2 * γ - 1) := by
      dsimp [α]; linarith [show 0 < k₀ * (γ * μ) by positivity]
    linarith only [hS_lt_prod, mul_lt_mul_of_pos_right hα_lt (mul_pos hΔ_pos hr₀)]
  have hx20 : compEq2 r₀ μ γ k₀ ε 0 < 1 / 2 := by
    rw [compEq2, hb0, div_lt_div_iff₀ hSp_pos two_pos, one_mul]
    refine lt_of_mul_lt_mul_left (lt_of_mul_lt_mul_right ?_ hSm_pos.le) hk₀.le
    rw [show k₀ * (-2 * ε ^ 2 * (γ * (μ - 2) + 1) * 2) * (S - c) =
        4 * (-α) * ε ^ 2 * (S - c) by dsimp [α]; ring,
      show k₀ * (S + c) * (S - c) =
        4 * (-α) * ε ^ 2 * (k₀ * (2 * γ - 1) * Δ * r₀) by rw [mul_assoc, hSS]; ring]
    exact mul_lt_mul_of_pos_left (by linarith only [hc_nn, hS_lt_k]) (by positivity)
  have hx21 : compEq2 r₀ μ γ k₀ ε 1 < 1 / 2 := by
    rw [compEq2, hb1, div_lt_div_iff₀ hSp_pos two_pos, one_mul]
    refine lt_of_mul_lt_mul_right ?_ hSm_pos.le
    rw [show 2 * γ * μ * ε ^ 2 * 2 * (S - c) = 4 * ε ^ 2 * ((S - c) * (γ * μ)) by ring,
      hSS, show 4 * (-α) * Δ * r₀ * ε ^ 2 * (2 * γ - 1) =
        4 * ε ^ 2 * ((-α) * (Δ * r₀) * (2 * γ - 1)) by ring]
    have h12 : (S - c) * (γ * μ) < (-α) * (Δ * r₀) * (γ * μ) := lt_of_le_of_lt
      (mul_le_mul_of_nonneg_right (sub_le_self S hc_nn) (by positivity))
      (mul_lt_mul_of_pos_right hS_lt_prod (mul_pos hγ₀ hμ₀))
    exact mul_lt_mul_of_pos_left (lt_trans h12
      (mul_lt_mul_of_pos_left (by linarith only [h1γμ_neg]) (mul_pos hαp (mul_pos hΔ_pos hr₀))))
      (by positivity)
  have hx3_sum : compEq3 r₀ μ γ k₀ ε 0 + compEq3 r₀ μ γ k₀ ε 1 < 1 := by
    rw [show compEq3 r₀ μ γ k₀ ε 0 + compEq3 r₀ μ γ k₀ ε 1 =
        (2 * ε ^ 2 * (2 * γ - 1)) / (S - c) by
      rw [compEq3, compBranch_sum_x, hS_eq, neg_add_eq_sub], div_lt_one hSm_pos]
    refine lt_of_mul_lt_mul_right ?_ hSp_pos.le
    rw [mul_comm (S - c), hSS, show 4 * (-α) * Δ * r₀ * ε ^ 2 * (2 * γ - 1) =
      2 * ε ^ 2 * (2 * γ - 1) * (2 * (-α) * (Δ * r₀)) by ring]
    exact mul_lt_mul_of_pos_left (by linarith only [hS_lt_prod, hc_lt_S]) (by positivity)
  have hx30p : 0 < compEq3 r₀ μ γ k₀ ε 0 := by
    rw [compEq3, hb0]; exact div_pos hnum0_pos (by linarith only [hSm_pos])
  have hx31p : 0 < compEq3 r₀ μ γ k₀ ε 1 := by
    rw [compEq3, hb1]; exact div_pos (by positivity) (by linarith only [hSm_pos])
  refine ⟨⟨by rw [compEq2, hb0]; exact div_pos hnum0_pos hSp_pos, hx20,
      by rw [compEq2, hb1]; exact div_pos (by positivity) hSp_pos, hx21,
      by rw [compEq2, hb2]; exact div_pos hTS_pos hTp_pos,
      by rw [compEq2, hb2, div_lt_one hTp_pos]; linarith only [hS_pos, hc_nn],
      by linarith only [hx20, hx21]⟩,
    ⟨hx30p, by linarith only [hx31p, hx3_sum], hx31p, by linarith only [hx30p, hx3_sum],
      by rw [compEq3, hb2]; exact div_pos hTS_pos hTm_pos,
      by rw [compEq3, hb2, div_lt_one (by linarith only [hTm_pos])]; linarith only [hc_lt_S],
      hx3_sum⟩⟩

/-- Admissibility of coexistence equilibria in the complementation model (Proposition 6,
`Turner_et_al_JMB.tex` lines 853–858): under $r_0, k_0, \varepsilon > 0$,
$\mu \in (0, 1)$, $\gamma > 0$ (no $\gamma < 1$ upper bound is required), $\mu < 2 - 1/\gamma$,
and $\varepsilon \le \varepsilon_{\max}(\omega)$, the discriminant is nonnegative, both equilibria
$\mathbf{x}_2^*$ and $\mathbf{x}_3^*$ belong to $\tilde{\mathcal{D}}$, and both annihilate
`compVectorField r₀ μ γ k₀ ε ε`. -/
theorem prop6_compEq2_and_compEq3_mem_compDomain {r₀ μ γ k₀ ε : ℝ}
    (hr₀ : 0 < r₀) (hk₀ : 0 < k₀) (hε : 0 < ε) (hμ₀ : 0 < μ) (hμ₁ : μ < 1)
    (hγ₀ : 0 < γ) (hμγ : μ < 2 - 1 / γ)
    (hε_le : ε ≤ compEpsThreshold r₀ μ γ k₀) :
    0 ≤ compEq23Disc r₀ μ γ k₀ ε ∧ compEq2 r₀ μ γ k₀ ε ∈ compDomain ∧
      compEq3 r₀ μ γ k₀ ε ∈ compDomain ∧
      compVectorField r₀ μ γ k₀ ε ε (compEq2 r₀ μ γ k₀ ε) = 0 ∧
      compVectorField r₀ μ γ k₀ ε ε (compEq3 r₀ μ γ k₀ ε) = 0 := by
  rcases comp_disc_and_eps_lt_of_prop6 hr₀ hk₀ hε hμ₀ hμ₁ hγ₀ hμγ hε_le with ⟨hε_lt, hdisc⟩
  rcases compBranch_strict_bounds hr₀ hk₀ hε hμ₀ hμ₁ hγ₀ hμγ hε_lt hdisc with
    ⟨⟨h20, _, h21, _, h22p, h22l, h2s⟩, ⟨h30, _, h31, _, h32p, h32l, h3s⟩⟩
  refine ⟨hdisc, (mem_compDomain_iff _).mpr ⟨h20.le, h21.le, h22p.le, h22l.le, h2s.le⟩,
    (mem_compDomain_iff _).mpr ⟨h30.le, h31.le, h32p.le, h32l.le, h3s.le⟩,
    compVectorField_compEq2_eq_zero hr₀ hk₀ hε hμ₀ hμ₁ hγ₀ hμγ hdisc,
    compVectorField_compEq3_eq_zero hr₀ hk₀ hε hμ₀ hμ₁ hγ₀ hμγ hdisc⟩

/-- Sharp Appendix B coordinate bounds (`Turner_et_al_JMB.tex` lines 1256–1291) for the upper
coexistence branch $\mathbf{x}_2^*$ under the hypotheses of Proposition 6 (with $\gamma > 0$):
$0 < x_{20} < 1/2$, $0 < x_{21} < 1/2$, $0 < p_2 < 1$, and $x_{20} + x_{21} < 1$. -/
theorem compEq2_bounds_of_prop6 {r₀ μ γ k₀ ε : ℝ}
    (hr₀ : 0 < r₀) (hk₀ : 0 < k₀) (hε : 0 < ε) (hμ₀ : 0 < μ) (hμ₁ : μ < 1)
    (hγ₀ : 0 < γ) (hμγ : μ < 2 - 1 / γ)
    (hε_le : ε ≤ compEpsThreshold r₀ μ γ k₀) :
    0 < compEq2 r₀ μ γ k₀ ε 0 ∧ compEq2 r₀ μ γ k₀ ε 0 < 1 / 2 ∧
      0 < compEq2 r₀ μ γ k₀ ε 1 ∧ compEq2 r₀ μ γ k₀ ε 1 < 1 / 2 ∧
      0 < compEq2 r₀ μ γ k₀ ε 2 ∧ compEq2 r₀ μ γ k₀ ε 2 < 1 ∧
      compEq2 r₀ μ γ k₀ ε 0 + compEq2 r₀ μ γ k₀ ε 1 < 1 := by
  rcases comp_disc_and_eps_lt_of_prop6 hr₀ hk₀ hε hμ₀ hμ₁ hγ₀ hμγ hε_le with ⟨hε_lt, hdisc⟩
  exact (compBranch_strict_bounds hr₀ hk₀ hε hμ₀ hμ₁ hγ₀ hμγ hε_lt hdisc).1

/-- Sharp Appendix B coordinate bounds (`Turner_et_al_JMB.tex` lines 1293–1325) for the lower
coexistence branch $\mathbf{x}_3^*$ under the hypotheses of Proposition 6 (with $\gamma > 0$):
$0 < x_{30} < 1$, $0 < x_{31} < 1$, $0 < p_3 < 1$, and $x_{30} + x_{31} < 1$. -/
theorem compEq3_bounds_of_prop6 {r₀ μ γ k₀ ε : ℝ}
    (hr₀ : 0 < r₀) (hk₀ : 0 < k₀) (hε : 0 < ε) (hμ₀ : 0 < μ) (hμ₁ : μ < 1)
    (hγ₀ : 0 < γ) (hμγ : μ < 2 - 1 / γ)
    (hε_le : ε ≤ compEpsThreshold r₀ μ γ k₀) :
    0 < compEq3 r₀ μ γ k₀ ε 0 ∧ compEq3 r₀ μ γ k₀ ε 0 < 1 ∧
      0 < compEq3 r₀ μ γ k₀ ε 1 ∧ compEq3 r₀ μ γ k₀ ε 1 < 1 ∧
      0 < compEq3 r₀ μ γ k₀ ε 2 ∧ compEq3 r₀ μ γ k₀ ε 2 < 1 ∧
      compEq3 r₀ μ γ k₀ ε 0 + compEq3 r₀ μ γ k₀ ε 1 < 1 := by
  rcases comp_disc_and_eps_lt_of_prop6 hr₀ hk₀ hε hμ₀ hμ₁ hγ₀ hμγ hε_le with ⟨hε_lt, hdisc⟩
  exact (compBranch_strict_bounds hr₀ hk₀ hε hμ₀ hμ₁ hγ₀ hμγ hε_lt hdisc).2

/-! ### Non-vacuity benchmarks from Figure 6 (`\label{fig:1}`, line 850) -/

/-- Figure 6a benchmark (`Turner_et_al_JMB.tex` line 850): for $r_0 = 1$, $\mu = 2/5$,
$\gamma = 3/5$, $k_0 = 1/2$, $\varepsilon = 7/50$, we have $\gamma \le (2 - \mu)^{-1}$ and hence
$\mathbf{x}_1^* = (0, 0, 0)$ is the unique equilibrium of `compVectorField` in
$\tilde{\mathcal{D}}$. -/
theorem fig6a_unique :
    (3 / 5 : ℝ) ≤ (2 - (2 / 5 : ℝ))⁻¹ ∧ compEq1 ∈ compDomain ∧
      compVectorField 1 (2 / 5) (3 / 5) (1 / 2) (7 / 50) (7 / 50) compEq1 = 0 ∧
      ∀ x ∈ compDomain,
        compVectorField 1 (2 / 5) (3 / 5) (1 / 2) (7 / 50) (7 / 50) x = 0 → x = compEq1 :=
  ⟨by norm_num, compEq1_mem_compDomain, compVectorField_compEq1_eq_zero _ _ _ _ _ _,
    fun _ hx hF ↦ eq_compEq1_of_gamma_le_threshold 1 (1 / 2) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hx hF⟩

/-- Figure 6b benchmark (`Turner_et_al_JMB.tex` line 850): for $r_0 = 1$, $\mu = 2/5$,
$\gamma = 9/10$, $k_0 = 1/2$, $\varepsilon = 7/50$, all hypotheses of Proposition 6 (including
$\gamma \in (0, 1)$) hold strictly, `0 < compEq23Disc`, and $\mathbf{x}_1^*, \mathbf{x}_2^*,
\mathbf{x}_3^*$ are three distinct equilibria in $\tilde{\mathcal{D}}$ with $\mathbf{x}_2^*,
\mathbf{x}_3^*$ in the strict interior. -/
theorem fig6b_admissible :
    (9 / 10 : ℝ) < 1 ∧ (2 / 5 : ℝ) < 2 - 1 / (9 / 10 : ℝ) ∧
      (7 / 50 : ℝ) ≤ compEpsThreshold 1 (2 / 5) (9 / 10) (1 / 2) ∧
      0 < compEq23Disc 1 (2 / 5) (9 / 10) (1 / 2) (7 / 50) ∧
      compEq2 1 (2 / 5) (9 / 10) (1 / 2) (7 / 50) ∈ compDomain ∧
      compEq3 1 (2 / 5) (9 / 10) (1 / 2) (7 / 50) ∈ compDomain ∧
      compVectorField 1 (2 / 5) (9 / 10) (1 / 2) (7 / 50) (7 / 50)
        (compEq2 1 (2 / 5) (9 / 10) (1 / 2) (7 / 50)) = 0 ∧
      compVectorField 1 (2 / 5) (9 / 10) (1 / 2) (7 / 50) (7 / 50)
        (compEq3 1 (2 / 5) (9 / 10) (1 / 2) (7 / 50)) = 0 ∧
      compEq2 1 (2 / 5) (9 / 10) (1 / 2) (7 / 50) ≠
        compEq3 1 (2 / 5) (9 / 10) (1 / 2) (7 / 50) ∧
      compEq2 1 (2 / 5) (9 / 10) (1 / 2) (7 / 50) ≠ compEq1 ∧
      compEq3 1 (2 / 5) (9 / 10) (1 / 2) (7 / 50) ≠ compEq1 := by
  have hp : (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 / 2 ∧ (0 : ℝ) < 7 / 50 ∧ (0 : ℝ) < 2 / 5 ∧
      (2 / 5 : ℝ) < 1 ∧ (0 : ℝ) < 9 / 10 ∧ (9 / 10 : ℝ) < 1 ∧
      (2 / 5 : ℝ) < 2 - 1 / (9 / 10 : ℝ) := by norm_num
  rcases hp with ⟨hr, hk, he, hm0, hm1, hg0, hg1, hμγ⟩
  have hε_le : (7 / 50 : ℝ) ≤ compEpsThreshold 1 (2 / 5) (9 / 10) (1 / 2) := by
    rw [compEpsThreshold_def,
      show -(9 / 10 : ℝ) * (1 - 2 / 5) * (1 / 2) * (1 - 2 * (9 / 10) + 9 / 10 * (2 / 5)) * 1 =
        297 / 2500 by norm_num,
      show -(1 / 2 : ℝ) * (1 - 2 * (9 / 10) + 9 / 10 * (2 / 5)) = 11 / 50 by norm_num,
      show (1 - 2 * (9 / 10 : ℝ)) * (9 / 10) * 1 * (1 - 2 / 5) * (1 / 2) *
        (1 - 2 * (9 / 10) + 9 / 10 * (2 / 5)) = 297 / 3125 by norm_num]
    have hsqrt : Real.sqrt (297 / 3125 : ℝ) ≤ 31 / 100 := by rw [Real.sqrt_le_iff]; norm_num
    rw [le_div_iff₀ (by have := Real.sqrt_nonneg (297 / 3125 : ℝ); linarith)]; linarith
  have hdisc : 0 < compEq23Disc 1 (2 / 5) (9 / 10) (1 / 2) (7 / 50) := by
    rw [compEq23Disc_def]; norm_num
  rcases prop6_compEq2_and_compEq3_mem_compDomain hr hk he hm0 hm1 hg0 hμγ hε_le with
    ⟨_, h2m, h3m, h2F, h3F⟩
  have h20 := (compEq2_bounds_of_prop6 hr hk he hm0 hm1 hg0 hμγ hε_le).1
  have h30 := (compEq3_bounds_of_prop6 hr hk he hm0 hm1 hg0 hμγ hε_le).1
  exact ⟨hg1, hμγ, hε_le, hdisc, h2m, h3m, h2F, h3F,
    compEq2_ne_compEq3 hr hk he hm0 hm1 hg0 hμγ hdisc,
    fun h ↦ h20.ne' (by simpa using congrArg (· 0) h),
    fun h ↦ h30.ne' (by simpa using congrArg (· 0) h)⟩

end Papers.arxiv_2609_13310

end
