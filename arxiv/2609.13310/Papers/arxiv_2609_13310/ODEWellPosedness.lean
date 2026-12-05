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

public import Mathlib.Analysis.ODE.ExistUnique
public import Papers.arxiv_2609_13310.Defs
public import Papers.arxiv_2609_13310.DelayedInvariance
public import Papers.arxiv_2609_13310.ComplementationEquilibria

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Local and Global Well-Posedness for the Non-Delayed Quasispecies ODE Systems

Formalizes local Picard--Lindelöf existence and uniqueness for arbitrary initial states in
$\mathbb{R}^4$ and $\mathbb{R}^3$, compact-interval forward invariance on $\mathcal{D}$, and
global forward existence and uniqueness on $[0, \infty)$ for every initial state in the
biologically feasible domains $\mathcal{D}$ and $\tilde{\mathcal{D}}$ under standard Lean axioms,
supporting Sections 2.1--2.2, 3.1, and 3.3 of Edward A. Turner, Francisco Crespo, Nolbert Morales,
Santiago F. Elena, and Josep Sardanyés, *Polymerase-mediated quasispecies dynamics: bifurcations,
complementation, and robustness of $\tau$-tipping* (`arXiv:2609.13310v1`).

## Main declarations

- `Papers.arxiv_2609_13310.fullModelRHS_norm_le_on_ball`,
  `Papers.arxiv_2609_13310.fullModelRHS_lipschitzOnWith_ball`,
  `Papers.arxiv_2609_13310.fullVectorField_norm_le_on_ball`,
  `Papers.arxiv_2609_13310.fullVectorField_lipschitzOnWith_ball`: explicit norm and Lipschitz
  bounds on closed balls in $\mathbb{R}^4$.
- `Papers.arxiv_2609_13310.exists_local_isFullODESolution`,
  `Papers.arxiv_2609_13310.eqOn_of_isFullODESolution_Icc`,
  `Papers.arxiv_2609_13310.exists_local_isCompODESolution`,
  `Papers.arxiv_2609_13310.eqOn_of_isCompODESolution_Icc`: local Cauchy--Lipschitz existence and
  uniqueness for arbitrary initial conditions in $\mathbb{R}^4$ and $\mathbb{R}^3$.
- `Papers.arxiv_2609_13310.mem_fullDomain_of_isFullODESolution_Icc`,
  `Papers.arxiv_2609_13310.mem_fullDomain_of_nonautonomous_Icc`: forward invariance of
  $\mathcal{D}$ on compact intervals `[0, b]`.
- `Papers.arxiv_2609_13310.exists_isFullODESolution_Ici_zero`,
  `Papers.arxiv_2609_13310.eqOn_of_isFullODESolution_Ici_zero`,
  `Papers.arxiv_2609_13310.existsUnique_isFullODESolution_Ici_zero`: global forward existence
  and uniqueness on $[0, \infty)$ in $\mathcal{D}$ for the four-variable full ODE system.
- `Papers.arxiv_2609_13310.exists_isCompODESolution_Ici_zero`,
  `Papers.arxiv_2609_13310.eqOn_of_isCompODESolution_Ici_zero`,
  `Papers.arxiv_2609_13310.existsUnique_isCompODESolution_Ici_zero`: global forward existence
  and uniqueness on $[0, \infty)$ in $\tilde{\mathcal{D}}$ for the three-variable complementation
  ODE system.

## Source correspondence

- Section 2.1 (`\label{eq:fullmodel}`, `Turner_et_al_JMB.tex` lines 144–158), Section 2.2
  (`\label{eq:DIviruses}`, lines 159–169), Section 3.1.1 (lines 176–188), and Section 3.3
  (`\label{sec:complementation}`, lines 800–809).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2609_13310

open Filter MeasureTheory Metric Set
open scoped NNReal Topology

/-! ### Explicit norm and Lipschitz bounds on closed balls in $\mathbb{R}^4$ -/

/-- Every state in $\mathcal{D}$ has sup-norm at most $1$. -/
theorem norm_le_one_of_mem_fullDomain {x : Fin 4 → ℝ} (hx : x ∈ fullDomain) : ‖x‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  rcases (mem_fullDomain_iff x).mp hx with ⟨h0, h1, h2, h3, hx01, hp01⟩
  intro i; rw [Real.norm_eq_abs]; fin_cases i <;> dsimp <;>
    rw [abs_of_nonneg (by assumption)] <;> linarith

/-- Explicit uniform norm bound for `fullModelRHS` and `fullVectorField` on
`Metric.closedBall (0 : Fin 4 → ℝ) B` whenever `0 ≤ B` and `|p₀|, |p₁| ≤ B`. -/
noncomputable def fullModelBallNormBound (r₀ r₁ μ γ k₀ k₁ ε εₚ B : ℝ) : ℝ≥0 :=
  ⟨(|1 - μ| * |γ| * |B| * ((|r₀| + |r₁|) * |B|) * (1 + 2 * |B|) + |ε| * |B|) +
    ((|μ| * |γ| * |B| + |1 - γ| * |B|) * ((|r₀| + |r₁|) * |B|) * (1 + 2 * |B|) + |ε| * |B|) +
    (|k₀| * |B| * (1 + 2 * |B|) + |εₚ| * |B|) +
    (|k₁| * |B| * (1 + 2 * |B|) + |εₚ| * |B|) + 1, by positivity⟩

theorem fullModelBallNormBound_pos (r₀ r₁ μ γ k₀ k₁ ε εₚ B : ℝ) :
    (0 : ℝ) < fullModelBallNormBound r₀ r₁ μ γ k₀ k₁ ε εₚ B := by
  change (0 : ℝ) < (|1 - μ| * |γ| * |B| * ((|r₀| + |r₁|) * |B|) * (1 + 2 * |B|) + |ε| * |B|) +
    ((|μ| * |γ| * |B| + |1 - γ| * |B|) * ((|r₀| + |r₁|) * |B|) * (1 + 2 * |B|) + |ε| * |B|) +
    (|k₀| * |B| * (1 + 2 * |B|) + |εₚ| * |B|) +
    (|k₁| * |B| * (1 + 2 * |B|) + |εₚ| * |B|) + 1
  positivity

private lemma coe_fullModelBallNormBound (r₀ r₁ μ γ k₀ k₁ ε εₚ : ℝ) {B : ℝ} (hB : 0 ≤ B) :
    (fullModelBallNormBound r₀ r₁ μ γ k₀ k₁ ε εₚ B : ℝ) =
      (|1 - μ| * |γ| * B * ((|r₀| + |r₁|) * B) * (1 + 2 * B) + |ε| * B) +
        ((|μ| * |γ| * B + |1 - γ| * B) * ((|r₀| + |r₁|) * B) * (1 + 2 * B) + |ε| * B) +
        (|k₀| * B * (1 + 2 * B) + |εₚ| * B) +
        (|k₁| * B * (1 + 2 * B) + |εₚ| * B) + 1 := by
  change (|1 - μ| * |γ| * |B| * ((|r₀| + |r₁|) * |B|) * (1 + 2 * |B|) + |ε| * |B|) +
    ((|μ| * |γ| * |B| + |1 - γ| * |B|) * ((|r₀| + |r₁|) * |B|) * (1 + 2 * |B|) + |ε| * |B|) +
    (|k₀| * |B| * (1 + 2 * |B|) + |εₚ| * |B|) +
    (|k₁| * |B| * (1 + 2 * |B|) + |εₚ| * |B|) + 1 = _
  rw [abs_of_nonneg hB]

/-- Explicit uniform Lipschitz constant for `fullModelRHS` and `fullVectorField` on
`Metric.closedBall (0 : Fin 4 → ℝ) B` whenever `0 ≤ B` and `|p₀|, |p₁| ≤ B`. -/
noncomputable def fullModelBallLipConst (r₀ r₁ μ γ k₀ k₁ ε εₚ B : ℝ) : ℝ≥0 :=
  ⟨|1 - μ| * |γ| * ((|r₀| + |r₁|) * |B|) * (1 + 4 * |B|) + |ε| +
    (|μ| * |γ| + |1 - γ|) * ((|r₀| + |r₁|) * |B|) * (1 + 4 * |B|) + |ε| +
    |k₀| * (1 + 4 * |B|) + |εₚ| +
    |k₁| * (1 + 4 * |B|) + |εₚ| +
    (|1 - μ| * |γ| * |B| + (|μ| * |γ| * |B| + |1 - γ| * |B|)) * (|r₀| + |r₁|) * (1 + 2 * |B|) + 1,
    by positivity⟩

private lemma coe_fullModelBallLipConst (r₀ r₁ μ γ k₀ k₁ ε εₚ : ℝ) {B : ℝ} (hB : 0 ≤ B) :
    (fullModelBallLipConst r₀ r₁ μ γ k₀ k₁ ε εₚ B : ℝ) =
      |1 - μ| * |γ| * ((|r₀| + |r₁|) * B) * (1 + 4 * B) + |ε| +
        (|μ| * |γ| + |1 - γ|) * ((|r₀| + |r₁|) * B) * (1 + 4 * B) + |ε| +
        |k₀| * (1 + 4 * B) + |εₚ| +
        |k₁| * (1 + 4 * B) + |εₚ| +
        (|1 - μ| * |γ| * B + (|μ| * |γ| * B + |1 - γ| * B)) * (|r₀| + |r₁|) * (1 + 2 * B) +
        1 := by
  change |1 - μ| * |γ| * ((|r₀| + |r₁|) * |B|) * (1 + 4 * |B|) + |ε| +
    (|μ| * |γ| + |1 - γ|) * ((|r₀| + |r₁|) * |B|) * (1 + 4 * |B|) + |ε| +
    |k₀| * (1 + 4 * |B|) + |εₚ| +
    |k₁| * (1 + 4 * |B|) + |εₚ| +
    (|1 - μ| * |γ| * |B| + (|μ| * |γ| * |B| + |1 - γ| * |B|)) * (|r₀| + |r₁|) * (1 + 2 * |B|) +
    1 = _
  rw [abs_of_nonneg hB]

private lemma abs_coord_le_of_mem_closedBall_zero {B : ℝ} {x : Fin 4 → ℝ}
    (hx : x ∈ closedBall (0 : Fin 4 → ℝ) B) (i : Fin 4) : |x i| ≤ B := by
  rw [mem_closedBall, dist_zero_right] at hx
  exact (Real.norm_eq_abs (x i)).symm.trans_le ((norm_le_pi_norm x i).trans hx)

private lemma abs_trilinear_sub_le {B : ℝ} (hB : 0 ≤ B) {u₁ v₁ w₁ u₂ v₂ w₂ : ℝ}
    (_hu₁ : |u₁| ≤ B) (hv₁ : |v₁| ≤ B) (hw₁ : |w₁| ≤ B)
    (hu₂ : |u₂| ≤ B) (_hv₂ : |v₂| ≤ B) (_hw₂ : |w₂| ≤ B) :
    |u₁ * (1 - v₁ - w₁) - u₂ * (1 - v₂ - w₂)| ≤
      (1 + 4 * B) * max |u₁ - u₂| (max |v₁ - v₂| |w₁ - w₂|) := by
  set d := max |u₁ - u₂| (max |v₁ - v₂| |w₁ - w₂|)
  have hd_nonneg : 0 ≤ d := le_trans (abs_nonneg _) (le_max_left _ _)
  have h1 : |1 - v₁ - w₁| ≤ 1 + 2 * B := by
    calc |1 - v₁ - w₁| ≤ |1 - v₁| + |w₁| := abs_sub _ _
      _ ≤ (|1| + |v₁|) + |w₁| := by gcongr; exact abs_sub _ _
      _ ≤ 1 + 2 * B := by rw [abs_one]; linarith
  have hdiff : |(1 - v₁ - w₁) - (1 - v₂ - w₂)| ≤ 2 * d := by
    rw [show (1 - v₁ - w₁) - (1 - v₂ - w₂) = -(v₁ - v₂) - (w₁ - w₂) by ring]
    calc |-(v₁ - v₂) - (w₁ - w₂)| ≤ |-(v₁ - v₂)| + |w₁ - w₂| := abs_sub _ _
      _ = |v₁ - v₂| + |w₁ - w₂| := by rw [abs_neg]
      _ ≤ d + d := add_le_add ((le_max_left _ _).trans (le_max_right _ _))
          ((le_max_right _ _).trans (le_max_right _ _))
      _ = 2 * d := by ring
  calc |u₁ * (1 - v₁ - w₁) - u₂ * (1 - v₂ - w₂)|
      = |(u₁ - u₂) * (1 - v₁ - w₁) + u₂ * ((1 - v₁ - w₁) - (1 - v₂ - w₂))| := by
        congr 1; ring
    _ ≤ |(u₁ - u₂) * (1 - v₁ - w₁)| + |u₂ * ((1 - v₁ - w₁) - (1 - v₂ - w₂))| := abs_add_le _ _
    _ = |u₁ - u₂| * |1 - v₁ - w₁| + |u₂| * |(1 - v₁ - w₁) - (1 - v₂ - w₂)| := by
        rw [abs_mul, abs_mul]
    _ ≤ d * (1 + 2 * B) + B * (2 * d) :=
        add_le_add (mul_le_mul (le_max_left _ _) h1 (abs_nonneg _) hd_nonneg)
          (mul_le_mul hu₂ hdiff (abs_nonneg _) hB)
    _ = (1 + 4 * B) * d := by ring

private lemma hasDerivWithinAt_fin4_iff {x : ℝ → Fin 4 → ℝ} {v : Fin 4 → ℝ} {S : Set ℝ} {t : ℝ} :
    HasDerivWithinAt x v S t ↔ ∀ i : Fin 4, HasDerivWithinAt (fun s ↦ x s i) (v i) S t := by
  simp_rw [hasDerivWithinAt_iff_hasFDerivWithinAt]
  exact hasFDerivWithinAt_pi'

/-- Uniform norm bound for `fullModelRHS` on `closedBall (0 : Fin 4 → ℝ) B`. -/
theorem fullModelRHS_norm_le_on_ball (r₀ r₁ μ γ k₀ k₁ ε εₚ : ℝ) {B : ℝ} (hB : 0 ≤ B)
    {x : Fin 4 → ℝ} (hx : x ∈ closedBall (0 : Fin 4 → ℝ) B)
    {p₀ p₁ : ℝ} (hp₀ : |p₀| ≤ B) (hp₁ : |p₁| ≤ B) :
    ‖fullModelRHS r₀ r₁ μ γ k₀ k₁ ε εₚ x p₀ p₁‖ ≤
      fullModelBallNormBound r₀ r₁ μ γ k₀ k₁ ε εₚ B := by
  rw [pi_norm_le_iff_of_nonneg (NNReal.coe_nonneg _)]
  have hx0 := abs_coord_le_of_mem_closedBall_zero hx 0
  have hx1 := abs_coord_le_of_mem_closedBall_zero hx 1
  have hx2 := abs_coord_le_of_mem_closedBall_zero hx 2
  have hx3 := abs_coord_le_of_mem_closedBall_zero hx 3
  have hR : |r₀ * p₀ + r₁ * p₁| ≤ (|r₀| + |r₁|) * B := by
    calc |r₀ * p₀ + r₁ * p₁| ≤ |r₀ * p₀| + |r₁ * p₁| := abs_add_le _ _
      _ = |r₀| * |p₀| + |r₁| * |p₁| := by rw [abs_mul, abs_mul]
      _ ≤ |r₀| * B + |r₁| * B := by gcongr
      _ = (|r₀| + |r₁|) * B := by ring
  have hX : |1 - x 0 - x 1| ≤ 1 + 2 * B := by
    calc |1 - x 0 - x 1| ≤ |1 - x 0| + |x 1| := abs_sub _ _
      _ ≤ (|1| + |x 0|) + |x 1| := by gcongr; exact abs_sub _ _
      _ ≤ 1 + 2 * B := by rw [abs_one]; linarith
  have hP : |1 - x 2 - x 3| ≤ 1 + 2 * B := by
    calc |1 - x 2 - x 3| ≤ |1 - x 2| + |x 3| := abs_sub _ _
      _ ≤ (|1| + |x 2|) + |x 3| := by gcongr; exact abs_sub _ _
      _ ≤ 1 + 2 * B := by rw [abs_one]; linarith
  have h0 : |fullModelRHS r₀ r₁ μ γ k₀ k₁ ε εₚ x p₀ p₁ 0| ≤
      |1 - μ| * |γ| * B * ((|r₀| + |r₁|) * B) * (1 + 2 * B) + |ε| * B := by
    rw [fullModelRHS_zero]
    calc |(1 - μ) * γ * x 0 * (r₀ * p₀ + r₁ * p₁) * (1 - x 0 - x 1) - ε * x 0|
        ≤ |(1 - μ) * γ * x 0 * (r₀ * p₀ + r₁ * p₁) * (1 - x 0 - x 1)| + |ε * x 0| := abs_sub _ _
      _ = |1 - μ| * |γ| * |x 0| * |r₀ * p₀ + r₁ * p₁| * |1 - x 0 - x 1| + |ε| * |x 0| := by
          simp only [abs_mul]
      _ ≤ |1 - μ| * |γ| * B * ((|r₀| + |r₁|) * B) * (1 + 2 * B) + |ε| * B := by gcongr
  have h1 : |fullModelRHS r₀ r₁ μ γ k₀ k₁ ε εₚ x p₀ p₁ 1| ≤
      (|μ| * |γ| * B + |1 - γ| * B) * ((|r₀| + |r₁|) * B) * (1 + 2 * B) + |ε| * B := by
    rw [fullModelRHS_one]
    have hA : |μ * γ * x 0 + (1 - γ) * x 1| ≤ |μ| * |γ| * B + |1 - γ| * B := by
      calc |μ * γ * x 0 + (1 - γ) * x 1|
          ≤ |μ * γ * x 0| + |(1 - γ) * x 1| := abs_add_le _ _
        _ = |μ| * |γ| * |x 0| + |1 - γ| * |x 1| := by simp only [abs_mul]
        _ ≤ |μ| * |γ| * B + |1 - γ| * B := by gcongr
    calc |(μ * γ * x 0 + (1 - γ) * x 1) * (r₀ * p₀ + r₁ * p₁) * (1 - x 0 - x 1) - ε * x 1|
        ≤ |(μ * γ * x 0 + (1 - γ) * x 1) * (r₀ * p₀ + r₁ * p₁) * (1 - x 0 - x 1)| +
            |ε * x 1| := abs_sub _ _
      _ = |μ * γ * x 0 + (1 - γ) * x 1| * |r₀ * p₀ + r₁ * p₁| * |1 - x 0 - x 1| +
            |ε| * |x 1| := by simp only [abs_mul]
      _ ≤ (|μ| * |γ| * B + |1 - γ| * B) * ((|r₀| + |r₁|) * B) * (1 + 2 * B) + |ε| * B := by
          gcongr
  have h2 : |fullModelRHS r₀ r₁ μ γ k₀ k₁ ε εₚ x p₀ p₁ 2| ≤
      |k₀| * B * (1 + 2 * B) + |εₚ| * B := by
    rw [fullModelRHS_two]
    calc |k₀ * x 0 * (1 - x 2 - x 3) - εₚ * x 2|
        ≤ |k₀ * x 0 * (1 - x 2 - x 3)| + |εₚ * x 2| := abs_sub _ _
      _ = |k₀| * |x 0| * |1 - x 2 - x 3| + |εₚ| * |x 2| := by simp only [abs_mul]
      _ ≤ |k₀| * B * (1 + 2 * B) + |εₚ| * B := by gcongr
  have h3 : |fullModelRHS r₀ r₁ μ γ k₀ k₁ ε εₚ x p₀ p₁ 3| ≤
      |k₁| * B * (1 + 2 * B) + |εₚ| * B := by
    rw [fullModelRHS_three]
    calc |k₁ * x 1 * (1 - x 2 - x 3) - εₚ * x 3|
        ≤ |k₁ * x 1 * (1 - x 2 - x 3)| + |εₚ * x 3| := abs_sub _ _
      _ = |k₁| * |x 1| * |1 - x 2 - x 3| + |εₚ| * |x 3| := by simp only [abs_mul]
      _ ≤ |k₁| * B * (1 + 2 * B) + |εₚ| * B := by gcongr
  intro i; rw [Real.norm_eq_abs, coe_fullModelBallNormBound r₀ r₁ μ γ k₀ k₁ ε εₚ hB]
  fin_cases i <;> dsimp only
  · rw [show (⟨0, by decide⟩ : Fin 4) = 0 from rfl]
    linarith [show 0 ≤ (|μ| * |γ| * B + |1 - γ| * B) * ((|r₀| + |r₁|) * B) *
      (1 + 2 * B) + |ε| * B by positivity,
      show 0 ≤ |k₀| * B * (1 + 2 * B) + |εₚ| * B by positivity,
      show 0 ≤ |k₁| * B * (1 + 2 * B) + |εₚ| * B by positivity]
  · rw [show (⟨1, by decide⟩ : Fin 4) = 1 from rfl]
    linarith [show 0 ≤ |1 - μ| * |γ| * B * ((|r₀| + |r₁|) * B) * (1 + 2 * B) + |ε| * B by
      positivity,
      show 0 ≤ |k₀| * B * (1 + 2 * B) + |εₚ| * B by positivity,
      show 0 ≤ |k₁| * B * (1 + 2 * B) + |εₚ| * B by positivity]
  · rw [show (⟨2, by decide⟩ : Fin 4) = 2 from rfl]
    linarith [show 0 ≤ |1 - μ| * |γ| * B * ((|r₀| + |r₁|) * B) * (1 + 2 * B) + |ε| * B by
      positivity,
      show 0 ≤ (|μ| * |γ| * B + |1 - γ| * B) * ((|r₀| + |r₁|) * B) * (1 + 2 * B) + |ε| * B by
        positivity,
      show 0 ≤ |k₁| * B * (1 + 2 * B) + |εₚ| * B by positivity]
  · rw [show (⟨3, by decide⟩ : Fin 4) = 3 from rfl]
    linarith [show 0 ≤ |1 - μ| * |γ| * B * ((|r₀| + |r₁|) * B) * (1 + 2 * B) + |ε| * B by
      positivity,
      show 0 ≤ (|μ| * |γ| * B + |1 - γ| * B) * ((|r₀| + |r₁|) * B) * (1 + 2 * B) + |ε| * B by
        positivity,
      show 0 ≤ |k₀| * B * (1 + 2 * B) + |εₚ| * B by positivity]

private lemma fullModelRHS_dist_le_on_ball (r₀ r₁ μ γ k₀ k₁ ε εₚ : ℝ) {B : ℝ} (hB : 0 ≤ B)
    {x y : Fin 4 → ℝ} (hx : x ∈ closedBall (0 : Fin 4 → ℝ) B)
    (hy : y ∈ closedBall (0 : Fin 4 → ℝ) B)
    {p₀ p₁ : ℝ} (hp₀ : |p₀| ≤ B) (hp₁ : |p₁| ≤ B) :
    ‖fullModelRHS r₀ r₁ μ γ k₀ k₁ ε εₚ x p₀ p₁ - fullModelRHS r₀ r₁ μ γ k₀ k₁ ε εₚ y p₀ p₁‖ ≤
      (|1 - μ| * |γ| * ((|r₀| + |r₁|) * B) * (1 + 4 * B) + |ε| +
        (|μ| * |γ| + |1 - γ|) * ((|r₀| + |r₁|) * B) * (1 + 4 * B) + |ε| +
        |k₀| * (1 + 4 * B) + |εₚ| +
        |k₁| * (1 + 4 * B) + |εₚ|) * ‖x - y‖ := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  have hx0 := abs_coord_le_of_mem_closedBall_zero hx 0
  have hx1 := abs_coord_le_of_mem_closedBall_zero hx 1
  have hx2 := abs_coord_le_of_mem_closedBall_zero hx 2
  have hx3 := abs_coord_le_of_mem_closedBall_zero hx 3
  have hy0 := abs_coord_le_of_mem_closedBall_zero hy 0
  have hy1 := abs_coord_le_of_mem_closedBall_zero hy 1
  have hy2 := abs_coord_le_of_mem_closedBall_zero hy 2
  have hy3 := abs_coord_le_of_mem_closedBall_zero hy 3
  have hd (i : Fin 4) : |x i - y i| ≤ ‖x - y‖ :=
    (Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm (x - y) i)
  have hd0 := hd 0
  have hd1 := hd 1
  have hR : |r₀ * p₀ + r₁ * p₁| ≤ (|r₀| + |r₁|) * B := by
    calc |r₀ * p₀ + r₁ * p₁| ≤ |r₀ * p₀| + |r₁ * p₁| := abs_add_le _ _
      _ = |r₀| * |p₀| + |r₁| * |p₁| := by rw [abs_mul, abs_mul]
      _ ≤ |r₀| * B + |r₁| * B := by gcongr
      _ = (|r₀| + |r₁|) * B := by ring
  have hb01 := (abs_trilinear_sub_le hB hx0 hx0 hx1 hy0 hy0 hy1).trans
    (mul_le_mul_of_nonneg_left (max_le (hd 0) (max_le (hd 0) (hd 1))) (by positivity))
  have hb10' : |x 1 * (1 - x 0 - x 1) - y 1 * (1 - y 0 - y 1)| ≤ (1 + 4 * B) * ‖x - y‖ :=
    (abs_trilinear_sub_le hB hx1 hx0 hx1 hy1 hy0 hy1).trans
      (mul_le_mul_of_nonneg_left (max_le (hd 1) (max_le (hd 0) (hd 1))) (by positivity))
  have hb02' : |x 0 * (1 - x 2 - x 3) - y 0 * (1 - y 2 - y 3)| ≤ (1 + 4 * B) * ‖x - y‖ :=
    (abs_trilinear_sub_le hB hx0 hx2 hx3 hy0 hy2 hy3).trans
      (mul_le_mul_of_nonneg_left (max_le (hd 0) (max_le (hd 2) (hd 3))) (by positivity))
  have hb12' : |x 1 * (1 - x 2 - x 3) - y 1 * (1 - y 2 - y 3)| ≤ (1 + 4 * B) * ‖x - y‖ :=
    (abs_trilinear_sub_le hB hx1 hx2 hx3 hy1 hy2 hy3).trans
      (mul_le_mul_of_nonneg_left (max_le (hd 1) (max_le (hd 2) (hd 3))) (by positivity))
  have h0 : |fullModelRHS r₀ r₁ μ γ k₀ k₁ ε εₚ x p₀ p₁ 0 -
      fullModelRHS r₀ r₁ μ γ k₀ k₁ ε εₚ y p₀ p₁ 0| ≤
      (|1 - μ| * |γ| * ((|r₀| + |r₁|) * B) * (1 + 4 * B) + |ε|) * ‖x - y‖ := by
    simp only [fullModelRHS_zero]
    rw [show ((1 - μ) * γ * x 0 * (r₀ * p₀ + r₁ * p₁) * (1 - x 0 - x 1) - ε * x 0) -
        ((1 - μ) * γ * y 0 * (r₀ * p₀ + r₁ * p₁) * (1 - y 0 - y 1) - ε * y 0) =
      (1 - μ) * γ * (r₀ * p₀ + r₁ * p₁) *
        (x 0 * (1 - x 0 - x 1) - y 0 * (1 - y 0 - y 1)) - ε * (x 0 - y 0) by ring]
    calc _ ≤ |(1 - μ) * γ * (r₀ * p₀ + r₁ * p₁) *
              (x 0 * (1 - x 0 - x 1) - y 0 * (1 - y 0 - y 1))| + |ε * (x 0 - y 0)| := abs_sub _ _
      _ = |1 - μ| * |γ| * |r₀ * p₀ + r₁ * p₁| *
            |x 0 * (1 - x 0 - x 1) - y 0 * (1 - y 0 - y 1)| + |ε| * |x 0 - y 0| := by
          simp only [abs_mul]
      _ ≤ |1 - μ| * |γ| * ((|r₀| + |r₁|) * B) * ((1 + 4 * B) * ‖x - y‖) + |ε| * ‖x - y‖ := by
          gcongr
      _ = (|1 - μ| * |γ| * ((|r₀| + |r₁|) * B) * (1 + 4 * B) + |ε|) * ‖x - y‖ := by ring
  have h1 : |fullModelRHS r₀ r₁ μ γ k₀ k₁ ε εₚ x p₀ p₁ 1 -
      fullModelRHS r₀ r₁ μ γ k₀ k₁ ε εₚ y p₀ p₁ 1| ≤
      ((|μ| * |γ| + |1 - γ|) * ((|r₀| + |r₁|) * B) * (1 + 4 * B) + |ε|) * ‖x - y‖ := by
    simp only [fullModelRHS_one]
    rw [show ((μ * γ * x 0 + (1 - γ) * x 1) * (r₀ * p₀ + r₁ * p₁) * (1 - x 0 - x 1) - ε * x 1) -
        ((μ * γ * y 0 + (1 - γ) * y 1) * (r₀ * p₀ + r₁ * p₁) * (1 - y 0 - y 1) - ε * y 1) =
      μ * γ * (r₀ * p₀ + r₁ * p₁) * (x 0 * (1 - x 0 - x 1) - y 0 * (1 - y 0 - y 1)) +
        (1 - γ) * (r₀ * p₀ + r₁ * p₁) * (x 1 * (1 - x 0 - x 1) - y 1 * (1 - y 0 - y 1)) -
        ε * (x 1 - y 1) by ring]
    calc _ ≤ |μ * γ * (r₀ * p₀ + r₁ * p₁) * (x 0 * (1 - x 0 - x 1) - y 0 * (1 - y 0 - y 1)) +
              (1 - γ) * (r₀ * p₀ + r₁ * p₁) *
                (x 1 * (1 - x 0 - x 1) - y 1 * (1 - y 0 - y 1))| + |ε * (x 1 - y 1)| :=
          abs_sub _ _
      _ ≤ |μ * γ * (r₀ * p₀ + r₁ * p₁) * (x 0 * (1 - x 0 - x 1) - y 0 * (1 - y 0 - y 1))| +
            |(1 - γ) * (r₀ * p₀ + r₁ * p₁) * (x 1 * (1 - x 0 - x 1) - y 1 * (1 - y 0 - y 1))| +
            |ε * (x 1 - y 1)| := by gcongr; exact abs_add_le _ _
      _ = |μ| * |γ| * |r₀ * p₀ + r₁ * p₁| * |x 0 * (1 - x 0 - x 1) - y 0 * (1 - y 0 - y 1)| +
            |1 - γ| * |r₀ * p₀ + r₁ * p₁| * |x 1 * (1 - x 0 - x 1) - y 1 * (1 - y 0 - y 1)| +
            |ε| * |x 1 - y 1| := by simp only [abs_mul]
      _ ≤ |μ| * |γ| * ((|r₀| + |r₁|) * B) * ((1 + 4 * B) * ‖x - y‖) +
            |1 - γ| * ((|r₀| + |r₁|) * B) * ((1 + 4 * B) * ‖x - y‖) + |ε| * ‖x - y‖ := by gcongr
      _ = ((|μ| * |γ| + |1 - γ|) * ((|r₀| + |r₁|) * B) * (1 + 4 * B) + |ε|) * ‖x - y‖ := by ring
  have h2 : |fullModelRHS r₀ r₁ μ γ k₀ k₁ ε εₚ x p₀ p₁ 2 -
      fullModelRHS r₀ r₁ μ γ k₀ k₁ ε εₚ y p₀ p₁ 2| ≤
      (|k₀| * (1 + 4 * B) + |εₚ|) * ‖x - y‖ := by
    simp only [fullModelRHS_two]
    rw [show (k₀ * x 0 * (1 - x 2 - x 3) - εₚ * x 2) - (k₀ * y 0 * (1 - y 2 - y 3) - εₚ * y 2) =
      k₀ * (x 0 * (1 - x 2 - x 3) - y 0 * (1 - y 2 - y 3)) - εₚ * (x 2 - y 2) by ring]
    calc _ ≤ |k₀ * (x 0 * (1 - x 2 - x 3) - y 0 * (1 - y 2 - y 3))| + |εₚ * (x 2 - y 2)| :=
          abs_sub _ _
      _ = |k₀| * |x 0 * (1 - x 2 - x 3) - y 0 * (1 - y 2 - y 3)| + |εₚ| * |x 2 - y 2| := by
          simp only [abs_mul]
      _ ≤ |k₀| * ((1 + 4 * B) * ‖x - y‖) + |εₚ| * ‖x - y‖ := by have := hd 2; gcongr
      _ = (|k₀| * (1 + 4 * B) + |εₚ|) * ‖x - y‖ := by ring
  have h3 : |fullModelRHS r₀ r₁ μ γ k₀ k₁ ε εₚ x p₀ p₁ 3 -
      fullModelRHS r₀ r₁ μ γ k₀ k₁ ε εₚ y p₀ p₁ 3| ≤
      (|k₁| * (1 + 4 * B) + |εₚ|) * ‖x - y‖ := by
    simp only [fullModelRHS_three]
    rw [show (k₁ * x 1 * (1 - x 2 - x 3) - εₚ * x 3) - (k₁ * y 1 * (1 - y 2 - y 3) - εₚ * y 3) =
      k₁ * (x 1 * (1 - x 2 - x 3) - y 1 * (1 - y 2 - y 3)) - εₚ * (x 3 - y 3) by ring]
    calc _ ≤ |k₁ * (x 1 * (1 - x 2 - x 3) - y 1 * (1 - y 2 - y 3))| + |εₚ * (x 3 - y 3)| :=
          abs_sub _ _
      _ = |k₁| * |x 1 * (1 - x 2 - x 3) - y 1 * (1 - y 2 - y 3)| + |εₚ| * |x 3 - y 3| := by
          simp only [abs_mul]
      _ ≤ |k₁| * ((1 + 4 * B) * ‖x - y‖) + |εₚ| * ‖x - y‖ := by have := hd 3; gcongr
      _ = (|k₁| * (1 + 4 * B) + |εₚ|) * ‖x - y‖ := by ring
  have hnn := norm_nonneg (x - y)
  intro i; rw [Pi.sub_apply, Real.norm_eq_abs]
  fin_cases i
  · exact h0.trans (mul_le_mul_of_nonneg_right (by
      linarith [show 0 ≤ (|μ| * |γ| + |1 - γ|) * ((|r₀| + |r₁|) * B) * (1 + 4 * B) + |ε| by
        positivity,
        show 0 ≤ |k₀| * (1 + 4 * B) + |εₚ| by positivity,
        show 0 ≤ |k₁| * (1 + 4 * B) + |εₚ| by positivity]) hnn)
  · exact h1.trans (mul_le_mul_of_nonneg_right (by
      linarith [show 0 ≤ |1 - μ| * |γ| * ((|r₀| + |r₁|) * B) * (1 + 4 * B) + |ε| by positivity,
        show 0 ≤ |k₀| * (1 + 4 * B) + |εₚ| by positivity,
        show 0 ≤ |k₁| * (1 + 4 * B) + |εₚ| by positivity]) hnn)
  · exact h2.trans (mul_le_mul_of_nonneg_right (by
      linarith [show 0 ≤ |1 - μ| * |γ| * ((|r₀| + |r₁|) * B) * (1 + 4 * B) + |ε| by positivity,
        show 0 ≤ (|μ| * |γ| + |1 - γ|) * ((|r₀| + |r₁|) * B) * (1 + 4 * B) + |ε| by positivity,
        show 0 ≤ |k₁| * (1 + 4 * B) + |εₚ| by positivity]) hnn)
  · exact h3.trans (mul_le_mul_of_nonneg_right (by
      linarith [show 0 ≤ |1 - μ| * |γ| * ((|r₀| + |r₁|) * B) * (1 + 4 * B) + |ε| by positivity,
        show 0 ≤ (|μ| * |γ| + |1 - γ|) * ((|r₀| + |r₁|) * B) * (1 + 4 * B) + |ε| by positivity,
        show 0 ≤ |k₀| * (1 + 4 * B) + |εₚ| by positivity]) hnn)

/-- Uniform Lipschitz bound for `fullModelRHS` on `closedBall (0 : Fin 4 → ℝ) B`. -/
theorem fullModelRHS_lipschitzOnWith_ball (r₀ r₁ μ γ k₀ k₁ ε εₚ : ℝ) {B : ℝ} (hB : 0 ≤ B)
    {p₀ p₁ : ℝ} (hp₀ : |p₀| ≤ B) (hp₁ : |p₁| ≤ B) :
    LipschitzOnWith (fullModelBallLipConst r₀ r₁ μ γ k₀ k₁ ε εₚ B)
      (fun x ↦ fullModelRHS r₀ r₁ μ γ k₀ k₁ ε εₚ x p₀ p₁) (closedBall (0 : Fin 4 → ℝ) B) := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, coe_fullModelBallLipConst r₀ r₁ μ γ k₀ k₁ ε εₚ hB]
  refine (fullModelRHS_dist_le_on_ball r₀ r₁ μ γ k₀ k₁ ε εₚ hB hx hy hp₀ hp₁).trans
    (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  have hextra : 0 ≤ (|1 - μ| * |γ| * B + (|μ| * |γ| * B + |1 - γ| * B)) * (|r₀| + |r₁|) *
      (1 + 2 * B) + 1 := by positivity
  linarith

/-- Uniform norm bound for the autonomous vector field `fullVectorField` on
`closedBall (0 : Fin 4 → ℝ) B`. -/
theorem fullVectorField_norm_le_on_ball (r₀ r₁ μ γ k₀ k₁ ε εₚ : ℝ) {B : ℝ} (hB : 0 ≤ B)
    {x : Fin 4 → ℝ} (hx : x ∈ closedBall (0 : Fin 4 → ℝ) B) :
    ‖fullVectorField r₀ r₁ μ γ k₀ k₁ ε εₚ x‖ ≤
      fullModelBallNormBound r₀ r₁ μ γ k₀ k₁ ε εₚ B := by
  rw [fullVectorField_def]
  exact fullModelRHS_norm_le_on_ball r₀ r₁ μ γ k₀ k₁ ε εₚ hB hx
    (abs_coord_le_of_mem_closedBall_zero hx 2) (abs_coord_le_of_mem_closedBall_zero hx 3)

/-- Uniform Lipschitz bound for the autonomous vector field `fullVectorField` on
`closedBall (0 : Fin 4 → ℝ) B`. -/
theorem fullVectorField_lipschitzOnWith_ball (r₀ r₁ μ γ k₀ k₁ ε εₚ : ℝ) {B : ℝ} (hB : 0 ≤ B) :
    LipschitzOnWith (fullModelBallLipConst r₀ r₁ μ γ k₀ k₁ ε εₚ B)
      (fullVectorField r₀ r₁ μ γ k₀ k₁ ε εₚ) (closedBall (0 : Fin 4 → ℝ) B) := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  have h1 := fullModelRHS_dist_le_on_ball r₀ r₁ μ γ k₀ k₁ ε εₚ hB hx hy
    (abs_coord_le_of_mem_closedBall_zero hx 2) (abs_coord_le_of_mem_closedBall_zero hx 3)
  have hy0 := abs_coord_le_of_mem_closedBall_zero hy 0
  have hy1 := abs_coord_le_of_mem_closedBall_zero hy 1
  have hd2 : |x 2 - y 2| ≤ ‖x - y‖ :=
    (Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm (x - y) 2)
  have hd3 : |x 3 - y 3| ≤ ‖x - y‖ :=
    (Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm (x - y) 3)
  have hY : |1 - y 0 - y 1| ≤ 1 + 2 * B := by
    calc |1 - y 0 - y 1| ≤ |1 - y 0| + |y 1| := abs_sub _ _
      _ ≤ (|1| + |y 0|) + |y 1| := by gcongr; exact abs_sub _ _
      _ ≤ 1 + 2 * B := by rw [abs_one]; linarith
  have hRdiff : |(r₀ * x 2 + r₁ * x 3) - (r₀ * y 2 + r₁ * y 3)| ≤ (|r₀| + |r₁|) * ‖x - y‖ := by
    rw [show (r₀ * x 2 + r₁ * x 3) - (r₀ * y 2 + r₁ * y 3) =
      r₀ * (x 2 - y 2) + r₁ * (x 3 - y 3) by ring]
    calc _ ≤ |r₀ * (x 2 - y 2)| + |r₁ * (x 3 - y 3)| := abs_add_le _ _
      _ = |r₀| * |x 2 - y 2| + |r₁| * |x 3 - y 3| := by rw [abs_mul, abs_mul]
      _ ≤ |r₀| * ‖x - y‖ + |r₁| * ‖x - y‖ := by gcongr
      _ = (|r₀| + |r₁|) * ‖x - y‖ := by ring
  have h2 : ‖fullModelRHS r₀ r₁ μ γ k₀ k₁ ε εₚ y (x 2) (x 3) -
      fullModelRHS r₀ r₁ μ γ k₀ k₁ ε εₚ y (y 2) (y 3)‖ ≤
      ((|1 - μ| * |γ| * B + (|μ| * |γ| * B + |1 - γ| * B)) * (|r₀| + |r₁|) *
        (1 + 2 * B)) * ‖x - y‖ := by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i; rw [Pi.sub_apply, Real.norm_eq_abs]
    fin_cases i <;> dsimp only
    · rw [show (⟨0, by decide⟩ : Fin 4) = 0 from rfl]
      simp only [fullModelRHS_zero]
      rw [show ((1 - μ) * γ * y 0 * (r₀ * x 2 + r₁ * x 3) * (1 - y 0 - y 1) - ε * y 0) -
          ((1 - μ) * γ * y 0 * (r₀ * y 2 + r₁ * y 3) * (1 - y 0 - y 1) - ε * y 0) =
        (1 - μ) * γ * y 0 * (1 - y 0 - y 1) *
          ((r₀ * x 2 + r₁ * x 3) - (r₀ * y 2 + r₁ * y 3)) by ring]
      simp only [abs_mul]
      calc |1 - μ| * |γ| * |y 0| * |1 - y 0 - y 1| *
              |(r₀ * x 2 + r₁ * x 3) - (r₀ * y 2 + r₁ * y 3)|
          ≤ |1 - μ| * |γ| * B * (1 + 2 * B) * ((|r₀| + |r₁|) * ‖x - y‖) := by gcongr
        _ ≤ ((|1 - μ| * |γ| * B + (|μ| * |γ| * B + |1 - γ| * B)) * (|r₀| + |r₁|) *
              (1 + 2 * B)) * ‖x - y‖ := by
            have := norm_nonneg (x - y)
            nlinarith [show 0 ≤ (|μ| * |γ| * B + |1 - γ| * B) * (|r₀| + |r₁|) * (1 + 2 * B) by
              positivity]
    · rw [show (⟨1, by decide⟩ : Fin 4) = 1 from rfl]
      simp only [fullModelRHS_one]
      have hA : |μ * γ * y 0 + (1 - γ) * y 1| ≤ |μ| * |γ| * B + |1 - γ| * B := by
        calc |μ * γ * y 0 + (1 - γ) * y 1|
            ≤ |μ * γ * y 0| + |(1 - γ) * y 1| := abs_add_le _ _
          _ = |μ| * |γ| * |y 0| + |1 - γ| * |y 1| := by simp only [abs_mul]
          _ ≤ |μ| * |γ| * B + |1 - γ| * B := by gcongr
      rw [show ((μ * γ * y 0 + (1 - γ) * y 1) * (r₀ * x 2 + r₁ * x 3) * (1 - y 0 - y 1) - ε * y 1) -
          ((μ * γ * y 0 + (1 - γ) * y 1) * (r₀ * y 2 + r₁ * y 3) * (1 - y 0 - y 1) - ε * y 1) =
        (μ * γ * y 0 + (1 - γ) * y 1) * (1 - y 0 - y 1) *
          ((r₀ * x 2 + r₁ * x 3) - (r₀ * y 2 + r₁ * y 3)) by ring]
      simp only [abs_mul]
      calc |μ * γ * y 0 + (1 - γ) * y 1| * |1 - y 0 - y 1| *
              |(r₀ * x 2 + r₁ * x 3) - (r₀ * y 2 + r₁ * y 3)|
          ≤ (|μ| * |γ| * B + |1 - γ| * B) * (1 + 2 * B) * ((|r₀| + |r₁|) * ‖x - y‖) := by gcongr
        _ ≤ ((|1 - μ| * |γ| * B + (|μ| * |γ| * B + |1 - γ| * B)) * (|r₀| + |r₁|) *
              (1 + 2 * B)) * ‖x - y‖ := by
            have := norm_nonneg (x - y)
            nlinarith [show 0 ≤ |1 - μ| * |γ| * B * (|r₀| + |r₁|) * (1 + 2 * B) by positivity]
    · rw [show (⟨2, by decide⟩ : Fin 4) = 2 from rfl]
      simp only [fullModelRHS_two, sub_self, abs_zero]
      positivity
    · rw [show (⟨3, by decide⟩ : Fin 4) = 3 from rfl]
      simp only [fullModelRHS_three, sub_self, abs_zero]
      positivity
  rw [fullVectorField_def, fullVectorField_def]
  calc ‖fullModelRHS r₀ r₁ μ γ k₀ k₁ ε εₚ x (x 2) (x 3) -
          fullModelRHS r₀ r₁ μ γ k₀ k₁ ε εₚ y (y 2) (y 3)‖
      ≤ ‖fullModelRHS r₀ r₁ μ γ k₀ k₁ ε εₚ x (x 2) (x 3) -
          fullModelRHS r₀ r₁ μ γ k₀ k₁ ε εₚ y (x 2) (x 3)‖ +
        ‖fullModelRHS r₀ r₁ μ γ k₀ k₁ ε εₚ y (x 2) (x 3) -
          fullModelRHS r₀ r₁ μ γ k₀ k₁ ε εₚ y (y 2) (y 3)‖ := norm_sub_le_norm_sub_add_norm_sub ..
    _ ≤ _ := by
        rw [coe_fullModelBallLipConst r₀ r₁ μ γ k₀ k₁ ε εₚ hB]
        calc _ ≤ _ + _ := add_le_add h1 h2
          _ ≤ _ := by
            rw [← add_mul]
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            linarith

/-! ### Local Picard--Lindelöf existence and uniqueness on $\mathbb{R}^4$ and $\mathbb{R}^3$ -/

/-- Local Picard--Lindelöf existence of a classical solution to the four-variable non-delayed
quasispecies ODE system for arbitrary parameters and arbitrary initial state
$\mathbf{x}_0 \in \mathbb{R}^4$. -/
theorem exists_local_isFullODESolution (r₀ r₁ μ γ k₀ k₁ ε εₚ t₀ : ℝ) (x₀ : Fin 4 → ℝ) :
    ∃ δ > 0, ∃ x : ℝ → Fin 4 → ℝ, x t₀ = x₀ ∧
      IsFullODESolution r₀ r₁ μ γ k₀ k₁ ε εₚ x (Icc (t₀ - δ) (t₀ + δ)) := by
  let B : ℝ := ‖x₀‖ + 1
  have hB : 0 ≤ B := by positivity
  let L := fullModelBallNormBound r₀ r₁ μ γ k₀ k₁ ε εₚ B
  let K := fullModelBallLipConst r₀ r₁ μ γ k₀ k₁ ε εₚ B
  have hL : (0 : ℝ) < L := fullModelBallNormBound_pos r₀ r₁ μ γ k₀ k₁ ε εₚ B
  let δ : ℝ := 1 / (L : ℝ)
  have hδ : 0 < δ := div_pos zero_lt_one hL
  have hsub : closedBall x₀ (1 : ℝ≥0) ⊆ closedBall (0 : Fin 4 → ℝ) B := fun y hy ↦ by
    rw [mem_closedBall, dist_eq_norm] at hy
    have hy' : ‖y - x₀‖ ≤ 1 := by simpa using hy
    rw [mem_closedBall, dist_zero_right]
    calc ‖y‖ = ‖(y - x₀) + x₀‖ := by simp
      _ ≤ ‖y - x₀‖ + ‖x₀‖ := norm_add_le _ _
      _ ≤ B := by dsimp [B]; linarith
  have hpl : IsPicardLindelof (fun _ ↦ fullVectorField r₀ r₁ μ γ k₀ k₁ ε εₚ)
      (tmin := t₀ - δ) (tmax := t₀ + δ) ⟨t₀, by constructor <;> linarith⟩ x₀ 1 0 L K := by
    refine IsPicardLindelof.of_time_independent
      (fun y hy ↦ fullVectorField_norm_le_on_ball r₀ r₁ μ γ k₀ k₁ ε εₚ hB (hsub hy))
      ((fullVectorField_lipschitzOnWith_ball r₀ r₁ μ γ k₀ k₁ ε εₚ hB).mono hsub) ?_
    simp only [NNReal.coe_one, NNReal.coe_zero, sub_zero, add_sub_cancel_left, sub_sub_cancel,
      max_self, δ]
    rw [mul_one_div_cancel hL.ne']
  obtain ⟨α, hα0, hα_deriv⟩ := hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  refine ⟨δ, hδ, α, hα0, (isFullODESolution_def _ _ _ _ _ _ _ _ _ _).mpr fun t ht i ↦ ?_⟩
  exact hasDerivWithinAt_fin4_iff.mp (hα_deriv t ht) i

/-- Local uniqueness on compact intervals `[a, b]` for solutions of the four-variable non-delayed
quasispecies ODE system agreeing at an initial time `t₀ ∈ [a, b]`. -/
theorem eqOn_of_isFullODESolution_Icc {r₀ r₁ μ γ k₀ k₁ ε εₚ a b t₀ : ℝ}
    (ht₀ : t₀ ∈ Icc a b) {x y : ℝ → Fin 4 → ℝ}
    (hx : IsFullODESolution r₀ r₁ μ γ k₀ k₁ ε εₚ x (Icc a b))
    (hy : IsFullODESolution r₀ r₁ μ γ k₀ k₁ ε εₚ y (Icc a b))
    (heq : x t₀ = y t₀) : EqOn x y (Icc a b) := by
  have hx_cont : ContinuousOn x (Icc a b) := continuousOn_pi.mpr fun i t ht ↦
    ((isFullODESolution_def _ _ _ _ _ _ _ _ _ _).mp hx t ht i).continuousWithinAt
  have hy_cont : ContinuousOn y (Icc a b) := continuousOn_pi.mpr fun i t ht ↦
    ((isFullODESolution_def _ _ _ _ _ _ _ _ _ _).mp hy t ht i).continuousWithinAt
  obtain ⟨Mx, hMx⟩ := isCompact_Icc.bddAbove_image (continuous_norm.comp_continuousOn hx_cont)
  obtain ⟨My, hMy⟩ := isCompact_Icc.bddAbove_image (continuous_norm.comp_continuousOn hy_cont)
  let B : ℝ := max (max Mx My) 0
  have hB : 0 ≤ B := le_max_right _ _
  let K := fullModelBallLipConst r₀ r₁ μ γ k₀ k₁ ε εₚ B
  have hlip : LipschitzOnWith K (fullVectorField r₀ r₁ μ γ k₀ k₁ ε εₚ)
      (closedBall (0 : Fin 4 → ℝ) B) :=
    fullVectorField_lipschitzOnWith_ball r₀ r₁ μ γ k₀ k₁ ε εₚ hB
  have hxs : ∀ t ∈ Icc a b, x t ∈ closedBall (0 : Fin 4 → ℝ) B := fun t ht ↦ by
    rw [mem_closedBall, dist_zero_right]
    exact (hMx ⟨t, ht, rfl⟩).trans ((le_max_left Mx My).trans (le_max_left _ 0))
  have hys : ∀ t ∈ Icc a b, y t ∈ closedBall (0 : Fin 4 → ℝ) B := fun t ht ↦ by
    rw [mem_closedBall, dist_zero_right]
    exact (hMy ⟨t, ht, rfl⟩).trans ((le_max_right Mx My).trans (le_max_left _ 0))
  have hx' : ∀ t ∈ Icc a b, HasDerivWithinAt x (fullVectorField r₀ r₁ μ γ k₀ k₁ ε εₚ (x t))
      (Icc a b) t := fun t ht ↦
    hasDerivWithinAt_fin4_iff.mpr fun i ↦
      (isFullODESolution_def _ _ _ _ _ _ _ _ _ _).mp hx t ht i
  have hy' : ∀ t ∈ Icc a b, HasDerivWithinAt y (fullVectorField r₀ r₁ μ γ k₀ k₁ ε εₚ (y t))
      (Icc a b) t := fun t ht ↦
    hasDerivWithinAt_fin4_iff.mpr fun i ↦
      (isFullODESolution_def _ _ _ _ _ _ _ _ _ _).mp hy t ht i
  rw [← Icc_union_Icc_eq_Icc ht₀.1 ht₀.2]
  refine EqOn.union ?_ ?_
  · exact ODE_solution_unique_of_mem_Icc_left (fun _ _ ↦ hlip)
      (hx_cont.mono (Icc_subset_Icc_right ht₀.2))
      (fun t ht ↦ (hx' t ⟨ht.1.le, ht.2.trans ht₀.2⟩).mono_of_mem_nhdsWithin
        (Filter.mem_of_superset (Filter.inter_mem self_mem_nhdsWithin
          (nhdsWithin_le_nhds (Ioi_mem_nhds ht.1)))
          fun s (hs : s ∈ Iic t ∩ Ioi a) ↦ ⟨hs.2.le, hs.1.trans (ht.2.trans ht₀.2)⟩))
      (fun t ht ↦ hxs t ⟨ht.1.le, ht.2.trans ht₀.2⟩)
      (hy_cont.mono (Icc_subset_Icc_right ht₀.2))
      (fun t ht ↦ (hy' t ⟨ht.1.le, ht.2.trans ht₀.2⟩).mono_of_mem_nhdsWithin
        (Filter.mem_of_superset (Filter.inter_mem self_mem_nhdsWithin
          (nhdsWithin_le_nhds (Ioi_mem_nhds ht.1)))
          fun s (hs : s ∈ Iic t ∩ Ioi a) ↦ ⟨hs.2.le, hs.1.trans (ht.2.trans ht₀.2)⟩))
      (fun t ht ↦ hys t ⟨ht.1.le, ht.2.trans ht₀.2⟩) heq
  · exact ODE_solution_unique_of_mem_Icc_right (fun _ _ ↦ hlip)
      (hx_cont.mono (Icc_subset_Icc_left ht₀.1))
      (fun t ht ↦ (hx' t ⟨ht₀.1.trans ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin
        (Filter.mem_of_superset (Filter.inter_mem self_mem_nhdsWithin
          (nhdsWithin_le_nhds (Iio_mem_nhds ht.2)))
          fun s (hs : s ∈ Ici t ∩ Iio b) ↦ ⟨ht₀.1.trans (ht.1.trans hs.1), hs.2.le⟩))
      (fun t ht ↦ hxs t ⟨ht₀.1.trans ht.1, ht.2.le⟩)
      (hy_cont.mono (Icc_subset_Icc_left ht₀.1))
      (fun t ht ↦ (hy' t ⟨ht₀.1.trans ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin
        (Filter.mem_of_superset (Filter.inter_mem self_mem_nhdsWithin
          (nhdsWithin_le_nhds (Iio_mem_nhds ht.2)))
          fun s (hs : s ∈ Ici t ∩ Iio b) ↦ ⟨ht₀.1.trans (ht.1.trans hs.1), hs.2.le⟩))
      (fun t ht ↦ hys t ⟨ht₀.1.trans ht.1, ht.2.le⟩) heq

/-- Local Picard--Lindelöf existence of a classical solution to the three-variable non-delayed
complementation ODE system for arbitrary parameters and arbitrary initial state
$\mathbf{x}_0 \in \mathbb{R}^3$. -/
theorem exists_local_isCompODESolution (r₀ μ γ k₀ ε εₚ t₀ : ℝ) (x₀ : Fin 3 → ℝ) :
    ∃ δ > 0, ∃ x : ℝ → Fin 3 → ℝ, x t₀ = x₀ ∧
      IsCompODESolution r₀ μ γ k₀ ε εₚ x (Icc (t₀ - δ) (t₀ + δ)) := by
  obtain ⟨δ, hδ, X, hX0, hX⟩ :=
    exists_local_isFullODESolution r₀ 1 μ γ k₀ 0 ε εₚ t₀ (embedCompToFull x₀)
  let x : ℝ → Fin 3 → ℝ := fun t ↦ mkState3 (X t 0) (X t 1) (X t 2)
  have hx0 : x t₀ = x₀ := by
    apply ext_state3 <;> simp [x, hX0]
  have hX3 : ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), X t 3 = 0 := by
    intro t ht
    have hX_cont : ContinuousOn (fun s ↦ X s 3) (Icc (t₀ - δ) (t₀ + δ)) := fun s hs ↦
      ((isFullODESolution_def _ _ _ _ _ _ _ _ _ _).mp hX s hs 3).continuousWithinAt
    have hX_der : ∀ s ∈ Icc (t₀ - δ) (t₀ + δ),
        HasDerivWithinAt (fun u ↦ X u 3) (-εₚ * X s 3) (Icc (t₀ - δ) (t₀ + δ)) s := fun s hs ↦ by
      simpa [fullVectorField_three, neg_mul] using
        (isFullODESolution_def _ _ _ _ _ _ _ _ _ _).mp hX s hs 3
    have h_zero_der : ∀ s ∈ Icc (t₀ - δ) (t₀ + δ),
        HasDerivWithinAt (fun _ : ℝ ↦ (0 : ℝ)) (-εₚ * (0 : ℝ)) (Icc (t₀ - δ) (t₀ + δ)) s :=
      fun s _ ↦ by simpa using hasDerivWithinAt_const s (Icc (t₀ - δ) (t₀ + δ)) (0 : ℝ)
    have hlip_lin : LipschitzOnWith ⟨|εₚ|, abs_nonneg _⟩ (fun z : ℝ ↦ -εₚ * z) univ :=
      LipschitzOnWith.of_dist_le_mul fun a _ b _ ↦ by
        rw [Real.dist_eq, Real.dist_eq, show -εₚ * a - -εₚ * b = -εₚ * (a - b) by ring, abs_mul,
          abs_neg]; rfl
    have ht₀_mem : t₀ ∈ Icc (t₀ - δ) (t₀ + δ) := ⟨by linarith, by linarith⟩
    have hX30 : X t₀ 3 = 0 := by simp [hX0]
    rw [← Icc_union_Icc_eq_Icc ht₀_mem.1 ht₀_mem.2] at ht
    rcases ht with htL | htR
    · exact ODE_solution_unique_of_mem_Icc_left (fun _ _ ↦ hlip_lin)
        (hX_cont.mono (Icc_subset_Icc_right ht₀_mem.2))
        (fun s hs ↦ (hX_der s ⟨hs.1.le, hs.2.trans ht₀_mem.2⟩).mono_of_mem_nhdsWithin
          (Filter.mem_of_superset (Filter.inter_mem self_mem_nhdsWithin
            (nhdsWithin_le_nhds (Ioi_mem_nhds hs.1)))
            fun u (hu : u ∈ Iic s ∩ Ioi (t₀ - δ)) ↦
              ⟨hu.2.le, hu.1.trans (hs.2.trans ht₀_mem.2)⟩))
        (fun _ _ ↦ trivial) continuousOn_const
        (fun s hs ↦ (h_zero_der s ⟨hs.1.le, hs.2.trans ht₀_mem.2⟩).mono_of_mem_nhdsWithin
          (Filter.mem_of_superset (Filter.inter_mem self_mem_nhdsWithin
            (nhdsWithin_le_nhds (Ioi_mem_nhds hs.1)))
            fun u (hu : u ∈ Iic s ∩ Ioi (t₀ - δ)) ↦
              ⟨hu.2.le, hu.1.trans (hs.2.trans ht₀_mem.2)⟩))
        (fun _ _ ↦ trivial) hX30 htL
    · exact ODE_solution_unique_of_mem_Icc_right (fun _ _ ↦ hlip_lin)
        (hX_cont.mono (Icc_subset_Icc_left ht₀_mem.1))
        (fun s hs ↦ (hX_der s ⟨ht₀_mem.1.trans hs.1, hs.2.le⟩).mono_of_mem_nhdsWithin
          (Filter.mem_of_superset (Filter.inter_mem self_mem_nhdsWithin
            (nhdsWithin_le_nhds (Iio_mem_nhds hs.2)))
            fun u (hu : u ∈ Ici s ∩ Iio (t₀ + δ)) ↦
              ⟨ht₀_mem.1.trans (hs.1.trans hu.1), hu.2.le⟩))
        (fun _ _ ↦ trivial) continuousOn_const
        (fun s hs ↦ (h_zero_der s ⟨ht₀_mem.1.trans hs.1, hs.2.le⟩).mono_of_mem_nhdsWithin
          (Filter.mem_of_superset (Filter.inter_mem self_mem_nhdsWithin
            (nhdsWithin_le_nhds (Iio_mem_nhds hs.2)))
            fun u (hu : u ∈ Ici s ∩ Iio (t₀ + δ)) ↦
              ⟨ht₀_mem.1.trans (hs.1.trans hu.1), hu.2.le⟩))
        (fun _ _ ↦ trivial) hX30 htR
  have h_embed : EqOn (fun t ↦ embedCompToFull (x t)) X (Icc (t₀ - δ) (t₀ + δ)) := fun t ht ↦
    ext_state4 (by simp [x]) (by simp [x]) (by simp [x]) (by simp [hX3 t ht])
  refine ⟨δ, hδ, x, hx0, (isCompODESolution_iff_embedCompToFull r₀ 1 μ γ k₀ ε εₚ x _).mpr ?_⟩
  rw [isFullODESolution_def] at hX ⊢
  intro t ht i
  have h1 := hX t ht i
  rw [← h_embed ht] at h1
  exact h1.congr (fun s hs ↦ congrFun (h_embed hs) i) (congrFun (h_embed ht) i)

/-- Local uniqueness on compact intervals `[a, b]` for solutions of the three-variable non-delayed
complementation ODE system agreeing at an initial time `t₀ ∈ [a, b]`. -/
theorem eqOn_of_isCompODESolution_Icc {r₀ μ γ k₀ ε εₚ a b t₀ : ℝ}
    (ht₀ : t₀ ∈ Icc a b) {x y : ℝ → Fin 3 → ℝ}
    (hx : IsCompODESolution r₀ μ γ k₀ ε εₚ x (Icc a b))
    (hy : IsCompODESolution r₀ μ γ k₀ ε εₚ y (Icc a b))
    (heq : x t₀ = y t₀) : EqOn x y (Icc a b) := by
  have hfull := eqOn_of_isFullODESolution_Icc ht₀
    ((isCompODESolution_iff_embedCompToFull r₀ 1 μ γ k₀ ε εₚ x (Icc a b)).mp hx)
    ((isCompODESolution_iff_embedCompToFull r₀ 1 μ γ k₀ ε εₚ y (Icc a b)).mp hy)
    (congrArg embedCompToFull heq)
  exact fun t ht ↦ embedCompToFull_injective (hfull ht)

/-! ### Compact-interval forward invariance of $\mathcal{D}$ -/

private lemma forall_pos_on_Icc_Ico_of_deriv_pos_at_zero {n : ℕ} (b : ℝ)
    (φ φ' : Fin n → ℝ → ℝ) (hcont : ∀ i, ContinuousOn (φ i) (Icc 0 b))
    (hderiv : ∀ i, ∀ t ∈ Ioo 0 b, HasDerivAt (φ i) (φ' i t) t) (h0 : ∀ i, 0 < φ i 0)
    (hcross : ∀ i, ∀ t ∈ Ioo 0 b, (∀ j, 0 ≤ φ j t) → φ i t = 0 → 0 < φ' i t) :
    ∀ i, ∀ t ∈ Ico 0 b, 0 < φ i t := by
  by_contra hnot; push Not at hnot; obtain ⟨i₁, t₁, ht₁_mem, ht₁_le⟩ := hnot
  let S : Set ℝ := ⋃ i : Fin n, (Icc 0 t₁ ∩ {t | φ i t ≤ 0})
  have hS_closed : IsClosed S := isClosed_iUnion_of_finite fun i ↦
    ((hcont i).mono (Icc_subset_Icc_right ht₁_mem.2.le)).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Iic
  have hS_bdd : BddBelow S := ⟨0, fun _ ht ↦ by rcases mem_iUnion.mp ht with ⟨_, h, _⟩; exact h.1⟩
  let t₀ := sInf S
  rcases mem_iUnion.mp (hS_closed.csInf_mem
      ⟨t₁, mem_iUnion.mpr ⟨i₁, ⟨ht₁_mem.1, le_rfl⟩, ht₁_le⟩⟩ hS_bdd) with ⟨i₀, ht₀_Icc, hi₀_le⟩
  have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀_Icc.1 fun h0eq ↦
    absurd (h0 i₀) (by simpa [t₀, ← h0eq] using hi₀_le : φ i₀ 0 ≤ 0).not_gt
  have ht₀_lt_b : t₀ < b := lt_of_le_of_lt ht₀_Icc.2 ht₁_mem.2
  have h_prev_pos (j : Fin n) (t : ℝ) (ht : t ∈ Ico 0 t₀) : 0 < φ j t := by
    by_contra hle; exact (csInf_le hS_bdd (mem_iUnion.mpr
      ⟨j, ⟨ht.1, ht.2.le.trans ht₀_Icc.2⟩, not_lt.mp hle⟩)).not_gt ht.2
  have h_all_nn (j : Fin n) : 0 ≤ φ j t₀ := ContinuousWithinAt.closure_le
    (by rw [closure_Ico ht₀_pos.ne]; exact right_mem_Icc.mpr ht₀_pos.le) continuousWithinAt_const
    ((hcont j t₀ ⟨ht₀_pos.le, ht₀_lt_b.le⟩).mono
      (Ico_subset_Icc_self.trans (Icc_subset_Icc_right ht₀_lt_b.le)))
    (fun t ht ↦ (h_prev_pos j t ht).le)
  have hi₀_eq : φ i₀ t₀ = 0 := le_antisymm hi₀_le (h_all_nn i₀)
  have hpos_deriv := hcross i₀ t₀ ⟨ht₀_pos, ht₀_lt_b⟩ h_all_nn hi₀_eq
  have hslope_le : ∀ᶠ t in 𝓝[<] t₀, slope (φ i₀) t₀ t ≤ 0 := by
    filter_upwards [Ico_mem_nhdsLT ht₀_pos] with t ht
    rw [slope_def_field, hi₀_eq, sub_zero]
    exact div_nonpos_of_nonneg_of_nonpos (h_prev_pos i₀ t ht).le (sub_nonpos.mpr ht.2.le)
  exact hpos_deriv.not_ge (le_of_tendsto ((hasDerivAt_iff_tendsto_slope.mp
    (hderiv i₀ t₀ ⟨ht₀_pos, ht₀_lt_b⟩)).mono_left
      (nhdsWithin_mono _ (fun _ ht ↦ ne_of_lt ht))) hslope_le)

private lemma forall_nonneg_on_Icc_of_exp_barrier_Icc {n : ℕ} (b L : ℝ) (hb : 0 ≤ b)
    (g g' : Fin n → ℝ → ℝ) (hcont : ∀ i, ContinuousOn (g i) (Icc 0 b))
    (hderiv : ∀ i, ∀ t ∈ Ioo 0 b, HasDerivAt (g i) (g' i t) t) (h0 : ∀ i, 0 ≤ g i 0)
    (hcross : ∀ i, ∀ t ∈ Ioo 0 b, ∀ w > 0, (∀ j, -w ≤ g j t) → g i t = -w →
      0 < g' i t + L * w) : ∀ i, ∀ t ∈ Icc 0 b, 0 ≤ g i t := by
  have hIco : ∀ i, ∀ t ∈ Ico 0 b, 0 ≤ g i t := by
    intro i t ht; by_contra hlt; rw [not_le] at hlt
    let w : ℝ → ℝ := fun s ↦ (-g i t / (2 * Real.exp (L * t))) * Real.exp (L * s)
    have hη : 0 < -g i t / (2 * Real.exp (L * t)) :=
      div_pos (neg_pos.mpr hlt) (mul_pos two_pos (Real.exp_pos _))
    have hw_d (s : ℝ) : HasDerivAt w (L * w s) s := by
      simpa [w, mul_comm, mul_left_comm, mul_assoc] using
        (((hasDerivAt_id s).const_mul L).exp).const_mul (-g i t / (2 * Real.exp (L * t)))
    have hpos := forall_pos_on_Icc_Ico_of_deriv_pos_at_zero b (fun j s ↦ g j s + w s)
      (fun j s ↦ g' j s + L * w s)
      (fun j ↦ (hcont j).add (by dsimp only [w]; fun_prop : Continuous w).continuousOn)
      (fun j s hs ↦ (hderiv j s hs).add (hw_d s))
      (fun j ↦ by simp only [w, mul_zero, Real.exp_zero, mul_one]; linarith [h0 j])
      (fun j s hs hall hzero ↦ hcross j s hs (w s) (mul_pos hη (Real.exp_pos _))
        (fun k ↦ by linarith [hall k]) (by linarith)) i t ht
    have hwt : w t = -g i t / 2 := by
      dsimp only [w]; field_simp [(Real.exp_pos (L * t)).ne']
    linarith
  intro i t ht
  rcases eq_or_lt_of_le ht.2 with htb | hlt
  · rw [htb]
    rcases eq_or_lt_of_le hb with hb0 | hb_pos
    · rw [← hb0]; exact h0 i
    · exact ContinuousWithinAt.closure_le
        (by rw [closure_Ico hb_pos.ne]; exact right_mem_Icc.mpr hb_pos.le)
        continuousWithinAt_const
        ((hcont i b (right_mem_Icc.mpr hb_pos.le)).mono Ico_subset_Icc_self)
        (fun s hs ↦ hIco i s hs)
  · exact hIco i t ⟨ht.1, hlt⟩

private lemma le_one_of_deriv_neg_at_one_Icc {b : ℝ} (f f' : ℝ → ℝ)
    (hf_cont : ContinuousOn f (Icc 0 b)) (hf0 : f 0 ≤ 1)
    (hf_deriv : ∀ t ∈ Ico 0 b, f t = 1 → HasDerivWithinAt f (f' t) (Ici t) t ∧ f' t < 0) :
    ∀ t ∈ Icc 0 b, f t ≤ 1 := by
  intro t₁ ht₁; by_contra hlt; rw [not_le] at hlt
  let S : Set ℝ := Icc 0 t₁ ∩ {t | f t ≤ 1}
  have hS_closed : IsClosed S :=
    (hf_cont.mono (Icc_subset_Icc_right ht₁.2)).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Iic
  have hS_bdd : BddAbove S := ⟨t₁, fun _ h ↦ h.1.2⟩
  let t₀ := sSup S
  have ht₀_mem : t₀ ∈ S := hS_closed.csSup_mem ⟨0, ⟨left_mem_Icc.mpr ht₁.1, hf0⟩⟩ hS_bdd
  have ht₀_lt : t₀ < t₁ :=
    lt_of_le_of_ne ht₀_mem.1.2 fun heq ↦ hlt.not_ge (by simpa [t₀, heq] using ht₀_mem.2)
  have h_gt (t : ℝ) (ht : t ∈ Ioc t₀ t₁) : 1 < f t := by
    by_contra hle
    exact (le_csSup hS_bdd ⟨⟨ht₀_mem.1.1.trans ht.1.le, ht.2⟩, not_lt.mp hle⟩).not_gt ht.1
  have heq1 : f t₀ = 1 := le_antisymm ht₀_mem.2 <| ContinuousWithinAt.closure_le
    (by rw [closure_Ioc ht₀_lt.ne]; exact left_mem_Icc.mpr ht₀_lt.le) continuousWithinAt_const
    ((hf_cont t₀ ⟨ht₀_mem.1.1, ht₀_lt.le.trans ht₁.2⟩).mono
      (Ioc_subset_Icc_self.trans (Icc_subset_Icc ht₀_mem.1.1 ht₁.2)))
    (fun t ht ↦ (h_gt t ht).le)
  obtain ⟨hd, hneg⟩ := hf_deriv t₀ ⟨ht₀_mem.1.1, ht₀_lt.trans_le ht₁.2⟩ heq1
  have hslope_ge : ∀ᶠ t in 𝓝[>] t₀, 0 ≤ slope f t₀ t := by
    filter_upwards [Ioc_mem_nhdsGT ht₀_lt] with t ht
    rw [slope_def_field, heq1]
    exact div_nonneg (sub_nonneg.mpr (h_gt t ht).le) (sub_pos.mpr ht.1).le
  have htend : Tendsto (slope f t₀) (𝓝[>] t₀) (𝓝 (f' t₀)) :=
    (hasDerivWithinAt_iff_tendsto_slope.mp hd).mono_left
      (nhdsWithin_mono _ fun _ ht ↦ ⟨ht.le, ne_of_gt ht⟩)
  exact hneg.not_ge (ge_of_tendsto htend hslope_ge)

/-- Compact-interval forward invariance of $\mathcal{D}$ on `[0, b]` for solutions of the
non-delayed four-variable quasispecies ODE system. -/
theorem mem_fullDomain_of_isFullODESolution_Icc {r₀ r₁ μ γ k₀ k₁ ε εₚ b : ℝ}
    (hb : 0 ≤ b) (hr₀ : 0 ≤ r₀) (hr₁ : 0 ≤ r₁) (hk₀ : 0 ≤ k₀) (hk₁ : 0 ≤ k₁)
    (hμ0 : 0 ≤ μ) (_hμ1 : μ ≤ 1) (hγ0 : 0 ≤ γ) (_hγ1 : γ ≤ 1) (hε : 0 < ε) (hεp : 0 < εₚ)
    {x : ℝ → Fin 4 → ℝ} (hx0 : x 0 ∈ fullDomain)
    (hx_sol : IsFullODESolution r₀ r₁ μ γ k₀ k₁ ε εₚ x (Icc 0 b)) :
    ∀ t ∈ Icc 0 b, x t ∈ fullDomain := by
  have hx0_mem := (mem_fullDomain_iff _).mp hx0
  have hsol_within (t : ℝ) (ht : t ∈ Icc 0 b) (i : Fin 4) :=
    (isFullODESolution_def r₀ r₁ μ γ k₀ k₁ ε εₚ x (Icc 0 b)).mp hx_sol t ht i
  have hx_cont (i : Fin 4) : ContinuousOn (fun s ↦ x s i) (Icc 0 b) := fun t ht ↦
    (hsol_within t ht i).continuousWithinAt
  have hsol_oo (t : ℝ) (ht : t ∈ Ioo 0 b) (i : Fin 4) :
      HasDerivAt (fun s ↦ x s i) (fullVectorField r₀ r₁ μ γ k₀ k₁ ε εₚ (x t) i) t :=
    (hsol_within t ⟨ht.1.le, ht.2.le⟩ i).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hsol_Ici (t : ℝ) (ht : t ∈ Ico 0 b) (i : Fin 4) :
      HasDerivWithinAt (fun s ↦ x s i)
        (fullVectorField r₀ r₁ μ γ k₀ k₁ ε εₚ (x t) i) (Ici t) t :=
    (hsol_within t (Ico_subset_Icc_self ht) i).mono_of_mem_nhdsWithin
      (Filter.mem_of_superset (Filter.inter_mem self_mem_nhdsWithin
        (nhdsWithin_le_nhds (Iio_mem_nhds ht.2))) fun s (hs : s ∈ Ici t ∩ Iio b) ↦
          ⟨ht.1.trans hs.1, hs.2.le⟩)
  have hX_le : ∀ t ∈ Icc 0 b, x t 0 + x t 1 ≤ 1 := le_one_of_deriv_neg_at_one_Icc
    (fun t ↦ x t 0 + x t 1) (fun t ↦ fullVectorField r₀ r₁ μ γ k₀ k₁ ε εₚ (x t) 0 +
      fullVectorField r₀ r₁ μ γ k₀ k₁ ε εₚ (x t) 1)
    ((hx_cont 0).add (hx_cont 1)) hx0_mem.2.2.2.2.1 fun t ht heq ↦ by
      refine ⟨(hsol_Ici t ht 0).add (hsol_Ici t ht 1), ?_⟩
      simp only [fullVectorField_zero, fullVectorField_one]
      rw [show 1 - x t 0 - x t 1 = 0 by linarith]; simp only [mul_zero, zero_sub]; nlinarith
  have hP_le : ∀ t ∈ Icc 0 b, x t 2 + x t 3 ≤ 1 := le_one_of_deriv_neg_at_one_Icc
    (fun t ↦ x t 2 + x t 3) (fun t ↦ fullVectorField r₀ r₁ μ γ k₀ k₁ ε εₚ (x t) 2 +
      fullVectorField r₀ r₁ μ γ k₀ k₁ ε εₚ (x t) 3)
    ((hx_cont 2).add (hx_cont 3)) hx0_mem.2.2.2.2.2 fun t ht heq ↦ by
      refine ⟨(hsol_Ici t ht 2).add (hsol_Ici t ht 3), ?_⟩
      simp only [fullVectorField_two, fullVectorField_three]
      rw [show 1 - x t 2 - x t 3 = 0 by linarith]; simp only [mul_zero, zero_sub]; nlinarith
  have hx0_nn : ∀ t ∈ Icc 0 b, 0 ≤ x t 0 := by
    let H₀ : ℝ → ℝ := fun t ↦
      |(1 - μ) * γ * (r₀ * x t 2 + r₁ * x t 3) * (1 - x t 0 - x t 1)|
    have hH₀_cont : ContinuousOn H₀ (Icc 0 b) :=
      (((continuousOn_const.mul ((continuousOn_const.mul (hx_cont 2)).add
        (continuousOn_const.mul (hx_cont 3)))).mul
        ((continuousOn_const.sub (hx_cont 0)).sub (hx_cont 1))).abs)
    obtain ⟨M₀, hM₀⟩ := isCompact_Icc.bddAbove_image hH₀_cont
    let L₀ : ℝ := max M₀ 0 + 1
    let g : Fin 1 → ℝ → ℝ | 0 => fun t ↦ x t 0
    let g' : Fin 1 → ℝ → ℝ | 0 => fun t ↦ fullVectorField r₀ r₁ μ γ k₀ k₁ ε εₚ (x t) 0
    exact forall_nonneg_on_Icc_of_exp_barrier_Icc b L₀ hb g g'
      (fun i ↦ by fin_cases i; exact hx_cont 0)
      (fun i t ht ↦ by fin_cases i; exact hsol_oo t ht 0)
      (fun i ↦ by fin_cases i; exact hx0_mem.1)
      (fun i t ht w hw_pos _ hzero ↦ by
        fin_cases i; dsimp only [g, g'] at hzero ⊢; simp only [fullVectorField_zero]
        have hlt : (1 - μ) * γ * (r₀ * x t 2 + r₁ * x t 3) * (1 - x t 0 - x t 1) < L₀ :=
          (le_abs_self _).trans_lt ((hM₀ ⟨t, Ioo_subset_Icc_self ht, rfl⟩).trans_lt
            (by dsimp only [L₀]; linarith [le_max_left M₀ 0]))
        rw [hzero] at hlt ⊢
        have h1 : 0 < (L₀ - (1 - μ) * γ * (r₀ * x t 2 + r₁ * x t 3) * (1 - -w - x t 1)) * w :=
          mul_pos (sub_pos.mpr hlt) hw_pos
        have h2 : 0 < ε * w := mul_pos hε hw_pos
        rw [show (1 - μ) * γ * -w * (r₀ * x t 2 + r₁ * x t 3) * (1 - -w - x t 1) -
            ε * -w + L₀ * w =
          (L₀ - (1 - μ) * γ * (r₀ * x t 2 + r₁ * x t 3) * (1 - -w - x t 1)) * w + ε * w by ring]
        exact add_pos h1 h2) 0
  obtain ⟨L, hL_pos, hLbnd⟩ : ∃ L : ℝ, 0 < L ∧ ∀ t ∈ Icc 0 b,
      μ * γ * x t 0 * (1 - x t 0 - x t 1) * (r₀ + r₁) +
        |(1 - γ) * (r₀ * x t 2 + r₁ * x t 3) * (1 - x t 0 - x t 1)| < L ∧
        k₁ * (1 - x t 2 - x t 3) < L := by
    let H : ℝ → ℝ := fun t ↦ μ * γ * x t 0 * (1 - x t 0 - x t 1) * (r₀ + r₁) +
      |(1 - γ) * (r₀ * x t 2 + r₁ * x t 3) * (1 - x t 0 - x t 1)| + |k₁ * (1 - x t 2 - x t 3)|
    have hH_cont : ContinuousOn H (Icc 0 b) :=
      ((((continuousOn_const.mul (hx_cont 0)).mul
          ((continuousOn_const.sub (hx_cont 0)).sub (hx_cont 1))).mul continuousOn_const).add
        ((((continuousOn_const.mul ((continuousOn_const.mul (hx_cont 2)).add
          (continuousOn_const.mul (hx_cont 3)))).mul
          ((continuousOn_const.sub (hx_cont 0)).sub (hx_cont 1))).abs))).add
        ((continuousOn_const.mul ((continuousOn_const.sub (hx_cont 2)).sub (hx_cont 3))).abs)
    obtain ⟨L₀, hL₀⟩ := isCompact_Icc.bddAbove_image hH_cont
    refine ⟨max L₀ 0 + 1, by positivity, fun t ht ↦ ?_⟩
    have hle : H t ≤ max L₀ 0 := (hL₀ ⟨t, ht, rfl⟩).trans (le_max_left L₀ 0)
    have h1 : 0 ≤ μ * γ * x t 0 * (1 - x t 0 - x t 1) * (r₀ + r₁) := by
      have := hx0_nn t ht; have : 0 ≤ 1 - x t 0 - x t 1 := by linarith [hX_le t ht]
      positivity
    exact ⟨by dsimp only [H] at hle; linarith [abs_nonneg (k₁ * (1 - x t 2 - x t 3))], by
      dsimp only [H] at hle
      linarith [abs_nonneg ((1 - γ) * (r₀ * x t 2 + r₁ * x t 3) * (1 - x t 0 - x t 1)),
        le_abs_self (k₁ * (1 - x t 2 - x t 3))]⟩
  let g : Fin 3 → ℝ → ℝ | 0 => fun t ↦ x t 1 | 1 => fun t ↦ x t 2 | 2 => fun t ↦ x t 3
  let g' : Fin 3 → ℝ → ℝ
    | 0 => fun t ↦ fullVectorField r₀ r₁ μ γ k₀ k₁ ε εₚ (x t) 1
    | 1 => fun t ↦ fullVectorField r₀ r₁ μ γ k₀ k₁ ε εₚ (x t) 2
    | 2 => fun t ↦ fullVectorField r₀ r₁ μ γ k₀ k₁ ε εₚ (x t) 3
  have hpos3 := forall_nonneg_on_Icc_of_exp_barrier_Icc b L hb g g'
    (fun i ↦ by fin_cases i <;> [exact hx_cont 1; exact hx_cont 2; exact hx_cont 3])
    (fun i t ht ↦ by
      fin_cases i
      · exact hsol_oo t ht 1
      · exact hsol_oo t ht 2
      · exact hsol_oo t ht 3)
    (fun i ↦ by fin_cases i <;> dsimp only [g] <;> linarith [hx0_mem.2.1, hx0_mem.2.2])
    (fun i t ht w hw_pos hall hzero ↦ by
      have htIcc := Ioo_subset_Icc_self ht; have hx0t := hx0_nn t htIcc
      have h1Xt : 0 ≤ 1 - x t 0 - x t 1 := by linarith [hX_le t htIcc]
      have h1Pt : 0 ≤ 1 - x t 2 - x t 3 := by linarith [hP_le t htIcc]
      fin_cases i
      · have hx1_eq : x t 1 = -w := hzero
        have hR_lb : -((r₀ + r₁) * w) ≤ r₀ * x t 2 + r₁ * x t 3 := by
          linarith [mul_le_mul_of_nonneg_left (hall 1 : -w ≤ x t 2) hr₀,
            mul_le_mul_of_nonneg_left (hall 2 : -w ≤ x t 3) hr₁]
        have ha : 0 ≤ μ * γ * x t 0 * (1 - x t 0 - x t 1) := by positivity
        have ht1 : -(μ * γ * x t 0 * (1 - x t 0 - x t 1) * (r₀ + r₁) * w) ≤
            μ * γ * x t 0 * (r₀ * x t 2 + r₁ * x t 3) * (1 - x t 0 - x t 1) := by
          convert mul_le_mul_of_nonneg_left hR_lb ha using 1 <;> ring
        have ht2 : -(|(1 - γ) * (r₀ * x t 2 + r₁ * x t 3) * (1 - x t 0 - x t 1)| * w) ≤
            (1 - γ) * (-w) * (r₀ * x t 2 + r₁ * x t 3) * (1 - x t 0 - x t 1) := by
          convert mul_le_mul_of_nonpos_left
            (le_abs_self ((1 - γ) * (r₀ * x t 2 + r₁ * x t 3) * (1 - x t 0 - x t 1)))
            (neg_nonpos.mpr hw_pos.le) using 1 <;> ring
        have hL' := mul_lt_mul_of_pos_right (hLbnd t htIcc).1 hw_pos; rw [add_mul] at hL'
        dsimp only [g']; simp only [fullVectorField_one]
        rw [show (μ * γ * x t 0 + (1 - γ) * x t 1) * (r₀ * x t 2 + r₁ * x t 3) *
              (1 - x t 0 - x t 1) - ε * x t 1 =
            μ * γ * x t 0 * (r₀ * x t 2 + r₁ * x t 3) * (1 - x t 0 - x t 1) +
              (1 - γ) * (-w) * (r₀ * x t 2 + r₁ * x t 3) * (1 - x t 0 - x t 1) +
              ε * w by rw [hx1_eq]; ring]
        linarith [mul_pos hε hw_pos]
      · have hp0_eq : x t 2 = -w := hzero
        have h0 : 0 ≤ k₀ * x t 0 * (1 - x t 2 - x t 3) := by positivity
        have hLw : 0 < (εₚ + L) * w := mul_pos (add_pos hεp hL_pos) hw_pos
        dsimp only [g']; simp only [fullVectorField_two]; rw [hp0_eq] at h0 ⊢; linarith
      · have hp1_eq : x t 3 = -w := hzero
        have ht1 : -(k₁ * (1 - x t 2 - x t 3) * w) ≤ k₁ * x t 1 * (1 - x t 2 - x t 3) := by
          convert mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hall 0 : -w ≤ x t 1) hk₁) h1Pt using 1; ring
        have hL' := mul_lt_mul_of_pos_right (hLbnd t htIcc).2 hw_pos
        dsimp only [g']; simp only [fullVectorField_three]
        rw [show k₁ * x t 1 * (1 - x t 2 - x t 3) - εₚ * x t 3 =
          k₁ * x t 1 * (1 - x t 2 - x t 3) + εₚ * w by rw [hp1_eq]; ring]
        linarith [mul_pos hεp hw_pos])
  exact fun t ht ↦ (mem_fullDomain_iff _).mpr
    ⟨hx0_nn t ht, hpos3 0 t ht, hpos3 1 t ht, hpos3 2 t ht, hX_le t ht, hP_le t ht⟩

/-- Compact-interval forward invariance of $\mathcal{D}$ on `[0, b]` for non-autonomous
lagged trajectories with `0 ≤ p₀ t, p₁ t ≤ 1`. -/
theorem mem_fullDomain_of_nonautonomous_Icc {r₀ r₁ μ γ k₀ k₁ ε εₚ b : ℝ}
    (hb : 0 ≤ b) (hr₀ : 0 ≤ r₀) (hr₁ : 0 ≤ r₁) (hk₀ : 0 ≤ k₀) (hk₁ : 0 ≤ k₁)
    (hμ0 : 0 ≤ μ) (_hμ1 : μ ≤ 1) (hγ0 : 0 ≤ γ) (_hγ1 : γ ≤ 1) (hε : 0 < ε) (hεp : 0 < εₚ)
    {p₀ p₁ : ℝ → ℝ} (hp₀ : ∀ t ∈ Icc 0 b, 0 ≤ p₀ t ∧ p₀ t ≤ 1)
    (hp₁ : ∀ t ∈ Icc 0 b, 0 ≤ p₁ t ∧ p₁ t ≤ 1)
    {x : ℝ → Fin 4 → ℝ} (hx0 : x 0 ∈ fullDomain)
    (hx_sol : ∀ t ∈ Icc 0 b, ∀ i : Fin 4,
      HasDerivWithinAt (fun s ↦ x s i)
        (fullModelRHS r₀ r₁ μ γ k₀ k₁ ε εₚ (x t) (p₀ t) (p₁ t) i) (Icc 0 b) t) :
    ∀ t ∈ Icc 0 b, x t ∈ fullDomain := by
  have hx0_mem := (mem_fullDomain_iff _).mp hx0
  have hx_cont (i : Fin 4) : ContinuousOn (fun s ↦ x s i) (Icc 0 b) := fun t ht ↦
    (hx_sol t ht i).continuousWithinAt
  have hsol_oo (t : ℝ) (ht : t ∈ Ioo 0 b) (i : Fin 4) :
      HasDerivAt (fun s ↦ x s i)
        (fullModelRHS r₀ r₁ μ γ k₀ k₁ ε εₚ (x t) (p₀ t) (p₁ t) i) t :=
    (hx_sol t ⟨ht.1.le, ht.2.le⟩ i).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hsol_Ici (t : ℝ) (ht : t ∈ Ico 0 b) (i : Fin 4) :
      HasDerivWithinAt (fun s ↦ x s i)
        (fullModelRHS r₀ r₁ μ γ k₀ k₁ ε εₚ (x t) (p₀ t) (p₁ t) i) (Ici t) t :=
    (hx_sol t (Ico_subset_Icc_self ht) i).mono_of_mem_nhdsWithin
      (Filter.mem_of_superset (Filter.inter_mem self_mem_nhdsWithin
        (nhdsWithin_le_nhds (Iio_mem_nhds ht.2))) fun s (hs : s ∈ Ici t ∩ Iio b) ↦
          ⟨ht.1.trans hs.1, hs.2.le⟩)
  have hX_le : ∀ t ∈ Icc 0 b, x t 0 + x t 1 ≤ 1 := le_one_of_deriv_neg_at_one_Icc
    (fun t ↦ x t 0 + x t 1)
    (fun t ↦ fullModelRHS r₀ r₁ μ γ k₀ k₁ ε εₚ (x t) (p₀ t) (p₁ t) 0 +
      fullModelRHS r₀ r₁ μ γ k₀ k₁ ε εₚ (x t) (p₀ t) (p₁ t) 1)
    ((hx_cont 0).add (hx_cont 1)) hx0_mem.2.2.2.2.1 fun t ht heq ↦ by
      refine ⟨(hsol_Ici t ht 0).add (hsol_Ici t ht 1), ?_⟩
      simp only [fullModelRHS_zero, fullModelRHS_one]
      rw [show 1 - x t 0 - x t 1 = 0 by linarith]; simp only [mul_zero, zero_sub]; nlinarith
  have hP_le : ∀ t ∈ Icc 0 b, x t 2 + x t 3 ≤ 1 := le_one_of_deriv_neg_at_one_Icc
    (fun t ↦ x t 2 + x t 3)
    (fun t ↦ fullModelRHS r₀ r₁ μ γ k₀ k₁ ε εₚ (x t) (p₀ t) (p₁ t) 2 +
      fullModelRHS r₀ r₁ μ γ k₀ k₁ ε εₚ (x t) (p₀ t) (p₁ t) 3)
    ((hx_cont 2).add (hx_cont 3)) hx0_mem.2.2.2.2.2 fun t ht heq ↦ by
      refine ⟨(hsol_Ici t ht 2).add (hsol_Ici t ht 3), ?_⟩
      simp only [fullModelRHS_two, fullModelRHS_three]
      rw [show 1 - x t 2 - x t 3 = 0 by linarith]; simp only [mul_zero, zero_sub]; nlinarith
  have hx0_nn : ∀ t ∈ Icc 0 b, 0 ≤ x t 0 := by
    let H₀ : ℝ → ℝ := fun t ↦ |1 - μ| * |γ| * (r₀ + r₁) * |1 - x t 0 - x t 1|
    have hH₀_cont : ContinuousOn H₀ (Icc 0 b) :=
      continuousOn_const.mul ((continuousOn_const.sub (hx_cont 0)).sub (hx_cont 1)).abs
    obtain ⟨M₀, hM₀⟩ := isCompact_Icc.bddAbove_image hH₀_cont
    let L₀ : ℝ := max M₀ 0 + 1
    let g : Fin 1 → ℝ → ℝ | 0 => fun t ↦ x t 0
    let g' : Fin 1 → ℝ → ℝ
      | 0 => fun t ↦ fullModelRHS r₀ r₁ μ γ k₀ k₁ ε εₚ (x t) (p₀ t) (p₁ t) 0
    exact forall_nonneg_on_Icc_of_exp_barrier_Icc b L₀ hb g g'
      (fun i ↦ by fin_cases i; exact hx_cont 0)
      (fun i t ht ↦ by fin_cases i; exact hsol_oo t ht 0)
      (fun i ↦ by fin_cases i; exact hx0_mem.1)
      (fun i t ht w hw_pos _ hzero ↦ by
        fin_cases i; dsimp only [g, g'] at hzero ⊢; simp only [fullModelRHS_zero]
        have htIcc := Ioo_subset_Icc_self ht
        have hR_nn : 0 ≤ r₀ * p₀ t + r₁ * p₁ t := by
          have := (hp₀ t htIcc).1; have := (hp₁ t htIcc).1; positivity
        have hR_le : r₀ * p₀ t + r₁ * p₁ t ≤ r₀ + r₁ := by
          nlinarith [(hp₀ t htIcc).2, (hp₁ t htIcc).2]
        have habs_le : (1 - μ) * γ * (r₀ * p₀ t + r₁ * p₁ t) * (1 - x t 0 - x t 1) ≤ H₀ t := by
          refine (le_abs_self _).trans ?_
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hR_nn]
          dsimp only [H₀]
          gcongr
        have hlt : (1 - μ) * γ * (r₀ * p₀ t + r₁ * p₁ t) * (1 - x t 0 - x t 1) < L₀ :=
          habs_le.trans_lt ((hM₀ ⟨t, htIcc, rfl⟩).trans_lt
            (by dsimp only [L₀]; linarith [le_max_left M₀ 0]))
        rw [hzero] at hlt ⊢
        have h1 : 0 < (L₀ - (1 - μ) * γ * (r₀ * p₀ t + r₁ * p₁ t) * (1 - -w - x t 1)) * w :=
          mul_pos (sub_pos.mpr hlt) hw_pos
        have h2 : 0 < ε * w := mul_pos hε hw_pos
        rw [show (1 - μ) * γ * -w * (r₀ * p₀ t + r₁ * p₁ t) * (1 - -w - x t 1) -
            ε * -w + L₀ * w =
          (L₀ - (1 - μ) * γ * (r₀ * p₀ t + r₁ * p₁ t) * (1 - -w - x t 1)) * w + ε * w by ring]
        exact add_pos h1 h2) 0
  obtain ⟨L, hL_pos, hLbnd⟩ : ∃ L : ℝ, 0 < L ∧ ∀ t ∈ Icc 0 b,
      |(1 - γ) * (r₀ + r₁) * (1 - x t 0 - x t 1)| < L ∧
        k₁ * (1 - x t 2 - x t 3) < L := by
    let H : ℝ → ℝ := fun t ↦ |(1 - γ) * (r₀ + r₁) * (1 - x t 0 - x t 1)| +
      |k₁ * (1 - x t 2 - x t 3)|
    have hH_cont : ContinuousOn H (Icc 0 b) :=
      ((continuousOn_const.mul ((continuousOn_const.sub (hx_cont 0)).sub (hx_cont 1))).abs).add
        ((continuousOn_const.mul ((continuousOn_const.sub (hx_cont 2)).sub (hx_cont 3))).abs)
    obtain ⟨L₀, hL₀⟩ := isCompact_Icc.bddAbove_image hH_cont
    refine ⟨max L₀ 0 + 1, by positivity, fun t ht ↦ ?_⟩
    have hle : H t ≤ max L₀ 0 := (hL₀ ⟨t, ht, rfl⟩).trans (le_max_left L₀ 0)
    exact ⟨by dsimp only [H] at hle; linarith [abs_nonneg (k₁ * (1 - x t 2 - x t 3))], by
      dsimp only [H] at hle
      linarith [abs_nonneg ((1 - γ) * (r₀ + r₁) * (1 - x t 0 - x t 1)),
        le_abs_self (k₁ * (1 - x t 2 - x t 3))]⟩
  let g : Fin 3 → ℝ → ℝ | 0 => fun t ↦ x t 1 | 1 => fun t ↦ x t 2 | 2 => fun t ↦ x t 3
  let g' : Fin 3 → ℝ → ℝ
    | 0 => fun t ↦ fullModelRHS r₀ r₁ μ γ k₀ k₁ ε εₚ (x t) (p₀ t) (p₁ t) 1
    | 1 => fun t ↦ fullModelRHS r₀ r₁ μ γ k₀ k₁ ε εₚ (x t) (p₀ t) (p₁ t) 2
    | 2 => fun t ↦ fullModelRHS r₀ r₁ μ γ k₀ k₁ ε εₚ (x t) (p₀ t) (p₁ t) 3
  have hpos3 := forall_nonneg_on_Icc_of_exp_barrier_Icc b L hb g g'
    (fun i ↦ by fin_cases i <;> [exact hx_cont 1; exact hx_cont 2; exact hx_cont 3])
    (fun i t ht ↦ by
      fin_cases i
      · exact hsol_oo t ht 1
      · exact hsol_oo t ht 2
      · exact hsol_oo t ht 3)
    (fun i ↦ by fin_cases i <;> dsimp only [g] <;> linarith [hx0_mem.2.1, hx0_mem.2.2])
    (fun i t ht w hw_pos hall hzero ↦ by
      have htIcc := Ioo_subset_Icc_self ht; have hx0t := hx0_nn t htIcc
      have h1Xt : 0 ≤ 1 - x t 0 - x t 1 := by linarith [hX_le t htIcc]
      have h1Pt : 0 ≤ 1 - x t 2 - x t 3 := by linarith [hP_le t htIcc]
      have hR_nn : 0 ≤ r₀ * p₀ t + r₁ * p₁ t := by
        have := (hp₀ t htIcc).1; have := (hp₁ t htIcc).1; positivity
      have hR_le : r₀ * p₀ t + r₁ * p₁ t ≤ r₀ + r₁ := by
        nlinarith [(hp₀ t htIcc).2, (hp₁ t htIcc).2]
      fin_cases i
      · have hx1_eq : x t 1 = -w := hzero
        have h1 : 0 ≤ μ * γ * x t 0 * (r₀ * p₀ t + r₁ * p₁ t) * (1 - x t 0 - x t 1) := by positivity
        have habs_R : |(1 - γ) * (r₀ * p₀ t + r₁ * p₁ t) * (1 - x t 0 - x t 1)| ≤
            |(1 - γ) * (r₀ + r₁) * (1 - x t 0 - x t 1)| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hR_nn, abs_of_nonneg h1Xt,
            abs_mul, abs_mul, abs_of_nonneg (add_nonneg hr₀ hr₁), abs_of_nonneg h1Xt]
          gcongr
        have ht2 : -(|(1 - γ) * (r₀ + r₁) * (1 - x t 0 - x t 1)| * w) ≤
            (1 - γ) * (-w) * (r₀ * p₀ t + r₁ * p₁ t) * (1 - x t 0 - x t 1) := by
          have hmul := neg_le_neg
            (mul_le_mul_of_nonneg_right ((le_abs_self _).trans habs_R) hw_pos.le)
          convert hmul using 1; ring
        have hL' := mul_lt_mul_of_pos_right (hLbnd t htIcc).1 hw_pos
        dsimp only [g']; simp only [fullModelRHS_one]
        rw [show (μ * γ * x t 0 + (1 - γ) * x t 1) * (r₀ * p₀ t + r₁ * p₁ t) *
              (1 - x t 0 - x t 1) - ε * x t 1 =
            μ * γ * x t 0 * (r₀ * p₀ t + r₁ * p₁ t) * (1 - x t 0 - x t 1) +
              (1 - γ) * (-w) * (r₀ * p₀ t + r₁ * p₁ t) * (1 - x t 0 - x t 1) +
              ε * w by rw [hx1_eq]; ring]
        linarith [mul_pos hε hw_pos]
      · have hp0_eq : x t 2 = -w := hzero
        have h0 : 0 ≤ k₀ * x t 0 * (1 - x t 2 - x t 3) := by positivity
        have hLw : 0 < (εₚ + L) * w := mul_pos (add_pos hεp hL_pos) hw_pos
        dsimp only [g']; simp only [fullModelRHS_two]; rw [hp0_eq] at h0 ⊢; linarith
      · have hp1_eq : x t 3 = -w := hzero
        have ht1 : -(k₁ * (1 - x t 2 - x t 3) * w) ≤ k₁ * x t 1 * (1 - x t 2 - x t 3) := by
          convert mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hall 0 : -w ≤ x t 1) hk₁) h1Pt using 1; ring
        have hL' := mul_lt_mul_of_pos_right (hLbnd t htIcc).2 hw_pos
        dsimp only [g']; simp only [fullModelRHS_three]
        rw [show k₁ * x t 1 * (1 - x t 2 - x t 3) - εₚ * x t 3 =
          k₁ * x t 1 * (1 - x t 2 - x t 3) + εₚ * w by rw [hp1_eq]; ring]
        linarith [mul_pos hεp hw_pos])
  exact fun t ht ↦ (mem_fullDomain_iff _).mpr
    ⟨hx0_nn t ht, hpos3 0 t ht, hpos3 1 t ht, hpos3 2 t ht, hX_le t ht, hP_le t ht⟩

/-! ### Global forward existence and uniqueness on $[0, \infty)$ -/

/-- Global forward existence of a classical solution on $[0, \infty)$ in $\mathcal{D}$ for the
four-variable non-delayed quasispecies ODE system starting from any $\mathbf{x}_0 \in \mathcal{D}$.
-/
theorem exists_isFullODESolution_Ici_zero {r₀ r₁ μ γ k₀ k₁ ε εₚ : ℝ}
    (hr₀ : 0 ≤ r₀) (hr₁ : 0 ≤ r₁) (hk₀ : 0 ≤ k₀) (hk₁ : 0 ≤ k₁)
    (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hε : 0 < ε) (hεp : 0 < εₚ)
    {x₀ : Fin 4 → ℝ} (hx₀ : x₀ ∈ fullDomain) :
    ∃ x : ℝ → Fin 4 → ℝ, (∀ t ≤ 0, x t = x₀) ∧
      IsFullODESolution r₀ r₁ μ γ k₀ k₁ ε εₚ x (Ici 0) ∧
      ∀ t ≥ 0, x t ∈ fullDomain := by
  classical
  let L := fullModelBallNormBound r₀ r₁ μ γ k₀ k₁ ε εₚ 2
  let K := fullModelBallLipConst r₀ r₁ μ γ k₀ k₁ ε εₚ 2
  have hL : (0 : ℝ) < L := fullModelBallNormBound_pos r₀ r₁ μ γ k₀ k₁ ε εₚ 2
  let δ : ℝ := 1 / (L : ℝ)
  have hδ : 0 < δ := div_pos zero_lt_one hL
  have hsub : ∀ y ∈ fullDomain, closedBall y (1 : ℝ≥0) ⊆ closedBall (0 : Fin 4 → ℝ) 2 :=
    fun y hy z hz ↦ by
      rw [mem_closedBall, dist_eq_norm] at hz
      have hzy : ‖z - y‖ ≤ 1 := by simpa using hz
      rw [mem_closedBall, dist_zero_right]
      calc ‖z‖ = ‖(z - y) + y‖ := by simp
        _ ≤ ‖z - y‖ + ‖y‖ := norm_add_le _ _
        _ ≤ 2 := by linarith [norm_le_one_of_mem_fullDomain hy]
  have hlocal : ∀ y ∈ fullDomain, ∃ α : ℝ → Fin 4 → ℝ, α 0 = y ∧
      IsFullODESolution r₀ r₁ μ γ k₀ k₁ ε εₚ α (Icc 0 δ) ∧
      ∀ s ∈ Icc 0 δ, α s ∈ fullDomain := by
    intro y hy
    have hpl : IsPicardLindelof (fun _ ↦ fullVectorField r₀ r₁ μ γ k₀ k₁ ε εₚ)
        (tmin := 0) (tmax := δ) ⟨0, ⟨le_rfl, hδ.le⟩⟩ y 1 0 L K := by
      refine IsPicardLindelof.of_time_independent
        (fun z hz ↦ fullVectorField_norm_le_on_ball r₀ r₁ μ γ k₀ k₁ ε εₚ zero_le_two
          (hsub y hy hz))
        ((fullVectorField_lipschitzOnWith_ball r₀ r₁ μ γ k₀ k₁ ε εₚ zero_le_two).mono
          (hsub y hy)) ?_
      simp only [NNReal.coe_one, NNReal.coe_zero, sub_zero, sub_self, δ]
      rw [max_eq_left hδ.le, mul_one_div_cancel hL.ne']
    obtain ⟨α, hα0, hα_deriv⟩ := hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
    have hα_sol : IsFullODESolution r₀ r₁ μ γ k₀ k₁ ε εₚ α (Icc 0 δ) :=
      (isFullODESolution_def _ _ _ _ _ _ _ _ _ _).mpr fun t ht i ↦
        hasDerivWithinAt_fin4_iff.mp (hα_deriv t ht) i
    exact ⟨α, hα0, hα_sol, mem_fullDomain_of_isFullODESolution_Icc hδ.le hr₀ hr₁ hk₀ hk₁
      hμ0 hμ1 hγ0 hγ1 hε hεp (hα0 ▸ hy) hα_sol⟩
  let step : (Fin 4 → ℝ) → ℝ → Fin 4 → ℝ := fun y ↦
    if hy : y ∈ fullDomain then Classical.choose (hlocal y hy) else fun _ ↦ y
  have hstep_zero : ∀ {y}, y ∈ fullDomain → step y 0 = y := fun {y} hy ↦ by
    dsimp [step]; rw [dite_eq_left hy]; exact (Classical.choose_spec (hlocal y hy)).1
  have hstep_sol : ∀ {y}, y ∈ fullDomain →
      IsFullODESolution r₀ r₁ μ γ k₀ k₁ ε εₚ (step y) (Icc 0 δ) := fun {y} hy ↦ by
    dsimp [step]; rw [dite_eq_left hy]; exact (Classical.choose_spec (hlocal y hy)).2.1
  have hstep_dom : ∀ {y}, y ∈ fullDomain → ∀ s ∈ Icc 0 δ, step y s ∈ fullDomain := fun {y} hy ↦ by
    dsimp [step]; rw [dite_eq_left hy]; exact (Classical.choose_spec (hlocal y hy)).2.2
  let ySeq : ℕ → Fin 4 → ℝ := Nat.rec x₀ (fun _ prev ↦ step prev δ)
  have hySeq_dom : ∀ n : ℕ, ySeq n ∈ fullDomain := by
    intro n; induction n with
    | zero => exact hx₀
    | succ n ih => exact hstep_dom ih δ ⟨hδ.le, le_rfl⟩
  let x : ℝ → Fin 4 → ℝ := fun t ↦
    if t ≤ 0 then x₀ else step (ySeq ⌊t / δ⌋₊) (t - (⌊t / δ⌋₊ : ℝ) * δ)
  have hx_le_zero : ∀ t ≤ 0, x t = x₀ := fun t ht ↦ ite_eq_left ht
  have hx_step_eq : ∀ (n : ℕ) {t : ℝ}, (n : ℝ) * δ ≤ t → t ≤ ((n + 1 : ℕ) : ℝ) * δ →
      x t = step (ySeq n) (t - (n : ℝ) * δ) := by
    intro n t hlo hhi
    rcases eq_or_lt_of_le hlo with rfl | hgt
    · rw [sub_self, hstep_zero (hySeq_dom n)]
      rcases n with _ | m
      · simp [x, ySeq]
      · have hpos : 0 < ((m + 1 : ℕ) : ℝ) * δ := mul_pos (Nat.cast_pos.mpr (Nat.succ_pos m)) hδ
        have hfl : ⌊(((m + 1 : ℕ) : ℝ) * δ) / δ⌋₊ = m + 1 := by
          rw [mul_div_cancel_right₀ _ hδ.ne', Nat.floor_natCast]
        simp only [x, not_le_of_gt hpos, ↓reduceIte, hfl, sub_self, hstep_zero (hySeq_dom (m + 1))]
    · have ht_pos : 0 < t := lt_of_le_of_lt (mul_nonneg (Nat.cast_nonneg n) hδ.le) hgt
      rcases eq_or_lt_of_le hhi with rfl | hlt
      · have hpos : 0 < ((n + 1 : ℕ) : ℝ) * δ := mul_pos (Nat.cast_pos.mpr (Nat.succ_pos n)) hδ
        have hfl : ⌊(((n + 1 : ℕ) : ℝ) * δ) / δ⌋₊ = n + 1 := by
          rw [mul_div_cancel_right₀ _ hδ.ne', Nat.floor_natCast]
        have hsub_eq : ((n + 1 : ℕ) : ℝ) * δ - (n : ℝ) * δ = δ := by push_cast; ring
        simp only [x, not_le_of_gt hpos, ↓reduceIte, hfl, sub_self, hstep_zero (hySeq_dom (n + 1)),
          hsub_eq]
        rfl
      · have hfl : ⌊t / δ⌋₊ = n := by
          rw [Nat.floor_eq_iff (div_nonneg ht_pos.le hδ.le)]
          refine ⟨(le_div_iff₀ hδ).mpr hgt.le, (div_lt_iff₀ hδ).mpr ?_⟩
          simpa [Nat.cast_add, Nat.cast_one] using hlt
        simp only [x, not_le_of_gt ht_pos, ↓reduceIte, hfl]
  have hx_dom : ∀ t ≥ 0, x t ∈ fullDomain := by
    intro t ht
    let n : ℕ := ⌊t / δ⌋₊
    have hn_le : (n : ℝ) * δ ≤ t := (le_div_iff₀ hδ).mp (Nat.floor_le (div_nonneg ht hδ.le))
    have hn_lt : t < ((n + 1 : ℕ) : ℝ) * δ := by
      simpa [Nat.cast_add, Nat.cast_one] using
        (div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one (t / δ))
    rw [hx_step_eq n hn_le hn_lt.le]
    exact hstep_dom (hySeq_dom n) _ ⟨sub_nonneg.mpr hn_le, by push_cast at hn_lt; linarith⟩
  have hpiece_deriv : ∀ (n : ℕ) {t : ℝ}, (n : ℝ) * δ ≤ t → t ≤ ((n + 1 : ℕ) : ℝ) * δ →
      ∀ i : Fin 4, HasDerivWithinAt (fun s ↦ x s i)
        (fullVectorField r₀ r₁ μ γ k₀ k₁ ε εₚ (x t) i)
        (Icc ((n : ℝ) * δ) (((n + 1 : ℕ) : ℝ) * δ)) t := by
    intro n t hlo hhi i
    have hs_mem : t - (n : ℝ) * δ ∈ Icc 0 δ :=
      ⟨sub_nonneg.mpr hlo, by push_cast at hhi; linarith⟩
    have hd1 := ((isFullODESolution_def _ _ _ _ _ _ _ _ _ _).mp
      (hstep_sol (hySeq_dom n)) (t - (n : ℝ) * δ) hs_mem i).comp t
      ((hasDerivAt_id t).sub_const ((n : ℝ) * δ)).hasDerivWithinAt
      (fun s (hs : s ∈ Icc ((n : ℝ) * δ) (((n + 1 : ℕ) : ℝ) * δ)) ↦
        ⟨sub_nonneg.mpr hs.1, by have h2 := hs.2; simp only [id_eq]; push_cast at h2; linarith⟩)
    simp only [Function.comp_def, id_eq, mul_one] at hd1
    have hcongr : EqOn (fun s ↦ step (ySeq n) (s - (n : ℝ) * δ) i) (fun s ↦ x s i)
        (Icc ((n : ℝ) * δ) (((n + 1 : ℕ) : ℝ) * δ)) := fun s hs ↦
      congrFun (hx_step_eq n hs.1 hs.2).symm i
    have hval : step (ySeq n) (t - (n : ℝ) * δ) = x t := (hx_step_eq n hlo hhi).symm
    rw [hval] at hd1
    exact hd1.congr hcongr.symm (congrFun hval i).symm
  refine ⟨x, hx_le_zero, (isFullODESolution_def _ _ _ _ _ _ _ _ _ _).mpr fun t ht i ↦ ?_, hx_dom⟩
  have hn_le : ((⌊t / δ⌋₊ : ℕ) : ℝ) * δ ≤ t :=
    (le_div_iff₀ hδ).mp (Nat.floor_le (div_nonneg ht hδ.le))
  have hn_lt : t < ((⌊t / δ⌋₊ + 1 : ℕ) : ℝ) * δ := by
    simpa [Nat.cast_add, Nat.cast_one] using
      (div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one (t / δ))
  have hdR := hpiece_deriv ⌊t / δ⌋₊ hn_le hn_lt.le i
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · have hn0 : ⌊(0 : ℝ) / δ⌋₊ = 0 := by simp
    have hd_Ici : HasDerivWithinAt (fun s ↦ x s i)
        (fullVectorField r₀ r₁ μ γ k₀ k₁ ε εₚ (x 0) i) (Ici 0) 0 :=
      hdR.mono_of_mem_nhdsWithin (by
        have hmem : Iio (((⌊(0 : ℝ) / δ⌋₊ + 1 : ℕ) : ℝ) * δ) ∈ 𝓝 (0 : ℝ) :=
          Iio_mem_nhds (by push_cast; positivity)
        exact Filter.mem_of_superset (Filter.inter_mem self_mem_nhdsWithin
          (nhdsWithin_le_nhds hmem)) fun s (hs : s ∈ Ici 0 ∩ Iio _) ↦
            ⟨by simpa [hn0] using hs.1, hs.2.le⟩)
    exact hd_Ici
  · rcases eq_or_lt_of_le hn_le with heq_node | hgt_node
    · rcases hfl_eq : ⌊t / δ⌋₊ with _ | m
      · rw [hfl_eq, Nat.cast_zero, zero_mul] at heq_node; linarith
      · rw [hfl_eq] at heq_node hn_lt hdR
        have heq_node' : ((m + 1 : ℕ) : ℝ) * δ = t := heq_node
        have hnode_le : (m : ℝ) * δ ≤ ((m + 1 : ℕ) : ℝ) * δ := by push_cast; linarith [hδ.le]
        have hdL := hpiece_deriv m (hnode_le.trans_eq heq_node') heq_node'.symm.le i
        have hdL_Iic : HasDerivWithinAt (fun s ↦ x s i)
            (fullVectorField r₀ r₁ μ γ k₀ k₁ ε εₚ (x t) i) (Iic t) t :=
          hdL.mono_of_mem_nhdsWithin (by
            have hmem : Ioi ((m : ℝ) * δ) ∈ 𝓝 t :=
              Ioi_mem_nhds (by push_cast at heq_node; linarith)
            exact Filter.mem_of_superset (Filter.inter_mem self_mem_nhdsWithin
              (nhdsWithin_le_nhds hmem)) fun s (hs : s ∈ Iic t ∩ Ioi _) ↦
                ⟨hs.2.le, heq_node ▸ hs.1⟩)
        have hdR_Ici : HasDerivWithinAt (fun s ↦ x s i)
            (fullVectorField r₀ r₁ μ γ k₀ k₁ ε εₚ (x t) i) (Ici t) t :=
          hdR.mono_of_mem_nhdsWithin (by
            have hmem : Iio (((m + 1 + 1 : ℕ) : ℝ) * δ) ∈ 𝓝 t := Iio_mem_nhds hn_lt
            exact Filter.mem_of_superset (Filter.inter_mem self_mem_nhdsWithin
              (nhdsWithin_le_nhds hmem)) fun s (hs : s ∈ Ici t ∩ Iio _) ↦
                ⟨heq_node.le.trans hs.1, hs.2.le⟩)
        have hfull : HasDerivAt (fun s ↦ x s i)
            (fullVectorField r₀ r₁ μ γ k₀ k₁ ε εₚ (x t) i) t := by
          have hu := hdL_Iic.union hdR_Ici
          rwa [Iic_union_Ici, hasDerivWithinAt_univ] at hu
        exact hfull.hasDerivWithinAt
    · have hfull : HasDerivAt (fun s ↦ x s i)
          (fullVectorField r₀ r₁ μ γ k₀ k₁ ε εₚ (x t) i) t :=
        hdR.hasDerivAt (Icc_mem_nhds hgt_node hn_lt)
      exact hfull.hasDerivWithinAt

/-- Global forward uniqueness on $[0, \infty)$ for solutions of the four-variable non-delayed
quasispecies ODE system starting from the same initial state in $\mathcal{D}$. -/
theorem eqOn_of_isFullODESolution_Ici_zero {r₀ r₁ μ γ k₀ k₁ ε εₚ : ℝ}
    {x y : ℝ → Fin 4 → ℝ}
    (hx : IsFullODESolution r₀ r₁ μ γ k₀ k₁ ε εₚ x (Ici 0))
    (hy : IsFullODESolution r₀ r₁ μ γ k₀ k₁ ε εₚ y (Ici 0))
    (heq : x 0 = y 0) : EqOn x y (Ici 0) := fun _ ht ↦
  eqOn_of_isFullODESolution_Icc ⟨le_rfl, ht⟩
    ((isFullODESolution_def _ _ _ _ _ _ _ _ _ _).mpr fun s hs i ↦
      ((isFullODESolution_def _ _ _ _ _ _ _ _ _ _).mp hx s hs.1 i).mono Icc_subset_Ici_self)
    ((isFullODESolution_def _ _ _ _ _ _ _ _ _ _).mpr fun s hs i ↦
      ((isFullODESolution_def _ _ _ _ _ _ _ _ _ _).mp hy s hs.1 i).mono Icc_subset_Ici_self)
    heq ⟨ht, le_rfl⟩

/-- Global forward existence and uniqueness on $[0, \infty)$ (with constant extension for $t \le 0$)
for the four-variable non-delayed quasispecies ODE system from any $\mathbf{x}_0 \in \mathcal{D}$.
-/
theorem existsUnique_isFullODESolution_Ici_zero {r₀ r₁ μ γ k₀ k₁ ε εₚ : ℝ}
    (hr₀ : 0 ≤ r₀) (hr₁ : 0 ≤ r₁) (hk₀ : 0 ≤ k₀) (hk₁ : 0 ≤ k₁)
    (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hε : 0 < ε) (hεp : 0 < εₚ)
    {x₀ : Fin 4 → ℝ} (hx₀ : x₀ ∈ fullDomain) :
    ∃! x : ℝ → Fin 4 → ℝ, (∀ t ≤ 0, x t = x₀) ∧
      IsFullODESolution r₀ r₁ μ γ k₀ k₁ ε εₚ x (Ici 0) ∧
      ∀ t ≥ 0, x t ∈ fullDomain := by
  obtain ⟨x, hx_neg, hx_sol, hx_dom⟩ := exists_isFullODESolution_Ici_zero
    hr₀ hr₁ hk₀ hk₁ hμ0 hμ1 hγ0 hγ1 hε hεp hx₀
  refine ⟨x, ⟨hx_neg, hx_sol, hx_dom⟩, fun y ⟨hy_neg, hy_sol, _⟩ ↦ funext fun t ↦ ?_⟩
  rcases le_total t 0 with ht | ht
  · rw [hy_neg t ht, hx_neg t ht]
  · exact eqOn_of_isFullODESolution_Ici_zero hy_sol hx_sol
      ((hy_neg 0 le_rfl).trans (hx_neg 0 le_rfl).symm) ht

/-- Global forward existence of a classical solution on $[0, \infty)$ in $\tilde{\mathcal{D}}$ for
the three-variable non-delayed complementation ODE system starting from any
$\mathbf{x}_0 \in \tilde{\mathcal{D}}$. -/
theorem exists_isCompODESolution_Ici_zero {r₀ μ γ k₀ ε εₚ : ℝ}
    (hr₀ : 0 ≤ r₀) (hk₀ : 0 ≤ k₀) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hε : 0 < ε) (hεp : 0 < εₚ)
    {x₀ : Fin 3 → ℝ} (hx₀ : x₀ ∈ compDomain) :
    ∃ x : ℝ → Fin 3 → ℝ, (∀ t ≤ 0, x t = x₀) ∧
      IsCompODESolution r₀ μ γ k₀ ε εₚ x (Ici 0) ∧
      ∀ t ≥ 0, x t ∈ compDomain := by
  obtain ⟨X, hX_neg, hX_sol, hX_dom⟩ := exists_isFullODESolution_Ici_zero
    hr₀ zero_le_one hk₀ le_rfl hμ0 hμ1 hγ0 hγ1 hε hεp
    ((embedCompToFull_mem_fullDomain_iff x₀).mpr hx₀)
  let x : ℝ → Fin 3 → ℝ := fun t ↦ mkState3 (X t 0) (X t 1) (X t 2)
  have hX3 : ∀ t : ℝ, X t 3 = 0 := fun t ↦ by
    rcases le_total t 0 with ht | ht
    · simp [hX_neg t ht]
    · have hX_cont : ContinuousOn (fun s ↦ X s 3) (Icc 0 t) := fun s hs ↦
        (((isFullODESolution_def _ _ _ _ _ _ _ _ _ _).mp hX_sol s hs.1 3).mono
          Icc_subset_Ici_self).continuousWithinAt
      have hX_der : ∀ s ∈ Ico 0 t,
          HasDerivWithinAt (fun u ↦ X u 3) (-εₚ * X s 3) (Ici s) s := fun s hs ↦ by
        have h := ((isFullODESolution_def _ _ _ _ _ _ _ _ _ _).mp hX_sol s hs.1 3).mono
          (Ici_subset_Ici.mpr hs.1)
        simpa [fullVectorField_three, neg_mul] using h
      have h_zero_der : ∀ s ∈ Ico 0 t,
          HasDerivWithinAt (fun _ : ℝ ↦ (0 : ℝ)) (-εₚ * (0 : ℝ)) (Ici s) s := fun s _ ↦ by
        simpa using hasDerivWithinAt_const s (Ici s) (0 : ℝ)
      have hlip_lin : LipschitzOnWith ⟨|εₚ|, abs_nonneg _⟩ (fun z : ℝ ↦ -εₚ * z) univ :=
        LipschitzOnWith.of_dist_le_mul fun a _ b _ ↦ by
          rw [Real.dist_eq, Real.dist_eq, show -εₚ * a - -εₚ * b = -εₚ * (a - b) by ring, abs_mul,
            abs_neg]; rfl
      exact ODE_solution_unique_of_mem_Icc_right (fun _ _ ↦ hlip_lin) hX_cont hX_der
        (fun _ _ ↦ trivial) continuousOn_const h_zero_der (fun _ _ ↦ trivial)
        (by simp [hX_neg 0 le_rfl]) ⟨ht, le_rfl⟩
  have h_embed : ∀ t : ℝ, embedCompToFull (x t) = X t := fun t ↦
    ext_state4 ((embedCompToFull_zero _).trans (mkState3_zero _ _ _))
      ((embedCompToFull_one _).trans (mkState3_one _ _ _))
      ((embedCompToFull_two _).trans (mkState3_two _ _ _))
      ((embedCompToFull_three _).trans (hX3 t).symm)
  refine ⟨x, fun t ht ↦ embedCompToFull_injective (by rw [h_embed t, hX_neg t ht]),
    (isCompODESolution_iff_embedCompToFull r₀ 1 μ γ k₀ ε εₚ x (Ici 0)).mpr ?_,
    fun t ht ↦ (embedCompToFull_mem_fullDomain_iff (x t)).mp (by rw [h_embed t]; exact hX_dom t ht)⟩
  simpa only [h_embed] using hX_sol

/-- Global forward uniqueness on $[0, \infty)$ for solutions of the three-variable non-delayed
complementation ODE system starting from the same initial state in $\tilde{\mathcal{D}}$. -/
theorem eqOn_of_isCompODESolution_Ici_zero {r₀ μ γ k₀ ε εₚ : ℝ}
    {x y : ℝ → Fin 3 → ℝ}
    (hx : IsCompODESolution r₀ μ γ k₀ ε εₚ x (Ici 0))
    (hy : IsCompODESolution r₀ μ γ k₀ ε εₚ y (Ici 0))
    (heq : x 0 = y 0) : EqOn x y (Ici 0) := fun _ ht ↦
  embedCompToFull_injective <|
    eqOn_of_isFullODESolution_Ici_zero
      ((isCompODESolution_iff_embedCompToFull r₀ 1 μ γ k₀ ε εₚ x (Ici 0)).mp hx)
      ((isCompODESolution_iff_embedCompToFull r₀ 1 μ γ k₀ ε εₚ y (Ici 0)).mp hy)
      (congrArg embedCompToFull heq) ht

/-- Global forward existence and uniqueness on $[0, \infty)$ (with constant extension for $t \le 0$)
for the three-variable non-delayed complementation ODE system from any
$\mathbf{x}_0 \in \tilde{\mathcal{D}}$. -/
theorem existsUnique_isCompODESolution_Ici_zero {r₀ μ γ k₀ ε εₚ : ℝ}
    (hr₀ : 0 ≤ r₀) (hk₀ : 0 ≤ k₀) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hε : 0 < ε) (hεp : 0 < εₚ)
    {x₀ : Fin 3 → ℝ} (hx₀ : x₀ ∈ compDomain) :
    ∃! x : ℝ → Fin 3 → ℝ, (∀ t ≤ 0, x t = x₀) ∧
      IsCompODESolution r₀ μ γ k₀ ε εₚ x (Ici 0) ∧
      ∀ t ≥ 0, x t ∈ compDomain := by
  obtain ⟨x, hx_neg, hx_sol, hx_dom⟩ := exists_isCompODESolution_Ici_zero
    hr₀ hk₀ hμ0 hμ1 hγ0 hγ1 hε hεp hx₀
  refine ⟨x, ⟨hx_neg, hx_sol, hx_dom⟩, fun y ⟨hy_neg, hy_sol, _⟩ ↦ funext fun t ↦ ?_⟩
  rcases le_total t 0 with ht | ht
  · rw [hy_neg t ht, hx_neg t ht]
  · exact eqOn_of_isCompODESolution_Ici_zero hy_sol hx_sol
      ((hy_neg 0 le_rfl).trans (hx_neg 0 le_rfl).symm) ht

end Papers.arxiv_2609_13310

end
