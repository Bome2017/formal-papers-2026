module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Zaupa, Mikael Johansson, "An
   Adaptive Multi-Parameter ADMM Algorithm for Embedded MPC", arXiv:2609.12992 (v1),
   https://arxiv.org/abs/2609.12992. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Sign
public import Papers.arxiv_2609_12992.MpcSplitting

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Adaptive Multi-Parameter Penalty Update and Post-Identification Dynamics

This module formalizes Section II.C, Section III.A, the post-identification regime results
(Definition 1, Assumption 1, Proposition 1, Proposition 2, and the time-varying clipping remark),
and the full-sequence sparse-condensed ADMM equivalence remark of Section III.B from
`arXiv:2609.12992v1`:

1. **Classical Adaptive ADMM Rules (Section II.C, Eqs. `(8)`–`(10)`)**: Dead-band residual
   balancing (`\label{eq:rb}`), square-root residual balancing (`\label{eq:rb_sqrt}`), and
   multi-block SRA penalty adaptation (`\label{eq:sra}`).
2. **Proposed Multi-Parameter Penalty Update (Section III.A, Eqs. `(11)`–`(15)`)**:
   - Per-constraint square-root residual balancing (`\label{eq:multiparameter_rb}`) and proof of
     its exact identity with the square root of the per-constraint SRA update when $G = I$.
   - Naive general-$G$ multi-parameter update (`\label{eq:update_rule_naive}`).
   - Safeguarded ratio $\phi_i^{(k+1)}$ and basic candidate $\hat{\rho}_i^{(k+1)}$ (Eq. `(12)`).
   - Active-set-aware intermediate correction $\tilde{\rho}_i^{(k+1)}$ (`\label{eq:rho_tilde}`).
   - Clipped log-domain under-relaxed penalty update $\rho_i^{(k+1)}$ (`\label{eq:update_rule}`),
     unclipped theoretical specialization ($\underline{\rho} = 0, \overline{\rho} = +\infty$), and
     strict positivity preservation (`rho_pos_of_init_pos`, line 216).
3. **Post-Identification Active-Set Structure and Penalty Dynamics (Section III.B)**:
   - **Definition 1**: Primal-dual solution `IsBoxAdmmSolution` of Problem `(5)` with $G = I$
     (derived from canonical `ADMM.IsAdmmSaddlePoint` in `isBoxAdmmSolution_of_isAdmmSaddlePoint`),
     active constraint predicate `IsActiveConstraint` ($y_i^\star \neq 0$, set $\mathbb{A}$), and
     inactive constraint predicate `IsInactiveConstraint` ($y_i^\star = 0$, set $\mathbb{I}$).
   - **Assumption 1 (`\label{assumption:1}`)**: Post-identification sign regime
     $\mathrm{sign}(y_i^{(k)}) = \mathrm{sign}(y_i^\star)$ for all $k \ge \bar{K}$,
     using `Real.sign` ($\mathrm{sign}(0) = 0$).
   - **Proposition 1 (`\label{prop:assumption_1}`)**: For all $k > \bar{K}$,
     $z_{\mathbb{A}}^{(k)} = z_{\mathbb{A}}^\star$ and
     $z_{\mathbb{I}}^{(k)} = w_{\mathbb{I}}^{(k)}$.
   - **Proposition 2 (`\label{prop:rho_dynamics}`)**: Under Assumption 1 and Eq. `(15)` with
     $\underline{\rho} = 0, \overline{\rho} = +\infty, \epsilon = 0$, the penalty updates satisfy
     $\rho_i^{(k+1)} \ge \beta \rho_i^{(k)}$ for $i \in \mathbb{A}$ ($\beta = \mu_2^\alpha > 1$)
     and $\rho_i^{(k+1)} \le \gamma \rho_i^{(k)}$ for $i \in \mathbb{I}$
     ($\gamma = \mu_1^\alpha \in (0, 1)$).
   - **Time-Varying Clipping Law (Section III.B, Eq. `(31)`)**: Evolving bounds
     $\underline{\rho}^{(k+1)} = \lambda_1 \underline{\rho}^{(k)}$ and
     $\overline{\rho}^{(k+1)} = \lambda_2 \overline{\rho}^{(k)}$ ($\lambda_1 \in (0, 1),
     \lambda_2 > 1$) preserve both interval containment and the geometric growth/decay dynamics of
     Proposition 2.
   - **Full-Sequence Condensed-Sparse Equivalence (Section III.B, lines 576–582)**: Induction over
     all $k \in \mathbb{N}$ proving equality of $y^{(k)}$, $\rho^{(k)}$, $r_p^{(k)}$, and
     $z^{(k+1)} - z^{(k)}$ (plus $r_{d,d}^{(k+1)} = F^\top r_{d,s}^{(k+1)}$).

## Main declarations

- `Papers.«arxiv-2609.12992».deadBandResidualBalancing`,
  `Papers.«arxiv-2609.12992».sqrtResidualBalancing`,
  `Papers.«arxiv-2609.12992».multiBlockSraUpdate`.
- `Papers.«arxiv-2609.12992».perConstraintSqrtRb`,
  `Papers.«arxiv-2609.12992».perConstraintSra`,
  `Papers.«arxiv-2609.12992».perConstraintSqrtRb_eq_sqrt_perConstraintSra`,
  `Papers.«arxiv-2609.12992».naiveMultiparamUpdate`,
  `Papers.«arxiv-2609.12992».safeguardedRatio`,
  `Papers.«arxiv-2609.12992».rhoHatUpdate`,
  `Papers.«arxiv-2609.12992».rhoTildeCoord`, `Papers.«arxiv-2609.12992».rhoTildeUpdate`,
  `Papers.«arxiv-2609.12992».ampAdmmRhoCoord`, `Papers.«arxiv-2609.12992».ampAdmmRhoUpdate`,
  `Papers.«arxiv-2609.12992».ampAdmmRhoCoordUnclipped`,
  `Papers.«arxiv-2609.12992».ampAdmmRhoUpdateUnclipped`,
  `Papers.«arxiv-2609.12992».ampAdmmRhoUpdateUnclipped_pos`,
  `Papers.«arxiv-2609.12992».rho_pos_of_init_pos`.
- `Papers.«arxiv-2609.12992».IsBoxAdmmSolution`,
  `Papers.«arxiv-2609.12992».isBoxAdmmSolution_of_isAdmmSaddlePoint`,
  `Papers.«arxiv-2609.12992».IsActiveConstraint`,
  `Papers.«arxiv-2609.12992».IsInactiveConstraint`,
  `Papers.«arxiv-2609.12992».activeSet`, `Papers.«arxiv-2609.12992».inactiveSet`,
  `Papers.«arxiv-2609.12992».InPostIdentificationRegime`.
- `Papers.«arxiv-2609.12992».prop_assumption_1_active`,
  `Papers.«arxiv-2609.12992».prop_assumption_1_inactive`,
  `Papers.«arxiv-2609.12992».prop_assumption_1`.
- `Papers.«arxiv-2609.12992».prop_rho_dynamics_active`,
  `Papers.«arxiv-2609.12992».prop_rho_dynamics_inactive`,
  `Papers.«arxiv-2609.12992».prop_rho_dynamics`,
  `Papers.«arxiv-2609.12992».rho_active_ge_pow_mul`,
  `Papers.«arxiv-2609.12992».rho_inactive_le_pow_mul`,
  `Papers.«arxiv-2609.12992».timeVarying_clipping_preserves_rho_dynamics`,
  `Papers.«arxiv-2609.12992».sparse_condensed_admm_seq_equiv`.

## Source correspondence

- `main.tex`, lines 161–190 (`\label{eq:rb}`, `\label{eq:rb_sqrt}`,
  `\label{eq:sra}`): `deadBandResidualBalancing`, `sqrtResidualBalancing`, `multiBlockSraUpdate`.
- `main.tex`, lines 191–244 (`\label{eq:multiparameter_rb}`,
  `\label{eq:update_rule_naive}`, Eq. `(12)`, `\label{eq:rho_tilde}`, `\label{eq:update_rule}`):
  `perConstraintSqrtRb`, `perConstraintSra`, `perConstraintSqrtRb_eq_sqrt_perConstraintSra`,
  `naiveMultiparamUpdate`, `safeguardedRatio`, `rhoHatUpdate`, `rhoTildeCoord`, `rhoTildeUpdate`,
  `ampAdmmRhoCoord`, `ampAdmmRhoUpdate`, `ampAdmmRhoCoordUnclipped`,
  `ampAdmmRhoUpdateUnclipped`, `ampAdmmRhoUpdateUnclipped_pos`, `rho_pos_of_init_pos`.
- `main.tex`, lines 321–333 (Definition 1 & `\label{assumption:1}`):
  `IsBoxAdmmSolution`, `isBoxAdmmSolution_of_isAdmmSaddlePoint`, `IsActiveConstraint`,
  `IsInactiveConstraint`, `activeSet`, `inactiveSet`, `InPostIdentificationRegime`.
- `main.tex`, lines 336–367 (`\label{prop:assumption_1}`):
  `prop_assumption_1_active`, `prop_assumption_1_inactive`, `prop_assumption_1`.
- `main.tex`, lines 370–394 (`\label{prop:rho_dynamics}`):
  `prop_rho_dynamics_active`, `prop_rho_dynamics_inactive`, `prop_rho_dynamics`,
  `rho_active_ge_pow_mul`, `rho_inactive_le_pow_mul`.
- `main.tex`, lines 576–591 (Section III.B remarks & Eq. `(31)`):
  `timeVaryingRhoMin`, `timeVaryingRhoMax`, `timeVarying_clipping_preserves_rho_dynamics`,
  `sparse_condensed_admm_seq_equiv`.
-/

@[expose] public section

namespace Papers.arxiv_2609_12992

open Matrix Set
open scoped Gradient InnerProductSpace

/-! ### Section II.C: Classical Adaptive ADMM Rules (`\label{eq:rb}`–`\label{eq:sra}`) -/

section ClassicalAdaptiveRules

/-- Dead-band residual balancing heuristic for a scalar penalty $\varrho^{(k+1)}$ in Eq. `(8)`
(`\label{eq:rb}`, lines 163–172) with parameters $\delta, \mu > 1$. -/
noncomputable def deadBandResidualBalancing (δ μ rpNorm rdNorm ϱ : ℝ) : ℝ :=
  if μ * rdNorm < rpNorm then δ * ϱ
  else if μ * rpNorm < rdNorm then ϱ / δ
  else ϱ

theorem deadBandResidualBalancing_def (δ μ rpNorm rdNorm ϱ : ℝ) :
    deadBandResidualBalancing δ μ rpNorm rdNorm ϱ =
      if μ * rdNorm < rpNorm then δ * ϱ
      else if μ * rpNorm < rdNorm then ϱ / δ
      else ϱ :=
  rfl

theorem deadBandResidualBalancing_of_primal_gt {δ μ rpNorm rdNorm ϱ : ℝ}
    (h : μ * rdNorm < rpNorm) :
    deadBandResidualBalancing δ μ rpNorm rdNorm ϱ = δ * ϱ := by
  simp [deadBandResidualBalancing_def, h]

theorem deadBandResidualBalancing_of_dual_gt {δ μ rpNorm rdNorm ϱ : ℝ}
    (h₁ : ¬(μ * rdNorm < rpNorm)) (h₂ : μ * rpNorm < rdNorm) :
    deadBandResidualBalancing δ μ rpNorm rdNorm ϱ = ϱ / δ := by
  simp [deadBandResidualBalancing_def, h₁, h₂]

theorem deadBandResidualBalancing_of_balanced {δ μ rpNorm rdNorm ϱ : ℝ}
    (h₁ : rpNorm ≤ μ * rdNorm) (h₂ : rdNorm ≤ μ * rpNorm) :
    deadBandResidualBalancing δ μ rpNorm rdNorm ϱ = ϱ := by
  simp [deadBandResidualBalancing_def, not_lt.mpr h₁, not_lt.mpr h₂]

theorem deadBandResidualBalancing_pos {δ μ rpNorm rdNorm ϱ : ℝ}
    (hδ : 0 < δ) (hϱ : 0 < ϱ) :
    0 < deadBandResidualBalancing δ μ rpNorm rdNorm ϱ := by
  rw [deadBandResidualBalancing_def]
  split_ifs
  · exact mul_pos hδ hϱ
  · exact div_pos hϱ hδ
  · exact hϱ

/-- Square-root residual balancing update $\varrho^{(k+1)} = \varrho^{(k)} \sqrt{\|r_p\| / \|r_d\|}$
in Eq. `(9)` (`\label{eq:rb_sqrt}`, lines 174–177). -/
noncomputable def sqrtResidualBalancing (rpNorm rdNorm ϱ : ℝ) : ℝ :=
  ϱ * Real.sqrt (rpNorm / rdNorm)

theorem sqrtResidualBalancing_def (rpNorm rdNorm ϱ : ℝ) :
    sqrtResidualBalancing rpNorm rdNorm ϱ = ϱ * Real.sqrt (rpNorm / rdNorm) :=
  rfl

/-- Multi-block SRA penalty adaptation $\rho_{\mathcal{I}_i}^{(k+1)} =
\|(y^{(k+1)} - y^{(k)})_{\mathcal{I}_i}\| / \|(z^{(k+1)} - z^{(k)})_{\mathcal{I}_i}\|$ in Eq. `(10)`
(`\label{eq:sra}`, lines 183–187). -/
noncomputable def multiBlockSraUpdate {m : Type*} (Iblock : Finset m)
    (yNext y zNext z : EuclideanSpace ℝ m) : ℝ :=
  Real.sqrt (∑ i ∈ Iblock, (yNext i - y i) ^ 2) /
    Real.sqrt (∑ i ∈ Iblock, (zNext i - z i) ^ 2)

theorem multiBlockSraUpdate_def {m : Type*} (Iblock : Finset m)
    (yNext y zNext z : EuclideanSpace ℝ m) :
    multiBlockSraUpdate Iblock yNext y zNext z =
      Real.sqrt (∑ i ∈ Iblock, (yNext i - y i) ^ 2) /
        Real.sqrt (∑ i ∈ Iblock, (zNext i - z i) ^ 2) :=
  rfl

end ClassicalAdaptiveRules

/-! ### Section III.A: Proposed Multi-Parameter Penalty Update
(`\label{eq:multiparameter_rb}`–`\label{eq:update_rule}`) -/

section MultiparameterUpdate

variable {n m : Type*}

/-- Per-constraint square-root residual balancing update
$\rho_i^{(k+1)} = \rho_i^{(k)} \sqrt{|r_p^{(k+1)}|_i / |r_d^{(k+1)}|_i}$ for box-constrained
problems in Eq. `(11)` (`\label{eq:multiparameter_rb}`, lines 195–200). -/
noncomputable def perConstraintSqrtRb (rp rd : EuclideanSpace ℝ m) (ρ : m → ℝ) (i : m) : ℝ :=
  ρ i * Real.sqrt (|rp i| / |rd i|)

theorem perConstraintSqrtRb_def (rp rd : EuclideanSpace ℝ m) (ρ : m → ℝ) (i : m) :
    perConstraintSqrtRb rp rd ρ i = ρ i * Real.sqrt (|rp i| / |rd i|) :=
  rfl

/-- Per-constraint SRA penalty ratio $|y^{(k+1)} - y^{(k)}|_i / |z^{(k+1)} - z^{(k)}|_i$
(Section III.A, lines 203–207). -/
noncomputable def perConstraintSra (yNext y zNext z : EuclideanSpace ℝ m) (i : m) : ℝ :=
  |yNext i - y i| / |zNext i - z i|

theorem perConstraintSra_def (yNext y zNext z : EuclideanSpace ℝ m) (i : m) :
    perConstraintSra yNext y zNext z i = |yNext i - y i| / |zNext i - z i| :=
  rfl

/-- **Section III.A SRA comparison identity** (lines 203–207): For $G = I$ and $\rho_i^{(k)} > 0$,
the per-constraint square-root residual-balancing update Eq. `(11)` equals the square root of the
per-constraint SRA update $\sqrt{|y^{(k+1)} - y^{(k)}|_i / |z^{(k+1)} - z^{(k)}|_i}$. -/
theorem perConstraintSqrtRb_eq_sqrt_perConstraintSra [Fintype m] [DecidableEq m]
    {ρ : m → ℝ} (hρ : ∀ i, 0 < ρ i)
    (wNext zNext z y : EuclideanSpace ℝ m) (i : m) :
    let rp := admmPrimalResidual (1 : Matrix m m ℝ) wNext zNext
    let rd := admmDualResidual (1 : Matrix m m ℝ) ρ zNext z
    let yNext := admmYUpdate (1 : Matrix m m ℝ) ρ wNext zNext y
    perConstraintSqrtRb rp rd ρ i = Real.sqrt (perConstraintSra yNext y zNext z i) := by
  intro rp rd yNext
  have hρ_pos : 0 < ρ i := hρ i
  have hρ_nn : 0 ≤ ρ i := hρ_pos.le
  have hrd_i : |rd i| = ρ i * |zNext i - z i| := by
    dsimp only [rd]
    rw [admmDualResidual_id, diagSmul_apply, PiLp.sub_apply, abs_mul, abs_of_pos hρ_pos]
  have hy_i : |yNext i - y i| = ρ i * |rp i| := by
    dsimp only [yNext, rp]
    rw [admmYUpdate_apply, add_sub_cancel_left, admmPrimalResidual_apply, abs_mul,
      abs_of_pos hρ_pos]
  rw [perConstraintSqrtRb_def, perConstraintSra_def, hrd_i, hy_i]
  have hne : ρ i ≠ 0 := hρ_pos.ne'
  calc
    ρ i * Real.sqrt (|rp i| / (ρ i * |zNext i - z i|)) =
        Real.sqrt ((ρ i) ^ 2) * Real.sqrt (|rp i| / (ρ i * |zNext i - z i|)) := by
      rw [Real.sqrt_sq hρ_nn]
    _ = Real.sqrt ((ρ i) ^ 2 * (|rp i| / (ρ i * |zNext i - z i|))) := by
      rw [← Real.sqrt_mul (sq_nonneg (ρ i))]
    _ = Real.sqrt (ρ i * |rp i| / |zNext i - z i|) := by
      congr 1
      field_simp [hne]

/-- Naive general-$G$ multi-parameter penalty update
$\rho_i^{(k+1)} = \rho_i^{(k)}
\sqrt{|G w^{(k+1)} - z^{(k+1)}|_i / |\rho^{(k)} (z^{(k+1)} - z^{(k)})|_i}$
in Eq. `(12)` (`\label{eq:update_rule_naive}`, lines 211–214). -/
noncomputable def naiveMultiparamUpdate [Fintype n] (G : Matrix m n ℝ)
    (wNext : EuclideanSpace ℝ n) (zNext z : EuclideanSpace ℝ m) (ρ : m → ℝ) (i : m) : ℝ :=
  ρ i * Real.sqrt (|admmPrimalResidual G wNext zNext i| / |diagSmul ρ (zNext - z) i|)

theorem naiveMultiparamUpdate_def [Fintype n] (G : Matrix m n ℝ)
    (wNext : EuclideanSpace ℝ n) (zNext z : EuclideanSpace ℝ m) (ρ : m → ℝ) (i : m) :
    naiveMultiparamUpdate G wNext zNext z ρ i =
      ρ i * Real.sqrt (|admmPrimalResidual G wNext zNext i| / |diagSmul ρ (zNext - z) i|) :=
  rfl

/-- Safeguarded residual ratio
$\phi_i^{(k+1)} = \frac{\max\{\eta, |G w^{(k+1)} - z^{(k+1)}|_i\}}
{\max\{\eta, |\rho^{(k)} (z^{(k+1)} - z^{(k)})|_i\}}$
in Eq. `(13a)` (lines 217–222). -/
noncomputable def safeguardedRatio [Fintype n] (G : Matrix m n ℝ) (η : ℝ)
    (wNext : EuclideanSpace ℝ n) (zNext z : EuclideanSpace ℝ m) (ρ : m → ℝ) (i : m) : ℝ :=
  max η |admmPrimalResidual G wNext zNext i| / max η |diagSmul ρ (zNext - z) i|

theorem safeguardedRatio_def [Fintype n] (G : Matrix m n ℝ) (η : ℝ)
    (wNext : EuclideanSpace ℝ n) (zNext z : EuclideanSpace ℝ m) (ρ : m → ℝ) (i : m) :
    safeguardedRatio G η wNext zNext z ρ i =
      max η |admmPrimalResidual G wNext zNext i| / max η |diagSmul ρ (zNext - z) i| :=
  rfl

theorem safeguardedRatio_pos [Fintype n] (G : Matrix m n ℝ) {η : ℝ} (hη : 0 < η)
    (wNext : EuclideanSpace ℝ n) (zNext z : EuclideanSpace ℝ m) (ρ : m → ℝ) (i : m) :
    0 < safeguardedRatio G η wNext zNext z ρ i :=
  div_pos (lt_of_lt_of_le hη (le_max_left _ _)) (lt_of_lt_of_le hη (le_max_left _ _))

/-- Safeguarded intermediate penalty candidate
$\hat{\rho}_i^{(k+1)} = \rho_i^{(k)} \sqrt{\phi_i^{(k+1)}}$ in Eq. `(13b)` (line 220). -/
noncomputable def rhoHatUpdate [Fintype n] (G : Matrix m n ℝ) (η : ℝ)
    (wNext : EuclideanSpace ℝ n) (zNext z : EuclideanSpace ℝ m) (ρ : m → ℝ) (i : m) : ℝ :=
  ρ i * Real.sqrt (safeguardedRatio G η wNext zNext z ρ i)

theorem rhoHatUpdate_def [Fintype n] (G : Matrix m n ℝ) (η : ℝ)
    (wNext : EuclideanSpace ℝ n) (zNext z : EuclideanSpace ℝ m) (ρ : m → ℝ) (i : m) :
    rhoHatUpdate G η wNext zNext z ρ i =
      ρ i * Real.sqrt (safeguardedRatio G η wNext zNext z ρ i) :=
  rfl

theorem rhoHatUpdate_pos [Fintype n] (G : Matrix m n ℝ) {η : ℝ} (hη : 0 < η)
    (wNext : EuclideanSpace ℝ n) (zNext z : EuclideanSpace ℝ m)
    {ρ : m → ℝ} (hρ : ∀ j, 0 < ρ j) (i : m) :
    0 < rhoHatUpdate G η wNext zNext z ρ i :=
  mul_pos (hρ i) (Real.sqrt_pos.mpr (safeguardedRatio_pos G hη wNext zNext z ρ i))

/-- Coordinatewise active-set-aware penalty correction $\tilde{\rho}_i^{(k+1)}$ in Eq. `(14)`
(`\label{eq:rho_tilde}`, lines 225–233):
$\min\{\hat{\rho}_i^{(k+1)}, \mu_1 \rho_i^{(k)}\}$ if $|y_i^{(k+1)}| \le \epsilon$, and
$\max\{\hat{\rho}_i^{(k+1)}, \mu_2 \rho_i^{(k)}\}$ otherwise. -/
noncomputable def rhoTildeCoord (μ₁ μ₂ ε yNext_i ρHat_i ρ_i : ℝ) : ℝ :=
  if |yNext_i| ≤ ε then min ρHat_i (μ₁ * ρ_i) else max ρHat_i (μ₂ * ρ_i)

theorem rhoTildeCoord_def (μ₁ μ₂ ε yNext_i ρHat_i ρ_i : ℝ) :
    rhoTildeCoord μ₁ μ₂ ε yNext_i ρHat_i ρ_i =
      if |yNext_i| ≤ ε then min ρHat_i (μ₁ * ρ_i) else max ρHat_i (μ₂ * ρ_i) :=
  rfl

theorem rhoTildeCoord_of_abs_le {μ₁ μ₂ ε yNext_i ρHat_i ρ_i : ℝ} (h : |yNext_i| ≤ ε) :
    rhoTildeCoord μ₁ μ₂ ε yNext_i ρHat_i ρ_i = min ρHat_i (μ₁ * ρ_i) := by
  simp [rhoTildeCoord_def, h]

theorem rhoTildeCoord_of_gt {μ₁ μ₂ ε yNext_i ρHat_i ρ_i : ℝ} (h : ε < |yNext_i|) :
    rhoTildeCoord μ₁ μ₂ ε yNext_i ρHat_i ρ_i = max ρHat_i (μ₂ * ρ_i) := by
  simp [rhoTildeCoord_def, not_le.mpr h]

theorem rhoTildeCoord_pos {μ₁ μ₂ ε yNext_i ρHat_i ρ_i : ℝ}
    (hμ₁ : 0 < μ₁) (hHat : 0 < ρHat_i) (hρ : 0 < ρ_i) :
    0 < rhoTildeCoord μ₁ μ₂ ε yNext_i ρHat_i ρ_i := by
  rw [rhoTildeCoord_def]
  split_ifs
  · exact lt_min hHat (mul_pos hμ₁ hρ)
  · exact lt_max_of_lt_left hHat

/-- Active-set-aware intermediate penalty vector $\tilde{\rho}^{(k+1)}$ in Eq. `(14)`
(`\label{eq:rho_tilde}`). -/
noncomputable def rhoTildeUpdate [Fintype n] (G : Matrix m n ℝ) (η μ₁ μ₂ ε : ℝ)
    (wNext : EuclideanSpace ℝ n) (zNext z yNext : EuclideanSpace ℝ m)
    (ρ : m → ℝ) (i : m) : ℝ :=
  rhoTildeCoord μ₁ μ₂ ε (yNext i) (rhoHatUpdate G η wNext zNext z ρ i) (ρ i)

theorem rhoTildeUpdate_def [Fintype n] (G : Matrix m n ℝ) (η μ₁ μ₂ ε : ℝ)
    (wNext : EuclideanSpace ℝ n) (zNext z yNext : EuclideanSpace ℝ m)
    (ρ : m → ℝ) (i : m) :
    rhoTildeUpdate G η μ₁ μ₂ ε wNext zNext z yNext ρ i =
      rhoTildeCoord μ₁ μ₂ ε (yNext i) (rhoHatUpdate G η wNext zNext z ρ i) (ρ i) :=
  rfl

/-- Clipped log-domain under-relaxed penalty coordinate update
$\rho_i^{(k+1)} = (\rho_i^{(k)})^{1-\alpha}
\left(\Pi_{[\underline{\rho}, \overline{\rho}]}(\tilde{\rho}_i^{(k+1)})\right)^\alpha$
in Eq. `(15)` (`\label{eq:update_rule}`, lines 236–241). -/
noncomputable def ampAdmmRhoCoord (α ρMin ρMax : ℝ) (hBounds : ρMin ≤ ρMax)
    (ρ_i ρTilde_i : ℝ) : ℝ :=
  ρ_i ^ (1 - α) * (Set.projIcc ρMin ρMax hBounds ρTilde_i : ℝ) ^ α

theorem ampAdmmRhoCoord_def (α ρMin ρMax : ℝ) (hBounds : ρMin ≤ ρMax)
    (ρ_i ρTilde_i : ℝ) :
    ampAdmmRhoCoord α ρMin ρMax hBounds ρ_i ρTilde_i =
      ρ_i ^ (1 - α) * (Set.projIcc ρMin ρMax hBounds ρTilde_i : ℝ) ^ α :=
  rfl

/-- Full clipped multi-parameter penalty vector update $\rho^{(k+1)}$ in Eq. `(15)`
(`\label{eq:update_rule}`). -/
noncomputable def ampAdmmRhoUpdate [Fintype n] (G : Matrix m n ℝ)
    (η μ₁ μ₂ ε α ρMin ρMax : ℝ) (hBounds : ρMin ≤ ρMax) (wNext : EuclideanSpace ℝ n)
    (zNext z yNext : EuclideanSpace ℝ m) (ρ : m → ℝ) (i : m) : ℝ :=
  ampAdmmRhoCoord α ρMin ρMax hBounds (ρ i)
    (rhoTildeUpdate G η μ₁ μ₂ ε wNext zNext z yNext ρ i)

theorem ampAdmmRhoUpdate_def [Fintype n] (G : Matrix m n ℝ)
    (η μ₁ μ₂ ε α ρMin ρMax : ℝ) (hBounds : ρMin ≤ ρMax) (wNext : EuclideanSpace ℝ n)
    (zNext z yNext : EuclideanSpace ℝ m) (ρ : m → ℝ) (i : m) :
    ampAdmmRhoUpdate G η μ₁ μ₂ ε α ρMin ρMax hBounds wNext zNext z yNext ρ i =
      ampAdmmRhoCoord α ρMin ρMax hBounds (ρ i)
        (rhoTildeUpdate G η μ₁ μ₂ ε wNext zNext z yNext ρ i) :=
  rfl

/-- Unclipped log-domain under-relaxed penalty coordinate update
$\rho_i^{(k+1)} = (\rho_i^{(k)})^{1-\alpha} (\tilde{\rho}_i^{(k+1)})^\alpha$ corresponding to
$\underline{\rho} = 0, \overline{\rho} = +\infty$ in Proposition 2 and Theorem 1. -/
noncomputable def ampAdmmRhoCoordUnclipped (α ρ_i ρTilde_i : ℝ) : ℝ :=
  ρ_i ^ (1 - α) * ρTilde_i ^ α

theorem ampAdmmRhoCoordUnclipped_def (α ρ_i ρTilde_i : ℝ) :
    ampAdmmRhoCoordUnclipped α ρ_i ρTilde_i = ρ_i ^ (1 - α) * ρTilde_i ^ α :=
  rfl

/-- Whenever $\tilde{\rho}_i^{(k+1)} \in [\underline{\rho}, \overline{\rho}]$, the clipped update
`ampAdmmRhoCoord` coincides with `ampAdmmRhoCoordUnclipped`. -/
theorem ampAdmmRhoCoord_eq_unclipped_of_mem (α ρMin ρMax : ℝ) (hBounds : ρMin ≤ ρMax)
    (ρ_i : ℝ) {ρTilde_i : ℝ} (hmem : ρTilde_i ∈ Icc ρMin ρMax) :
    ampAdmmRhoCoord α ρMin ρMax hBounds ρ_i ρTilde_i =
      ampAdmmRhoCoordUnclipped α ρ_i ρTilde_i := by
  rw [ampAdmmRhoCoord_def, ampAdmmRhoCoordUnclipped_def, Set.projIcc_of_mem hBounds hmem]

/-- Unclipped multi-parameter penalty vector update
($\underline{\rho} = 0, \overline{\rho} = +\infty$) used in the theoretical analysis of
Section III.B (Proposition 2 and Theorem 1). -/
noncomputable def ampAdmmRhoUpdateUnclipped [Fintype n] (G : Matrix m n ℝ) (η μ₁ μ₂ ε α : ℝ)
    (wNext : EuclideanSpace ℝ n) (zNext z yNext : EuclideanSpace ℝ m)
    (ρ : m → ℝ) (i : m) : ℝ :=
  ampAdmmRhoCoordUnclipped α (ρ i)
    (rhoTildeUpdate G η μ₁ μ₂ ε wNext zNext z yNext ρ i)

theorem ampAdmmRhoUpdateUnclipped_def [Fintype n] (G : Matrix m n ℝ) (η μ₁ μ₂ ε α : ℝ)
    (wNext : EuclideanSpace ℝ n) (zNext z yNext : EuclideanSpace ℝ m)
    (ρ : m → ℝ) (i : m) :
    ampAdmmRhoUpdateUnclipped G η μ₁ μ₂ ε α wNext zNext z yNext ρ i =
      ampAdmmRhoCoordUnclipped α (ρ i)
        (rhoTildeUpdate G η μ₁ μ₂ ε wNext zNext z yNext ρ i) :=
  rfl

/-- **Safeguarded positivity preservation (Section III.A, line 216)**:
For $\eta > 0$, $\mu_1 > 0$, and strictly positive current penalties $\rho^{(k)} > 0$, the
unclipped AMP-ADMM penalty update produces strictly positive entries $\rho_i^{(k+1)} > 0$. -/
theorem ampAdmmRhoUpdateUnclipped_pos [Fintype n] (G : Matrix m n ℝ)
    {η μ₁ μ₂ ε α : ℝ} (hη : 0 < η) (hμ₁ : 0 < μ₁)
    (wNext : EuclideanSpace ℝ n) (zNext z yNext : EuclideanSpace ℝ m)
    {ρ : m → ℝ} (hρ : ∀ j, 0 < ρ j) (i : m) :
    0 < ampAdmmRhoUpdateUnclipped G η μ₁ μ₂ ε α wNext zNext z yNext ρ i := by
  rw [ampAdmmRhoUpdateUnclipped_def, ampAdmmRhoCoordUnclipped_def]
  have hHat : 0 < rhoHatUpdate G η wNext zNext z ρ i :=
    rhoHatUpdate_pos G hη wNext zNext z hρ i
  have hTilde : 0 < rhoTildeUpdate G η μ₁ μ₂ ε wNext zNext z yNext ρ i :=
    rhoTildeCoord_pos hμ₁ hHat (hρ i)
  exact mul_pos (Real.rpow_pos_of_pos (hρ i) (1 - α)) (Real.rpow_pos_of_pos hTilde α)

/-- Inductive positivity of the unclipped AMP-ADMM penalty sequence: if $\rho^{(0)} > 0$
componentwise and $\eta > 0, \mu_1 > 0$, then $\rho^{(k)} > 0$ for every $k \in \mathbb{N}$. -/
theorem rho_pos_of_init_pos [Fintype n] (G : Matrix m n ℝ)
    {η μ₁ μ₂ ε α : ℝ} (hη : 0 < η) (hμ₁ : 0 < μ₁)
    {w : ℕ → EuclideanSpace ℝ n} {z y : ℕ → EuclideanSpace ℝ m} {ρ : ℕ → m → ℝ}
    (hρ₀ : ∀ i, 0 < ρ 0 i)
    (hρ_step : ∀ k i,
      ρ (k + 1) i =
        ampAdmmRhoUpdateUnclipped G η μ₁ μ₂ ε α
          (w (k + 1)) (z (k + 1)) (z k) (y (k + 1)) (ρ k) i) :
    ∀ k i, 0 < ρ k i := by
  intro k
  induction k with
  | zero => exact hρ₀
  | succ k ih =>
    intro i
    rw [hρ_step k i]
    exact ampAdmmRhoUpdateUnclipped_pos G hη hμ₁ (w (k + 1)) (z (k + 1)) (z k) (y (k + 1)) ih i

end MultiparameterUpdate

/-! ### Section III.B: Definition 1, Assumption 1, Proposition 1, and Proposition 2 -/

section PostIdentificationAnalysis

variable {m : Type*}

/-- Primal-dual KKT solution predicate for Problem `(5)` (`\label{eq:admm_mpc}`) with $G = I$:
1. Primal equality $w^\star = z^\star$ and box feasibility $a \le z^\star \le b$,
2. Normal-cone dual optimality $\forall z \in [a, b], \langle y^\star, z - z^\star \rangle \le 0$
   (so $y^\star \in N_{[a, b]}(z^\star)$),
3. Primal stationarity $\nabla f(w^\star) + y^\star = 0$. -/
def IsBoxAdmmSolution [Fintype m] (gradF : EuclideanSpace ℝ m → EuclideanSpace ℝ m)
    (a b wStar zStar yStar : EuclideanSpace ℝ m) : Prop :=
  wStar = zStar ∧
    IsBoxConstraintSatisfied a b zStar ∧
    (∀ z, IsBoxConstraintSatisfied a b z → ⟪yStar, z - zStar⟫_ℝ ≤ 0) ∧
    gradF wStar + yStar = 0

@[simp, grind =]
theorem isBoxAdmmSolution_iff [Fintype m] {gradF : EuclideanSpace ℝ m → EuclideanSpace ℝ m}
    {a b wStar zStar yStar : EuclideanSpace ℝ m} :
    IsBoxAdmmSolution gradF a b wStar zStar yStar ↔
      wStar = zStar ∧
        IsBoxConstraintSatisfied a b zStar ∧
        (∀ z, IsBoxConstraintSatisfied a b z → ⟪yStar, z - zStar⟫_ℝ ≤ 0) ∧
        gradF wStar + yStar = 0 :=
  Iff.rfl

/-- Canonical bridge from `ADMM.IsAdmmSaddlePoint` (in `PaperLib.Optimization.ADMM.Basic`)
to `IsBoxAdmmSolution`: every saddle point $(w^\star, z^\star, y^\star)$ of the box-constrained
ADMM Lagrangian Eq. `(5)` with $G = I$ and $f$ differentiable at $w^\star$ satisfies the KKT
conditions `IsBoxAdmmSolution (∇ f) a b wStar zStar yStar`. -/
theorem isBoxAdmmSolution_of_isAdmmSaddlePoint [Fintype m]
    {f : EuclideanSpace ℝ m → ℝ} {a b wStar zStar yStar : EuclideanSpace ℝ m}
    (hab : ∀ i, a i ≤ b i)
    (hdiff : DifferentiableAt ℝ f wStar)
    (hsad : ADMM.IsAdmmSaddlePoint (fun w ↦ (f w : EReal))
      (VariationalAnalysis.charIndicator {z | IsBoxConstraintSatisfied a b z})
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ m))
      (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ m)) 0 wStar zStar yStar) :
    IsBoxAdmmSolution (∇ f) a b wStar zStar yStar := by
  have hf_bot : ∀ w, (f w : EReal) ≠ ⊥ := fun _ ↦ EReal.coe_ne_bot _
  have hg_bot : ∀ z,
      VariationalAnalysis.charIndicator {z | IsBoxConstraintSatisfied a b z} z ≠ ⊥ :=
    fun z ↦ VariationalAnalysis.charIndicator_ne_bot _ z
  have ha_box : IsBoxConstraintSatisfied a b a := fun i ↦ ⟨le_rfl, hab i⟩
  have hdom : ∃ w z, (f w : EReal) ≠ ⊤ ∧
      VariationalAnalysis.charIndicator {z | IsBoxConstraintSatisfied a b z} z ≠ ⊤ := by
    refine ⟨wStar, a, EReal.coe_ne_top _, ?_⟩
    rw [VariationalAnalysis.charIndicator_of_mem ha_box]
    exact EReal.zero_ne_top
  have hfeas := hsad.primal_feasible hf_bot hg_bot hdom
  have hwz : wStar = zStar :=
    add_neg_eq_zero.mp (by simpa using hfeas.2.2.2.2)
  have hz_box : IsBoxConstraintSatisfied a b zStar := by
    by_contra hnot
    exact hfeas.2.2.2.1 (VariationalAnalysis.charIndicator_of_notMem hnot)
  have hnc : ∀ z, IsBoxConstraintSatisfied a b z → ⟪yStar, z - zStar⟫_ℝ ≤ 0 := by
    intro z hz
    have hle := hsad.2 wStar z
    rw [ADMM.admmLagrangian_def, ADMM.admmLagrangian_def,
      VariationalAnalysis.charIndicator_of_mem hz_box,
      VariationalAnalysis.charIndicator_of_mem hz, add_zero,
      ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hle
    have hsub :
        ⟪yStar, wStar - zStar⟫_ℝ ≤ ⟪yStar, wStar - z⟫_ℝ := by
      simpa [sub_eq_add_neg] using hle
    have h1 : ⟪yStar, wStar - zStar⟫_ℝ - ⟪yStar, wStar - z⟫_ℝ = ⟪yStar, z - zStar⟫_ℝ := by
      rw [← inner_sub_right]
      congr 1
      abel
    linarith
  have hstat : ∇ f wStar + yStar = 0 := by
    have hmin : ∀ w, f wStar + ⟪yStar, wStar⟫_ℝ ≤ f w + ⟪yStar, w⟫_ℝ := by
      intro w
      have hle := hsad.2 w zStar
      rw [ADMM.admmLagrangian_def, ADMM.admmLagrangian_def,
        VariationalAnalysis.charIndicator_of_mem hz_box, add_zero, add_zero,
        ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hle
      have hsub : f wStar + ⟪yStar, wStar - zStar⟫_ℝ ≤ f w + ⟪yStar, w - zStar⟫_ℝ := by
        simpa [sub_eq_add_neg] using hle
      rw [inner_sub_right, inner_sub_right] at hsub
      linarith
    have hloc : IsLocalMin (fun w ↦ f w + ⟪yStar, w⟫_ℝ) wStar :=
      Filter.Eventually.of_forall hmin
    have hfderiv_zero : fderiv ℝ (fun w ↦ f w + ⟪yStar, w⟫_ℝ) wStar = 0 :=
      hloc.fderiv_eq_zero
    have hgrad_f : HasFDerivAt f
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ m) (∇ f wStar)) wStar :=
      hasGradientAt_iff_hasFDerivAt.mp hdiff.hasGradientAt
    have hgrad_lin : HasFDerivAt (fun w ↦ ⟪yStar, w⟫_ℝ)
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ m) yStar) wStar :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ m) yStar).hasFDerivAt
    have hgrad_sum : HasFDerivAt (fun w ↦ f w + ⟪yStar, w⟫_ℝ)
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ m) (∇ f wStar + yStar)) wStar := by
      rw [map_add]
      exact hgrad_f.add hgrad_lin
    have hfderiv_eq := hgrad_sum.fderiv
    rw [hfderiv_zero] at hfderiv_eq
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ m)).injective
      (hfderiv_eq.symm.trans (map_zero _).symm)
  exact ⟨hwz, hz_box, hnc, hstat⟩

/-- At a primal-dual solution $(w^\star, z^\star, y^\star)$, any coordinate with $y_i^\star > 0$
attains the upper bound $z_i^\star = b_i$ (used in the proof of Proposition 1, line 355). -/
theorem IsBoxAdmmSolution.zStar_eq_b_of_yStar_pos [Fintype m]
    {gradF : EuclideanSpace ℝ m → EuclideanSpace ℝ m}
    {a b wStar zStar yStar : EuclideanSpace ℝ m}
    (hsol : IsBoxAdmmSolution gradF a b wStar zStar yStar)
    {i : m} (hy : 0 < yStar i) :
    zStar i = b i := by
  classical
  have hz_box := hsol.2.1
  let zTest : EuclideanSpace ℝ m :=
    WithLp.toLp 2 (Function.update zStar.ofLp i (b i))
  have hzTest_box : IsBoxConstraintSatisfied a b zTest := by
    intro j
    by_cases hji : j = i
    · subst hji
      simp only [zTest, Function.update_self]
      exact ⟨(hz_box j).1.trans (hz_box j).2, le_rfl⟩
    · simp only [zTest, Function.update_of_ne hji]
      exact hz_box j
  have hnc := hsol.2.2.1 zTest hzTest_box
  rw [PiLp.inner_apply] at hnc
  have hsum :
      (∑ j, ⟪yStar.ofLp j, (zTest - zStar).ofLp j⟫_ℝ) = (b i - zStar i) * yStar i := by
    rw [Finset.sum_eq_single i]
    · simp [zTest]
    · intro j _ hji
      simp [zTest, Function.update_of_ne hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hsum] at hnc
  have hle : b i ≤ zStar i := by
    by_contra hlt
    have hpos : 0 < (b i - zStar i) * yStar i :=
      mul_pos (sub_pos.mpr (not_le.mp hlt)) hy
    linarith
  exact le_antisymm (hz_box i).2 hle

/-- At a primal-dual solution $(w^\star, z^\star, y^\star)$, any coordinate with $y_i^\star < 0$
attains the lower bound $z_i^\star = a_i$ (used in the proof of Proposition 1, line 355). -/
theorem IsBoxAdmmSolution.zStar_eq_a_of_yStar_neg [Fintype m]
    {gradF : EuclideanSpace ℝ m → EuclideanSpace ℝ m}
    {a b wStar zStar yStar : EuclideanSpace ℝ m}
    (hsol : IsBoxAdmmSolution gradF a b wStar zStar yStar)
    {i : m} (hy : yStar i < 0) :
    zStar i = a i := by
  classical
  have hz_box := hsol.2.1
  let zTest : EuclideanSpace ℝ m :=
    WithLp.toLp 2 (Function.update zStar.ofLp i (a i))
  have hzTest_box : IsBoxConstraintSatisfied a b zTest := by
    intro j
    by_cases hji : j = i
    · subst hji
      simp only [zTest, Function.update_self]
      exact ⟨le_rfl, (hz_box j).1.trans (hz_box j).2⟩
    · simp only [zTest, Function.update_of_ne hji]
      exact hz_box j
  have hnc := hsol.2.2.1 zTest hzTest_box
  rw [PiLp.inner_apply] at hnc
  have hsum :
      (∑ j, ⟪yStar.ofLp j, (zTest - zStar).ofLp j⟫_ℝ) = (a i - zStar i) * yStar i := by
    rw [Finset.sum_eq_single i]
    · simp [zTest]
    · intro j _ hji
      simp [zTest, Function.update_of_ne hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hsum] at hnc
  have hge : zStar i ≤ a i := by
    by_contra hlt
    have hpos : 0 < (a i - zStar i) * yStar i :=
      mul_pos_of_neg_of_neg (sub_neg.mpr (not_le.mp hlt)) hy
    linarith
  exact le_antisymm hge (hz_box i).1

/-- **Definition 1** (lines 321–323): Constraint $i$ is active at a primal-dual solution
$(w^\star, z^\star, y^\star)$ if $y_i^\star \neq 0$. -/
def IsActiveConstraint (yStar : EuclideanSpace ℝ m) (i : m) : Prop :=
  yStar i ≠ 0

@[simp, grind =]
theorem isActiveConstraint_iff {yStar : EuclideanSpace ℝ m} {i : m} :
    IsActiveConstraint yStar i ↔ yStar i ≠ 0 :=
  Iff.rfl

/-- **Definition 1** (lines 321–323): Constraint $i$ is inactive at a primal-dual solution
$(w^\star, z^\star, y^\star)$ if $y_i^\star = 0$. -/
def IsInactiveConstraint (yStar : EuclideanSpace ℝ m) (i : m) : Prop :=
  yStar i = 0

@[simp, grind =]
theorem isInactiveConstraint_iff {yStar : EuclideanSpace ℝ m} {i : m} :
    IsInactiveConstraint yStar i ↔ yStar i = 0 :=
  Iff.rfl

/-- Active constraint index set $\mathbb{A} = \{i \mid y_i^\star \neq 0\}$ (Definition 1). -/
def activeSet (yStar : EuclideanSpace ℝ m) : Set m :=
  {i | IsActiveConstraint yStar i}

@[simp, grind =]
theorem mem_activeSet_iff {yStar : EuclideanSpace ℝ m} {i : m} :
    i ∈ activeSet yStar ↔ yStar i ≠ 0 :=
  Iff.rfl

/-- Inactive constraint index set $\mathbb{I} = \{i \mid y_i^\star = 0\}$ (Definition 1). -/
def inactiveSet (yStar : EuclideanSpace ℝ m) : Set m :=
  {i | IsInactiveConstraint yStar i}

@[simp, grind =]
theorem mem_inactiveSet_iff {yStar : EuclideanSpace ℝ m} {i : m} :
    i ∈ inactiveSet yStar ↔ yStar i = 0 :=
  Iff.rfl

/-- At a primal-dual solution $(w^\star, z^\star, y^\star)$,
$\nabla_{w_{\mathbb{I}}} f(w^\star) = 0$ on all inactive coordinates $i \in \mathbb{I}$
(used in the proof of Theorem 1, line 457). -/
theorem IsBoxAdmmSolution.gradF_eq_zero_of_inactive [Fintype m]
    {gradF : EuclideanSpace ℝ m → EuclideanSpace ℝ m}
    {a b wStar zStar yStar : EuclideanSpace ℝ m}
    (hsol : IsBoxAdmmSolution gradF a b wStar zStar yStar)
    {i : m} (hi : i ∈ inactiveSet yStar) :
    gradF wStar i = 0 := by
  have hstat : (gradF wStar + yStar) i = 0 := by rw [hsol.2.2.2]; rfl
  rw [PiLp.add_apply, mem_inactiveSet_iff.mp hi, add_zero] at hstat
  exact hstat

/-- **Assumption 1 (`\label{assumption:1}`, lines 324–332)**: Post-identification regime predicate
stating that for all $k \ge \bar{K}$ and all coordinates $i$,
$\mathrm{sign}(y_i^{(k)}) = \mathrm{sign}(y_i^\star)$, where
$\mathrm{sign}(0) = 0$ (`Real.sign`). -/
def InPostIdentificationRegime (yStar : EuclideanSpace ℝ m) (Kbar : ℕ)
    (y : ℕ → EuclideanSpace ℝ m) : Prop :=
  ∀ k ≥ Kbar, ∀ i, Real.sign (y k i) = Real.sign (yStar i)

@[simp, grind =]
theorem inPostIdentificationRegime_iff {yStar : EuclideanSpace ℝ m} {Kbar : ℕ}
    {y : ℕ → EuclideanSpace ℝ m} :
    InPostIdentificationRegime yStar Kbar y ↔
      ∀ k ≥ Kbar, ∀ i, Real.sign (y k i) = Real.sign (yStar i) :=
  Iff.rfl

theorem InPostIdentificationRegime.y_pos_of_yStar_pos
    {yStar : EuclideanSpace ℝ m} {Kbar : ℕ} {y : ℕ → EuclideanSpace ℝ m}
    (hasm : InPostIdentificationRegime yStar Kbar y) {k : ℕ} (hk : Kbar ≤ k)
    {i : m} (hy : 0 < yStar i) :
    0 < y k i := by
  have hsign := hasm k hk i
  rw [Real.sign_of_pos hy] at hsign
  rcases lt_trichotomy (y k i) 0 with hneg | hzero | hpos
  · rw [Real.sign_of_neg hneg] at hsign; norm_num at hsign
  · rw [hzero, Real.sign_zero] at hsign; norm_num at hsign
  · exact hpos

theorem InPostIdentificationRegime.y_neg_of_yStar_neg
    {yStar : EuclideanSpace ℝ m} {Kbar : ℕ} {y : ℕ → EuclideanSpace ℝ m}
    (hasm : InPostIdentificationRegime yStar Kbar y) {k : ℕ} (hk : Kbar ≤ k)
    {i : m} (hy : yStar i < 0) :
    y k i < 0 := by
  have hsign := hasm k hk i
  rw [Real.sign_of_neg hy] at hsign
  rcases lt_trichotomy (y k i) 0 with hneg | hzero | hpos
  · exact hneg
  · rw [hzero, Real.sign_zero] at hsign; norm_num at hsign
  · rw [Real.sign_of_pos hpos] at hsign; norm_num at hsign

theorem InPostIdentificationRegime.y_eq_zero_of_inactive
    {yStar : EuclideanSpace ℝ m} {Kbar : ℕ} {y : ℕ → EuclideanSpace ℝ m}
    (hasm : InPostIdentificationRegime yStar Kbar y) {k : ℕ} (hk : Kbar ≤ k)
    {i : m} (hi : i ∈ inactiveSet yStar) :
    y k i = 0 := by
  have hsign := hasm k hk i
  rw [mem_inactiveSet_iff.mp hi, Real.sign_zero, Real.sign_eq_zero_iff] at hsign
  exact hsign

theorem InPostIdentificationRegime.y_ne_zero_of_active
    {yStar : EuclideanSpace ℝ m} {Kbar : ℕ} {y : ℕ → EuclideanSpace ℝ m}
    (hasm : InPostIdentificationRegime yStar Kbar y) {k : ℕ} (hk : Kbar ≤ k)
    {i : m} (hi : i ∈ activeSet yStar) :
    y k i ≠ 0 := by
  intro h0
  have hsign := hasm k hk i
  rw [h0, Real.sign_zero, eq_comm, Real.sign_eq_zero_iff] at hsign
  exact (mem_activeSet_iff.mp hi) hsign

/-- Helper lemma for Proposition 1: if $u > \Pi_{[a_i, b_i]}(u)$, then
$\Pi_{[a_i, b_i]}(u) = b_i$. -/
private lemma projIcc_eq_right_of_lt {ai bi u : ℝ} (hab : ai ≤ bi)
    (hlt : (Set.projIcc ai bi hab u : ℝ) < u) :
    (Set.projIcc ai bi hab u : ℝ) = bi := by
  rw [Set.coe_projIcc] at hlt ⊢
  have hbu : bi < u := by
    by_contra hle
    rw [min_eq_right (not_lt.mp hle)] at hlt
    exact not_lt.mpr (le_max_right ai u) hlt
  rw [min_eq_left hbu.le, max_eq_right hab]

/-- Helper lemma for Proposition 1: if $u < \Pi_{[a_i, b_i]}(u)$, then
$\Pi_{[a_i, b_i]}(u) = a_i$. -/
private lemma projIcc_eq_left_of_gt {ai bi u : ℝ} (hab : ai ≤ bi)
    (hgt : u < (Set.projIcc ai bi hab u : ℝ)) :
    (Set.projIcc ai bi hab u : ℝ) = ai := by
  rw [Set.coe_projIcc] at hgt ⊢
  have hua : u < ai := by
    by_contra hge
    have hau : ai ≤ u := not_lt.mp hge
    rcases le_total bi u with hbu | hub
    · rw [min_eq_left hbu, max_eq_right hab] at hgt
      linarith
    · rw [min_eq_right hub, max_eq_right hau] at hgt
      linarith
  rw [min_eq_right (hua.le.trans hab), max_eq_left hua.le]

/-- **Proposition 1, Active Constraints (`\label{prop:assumption_1}`, lines 336–356)**:
Under Assumption 1, for all $k > \bar{K}$ and all active constraints $i \in \mathbb{A}$,
$z_i^{(k)} = z_i^\star$. -/
theorem prop_assumption_1_active [Fintype m]
    {gradF : EuclideanSpace ℝ m → EuclideanSpace ℝ m}
    {a b wStar zStar yStar : EuclideanSpace ℝ m} (hab : ∀ i, a i ≤ b i)
    (hsol : IsBoxAdmmSolution gradF a b wStar zStar yStar)
    {w z y : ℕ → EuclideanSpace ℝ m} {ρ : ℕ → m → ℝ}
    (hρ : ∀ k i, 0 < ρ k i)
    (hz_step : ∀ k i,
      z (k + 1) i = (Set.projIcc (a i) (b i) (hab i) (w (k + 1) i + (ρ k i)⁻¹ * y k i) : ℝ))
    (hy_step : ∀ k i, y (k + 1) i = y k i + ρ k i * (w (k + 1) i - z (k + 1) i))
    {Kbar : ℕ} (hasm : InPostIdentificationRegime yStar Kbar y)
    {k : ℕ} (hk : Kbar < k) {i : m} (hi : i ∈ activeSet yStar) :
    z k i = zStar i := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 :=
    Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.zero_lt_of_lt hk))
  have hk' : Kbar ≤ k' := Nat.le_of_lt_succ hk
  have hk'1 : Kbar ≤ k' + 1 := Nat.le_succ_of_le hk'
  have hρ_pos : 0 < ρ k' i := hρ k' i
  have hy_eq :
      y (k' + 1) i = ρ k' i * ((w (k' + 1) i + (ρ k' i)⁻¹ * y k' i) - z (k' + 1) i) := by
    rw [hy_step k' i]
    have hne : ρ k' i ≠ 0 := hρ_pos.ne'
    field_simp [hne]
    ring
  rcases lt_or_gt_of_ne (mem_activeSet_iff.mp hi) with hneg | hpos
  · have hy_neg : y (k' + 1) i < 0 := hasm.y_neg_of_yStar_neg hk'1 hneg
    rw [hy_eq] at hy_neg
    have hsub_neg : (w (k' + 1) i + (ρ k' i)⁻¹ * y k' i) - z (k' + 1) i < 0 :=
      neg_of_mul_neg_right hy_neg hρ_pos.le
    have hgt : w (k' + 1) i + (ρ k' i)⁻¹ * y k' i < z (k' + 1) i := sub_neg.mp hsub_neg
    rw [hz_step k' i] at hgt ⊢
    rw [projIcc_eq_left_of_gt (hab i) hgt, hsol.zStar_eq_a_of_yStar_neg hneg]
  · have hy_pos : 0 < y (k' + 1) i := hasm.y_pos_of_yStar_pos hk'1 hpos
    rw [hy_eq] at hy_pos
    have hsub_pos : 0 < (w (k' + 1) i + (ρ k' i)⁻¹ * y k' i) - z (k' + 1) i :=
      pos_of_mul_pos_right hy_pos hρ_pos.le
    have hlt : z (k' + 1) i < w (k' + 1) i + (ρ k' i)⁻¹ * y k' i := sub_pos.mp hsub_pos
    rw [hz_step k' i] at hlt ⊢
    rw [projIcc_eq_right_of_lt (hab i) hlt, hsol.zStar_eq_b_of_yStar_pos hpos]

/-- **Proposition 1, Inactive Constraints (`\label{prop:assumption_1}`, lines 336–367)**:
Under Assumption 1, for all $k > \bar{K}$ and all inactive constraints $i \in \mathbb{I}$,
$z_i^{(k)} = w_i^{(k)}$. -/
theorem prop_assumption_1_inactive
    {yStar : EuclideanSpace ℝ m}
    {w z y : ℕ → EuclideanSpace ℝ m} {ρ : ℕ → m → ℝ}
    (hρ : ∀ k i, 0 < ρ k i)
    (hy_step : ∀ k i, y (k + 1) i = y k i + ρ k i * (w (k + 1) i - z (k + 1) i))
    {Kbar : ℕ} (hasm : InPostIdentificationRegime yStar Kbar y)
    {k : ℕ} (hk : Kbar < k) {i : m} (hi : i ∈ inactiveSet yStar) :
    z k i = w k i := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 :=
    Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.zero_lt_of_lt hk))
  have hk' : Kbar ≤ k' := Nat.le_of_lt_succ hk
  have hk'1 : Kbar ≤ k' + 1 := Nat.le_succ_of_le hk'
  have hy0 : y k' i = 0 := hasm.y_eq_zero_of_inactive hk' hi
  have hy1 : y (k' + 1) i = 0 := hasm.y_eq_zero_of_inactive hk'1 hi
  have hstep := hy_step k' i
  rw [hy0, hy1, zero_add] at hstep
  have hsub : w (k' + 1) i - z (k' + 1) i = 0 :=
    (mul_eq_zero.mp hstep.symm).resolve_left (hρ k' i).ne'
  exact (sub_eq_zero.mp hsub).symm

/-- **Proposition 1 (`\label{prop:assumption_1}`, lines 336–345)**:
Under Assumption 1, for all $k > \bar{K}$, $z_{\mathbb{A}}^{(k)} = z_{\mathbb{A}}^\star$ and
$z_{\mathbb{I}}^{(k)} = w_{\mathbb{I}}^{(k)}$. -/
theorem prop_assumption_1 [Fintype m]
    {gradF : EuclideanSpace ℝ m → EuclideanSpace ℝ m}
    {a b wStar zStar yStar : EuclideanSpace ℝ m} (hab : ∀ i, a i ≤ b i)
    (hsol : IsBoxAdmmSolution gradF a b wStar zStar yStar)
    {w z y : ℕ → EuclideanSpace ℝ m} {ρ : ℕ → m → ℝ}
    (hρ : ∀ k i, 0 < ρ k i)
    (hz_step : ∀ k i,
      z (k + 1) i = (Set.projIcc (a i) (b i) (hab i) (w (k + 1) i + (ρ k i)⁻¹ * y k i) : ℝ))
    (hy_step : ∀ k i, y (k + 1) i = y k i + ρ k i * (w (k + 1) i - z (k + 1) i))
    {Kbar : ℕ} (hasm : InPostIdentificationRegime yStar Kbar y) :
    ∀ k > Kbar,
      (∀ i ∈ activeSet yStar, z k i = zStar i) ∧
      (∀ i ∈ inactiveSet yStar, z k i = w k i) :=
  fun _ hk ↦
    ⟨fun _ hi ↦ prop_assumption_1_active hab hsol hρ hz_step hy_step hasm hk hi,
     fun _ hi ↦ prop_assumption_1_inactive hρ hy_step hasm hk hi⟩

/-- **Proposition 2, Active Constraints (`\label{prop:rho_dynamics}`, lines 370–388)**:
When Assumption 1 holds, the unclipped update rule Eq. `(15)` with $\underline{\rho} = 0$,
$\overline{\rho} = +\infty$, and $\epsilon = 0$ satisfies
$\rho_i^{(k+1)} \ge \mu_2^\alpha \rho_i^{(k)}$ for all $i \in \mathbb{A}$ and $k \ge \bar{K}$
(in fact for all $k + 1 \ge \bar{K}$), where $\beta = \mu_2^\alpha > 1$. -/
theorem prop_rho_dynamics_active
    {n : Type*} [Fintype n] (G : Matrix m n ℝ)
    {η μ₁ μ₂ α : ℝ} (hμ₂ : 1 < μ₂) (hα₀ : 0 < α)
    {yStar : EuclideanSpace ℝ m}
    {w : ℕ → EuclideanSpace ℝ n} {z y : ℕ → EuclideanSpace ℝ m} {ρ : ℕ → m → ℝ}
    (hρ : ∀ k i, 0 < ρ k i)
    (hρ_step : ∀ k i,
      ρ (k + 1) i =
        ampAdmmRhoUpdateUnclipped G η μ₁ μ₂ 0 α (w (k + 1)) (z (k + 1)) (z k) (y (k + 1)) (ρ k) i)
    {Kbar : ℕ} (hasm : InPostIdentificationRegime yStar Kbar y)
    {k : ℕ} (hk : Kbar ≤ k) {i : m} (hi : i ∈ activeSet yStar) :
    μ₂ ^ α * ρ k i ≤ ρ (k + 1) i := by
  have hk1 : Kbar ≤ k + 1 := Nat.le_succ_of_le hk
  have hy_ne : y (k + 1) i ≠ 0 := hasm.y_ne_zero_of_active hk1 hi
  have habs_pos : 0 < |y (k + 1) i| := abs_pos.mpr hy_ne
  have hρ_pos : 0 < ρ k i := hρ k i
  have hμ₂_pos : 0 < μ₂ := zero_lt_one.trans hμ₂
  rw [hρ_step k i, ampAdmmRhoUpdateUnclipped_def, ampAdmmRhoCoordUnclipped_def,
    rhoTildeUpdate_def, rhoTildeCoord_of_gt habs_pos]
  have hle_tilde : μ₂ * ρ k i ≤ max (rhoHatUpdate G η (w (k + 1)) (z (k + 1)) (z k) (ρ k) i)
      (μ₂ * ρ k i) :=
    le_max_right _ _
  have hpow_le :
      (μ₂ * ρ k i) ^ α ≤
        (max (rhoHatUpdate G η (w (k + 1)) (z (k + 1)) (z k) (ρ k) i) (μ₂ * ρ k i)) ^ α :=
    Real.rpow_le_rpow (mul_pos hμ₂_pos hρ_pos).le hle_tilde hα₀.le
  have hsplit :
      (ρ k i) ^ (1 - α) * (μ₂ * ρ k i) ^ α = μ₂ ^ α * ρ k i := by
    rw [Real.mul_rpow hμ₂_pos.le hρ_pos.le, mul_left_comm,
      ← Real.rpow_add hρ_pos, sub_add_cancel, Real.rpow_one]
  calc
    μ₂ ^ α * ρ k i = (ρ k i) ^ (1 - α) * (μ₂ * ρ k i) ^ α := hsplit.symm
    _ ≤ (ρ k i) ^ (1 - α) *
        (max (rhoHatUpdate G η (w (k + 1)) (z (k + 1)) (z k) (ρ k) i) (μ₂ * ρ k i)) ^ α :=
      mul_le_mul_of_nonneg_left hpow_le (Real.rpow_nonneg hρ_pos.le (1 - α))

/-- **Proposition 2, Inactive Constraints (`\label{prop:rho_dynamics}`, lines 370–394)**:
When Assumption 1 holds, the unclipped update rule Eq. `(15)` with $\underline{\rho} = 0$,
$\overline{\rho} = +\infty$, and $\epsilon = 0$ satisfies
$\rho_i^{(k+1)} \le \mu_1^\alpha \rho_i^{(k)}$ for all $i \in \mathbb{I}$ and $k \ge \bar{K}$,
where $\gamma = \mu_1^\alpha \in (0, 1)$. -/
theorem prop_rho_dynamics_inactive
    {n : Type*} [Fintype n] (G : Matrix m n ℝ)
    {η μ₁ μ₂ α : ℝ} (hη : 0 < η) (hμ₁₀ : 0 < μ₁) (hα₀ : 0 < α)
    {yStar : EuclideanSpace ℝ m}
    {w : ℕ → EuclideanSpace ℝ n} {z y : ℕ → EuclideanSpace ℝ m} {ρ : ℕ → m → ℝ}
    (hρ : ∀ k i, 0 < ρ k i)
    (hρ_step : ∀ k i,
      ρ (k + 1) i =
        ampAdmmRhoUpdateUnclipped G η μ₁ μ₂ 0 α (w (k + 1)) (z (k + 1)) (z k) (y (k + 1)) (ρ k) i)
    {Kbar : ℕ} (hasm : InPostIdentificationRegime yStar Kbar y)
    {k : ℕ} (hk : Kbar ≤ k) {i : m} (hi : i ∈ inactiveSet yStar) :
    ρ (k + 1) i ≤ μ₁ ^ α * ρ k i := by
  have hk1 : Kbar ≤ k + 1 := Nat.le_succ_of_le hk
  have hy_zero : y (k + 1) i = 0 := hasm.y_eq_zero_of_inactive hk1 hi
  have habs_le : |y (k + 1) i| ≤ 0 := by simp [hy_zero]
  have hρ_pos : 0 < ρ k i := hρ k i
  have hHat_pos : 0 < rhoHatUpdate G η (w (k + 1)) (z (k + 1)) (z k) (ρ k) i :=
    rhoHatUpdate_pos G hη (w (k + 1)) (z (k + 1)) (z k) (hρ k) i
  rw [hρ_step k i, ampAdmmRhoUpdateUnclipped_def, ampAdmmRhoCoordUnclipped_def,
    rhoTildeUpdate_def, rhoTildeCoord_of_abs_le habs_le]
  have htilde_pos :
      0 < min (rhoHatUpdate G η (w (k + 1)) (z (k + 1)) (z k) (ρ k) i) (μ₁ * ρ k i) :=
    lt_min hHat_pos (mul_pos hμ₁₀ hρ_pos)
  have htilde_le :
      min (rhoHatUpdate G η (w (k + 1)) (z (k + 1)) (z k) (ρ k) i) (μ₁ * ρ k i) ≤ μ₁ * ρ k i :=
    min_le_right _ _
  have hpow_le :
      (min (rhoHatUpdate G η (w (k + 1)) (z (k + 1)) (z k) (ρ k) i) (μ₁ * ρ k i)) ^ α ≤
        (μ₁ * ρ k i) ^ α :=
    Real.rpow_le_rpow htilde_pos.le htilde_le hα₀.le
  have hsplit :
      (ρ k i) ^ (1 - α) * (μ₁ * ρ k i) ^ α = μ₁ ^ α * ρ k i := by
    rw [Real.mul_rpow hμ₁₀.le hρ_pos.le, mul_left_comm,
      ← Real.rpow_add hρ_pos, sub_add_cancel, Real.rpow_one]
  calc
    (ρ k i) ^ (1 - α) *
        (min (rhoHatUpdate G η (w (k + 1)) (z (k + 1)) (z k) (ρ k) i) (μ₁ * ρ k i)) ^ α ≤
      (ρ k i) ^ (1 - α) * (μ₁ * ρ k i) ^ α :=
      mul_le_mul_of_nonneg_left hpow_le (Real.rpow_nonneg hρ_pos.le (1 - α))
    _ = μ₁ ^ α * ρ k i := hsplit

/-- **Proposition 2 (`\label{prop:rho_dynamics}`, lines 370–381)**:
When Assumption 1 holds, the proposed update rule Eq. `(15)` with $\underline{\rho} = 0$,
$\overline{\rho} = +\infty$, and $\epsilon = 0$ satisfies Eq. `(17)` (`\label{eq:assumption_2}`):
there exist $\beta > 1$ and $\gamma \in (0, 1)$ (namely $\beta = \mu_2^\alpha$ and
$\gamma = \mu_1^\alpha$) such that for all $k \ge \bar{K}$,
$\rho_i^{(k+1)} \ge \beta \rho_i^{(k)}$ for all $i \in \mathbb{A}$ and
$\rho_i^{(k+1)} \le \gamma \rho_i^{(k)}$ for all $i \in \mathbb{I}$. -/
theorem prop_rho_dynamics
    {n : Type*} [Fintype n] (G : Matrix m n ℝ)
    {η μ₁ μ₂ α : ℝ} (hη : 0 < η) (hμ₁₀ : 0 < μ₁) (hμ₁₁ : μ₁ < 1) (hμ₂ : 1 < μ₂)
    (hα₀ : 0 < α)
    {yStar : EuclideanSpace ℝ m}
    {w : ℕ → EuclideanSpace ℝ n} {z y : ℕ → EuclideanSpace ℝ m} {ρ : ℕ → m → ℝ}
    (hρ₀ : ∀ i, 0 < ρ 0 i)
    (hρ_step : ∀ k i,
      ρ (k + 1) i =
        ampAdmmRhoUpdateUnclipped G η μ₁ μ₂ 0 α (w (k + 1)) (z (k + 1)) (z k) (y (k + 1)) (ρ k) i)
    {Kbar : ℕ} (hasm : InPostIdentificationRegime yStar Kbar y) :
    ∃ β > 1, ∃ γ ∈ Ioo (0 : ℝ) 1,
      ∀ k ≥ Kbar,
        (∀ i ∈ activeSet yStar, β * ρ k i ≤ ρ (k + 1) i) ∧
        (∀ i ∈ inactiveSet yStar, ρ (k + 1) i ≤ γ * ρ k i) := by
  have hρ : ∀ k i, 0 < ρ k i := rho_pos_of_init_pos G hη hμ₁₀ hρ₀ hρ_step
  refine ⟨μ₂ ^ α, Real.one_lt_rpow hμ₂ hα₀, μ₁ ^ α,
    ⟨Real.rpow_pos_of_pos hμ₁₀ α, Real.rpow_lt_one hμ₁₀.le hμ₁₁ hα₀⟩, fun k hk ↦ ⟨?_, ?_⟩⟩
  · intro i hi
    exact prop_rho_dynamics_active G hμ₂ hα₀ hρ hρ_step hasm hk hi
  · intro i hi
    exact prop_rho_dynamics_inactive G hη hμ₁₀ hα₀ hρ hρ_step hasm hk hi

/-- Multi-step geometric growth of active penalty parameters: for all $k \in \mathbb{N}$ and
$i \in \mathbb{A}$, $\rho_i^{(\bar{K} + k)} \ge \beta^k \rho_i^{(\bar{K})}$. -/
theorem rho_active_ge_pow_mul
    {yStar : EuclideanSpace ℝ m} {ρ : ℕ → m → ℝ} {β : ℝ} (hβ : 0 ≤ β) {Kbar : ℕ}
    (hstep : ∀ k ≥ Kbar, ∀ i ∈ activeSet yStar, β * ρ k i ≤ ρ (k + 1) i)
    (k : ℕ) {i : m} (hi : i ∈ activeSet yStar) :
    β ^ k * ρ Kbar i ≤ ρ (Kbar + k) i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.add_succ, pow_succ', mul_assoc]
    exact (mul_le_mul_of_nonneg_left ih hβ).trans
      (hstep (Kbar + k) (Nat.le_add_right Kbar k) i hi)

/-- Multi-step geometric decay of inactive penalty parameters: for all $k \in \mathbb{N}$ and
$i \in \mathbb{I}$, $\rho_i^{(\bar{K} + k)} \le \gamma^k \rho_i^{(\bar{K})}$. -/
theorem rho_inactive_le_pow_mul
    {yStar : EuclideanSpace ℝ m} {ρ : ℕ → m → ℝ} {γ : ℝ} (hγ : 0 ≤ γ) {Kbar : ℕ}
    (hstep : ∀ k ≥ Kbar, ∀ i ∈ inactiveSet yStar, ρ (k + 1) i ≤ γ * ρ k i)
    (k : ℕ) {i : m} (hi : i ∈ inactiveSet yStar) :
    ρ (Kbar + k) i ≤ γ ^ k * ρ Kbar i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.add_succ, pow_succ', mul_assoc]
    exact (hstep (Kbar + k) (Nat.le_add_right Kbar k) i hi).trans
      (mul_le_mul_of_nonneg_left ih hγ)

/-! ### Section III.B Remark: Time-Varying Clipping Bounds (Eq. `(31)`) -/

/-- Time-varying lower clipping bound $\underline{\rho}^{(k)} = \lambda_1^k \underline{\rho}^{(0)}$
satisfying $\underline{\rho}^{(k+1)} = \lambda_1 \underline{\rho}^{(k)}$ in Eq. `(31)`
(lines 584–589). -/
noncomputable def timeVaryingRhoMin (lam₁ ρMin₀ : ℝ) (k : ℕ) : ℝ :=
  lam₁ ^ k * ρMin₀

@[simp, grind =]
theorem timeVaryingRhoMin_zero (lam₁ ρMin₀ : ℝ) :
    timeVaryingRhoMin lam₁ ρMin₀ 0 = ρMin₀ := by
  simp [timeVaryingRhoMin]

@[simp, grind =]
theorem timeVaryingRhoMin_succ (lam₁ ρMin₀ : ℝ) (k : ℕ) :
    timeVaryingRhoMin lam₁ ρMin₀ (k + 1) = lam₁ * timeVaryingRhoMin lam₁ ρMin₀ k := by
  simp [timeVaryingRhoMin, pow_succ', mul_assoc]

/-- Time-varying upper clipping bound $\overline{\rho}^{(k)} = \lambda_2^k \overline{\rho}^{(0)}$
satisfying $\overline{\rho}^{(k+1)} = \lambda_2 \overline{\rho}^{(k)}$ in Eq. `(31)`
(lines 584–589). -/
noncomputable def timeVaryingRhoMax (lam₂ ρMax₀ : ℝ) (k : ℕ) : ℝ :=
  lam₂ ^ k * ρMax₀

@[simp, grind =]
theorem timeVaryingRhoMax_zero (lam₂ ρMax₀ : ℝ) :
    timeVaryingRhoMax lam₂ ρMax₀ 0 = ρMax₀ := by
  simp [timeVaryingRhoMax]

@[simp, grind =]
theorem timeVaryingRhoMax_succ (lam₂ ρMax₀ : ℝ) (k : ℕ) :
    timeVaryingRhoMax lam₂ ρMax₀ (k + 1) = lam₂ * timeVaryingRhoMax lam₂ ρMax₀ k := by
  simp [timeVaryingRhoMax, pow_succ', mul_assoc]

/-- **Section III.B Remark (Eq. `(31)`, lines 583–591)**: Under the time-varying clipping law
$\underline{\rho}^{(k+1)} = \lambda_1 \underline{\rho}^{(k)}$ ($\lambda_1 \in (0, 1)$) and
$\overline{\rho}^{(k+1)} = \lambda_2 \overline{\rho}^{(k)}$ ($\lambda_2 > 1$), if
$\rho_i^{(k)} \in [\underline{\rho}^{(k)}, \overline{\rho}^{(k)}]$, the clipped update rule
Eq. `(15)` simultaneously keeps
$\rho_i^{(k+1)} \in [\underline{\rho}^{(k+1)}, \overline{\rho}^{(k+1)}]$ and enforces the
Proposition 2 geometric growth/decay dynamics with $\beta = \min(\mu_2, \lambda_2)^\alpha > 1$
and $\gamma = \max(\mu_1, \lambda_1)^\alpha \in (0, 1)$. -/
theorem timeVarying_clipping_preserves_rho_dynamics
    {μ₁ μ₂ lam₁ lam₂ α ρMin_k ρMax_k ρ_i ρHat_i : ℝ}
    (hμ₁₀ : 0 < μ₁) (hμ₂ : 1 < μ₂)
    (hlam₁₀ : 0 < lam₁) (hlam₁₁ : lam₁ < 1) (hlam₂ : 1 < lam₂)
    (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (hMin_pos : 0 < ρMin_k) (hρ_mem : ρ_i ∈ Icc ρMin_k ρMax_k) :
    let ρMin_next := lam₁ * ρMin_k
    let ρMax_next := lam₂ * ρMax_k
    have hBounds_next : ρMin_next ≤ ρMax_next :=
      (mul_le_mul_of_nonneg_right hlam₁₁.le hMin_pos.le).trans
        ((one_mul ρMin_k).le.trans ((hρ_mem.1.trans hρ_mem.2).trans
          ((le_mul_of_one_le_left (hMin_pos.le.trans (hρ_mem.1.trans hρ_mem.2)) hlam₂.le))))
    (∀ yNext_i,
      ampAdmmRhoCoord α ρMin_next ρMax_next hBounds_next ρ_i
        (rhoTildeCoord μ₁ μ₂ 0 yNext_i ρHat_i ρ_i) ∈ Icc ρMin_next ρMax_next) ∧
    (∀ yNext_i ≠ 0,
      min μ₂ lam₂ ^ α * ρ_i ≤
        ampAdmmRhoCoord α ρMin_next ρMax_next hBounds_next ρ_i
          (rhoTildeCoord μ₁ μ₂ 0 yNext_i ρHat_i ρ_i)) ∧
    (ampAdmmRhoCoord α ρMin_next ρMax_next hBounds_next ρ_i
        (rhoTildeCoord μ₁ μ₂ 0 0 ρHat_i ρ_i) ≤
      max μ₁ lam₁ ^ α * ρ_i) := by
  intro ρMin_next ρMax_next hBounds_next
  have hρ_pos : 0 < ρ_i := lt_of_lt_of_le hMin_pos hρ_mem.1
  have hMin_next_pos : 0 < ρMin_next := mul_pos hlam₁₀ hMin_pos
  have h1α_nn : 0 ≤ 1 - α := sub_nonneg.mpr hα₁
  refine ⟨fun yNext_i ↦ ?_, fun yNext_i hy ↦ ?_, ?_⟩
  · set c := (Set.projIcc ρMin_next ρMax_next hBounds_next
      (rhoTildeCoord μ₁ μ₂ 0 yNext_i ρHat_i ρ_i) : ℝ)
    have hc_mem : c ∈ Icc ρMin_next ρMax_next :=
      (Set.projIcc ρMin_next ρMax_next hBounds_next _).2
    have hc_pos : 0 < c := lt_of_lt_of_le hMin_next_pos hc_mem.1
    rw [ampAdmmRhoCoord_def]
    refine ⟨?_, ?_⟩
    · have hρ_ge : ρMin_next ≤ ρ_i :=
        (mul_le_of_le_one_left hMin_pos.le hlam₁₁.le).trans hρ_mem.1
      calc
        ρMin_next = ρMin_next ^ (1 - α) * ρMin_next ^ α := by
          rw [← Real.rpow_add hMin_next_pos, sub_add_cancel, Real.rpow_one]
        _ ≤ ρ_i ^ (1 - α) * c ^ α :=
          mul_le_mul (Real.rpow_le_rpow hMin_next_pos.le hρ_ge h1α_nn)
            (Real.rpow_le_rpow hMin_next_pos.le hc_mem.1 hα₀.le)
            (Real.rpow_nonneg hMin_next_pos.le α) (Real.rpow_nonneg hρ_pos.le (1 - α))
    · have hρ_le : ρ_i ≤ ρMax_next :=
        hρ_mem.2.trans (le_mul_of_one_le_left (hρ_pos.le.trans hρ_mem.2) hlam₂.le)
      calc
        ρ_i ^ (1 - α) * c ^ α ≤ ρMax_next ^ (1 - α) * ρMax_next ^ α :=
          mul_le_mul (Real.rpow_le_rpow hρ_pos.le hρ_le h1α_nn)
            (Real.rpow_le_rpow hc_pos.le hc_mem.2 hα₀.le)
            (Real.rpow_nonneg hc_pos.le α)
            (Real.rpow_nonneg (hρ_pos.le.trans hρ_le) (1 - α))
        _ = ρMax_next := by
          rw [← Real.rpow_add (lt_of_lt_of_le hρ_pos hρ_le), sub_add_cancel, Real.rpow_one]
  · have habs_pos : 0 < |yNext_i| := abs_pos.mpr hy
    rw [ampAdmmRhoCoord_def, rhoTildeCoord_of_gt habs_pos]
    set t := max ρHat_i (μ₂ * ρ_i)
    have ht_ge : min μ₂ lam₂ * ρ_i ≤ (Set.projIcc ρMin_next ρMax_next hBounds_next t : ℝ) := by
      rw [Set.coe_projIcc]
      refine le_trans ?_ (le_max_right ρMin_next (min ρMax_next t))
      refine le_min ?_ ?_
      · exact (mul_le_mul_of_nonneg_right (min_le_right μ₂ lam₂) hρ_pos.le).trans
          (mul_le_mul_of_nonneg_left hρ_mem.2 (zero_le_one.trans hlam₂.le))
      · exact (mul_le_mul_of_nonneg_right (min_le_left μ₂ lam₂) hρ_pos.le).trans
          (le_max_right ρHat_i (μ₂ * ρ_i))
    have hmin_pos : 0 < min μ₂ lam₂ := lt_min (zero_lt_one.trans hμ₂) (zero_lt_one.trans hlam₂)
    calc
      min μ₂ lam₂ ^ α * ρ_i = ρ_i ^ (1 - α) * (min μ₂ lam₂ * ρ_i) ^ α := by
        rw [Real.mul_rpow hmin_pos.le hρ_pos.le, mul_left_comm,
          ← Real.rpow_add hρ_pos, sub_add_cancel, Real.rpow_one]
      _ ≤ ρ_i ^ (1 - α) * (Set.projIcc ρMin_next ρMax_next hBounds_next t : ℝ) ^ α :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (mul_pos hmin_pos hρ_pos).le ht_ge hα₀.le)
          (Real.rpow_nonneg hρ_pos.le (1 - α))
  · have habs_le : |(0 : ℝ)| ≤ 0 := by simp
    rw [ampAdmmRhoCoord_def, rhoTildeCoord_of_abs_le habs_le]
    set t := min ρHat_i (μ₁ * ρ_i)
    have ht_le : (Set.projIcc ρMin_next ρMax_next hBounds_next t : ℝ) ≤ max μ₁ lam₁ * ρ_i := by
      rw [Set.coe_projIcc]
      refine max_le ?_ ?_
      · exact (mul_le_mul_of_nonneg_left hρ_mem.1 hlam₁₀.le).trans
          (mul_le_mul_of_nonneg_right (le_max_right μ₁ lam₁) hρ_pos.le)
      · exact (min_le_right ρMax_next t).trans
          ((min_le_right ρHat_i (μ₁ * ρ_i)).trans
            (mul_le_mul_of_nonneg_right (le_max_left μ₁ lam₁) hρ_pos.le))
    have hproj_pos :
        0 < (Set.projIcc ρMin_next ρMax_next hBounds_next t : ℝ) :=
      lt_of_lt_of_le hMin_next_pos (Set.projIcc ρMin_next ρMax_next hBounds_next t).2.1
    have hmax_pos : 0 < max μ₁ lam₁ := lt_max_of_lt_left hμ₁₀
    calc
      ρ_i ^ (1 - α) * (Set.projIcc ρMin_next ρMax_next hBounds_next t : ℝ) ^ α ≤
        ρ_i ^ (1 - α) * (max μ₁ lam₁ * ρ_i) ^ α :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hproj_pos.le ht_le hα₀.le)
          (Real.rpow_nonneg hρ_pos.le (1 - α))
      _ = max μ₁ lam₁ ^ α * ρ_i := by
        rw [Real.mul_rpow hmax_pos.le hρ_pos.le, mul_left_comm,
          ← Real.rpow_add hρ_pos, sub_add_cancel, Real.rpow_one]

/-! ### Section III.B Remark: Full-Sequence Condensed-Sparse AMP-ADMM Equivalence -/

/-- **Section III.B Remark (lines 576–582)**: Running AMP-ADMM with clipped penalty updates
Eq. `(15)` on the sparse and condensed formulations with compatible initialization
$z_s^{(0)} = z_d^{(0)} + c_0$, $y_s^{(0)} = y_d^{(0)}$, $\rho_s^{(0)} = \rho_d^{(0)}$, and
sparse $w$-updates minimizing over $\mathcal{X} = \mathrm{range}(\Phi)$ (with unique condensed
$w$-minimizers) produces $w_s^{(k+1)} = F w_d^{(k+1)} + e_0$, identical dual iterates
$y_s^{(k)} = y_d^{(k)}$, shifted $z$-iterates $z_s^{(k)} = z_d^{(k)} + c_0$, identical penalty
sequences $\rho_s^{(k)} = \rho_d^{(k)}$, identical primal residuals
$r_{p,s}^{(k+1)} = r_{p,d}^{(k+1)}$, identical $z$-increments, and
$r_{d,d}^{(k+1)} = F^\top r_{d,s}^{(k+1)}$ for all $k \in \mathbb{N}$. -/
theorem sparse_condensed_admm_seq_equiv {n ns : Type*} [Fintype n] [Fintype ns] [Fintype m]
    (fd : EuclideanSpace ℝ n → ℝ) (fs : EuclideanSpace ℝ ns → ℝ)
    (F : Matrix ns n ℝ) (e₀ : EuclideanSpace ℝ ns)
    (Gd : Matrix m n ℝ) (Gs : Matrix m ns ℝ)
    (ad bd : EuclideanSpace ℝ m) (hab : ∀ i, ad i ≤ bd i)
    (hf_eq : ∀ w, fs (affineRolloutMap F e₀ w) = fd w)
    (hG_eq : Gs * F = Gd)
    (η μ₁ μ₂ ε α ρMin ρMax : ℝ) (hBounds : ρMin ≤ ρMax)
    {wd : ℕ → EuclideanSpace ℝ n} {ws : ℕ → EuclideanSpace ℝ ns}
    {zd zs yd ys : ℕ → EuclideanSpace ℝ m} {ρd ρs : ℕ → m → ℝ}
    (hwd_uniq : ∀ k w, IsAdmmWUpdate fd Gd (ρd k) (zd k) (yd k) w → w = wd (k + 1))
    (hws_step : ∀ k,
      ws (k + 1) ∈ Set.range (affineRolloutMap F e₀) ∧
        ∀ w ∈ Set.range (affineRolloutMap F e₀),
          admmWSubproblemObj fs Gs (ρs k) (zs k) (ys k) (ws (k + 1)) ≤
            admmWSubproblemObj fs Gs (ρs k) (zs k) (ys k) w)
    (hz₀ : zs 0 = zd 0 + WithLp.toLp 2 (Gs *ᵥ e₀.ofLp))
    (hy₀ : ys 0 = yd 0)
    (hρ₀ : ρs 0 = ρd 0)
    (hzd_step : ∀ k, zd (k + 1) = admmZUpdate Gd ad bd hab (ρd k) (wd (k + 1)) (yd k))
    (hzs_step : ∀ k, zs (k + 1) =
      admmZUpdate Gs (ad + WithLp.toLp 2 (Gs *ᵥ e₀.ofLp)) (bd + WithLp.toLp 2 (Gs *ᵥ e₀.ofLp))
        (fun i ↦ add_le_add_left (hab i) _) (ρs k) (ws (k + 1)) (ys k))
    (hyd_step : ∀ k, yd (k + 1) = admmYUpdate Gd (ρd k) (wd (k + 1)) (zd (k + 1)) (yd k))
    (hys_step : ∀ k, ys (k + 1) = admmYUpdate Gs (ρs k) (ws (k + 1)) (zs (k + 1)) (ys k))
    (hρd_step : ∀ k i, ρd (k + 1) i =
      ampAdmmRhoUpdate Gd η μ₁ μ₂ ε α ρMin ρMax hBounds
        (wd (k + 1)) (zd (k + 1)) (zd k) (yd (k + 1)) (ρd k) i)
    (hρs_step : ∀ k i, ρs (k + 1) i =
      ampAdmmRhoUpdate Gs η μ₁ μ₂ ε α ρMin ρMax hBounds
        (ws (k + 1)) (zs (k + 1)) (zs k) (ys (k + 1)) (ρs k) i) :
    let c₀ : EuclideanSpace ℝ m := WithLp.toLp 2 (Gs *ᵥ e₀.ofLp)
    (∀ k, zs k = zd k + c₀ ∧ ys k = yd k ∧ ρs k = ρd k) ∧
    (∀ k,
      ws (k + 1) = affineRolloutMap F e₀ (wd (k + 1)) ∧
      admmPrimalResidual Gs (ws (k + 1)) (zs (k + 1)) =
        admmPrimalResidual Gd (wd (k + 1)) (zd (k + 1)) ∧
      zs (k + 1) - zs k = zd (k + 1) - zd k ∧
      admmDualResidual Gd (ρd k) (zd (k + 1)) (zd k) =
        WithLp.toLp 2 (Fᵀ *ᵥ (admmDualResidual Gs (ρs k) (zs (k + 1)) (zs k)).ofLp)) := by
  intro c₀
  have hstep_w : ∀ k, zs k = zd k + c₀ → ys k = yd k → ρs k = ρd k →
      ws (k + 1) = affineRolloutMap F e₀ (wd (k + 1)) := by
    intro k hzk hyk hρk
    obtain ⟨⟨wTilde, hwTilde⟩, hmin_s⟩ := hws_step k
    rw [hzk, hyk, hρk, ← hwTilde] at hmin_s
    have hwTilde_min : IsAdmmWUpdate fd Gd (ρd k) (zd k) (yd k) wTilde :=
      (isAdmmWUpdate_sparse_iff_condensed fd fs F e₀ Gd Gs (ρd k) (zd k) (yd k)
        hf_eq hG_eq wTilde).mp hmin_s
    rw [← hwTilde, hwd_uniq k wTilde hwTilde_min]
  have hmain : ∀ k, zs k = zd k + c₀ ∧ ys k = yd k ∧ ρs k = ρd k := by
    intro k
    induction k with
    | zero => exact ⟨hz₀, hy₀, hρ₀⟩
    | succ k ih =>
      rcases ih with ⟨hz_ih, hy_ih, hρ_ih⟩
      have hw_k1 : ws (k + 1) = affineRolloutMap F e₀ (wd (k + 1)) :=
        hstep_w k hz_ih hy_ih hρ_ih
      have hstep :=
        (sparse_condensed_admm_step_equiv fd fs F e₀ Gd Gs ad bd hab (ρd k) (zd k) (yd k)
          hf_eq hG_eq).2 (wd (k + 1))
      have hzs_eq : zs (k + 1) = zd (k + 1) + c₀ := by
        rw [hzs_step k, hw_k1, hy_ih, hρ_ih, hzd_step k]
        exact hstep.1
      have hys_eq : ys (k + 1) = yd (k + 1) := by
        rw [hys_step k, hw_k1, hy_ih, hρ_ih, hzs_eq, hyd_step k, hzd_step k]
        simpa [hstep.1] using hstep.2.1
      have hz_diff : zs (k + 1) - zs k = zd (k + 1) - zd k := by
        rw [hzs_eq, hz_ih, add_sub_add_right_eq_sub]
      have hrp_eq :
          admmPrimalResidual Gs (ws (k + 1)) (zs (k + 1)) =
            admmPrimalResidual Gd (wd (k + 1)) (zd (k + 1)) := by
        rw [hw_k1, hzs_eq, hzd_step k]
        simpa [hstep.1] using hstep.2.2.2
      have hρ_eq : ρs (k + 1) = ρd (k + 1) := by
        funext i
        rw [hρs_step k i, hρd_step k i]
        simp only [ampAdmmRhoUpdate_def, rhoTildeUpdate_def, rhoHatUpdate_def,
          safeguardedRatio_def, hρ_ih, hys_eq, hrp_eq, hz_diff]
      exact ⟨hzs_eq, hys_eq, hρ_eq⟩
  refine ⟨hmain, fun k ↦ ?_⟩
  rcases hmain k with ⟨hz_k, hy_k, hρ_k⟩
  rcases hmain (k + 1) with ⟨hz_k1, _, _⟩
  have hw_k1 : ws (k + 1) = affineRolloutMap F e₀ (wd (k + 1)) := hstep_w k hz_k hy_k hρ_k
  have hstep :=
    (sparse_condensed_admm_step_equiv fd fs F e₀ Gd Gs ad bd hab (ρd k) (zd k) (yd k)
      hf_eq hG_eq).2 (wd (k + 1))
  have hrp_eq :
      admmPrimalResidual Gs (ws (k + 1)) (zs (k + 1)) =
        admmPrimalResidual Gd (wd (k + 1)) (zd (k + 1)) := by
    rw [hw_k1, hz_k1, hzd_step k]
    simpa [hstep.1] using hstep.2.2.2
  have hz_diff : zs (k + 1) - zs k = zd (k + 1) - zd k := by
    rw [hz_k1, hz_k, add_sub_add_right_eq_sub]
  refine ⟨hw_k1, hrp_eq, hz_diff, ?_⟩
  rw [hρ_k]
  exact admmDualResidual_condensed_eq_transpose_sparse F Gd Gs hG_eq (ρd k) hz_diff

end PostIdentificationAnalysis

end Papers.arxiv_2609_12992
