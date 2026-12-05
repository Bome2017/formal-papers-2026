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
public import Papers.arxiv_2609_13310.MutantEquilibria

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Coexistence Equilibria of the Full Quasispecies Model

Formalization of the coexistence discriminant, corrected equilibria $\mathbf{x}_4^*$ and
$\mathbf{x}_5^*$, literal printed formulas from Section 3.1.1 (`Turner_et_al_JMB.tex` L212),
Proposition 3 bound $\varepsilon_{\max}^{\mathrm{coex}}(\omega)$, complete
five-equilibrium classification in $\mathcal{D}$, admissibility, a Zone 5 witness, and refutations
of the printed $x_{1(4,5)}$ formula under standard Lean axioms (`arXiv:2609.13310v1`).

## Main declarations

- `fullEq45Disc`, `fullEq4`, `fullEq5`, `fullEq45EpsThreshold`: discriminant, corrected
  equilibria, and Proposition 3 bound; `fullVectorField_fullEq4_eq_zero`,
  `fullVectorField_fullEq5_eq_zero`, `eq_fullEq1_to_fullEq5_of_mem_fullDomain`: verification and
  classification; `prop3_fullEq4_and_fullEq5_mem_fullDomain`, `zone5Point`,
  `zone5Point_admissible`: admissibility in $\mathcal{D}$ and Zone 5 witness.
- `fullEq4Printed`, `fullEq5Printed`, `fullVectorField_fullEq4Printed_ne_zero`,
  `fullVectorField_fullEq5Printed_ne_zero`, `zone5Point_printed_not_equilibrium`: printed formulas
  and refutations of $-\beta(\delta - \varepsilon/r_1)$ at L212 (`Turner_et_al_JMB.tex`).

## Source correspondence & formalization notes

- Section 3.1.1 (`Turner_et_al_JMB.tex` L208–219), Proposition 3 (`\label{eq:eq4y5}`, L240–245),
  Appendix A.2 (L1070–1225), Table 1 Zone 5 (`\label{tab:eigenvalues}`, L306).
- Statement discrepancy (`Turner_et_al_JMB.tex` L212, `arXiv:2609.13310v1`): printed $x_{1(4,5)}$
  uses $-\beta(\delta - \varepsilon/r_1)$ instead of $-\beta(\delta + \varepsilon/r_1)$, refuted by
  `fullVectorField_fullEq4Printed_ne_zero`, `fullVectorField_fullEq5Printed_ne_zero`, and
  `zone5Point_printed_not_equilibrium`.
-/

public section

namespace Papers.arxiv_2609_13310

/-! ### Coexistence discriminant, equilibrium formulas, and degradation threshold -/

/-- Coexistence quadratic discriminant
$(\delta(\alpha - \beta) + \varepsilon(\alpha - \beta/r_1))^2 -
4\delta\varepsilon^2(2\gamma - 1)(\alpha - \beta)$. -/
noncomputable def fullEq45Disc (ω : Fin 6 → ℝ) : ℝ :=
  (paramDelta ω * (paramAlpha ω - paramBeta ω) + ω 5 * (paramAlpha ω - paramBeta ω / ω 4)) ^ 2 -
    4 * paramDelta ω * (ω 5) ^ 2 * (2 * ω 2 - 1) * (paramAlpha ω - paramBeta ω)

theorem fullEq45Disc_def (ω : Fin 6 → ℝ) : fullEq45Disc ω =
    (paramDelta ω * (paramAlpha ω - paramBeta ω) + ω 5 * (paramAlpha ω - paramBeta ω / ω 4)) ^ 2 -
      4 * paramDelta ω * (ω 5) ^ 2 * (2 * ω 2 - 1) * (paramAlpha ω - paramBeta ω) := by rfl

private noncomputable def coexistBranch (ω : Fin 6 → ℝ) (s : ℝ) : Fin 4 → ℝ :=
  mkState4
    (paramAlpha ω * (-paramAlpha ω * (paramDelta ω + ω 5) + paramBeta ω * (paramDelta ω +
      ω 5 / ω 4) - s) / (ω 0 * paramDelta ω * (4 * ω 2 - 2) * (paramAlpha ω - paramBeta ω)))
    (ω 3 * (paramAlpha ω * (paramDelta ω + ω 5) - paramBeta ω * (paramDelta ω + ω 5 / ω 4) + s) /
      ((4 * ω 2 - 2) * (ω 3 - 1) * (paramAlpha ω - paramBeta ω)))
    (paramAlpha ω * (paramAlpha ω * (paramDelta ω - ω 5) - paramBeta ω * (paramDelta ω -
      ω 5 / ω 4) + s) / (2 * paramDelta ω * (paramAlpha ω + (1 - 2 * ω 2) * ω 5 -
      ω 2 * ω 1 * ω 3) * (paramAlpha ω - paramBeta ω)))
    (ω 1 * ω 3 * (-paramAlpha ω * (paramDelta ω - ω 5) + paramBeta ω * (paramDelta ω -
      ω 5 / ω 4) - s) / (2 * (ω 3 - 1) * (paramAlpha ω + (1 - 2 * ω 2) * ω 5 -
      ω 2 * ω 1 * ω 3) * (paramAlpha ω - paramBeta ω)))

/-- Corrected upper-branch coexistence equilibrium $\mathbf{x}_4^*(\omega)$ with
$-\beta(\delta + \varepsilon/r_1)$ in the $x_1$ numerator and upper signs on the radical. -/
noncomputable def fullEq4 (ω : Fin 6 → ℝ) : Fin 4 → ℝ :=
  coexistBranch ω (Real.sqrt (fullEq45Disc ω))

theorem fullEq4_def (ω : Fin 6 → ℝ) : fullEq4 ω = mkState4
    (paramAlpha ω * (-paramAlpha ω * (paramDelta ω + ω 5) + paramBeta ω * (paramDelta ω +
      ω 5 / ω 4) - Real.sqrt (fullEq45Disc ω)) /
      (ω 0 * paramDelta ω * (4 * ω 2 - 2) * (paramAlpha ω - paramBeta ω)))
    (ω 3 * (paramAlpha ω * (paramDelta ω + ω 5) - paramBeta ω * (paramDelta ω + ω 5 / ω 4) +
      Real.sqrt (fullEq45Disc ω)) / ((4 * ω 2 - 2) * (ω 3 - 1) * (paramAlpha ω - paramBeta ω)))
    (paramAlpha ω * (paramAlpha ω * (paramDelta ω - ω 5) - paramBeta ω * (paramDelta ω -
      ω 5 / ω 4) + Real.sqrt (fullEq45Disc ω)) / (2 * paramDelta ω * (paramAlpha ω +
      (1 - 2 * ω 2) * ω 5 - ω 2 * ω 1 * ω 3) * (paramAlpha ω - paramBeta ω)))
    (ω 1 * ω 3 * (-paramAlpha ω * (paramDelta ω - ω 5) + paramBeta ω * (paramDelta ω -
      ω 5 / ω 4) - Real.sqrt (fullEq45Disc ω)) / (2 * (ω 3 - 1) * (paramAlpha ω +
      (1 - 2 * ω 2) * ω 5 - ω 2 * ω 1 * ω 3) * (paramAlpha ω - paramBeta ω))) := by rfl

@[simp, grind =] lemma fullEq4_zero (ω : Fin 6 → ℝ) : fullEq4 ω 0 =
    paramAlpha ω * (-paramAlpha ω * (paramDelta ω + ω 5) + paramBeta ω * (paramDelta ω +
      ω 5 / ω 4) - Real.sqrt (fullEq45Disc ω)) /
      (ω 0 * paramDelta ω * (4 * ω 2 - 2) * (paramAlpha ω - paramBeta ω)) := by simp [fullEq4_def]
@[simp, grind =] lemma fullEq4_one (ω : Fin 6 → ℝ) : fullEq4 ω 1 =
    ω 3 * (paramAlpha ω * (paramDelta ω + ω 5) - paramBeta ω * (paramDelta ω + ω 5 / ω 4) +
      Real.sqrt (fullEq45Disc ω)) /
      ((4 * ω 2 - 2) * (ω 3 - 1) * (paramAlpha ω - paramBeta ω)) := by simp [fullEq4_def]
@[simp, grind =] lemma fullEq4_two (ω : Fin 6 → ℝ) : fullEq4 ω 2 =
    paramAlpha ω * (paramAlpha ω * (paramDelta ω - ω 5) - paramBeta ω * (paramDelta ω -
      ω 5 / ω 4) + Real.sqrt (fullEq45Disc ω)) / (2 * paramDelta ω * (paramAlpha ω +
      (1 - 2 * ω 2) * ω 5 - ω 2 * ω 1 * ω 3) * (paramAlpha ω - paramBeta ω)) := by
  simp [fullEq4_def]
@[simp, grind =] lemma fullEq4_three (ω : Fin 6 → ℝ) : fullEq4 ω 3 =
    ω 1 * ω 3 * (-paramAlpha ω * (paramDelta ω - ω 5) + paramBeta ω * (paramDelta ω -
      ω 5 / ω 4) - Real.sqrt (fullEq45Disc ω)) / (2 * (ω 3 - 1) * (paramAlpha ω +
      (1 - 2 * ω 2) * ω 5 - ω 2 * ω 1 * ω 3) * (paramAlpha ω - paramBeta ω)) := by
  simp [fullEq4_def]

/-- Corrected lower-branch coexistence equilibrium $\mathbf{x}_5^*(\omega)$ with
$-\beta(\delta + \varepsilon/r_1)$ in the $x_1$ numerator and lower signs on the radical. -/
noncomputable def fullEq5 (ω : Fin 6 → ℝ) : Fin 4 → ℝ :=
  coexistBranch ω (-Real.sqrt (fullEq45Disc ω))

theorem fullEq5_def (ω : Fin 6 → ℝ) : fullEq5 ω = mkState4
    (paramAlpha ω * (-paramAlpha ω * (paramDelta ω + ω 5) + paramBeta ω * (paramDelta ω +
      ω 5 / ω 4) + Real.sqrt (fullEq45Disc ω)) /
      (ω 0 * paramDelta ω * (4 * ω 2 - 2) * (paramAlpha ω - paramBeta ω)))
    (ω 3 * (paramAlpha ω * (paramDelta ω + ω 5) - paramBeta ω * (paramDelta ω + ω 5 / ω 4) -
      Real.sqrt (fullEq45Disc ω)) / ((4 * ω 2 - 2) * (ω 3 - 1) * (paramAlpha ω - paramBeta ω)))
    (paramAlpha ω * (paramAlpha ω * (paramDelta ω - ω 5) - paramBeta ω * (paramDelta ω -
      ω 5 / ω 4) - Real.sqrt (fullEq45Disc ω)) / (2 * paramDelta ω * (paramAlpha ω +
      (1 - 2 * ω 2) * ω 5 - ω 2 * ω 1 * ω 3) * (paramAlpha ω - paramBeta ω)))
    (ω 1 * ω 3 * (-paramAlpha ω * (paramDelta ω - ω 5) + paramBeta ω * (paramDelta ω -
      ω 5 / ω 4) + Real.sqrt (fullEq45Disc ω)) / (2 * (ω 3 - 1) * (paramAlpha ω +
      (1 - 2 * ω 2) * ω 5 - ω 2 * ω 1 * ω 3) * (paramAlpha ω - paramBeta ω))) := by
  apply ext_state4 <;> simp [fullEq5, coexistBranch, sub_eq_add_neg]

@[simp, grind =] lemma fullEq5_zero (ω : Fin 6 → ℝ) : fullEq5 ω 0 =
    paramAlpha ω * (-paramAlpha ω * (paramDelta ω + ω 5) + paramBeta ω * (paramDelta ω +
      ω 5 / ω 4) + Real.sqrt (fullEq45Disc ω)) /
      (ω 0 * paramDelta ω * (4 * ω 2 - 2) * (paramAlpha ω - paramBeta ω)) := by simp [fullEq5_def]
@[simp, grind =] lemma fullEq5_one (ω : Fin 6 → ℝ) : fullEq5 ω 1 =
    ω 3 * (paramAlpha ω * (paramDelta ω + ω 5) - paramBeta ω * (paramDelta ω + ω 5 / ω 4) -
      Real.sqrt (fullEq45Disc ω)) /
      ((4 * ω 2 - 2) * (ω 3 - 1) * (paramAlpha ω - paramBeta ω)) := by simp [fullEq5_def]
@[simp, grind =] lemma fullEq5_two (ω : Fin 6 → ℝ) : fullEq5 ω 2 =
    paramAlpha ω * (paramAlpha ω * (paramDelta ω - ω 5) - paramBeta ω * (paramDelta ω -
      ω 5 / ω 4) - Real.sqrt (fullEq45Disc ω)) / (2 * paramDelta ω * (paramAlpha ω +
      (1 - 2 * ω 2) * ω 5 - ω 2 * ω 1 * ω 3) * (paramAlpha ω - paramBeta ω)) := by
  simp [fullEq5_def]
@[simp, grind =] lemma fullEq5_three (ω : Fin 6 → ℝ) : fullEq5 ω 3 =
    ω 1 * ω 3 * (-paramAlpha ω * (paramDelta ω - ω 5) + paramBeta ω * (paramDelta ω -
      ω 5 / ω 4) + Real.sqrt (fullEq45Disc ω)) / (2 * (ω 3 - 1) * (paramAlpha ω +
      (1 - 2 * ω 2) * ω 5 - ω 2 * ω 1 * ω 3) * (paramAlpha ω - paramBeta ω)) := by
  simp [fullEq5_def]

/-- Literal printed upper-branch expression for $\mathbf{x}_4^*(\omega)$ from
`Turner_et_al_JMB.tex` line 212, with $-\beta(\delta - \varepsilon/r_1)$ in $x_1$. -/
noncomputable def fullEq4Printed (ω : Fin 6 → ℝ) : Fin 4 → ℝ :=
  mkState4 (fullEq4 ω 0)
    (ω 3 * (paramAlpha ω * (paramDelta ω + ω 5) - paramBeta ω * (paramDelta ω - ω 5 / ω 4) +
      Real.sqrt (fullEq45Disc ω)) / ((4 * ω 2 - 2) * (ω 3 - 1) * (paramAlpha ω - paramBeta ω)))
    (fullEq4 ω 2) (fullEq4 ω 3)

theorem fullEq4Printed_def (ω : Fin 6 → ℝ) : fullEq4Printed ω = mkState4 (fullEq4 ω 0)
    (ω 3 * (paramAlpha ω * (paramDelta ω + ω 5) - paramBeta ω * (paramDelta ω - ω 5 / ω 4) +
      Real.sqrt (fullEq45Disc ω)) / ((4 * ω 2 - 2) * (ω 3 - 1) * (paramAlpha ω - paramBeta ω)))
    (fullEq4 ω 2) (fullEq4 ω 3) := by rfl

@[simp, grind =] lemma fullEq4Printed_zero (ω : Fin 6 → ℝ) :
    fullEq4Printed ω 0 = fullEq4 ω 0 := by simp [fullEq4Printed_def]
@[simp, grind =] lemma fullEq4Printed_one (ω : Fin 6 → ℝ) : fullEq4Printed ω 1 =
    ω 3 * (paramAlpha ω * (paramDelta ω + ω 5) - paramBeta ω * (paramDelta ω - ω 5 / ω 4) +
      Real.sqrt (fullEq45Disc ω)) /
      ((4 * ω 2 - 2) * (ω 3 - 1) * (paramAlpha ω - paramBeta ω)) := by simp [fullEq4Printed_def]
@[simp, grind =] lemma fullEq4Printed_two (ω : Fin 6 → ℝ) :
    fullEq4Printed ω 2 = fullEq4 ω 2 := by simp [fullEq4Printed_def]
@[simp, grind =] lemma fullEq4Printed_three (ω : Fin 6 → ℝ) :
    fullEq4Printed ω 3 = fullEq4 ω 3 := by simp [fullEq4Printed_def]

/-- Literal printed lower-branch expression for $\mathbf{x}_5^*(\omega)$ from
`Turner_et_al_JMB.tex` line 212, with $-\beta(\delta - \varepsilon/r_1)$ in $x_1$. -/
noncomputable def fullEq5Printed (ω : Fin 6 → ℝ) : Fin 4 → ℝ :=
  mkState4 (fullEq5 ω 0)
    (ω 3 * (paramAlpha ω * (paramDelta ω + ω 5) - paramBeta ω * (paramDelta ω - ω 5 / ω 4) -
      Real.sqrt (fullEq45Disc ω)) / ((4 * ω 2 - 2) * (ω 3 - 1) * (paramAlpha ω - paramBeta ω)))
    (fullEq5 ω 2) (fullEq5 ω 3)

theorem fullEq5Printed_def (ω : Fin 6 → ℝ) : fullEq5Printed ω = mkState4 (fullEq5 ω 0)
    (ω 3 * (paramAlpha ω * (paramDelta ω + ω 5) - paramBeta ω * (paramDelta ω - ω 5 / ω 4) -
      Real.sqrt (fullEq45Disc ω)) / ((4 * ω 2 - 2) * (ω 3 - 1) * (paramAlpha ω - paramBeta ω)))
    (fullEq5 ω 2) (fullEq5 ω 3) := by rfl

@[simp, grind =] lemma fullEq5Printed_zero (ω : Fin 6 → ℝ) :
    fullEq5Printed ω 0 = fullEq5 ω 0 := by simp [fullEq5Printed_def]
@[simp, grind =] lemma fullEq5Printed_one (ω : Fin 6 → ℝ) : fullEq5Printed ω 1 =
    ω 3 * (paramAlpha ω * (paramDelta ω + ω 5) - paramBeta ω * (paramDelta ω - ω 5 / ω 4) -
      Real.sqrt (fullEq45Disc ω)) /
      ((4 * ω 2 - 2) * (ω 3 - 1) * (paramAlpha ω - paramBeta ω)) := by simp [fullEq5Printed_def]
@[simp, grind =] lemma fullEq5Printed_two (ω : Fin 6 → ℝ) :
    fullEq5Printed ω 2 = fullEq5 ω 2 := by simp [fullEq5Printed_def]
@[simp, grind =] lemma fullEq5Printed_three (ω : Fin 6 → ℝ) :
    fullEq5Printed ω 3 = fullEq5 ω 3 := by simp [fullEq5Printed_def]

/-- Critical degradation bound of Proposition 3 ensuring real and biologically admissible
coexistence equilibria $\mathbf{x}_4^*$ and $\mathbf{x}_5^*$. -/
noncomputable def fullEq45EpsThreshold (ω : Fin 6 → ℝ) : ℝ :=
  ω 2 * (1 - ω 3) * (ω 1 * ω 2 * ω 3 * ω 4 - ω 0 * (1 - 2 * ω 2 + ω 2 * ω 3)) /
    (ω 1 * ω 2 * ω 3 - ω 0 * (1 - 2 * ω 2 + ω 2 * ω 3) +
      2 * Real.sqrt ((1 - 2 * ω 2) * ω 2 * (1 - ω 3) *
        (ω 0 * (1 - 2 * ω 2 + ω 2 * ω 3) - ω 1 * ω 4 * ω 2 * ω 3)))

theorem fullEq45EpsThreshold_def (ω : Fin 6 → ℝ) : fullEq45EpsThreshold ω =
    ω 2 * (1 - ω 3) * (ω 1 * ω 2 * ω 3 * ω 4 - ω 0 * (1 - 2 * ω 2 + ω 2 * ω 3)) /
      (ω 1 * ω 2 * ω 3 - ω 0 * (1 - 2 * ω 2 + ω 2 * ω 3) +
        2 * Real.sqrt ((1 - 2 * ω 2) * ω 2 * (1 - ω 3) *
          (ω 0 * (1 - 2 * ω 2 + ω 2 * ω 3) - ω 1 * ω 4 * ω 2 * ω 3))) := by rfl

/-! ### Parameter sign lemmas and vector-field verification -/

private lemma coexist_signs {ω : Fin 6 → ℝ} (hω : ω ∈ paramDomainOmega)
    (hμ : ω 3 ≤ 2 - 1 / ω 2) :
    1 / 2 < ω 2 ∧ paramAlpha ω ≤ 0 ∧ 0 < paramBeta ω ∧ paramDelta ω < 0 ∧
      paramAlpha ω - paramBeta ω < 0 ∧ paramAlpha ω - paramBeta ω / ω 4 < 0 ∧
      paramAlpha ω + (1 - 2 * ω 2) * ω 5 - ω 2 * ω 1 * ω 3 < 0 := by
  rcases (mem_paramDomainOmega_iff ω).mp hω with ⟨hk₀, _, hk₁, _, hγ, _, hμp, hμl, hr₁, _, hε⟩
  have hγ_half : 1 / 2 < ω 2 := by
    linarith [show 1 < 2 * ω 2 from (div_lt_iff₀ hγ).mp (by linarith)]
  have hα : paramAlpha ω ≤ 0 := by
    have hmul := mul_le_mul_of_nonneg_left hμ hγ.le
    rw [mul_sub, mul_one_div_cancel hγ.ne'] at hmul
    rw [paramAlpha_def]; exact mul_nonpos_of_nonneg_of_nonpos hk₀.le (by linarith)
  have hβ : 0 < paramBeta ω := by rw [paramBeta_def]; positivity
  have hδ : paramDelta ω < 0 := by
    rw [paramDelta_def]; exact mul_neg_of_pos_of_neg hγ (by linarith)
  have hpos : 0 < ω 2 * ω 1 * ω 3 := by positivity
  have hP₁ : paramAlpha ω - paramBeta ω / ω 4 < 0 := by
    rw [paramBeta_def, show ω 1 * ω 4 * ω 2 * ω 3 / ω 4 = ω 2 * ω 1 * ω 3 by field_simp [hr₁.ne']]
    linarith
  have hM₀ : paramAlpha ω + (1 - 2 * ω 2) * ω 5 - ω 2 * ω 1 * ω 3 < 0 := by
    linarith [mul_neg_of_neg_of_pos (by linarith : 1 - 2 * ω 2 < 0) hε]
  exact ⟨hγ_half, hα, hβ, hδ, by linarith, hP₁, hM₀⟩

private lemma coexist_denoms_ne_zero {ω : Fin 6 → ℝ} (hω : ω ∈ paramDomainOmega)
    (hμ : ω 3 ≤ 2 - 1 / ω 2) :
    ω 0 ≠ 0 ∧ ω 2 ≠ 0 ∧ ω 4 ≠ 0 ∧ paramDelta ω ≠ 0 ∧ 4 * ω 2 - 2 ≠ 0 ∧ ω 3 - 1 ≠ 0 ∧
      paramAlpha ω - paramBeta ω ≠ 0 ∧
      paramAlpha ω + (1 - 2 * ω 2) * ω 5 - ω 2 * ω 1 * ω 3 ≠ 0 := by
  rcases coexist_signs hω hμ with ⟨hγ_half, _, _, hδ_neg, hαβ_neg, _, hM₀_neg⟩
  rcases (mem_paramDomainOmega_iff ω).mp hω with ⟨hk₀, _, _, _, _, _, _, hμl, hr₁, _, _⟩
  exact ⟨hk₀.ne', by linarith, hr₁.ne', hδ_neg.ne, by linarith, sub_ne_zero.mpr hμl.ne,
    hαβ_neg.ne, hM₀_neg.ne⟩

private lemma four_delta_eps_sq_pos {ω : Fin 6 → ℝ} (hω : ω ∈ paramDomainOmega)
    (hμ : ω 3 ≤ 2 - 1 / ω 2) :
    0 < 4 * paramDelta ω * (ω 5) ^ 2 * (2 * ω 2 - 1) * (paramAlpha ω - paramBeta ω) := by
  rcases coexist_signs hω hμ with ⟨hγ_half, _, _, hδ_neg, hαβ_neg, _, _⟩
  rcases (mem_paramDomainOmega_iff ω).mp hω with ⟨_, _, _, _, _, _, _, _, _, _, hε_pos⟩
  convert mul_pos (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 4) (sq_pos_of_pos hε_pos))
    (by linarith : 0 < 2 * ω 2 - 1)) (mul_pos_iff.mpr (Or.inr ⟨hδ_neg, hαβ_neg⟩)) using 1; ring

private lemma invariantLinearForm_coexistBranch {ω : Fin 6 → ℝ} (hω : ω ∈ paramDomainOmega)
    (hμ : ω 3 ≤ 2 - 1 / ω 2) (s : ℝ) :
    invariantLinearForm (ω 2) (ω 3) (coexistBranch ω s) = 0 := by
  rcases coexist_denoms_ne_zero hω hμ with
    ⟨hk₀_ne, hγ_ne, hr₁_ne, hδ_ne, h4γ_ne, hμ1_ne, hαβ_ne, _⟩
  rw [invariantLinearForm_def]; simp only [coexistBranch, mkState4_zero, mkState4_one]
  field_simp [hk₀_ne, hδ_ne, h4γ_ne, hμ1_ne, hαβ_ne]
  rw [paramAlpha_def, paramBeta_def, paramDelta_def]; field_simp [hr₁_ne, hγ_ne]; ring

/-- The corrected branch $\mathbf{x}_4^*(\omega)$ lies on $\Lambda(\mathbf{x}) = 0$. -/
theorem invariantLinearForm_fullEq4_eq_zero {ω : Fin 6 → ℝ} (hω : ω ∈ paramDomainOmega)
    (hμ : ω 3 ≤ 2 - 1 / ω 2) : invariantLinearForm (ω 2) (ω 3) (fullEq4 ω) = 0 :=
  invariantLinearForm_coexistBranch hω hμ _

/-- The corrected branch $\mathbf{x}_5^*(\omega)$ lies on $\Lambda(\mathbf{x}) = 0$. -/
theorem invariantLinearForm_fullEq5_eq_zero {ω : Fin 6 → ℝ} (hω : ω ∈ paramDomainOmega)
    (hμ : ω 3 ≤ 2 - 1 / ω 2) : invariantLinearForm (ω 2) (ω 3) (fullEq5 ω) = 0 :=
  invariantLinearForm_coexistBranch hω hμ _

/-- Whenever $\mathbf{x}_4^*(\omega) \in \mathcal{D}$, it lies in $\mathcal{A}$. -/
theorem fullEq4_mem_invariantSetA {ω : Fin 6 → ℝ} (hω : ω ∈ paramDomainOmega)
    (hμ : ω 3 ≤ 2 - 1 / ω 2) (hmem : fullEq4 ω ∈ fullDomain) :
    fullEq4 ω ∈ invariantSetA (ω 2) (ω 3) :=
  (mem_invariantSetA_iff (ω 2) (ω 3) (fullEq4 ω)).mpr
    ⟨hmem, invariantLinearForm_fullEq4_eq_zero hω hμ⟩

/-- Whenever $\mathbf{x}_5^*(\omega) \in \mathcal{D}$, it lies in $\mathcal{A}$. -/
theorem fullEq5_mem_invariantSetA {ω : Fin 6 → ℝ} (hω : ω ∈ paramDomainOmega)
    (hμ : ω 3 ≤ 2 - 1 / ω 2) (hmem : fullEq5 ω ∈ fullDomain) :
    fullEq5 ω ∈ invariantSetA (ω 2) (ω 3) :=
  (mem_invariantSetA_iff (ω 2) (ω 3) (fullEq5 ω)).mpr
    ⟨hmem, invariantLinearForm_fullEq5_eq_zero hω hμ⟩

private lemma coexistBranch_sum_x {ω : Fin 6 → ℝ} (hω : ω ∈ paramDomainOmega)
    (hμ : ω 3 ≤ 2 - 1 / ω 2) (s : ℝ) :
    coexistBranch ω s 0 + coexistBranch ω s 1 =
      (paramDelta ω * (paramAlpha ω - paramBeta ω) +
        ω 5 * (paramAlpha ω - paramBeta ω / ω 4) + s) /
        (2 * paramDelta ω * (paramAlpha ω - paramBeta ω)) := by
  rcases coexist_denoms_ne_zero hω hμ with
    ⟨hk₀_ne, hγ_ne, hr₁_ne, hδ_ne, h4γ_ne, hμ1_ne, hαβ_ne, _⟩
  simp only [coexistBranch, mkState4_zero, mkState4_one]
  field_simp [hk₀_ne, hδ_ne, h4γ_ne, hμ1_ne, hαβ_ne]
  rw [paramAlpha_def, paramBeta_def, paramDelta_def]; field_simp [hr₁_ne, hγ_ne]; ring

private lemma coexistBranch_sum_p {ω : Fin 6 → ℝ} (hω : ω ∈ paramDomainOmega)
    (hμ : ω 3 ≤ 2 - 1 / ω 2) (s : ℝ) :
    coexistBranch ω s 2 + coexistBranch ω s 3 =
      (paramAlpha ω - ω 2 * ω 1 * ω 3) * (paramDelta ω * (paramAlpha ω - paramBeta ω) -
        ω 5 * (paramAlpha ω - paramBeta ω / ω 4) + s) /
        (2 * paramDelta ω * (paramAlpha ω + (1 - 2 * ω 2) * ω 5 - ω 2 * ω 1 * ω 3) *
          (paramAlpha ω - paramBeta ω)) := by
  rcases coexist_denoms_ne_zero hω hμ with ⟨_, hγ_ne, hr₁_ne, hδ_ne, _, hμ1_ne, hαβ_ne, hM₀_ne⟩
  simp only [coexistBranch, mkState4_two, mkState4_three]
  field_simp [hδ_ne, hμ1_ne, hαβ_ne, hM₀_ne]
  rw [paramAlpha_def, paramBeta_def, paramDelta_def]; field_simp [hr₁_ne, hγ_ne]; ring

private lemma fullVectorField_coexistBranch_eq_zero {ω : Fin 6 → ℝ} (hω : ω ∈ paramDomainOmega)
    (hμ : ω 3 ≤ 2 - 1 / ω 2) (s : ℝ) (hs : s ^ 2 = fullEq45Disc ω) :
    fullVectorField 1 (ω 4) (ω 3) (ω 2) (ω 0) (ω 1) (ω 5) (ω 5) (coexistBranch ω s) = 0 := by
  rcases coexist_denoms_ne_zero hω hμ with
    ⟨hk₀_ne, _, hr₁_ne, hδ_ne, h4γ_ne, hμ1_ne, hαβ_ne, hM₀_ne⟩
  have h2γ_ne : 2 * ω 2 - 1 ≠ 0 := fun h ↦ h4γ_ne (by linarith)
  set α := paramAlpha ω; set β := paramBeta ω; set δ := paramDelta ω
  set S := δ * (α - β) + ω 5 * (α - β / ω 4); set T := δ * (α - β) - ω 5 * (α - β / ω 4)
  set P₁ := α - β / ω 4; set M₀ := α + (1 - 2 * ω 2) * ω 5 - ω 2 * ω 1 * ω 3
  have hδ_eq : δ = ω 2 * (ω 3 - 1) := paramDelta_def ω
  have hβ_eq : β = ω 1 * ω 4 * ω 2 * ω 3 := paramBeta_def ω
  have hP₁_eq : P₁ = α - ω 2 * ω 1 * ω 3 := by dsimp [P₁]; rw [hβ_eq]; field_simp [hr₁_ne]
  have hM₀_eq : M₀ = P₁ - (2 * ω 2 - 1) * ω 5 := by dsimp [M₀]; rw [hP₁_eq]; ring
  have hs_S : s ^ 2 = S ^ 2 - 4 * δ * (ω 5) ^ 2 * (2 * ω 2 - 1) * (α - β) := by
    simpa [fullEq45Disc_def, S, α, β, δ] using hs
  have hd2δM₀αβ := mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hδ_ne) hM₀_ne) hαβ_ne
  have hd2δ2γ := mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hδ_ne) h2γ_ne) hαβ_ne
  have hx0_eq : ω 0 * coexistBranch ω s 0 =
      -α * ((S + s) / (2 * δ * (2 * ω 2 - 1) * (α - β))) := by
    simp only [coexistBranch, mkState4_zero]
    rw [show -α * (δ + ω 5) + β * (δ + ω 5 / ω 4) - s = -(S + s) by dsimp [S]; ring,
      mul_div_assoc', ← mul_div_assoc (-α), div_eq_div_iff
        (mul_ne_zero (mul_ne_zero (mul_ne_zero hk₀_ne hδ_ne) h4γ_ne) hαβ_ne) hd2δ2γ]; ring
  have hx1_eq : coexistBranch ω s 1 =
      ω 2 * ω 3 * (S + s) / (2 * δ * (2 * ω 2 - 1) * (α - β)) := by
    simp only [coexistBranch, mkState4_one]
    rw [div_eq_div_iff (mul_ne_zero (mul_ne_zero h4γ_ne hμ1_ne) hαβ_ne) hd2δ2γ, hδ_eq]
    dsimp [S]; ring
  have hp0_eq : coexistBranch ω s 2 = α * (T + s) / (2 * δ * M₀ * (α - β)) := by
    simp only [coexistBranch, mkState4_two]; congr 1; dsimp [T]; ring
  have hp1_eq : coexistBranch ω s 3 = -ω 2 * ω 1 * ω 3 * (T + s) / (2 * δ * M₀ * (α - β)) := by
    simp only [coexistBranch, mkState4_three]
    rw [div_eq_div_iff (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hμ1_ne) hM₀_ne) hαβ_ne)
      hd2δM₀αβ, hδ_eq]; dsimp [T]; ring
  have hsum_x : coexistBranch ω s 0 + coexistBranch ω s 1 = (S + s) / (2 * δ * (α - β)) := by
    simpa [S, α, β, δ] using coexistBranch_sum_x hω hμ s
  have hsum_p : coexistBranch ω s 2 + coexistBranch ω s 3 =
      P₁ * (T + s) / (2 * δ * M₀ * (α - β)) := by
    rw [hP₁_eq]; simpa [T, α, β, δ, M₀] using coexistBranch_sum_p hω hμ s
  have hprod_p : coexistBranch ω s 2 + ω 4 * coexistBranch ω s 3 = (T + s) / (2 * δ * M₀) := by
    rw [hp0_eq, hp1_eq]; field_simp [hδ_ne, hM₀_ne, hαβ_ne]; rw [hβ_eq]; ring
  have hRX : (1 - ω 3) * ω 2 * (1 * coexistBranch ω s 2 + ω 4 * coexistBranch ω s 3) *
      (1 - coexistBranch ω s 0 - coexistBranch ω s 1) = ω 5 := by
    rw [show 1 - coexistBranch ω s 0 - coexistBranch ω s 1 =
      1 - (coexistBranch ω s 0 + coexistBranch ω s 1) by ring, hsum_x, one_mul, hprod_p]
    field_simp [hδ_ne, hM₀_ne, hαβ_ne]
    rw [show (1 - ω 3) * ω 2 * (T + s) * (2 * δ * (α - β) - (S + s)) =
      (1 - ω 3) * ω 2 * (T ^ 2 - s ^ 2) by dsimp [S, T]; ring, hs_S, hM₀_eq]
    dsimp [S, T, P₁]; rw [hδ_eq]; ring
  have hlin : ω 2 * ω 3 * coexistBranch ω s 0 +
      (1 + ω 2 * (ω 3 - 2)) * coexistBranch ω s 1 = 0 := by
    simpa [invariantLinearForm_def] using invariantLinearForm_coexistBranch hω hμ s
  have hF2_core : ((S + s) / (2 * δ * (2 * ω 2 - 1) * (α - β))) *
      (1 - (coexistBranch ω s 2 + coexistBranch ω s 3)) +
      ω 5 * ((T + s) / (2 * δ * M₀ * (α - β))) = 0 := by
    rw [hsum_p, one_sub_div hd2δM₀αβ, div_mul_div_comm, ← mul_div_assoc (ω 5),
      div_add_div _ _ (mul_ne_zero hd2δ2γ hd2δM₀αβ) hd2δM₀αβ, div_eq_zero_iff]; left
    have hTS : (T + s) * (S + s) =
        2 * δ * (α - β) * (S + s) - 4 * δ * (ω 5) ^ 2 * (2 * ω 2 - 1) * (α - β) := by
      rw [show (T + s) * (S + s) = T * S + (T + S) * s + s ^ 2 by ring, hs_S]; dsimp [S, T]; ring
    rw [hM₀_eq]; dsimp [S, T, P₁] at hTS ⊢
    linear_combination -(2 * δ * (α - β / ω 4 - (2 * ω 2 - 1) * ω 5) *
      (α - β) * (α - β / ω 4)) * hTS
  set sumP := coexistBranch ω s 2 + coexistBranch ω s 3; apply ext_state4
  · simp only [fullVectorField_zero, Pi.zero_apply]; linear_combination coexistBranch ω s 0 * hRX
  · simp only [fullVectorField_one, Pi.zero_apply]
    refine (mul_eq_zero.mp (by
      rw [show (1 - ω 3) * ω 2 * ((ω 3 * ω 2 * coexistBranch ω s 0 + (1 - ω 2) *
          coexistBranch ω s 1) * (1 * coexistBranch ω s 2 + ω 4 * coexistBranch ω s 3) *
          (1 - coexistBranch ω s 0 - coexistBranch ω s 1) - ω 5 * coexistBranch ω s 1) =
        (ω 3 * ω 2 * coexistBranch ω s 0 + (1 - ω 2) * coexistBranch ω s 1) *
          ((1 - ω 3) * ω 2 * (1 * coexistBranch ω s 2 + ω 4 * coexistBranch ω s 3) *
          (1 - coexistBranch ω s 0 - coexistBranch ω s 1)) -
          (1 - ω 3) * ω 2 * ω 5 * coexistBranch ω s 1 by ring, hRX]
      linear_combination ω 5 * hlin)).resolve_left (fun h ↦ hδ_ne (by rw [hδ_eq]; linarith))
  · simp only [fullVectorField_two, Pi.zero_apply]
    rw [show 1 - coexistBranch ω s 2 - coexistBranch ω s 3 = 1 - sumP by dsimp [sumP]; ring,
      hx0_eq, hp0_eq]; dsimp [sumP]; linear_combination -α * hF2_core
  · simp only [fullVectorField_three, Pi.zero_apply]
    rw [show 1 - coexistBranch ω s 2 - coexistBranch ω s 3 = 1 - sumP by dsimp [sumP]; ring,
      hx1_eq, hp1_eq]; dsimp [sumP]; linear_combination ω 2 * ω 1 * ω 3 * hF2_core

/-- Whenever $\omega \in \Omega$, $\mu \le 2 - 1/\gamma$, and `0 ≤ fullEq45Disc ω`,
$\mathbf{x}_4^*(\omega)$ annihilates `fullVectorField`. -/
theorem fullVectorField_fullEq4_eq_zero {ω : Fin 6 → ℝ} (hω : ω ∈ paramDomainOmega)
    (hμ : ω 3 ≤ 2 - 1 / ω 2) (hdisc : 0 ≤ fullEq45Disc ω) :
    fullVectorField 1 (ω 4) (ω 3) (ω 2) (ω 0) (ω 1) (ω 5) (ω 5) (fullEq4 ω) = 0 :=
  fullVectorField_coexistBranch_eq_zero hω hμ _ (Real.sq_sqrt hdisc)

/-- Whenever $\omega \in \Omega$, $\mu \le 2 - 1/\gamma$, and `0 ≤ fullEq45Disc ω`,
$\mathbf{x}_5^*(\omega)$ annihilates `fullVectorField`. -/
theorem fullVectorField_fullEq5_eq_zero {ω : Fin 6 → ℝ} (hω : ω ∈ paramDomainOmega)
    (hμ : ω 3 ≤ 2 - 1 / ω 2) (hdisc : 0 ≤ fullEq45Disc ω) :
    fullVectorField 1 (ω 4) (ω 3) (ω 2) (ω 0) (ω 1) (ω 5) (ω 5) (fullEq5 ω) = 0 :=
  fullVectorField_coexistBranch_eq_zero hω hμ _ (by rw [neg_sq, Real.sq_sqrt hdisc])

/-! ### Complete five-equilibrium classification inside $\mathcal{D}$ -/

private lemma invariantLinearForm_of_x0_ne_zero {ω : Fin 6 → ℝ} {x : Fin 4 → ℝ}
    (hω : ω ∈ paramDomainOmega) (hx0 : x 0 ≠ 0)
    (hF : fullVectorField 1 (ω 4) (ω 3) (ω 2) (ω 0) (ω 1) (ω 5) (ω 5) x = 0) :
    invariantLinearForm (ω 2) (ω 3) x = 0 := by
  rcases (mem_paramDomainOmega_iff ω).mp hω with ⟨_, _, _, _, _, _, _, _, _, _, hε_pos⟩
  have hF0 := congrFun hF 0; have hF1 := congrFun hF 1
  simp only [fullVectorField_zero, fullVectorField_one, Pi.zero_apply] at hF0 hF1
  have hRX : (1 - ω 3) * ω 2 * (1 * x 2 + ω 4 * x 3) * (1 - x 0 - x 1) = ω 5 := by
    linarith [(mul_eq_zero.mp (show x 0 * ((1 - ω 3) * ω 2 * (1 * x 2 + ω 4 * x 3) *
      (1 - x 0 - x 1) - ω 5) = 0 by linarith [hF0])).resolve_left hx0]
  refine (mul_eq_zero.mp (by
    rw [invariantLinearForm_def]
    linear_combination ((1 - ω 3) * ω 2) * hF1 -
      (ω 3 * ω 2 * x 0 + (1 - ω 2) * x 1) * hRX)).resolve_left hε_pos.ne'

private lemma eq_of_eq_sum_x_of_F23 {ω : Fin 6 → ℝ} {x y : Fin 4 → ℝ}
    (hω : ω ∈ paramDomainOmega) (hx0 : 0 ≤ x 0) (hx1 : 0 ≤ x 1) (hγ : 1 / 2 < ω 2)
    (hlin_x : invariantLinearForm (ω 2) (ω 3) x = 0)
    (hlin_y : invariantLinearForm (ω 2) (ω 3) y = 0) (hsum : x 0 + x 1 = y 0 + y 1)
    (hFx : fullVectorField 1 (ω 4) (ω 3) (ω 2) (ω 0) (ω 1) (ω 5) (ω 5) x = 0)
    (hFy : fullVectorField 1 (ω 4) (ω 3) (ω 2) (ω 0) (ω 1) (ω 5) (ω 5) y = 0) : x = y := by
  rcases (mem_paramDomainOmega_iff ω).mp hω with ⟨hk₀, _, hk₁, _, _, _, _, _, _, _, hε⟩
  rw [invariantLinearForm_def] at hlin_x hlin_y
  have hx1_eq : x 1 = y 1 := by
    linarith [(mul_eq_zero.mp (by linear_combination hlin_y - hlin_x + ω 2 * ω 3 * hsum :
      (2 * ω 2 - 1) * (x 1 - y 1) = 0)).resolve_left (by linarith)]
  have hx0_eq : x 0 = y 0 := by linarith
  have hFx2 := congrFun hFx 2; have hFx3 := congrFun hFx 3
  have hFy2 := congrFun hFy 2; have hFy3 := congrFun hFy 3
  simp only [fullVectorField_two, fullVectorField_three, Pi.zero_apply] at hFx2 hFx3 hFy2 hFy3
  have hK_pos : 0 < ω 0 * x 0 + ω 1 * x 1 + ω 5 := by positivity
  have hsum_p : x 2 + x 3 = y 2 + y 3 := by
    linarith [(mul_eq_zero.mp (by rw [← hx0_eq] at hFy2; rw [← hx1_eq] at hFy3; linarith :
      (ω 0 * x 0 + ω 1 * x 1 + ω 5) * (x 2 + x 3 - (y 2 + y 3)) = 0)).resolve_left hK_pos.ne']
  have hx2_eq : x 2 = y 2 := by
    linarith [(mul_eq_zero.mp (by
      rw [← hx0_eq] at hFy2; rw [show 1 - x 2 - x 3 = 1 - y 2 - y 3 by linarith] at hFx2
      linarith : ω 5 * (x 2 - y 2) = 0)).resolve_left hε.ne']
  exact ext_state4 hx0_eq hx1_eq hx2_eq (by linarith)

/-- Complete five-equilibrium classification inside $\mathcal{D}$: for any $\omega \in \Omega$ and
$\mathbf{x} \in \mathcal{D}$ annihilating `fullVectorField`, either $\mathbf{x} = \mathbf{x}_1^*$,
or `0 ≤ fullEq23Disc ω` and $\mathbf{x} \in \{\mathbf{x}_2^*, \mathbf{x}_3^*\}$, or
$\mu < 2 - 1/\gamma$, `0 ≤ fullEq45Disc ω`, and
$\mathbf{x} \in \{\mathbf{x}_4^*, \mathbf{x}_5^*\}$. -/
theorem eq_fullEq1_to_fullEq5_of_mem_fullDomain {ω : Fin 6 → ℝ} {x : Fin 4 → ℝ}
    (hω : ω ∈ paramDomainOmega) (hx : x ∈ fullDomain)
    (hF : fullVectorField 1 (ω 4) (ω 3) (ω 2) (ω 0) (ω 1) (ω 5) (ω 5) x = 0) :
    x = fullEq1 ∨ (0 ≤ fullEq23Disc ω ∧ (x = fullEq2 ω ∨ x = fullEq3 ω)) ∨
      (ω 3 < 2 - 1 / ω 2 ∧ 0 ≤ fullEq45Disc ω ∧ (x = fullEq4 ω ∨ x = fullEq5 ω)) := by
  by_cases hx0 : x 0 = 0
  · exact (eq_fullEq1_or_fullEq2_or_fullEq3_of_x0_eq_zero hω hx hx0 hF).imp_right Or.inl
  · right; right
    rcases (mem_fullDomain_iff x).mp hx with ⟨hx0_nonneg, hx1_nonneg, _, _, _, _⟩
    rcases (mem_paramDomainOmega_iff ω).mp hω with
      ⟨_, _, _, _, hγ_pos, _, hμ_pos, _, _, _, hε_pos⟩
    have hlin := invariantLinearForm_of_x0_ne_zero hω hx0 hF
    have hlin' := hlin; rw [invariantLinearForm_def] at hlin'
    have h1γμ : 1 + ω 2 * (ω 3 - 2) < 0 := by
      have hx0_pos : 0 < x 0 := lt_of_le_of_ne hx0_nonneg (Ne.symm hx0)
      by_contra hge; push Not at hge
      linarith [(by positivity : 0 < ω 2 * ω 3 * x 0), mul_nonneg hge hx1_nonneg]
    have hμ_lt : ω 3 < 2 - 1 / ω 2 := lt_of_mul_lt_mul_left
      (by rw [mul_sub, mul_one_div_cancel hγ_pos.ne']; linarith) hγ_pos.le
    rcases coexist_signs hω hμ_lt.le with ⟨hγ_half, _⟩
    rcases coexist_denoms_ne_zero hω hμ_lt.le with ⟨_, _, hr₁_ne, hδ_ne, _, _, hαβ_ne, _⟩
    set u := x 0 + x 1; set K := ω 0 * x 0 + ω 1 * x 1 + ω 5
    have hx0_u : (2 * ω 2 - 1) * (ω 0 * x 0) = -paramAlpha ω * u := by
      dsimp [u]; rw [paramAlpha_def]; linear_combination ω 0 * hlin'
    have hx1_u : (2 * ω 2 - 1) * x 1 = ω 2 * ω 3 * u := by dsimp [u]; linarith
    have hF0 := congrFun hF 0; have hF2 := congrFun hF 2; have hF3 := congrFun hF 3
    simp only [fullVectorField_zero, fullVectorField_two, fullVectorField_three,
      Pi.zero_apply] at hF0 hF2 hF3
    have hRX : (1 - ω 3) * ω 2 * (x 2 + ω 4 * x 3) * (1 - u) = ω 5 := by
      linarith [(mul_eq_zero.mp (show x 0 * ((1 - ω 3) * ω 2 * (1 * x 2 + ω 4 * x 3) *
        (1 - x 0 - x 1) - ω 5) = 0 by linarith [hF0])).resolve_left hx0]
    have hKp : K * (1 - x 2 - x 3) = ω 5 := by dsimp [K]; linarith
    have hKx2 : K * x 2 = ω 0 * x 0 := by
      linarith [(mul_eq_zero.mp (by linear_combination -K * hF2 + ω 0 * x 0 * hKp :
        ω 5 * (K * x 2 - ω 0 * x 0) = 0)).resolve_left hε_pos.ne']
    have hKx3 : K * x 3 = ω 1 * x 1 := by
      linarith [(mul_eq_zero.mp (by linear_combination -K * hF3 + ω 1 * x 1 * hKp :
        ω 5 * (K * x 3 - ω 1 * x 1) = 0)).resolve_left hε_pos.ne']
    have hKR : (2 * ω 2 - 1) * K * (x 2 + ω 4 * x 3) = -(paramAlpha ω - paramBeta ω) * u := by
      rw [paramBeta_def]; linear_combination (2 * ω 2 - 1) * hKx2 +
        (2 * ω 2 - 1) * ω 4 * hKx3 + hx0_u + ω 1 * ω 4 * hx1_u
    have hK_lin : (2 * ω 2 - 1) * K =
        -(paramAlpha ω - paramBeta ω / ω 4) * u + (2 * ω 2 - 1) * ω 5 := by
      rw [show (2 * ω 2 - 1) * K = (2 * ω 2 - 1) * (ω 0 * x 0) + ω 1 * ((2 * ω 2 - 1) * x 1) +
        (2 * ω 2 - 1) * ω 5 by dsimp [K]; ring, hx0_u, hx1_u, paramBeta_def]
      field_simp [hr₁_ne]; ring
    set S := paramDelta ω * (paramAlpha ω - paramBeta ω) +
      ω 5 * (paramAlpha ω - paramBeta ω / ω 4)
    have hquad : paramDelta ω * (paramAlpha ω - paramBeta ω) * u ^ 2 - S * u +
        (2 * ω 2 - 1) * (ω 5) ^ 2 = 0 := by
      have hmul := congrArg (fun t ↦ (2 * ω 2 - 1) * K * t) hRX
      rw [show (2 * ω 2 - 1) * K * ((1 - ω 3) * ω 2 * (x 2 + ω 4 * x 3) * (1 - u)) = (1 - ω 3) *
          ω 2 * ((2 * ω 2 - 1) * K * (x 2 + ω 4 * x 3)) * (1 - u) by ring, hKR, hK_lin,
        show (1 - ω 3) * ω 2 = -paramDelta ω by rw [paramDelta_def]; ring] at hmul
      dsimp [S]; linarith [hmul]
    have hsq : (2 * paramDelta ω * (paramAlpha ω - paramBeta ω) * u - S) ^ 2 =
        fullEq45Disc ω := by
      rw [fullEq45Disc_def]; dsimp [S]
      linear_combination (4 * paramDelta ω * (paramAlpha ω - paramBeta ω)) * hquad
    have hdisc : 0 ≤ fullEq45Disc ω := by rw [← hsq]; exact sq_nonneg _
    refine ⟨hμ_lt, hdisc, ?_⟩
    have hstep : ∀ s : ℝ, 2 * paramDelta ω * (paramAlpha ω - paramBeta ω) * u - S = s →
        s ^ 2 = fullEq45Disc ω → x = coexistBranch ω s := fun s hs hsq_s ↦
      eq_of_eq_sum_x_of_F23 hω hx0_nonneg hx1_nonneg hγ_half hlin
        (invariantLinearForm_coexistBranch hω hμ_lt.le s) (by
          rw [coexistBranch_sum_x hω hμ_lt.le]; change u = (S + s) / _
          rw [eq_div_iff (mul_ne_zero (mul_ne_zero two_ne_zero hδ_ne) hαβ_ne)]; linarith)
        hF (fullVectorField_coexistBranch_eq_zero hω hμ_lt.le s hsq_s)
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hsq.trans (Real.sq_sqrt hdisc).symm) with hpos | hneg
    · exact Or.inl (hstep _ hpos (Real.sq_sqrt hdisc))
    · exact Or.inr (hstep _ hneg (by rw [neg_sq, Real.sq_sqrt hdisc]))

/-! ### Admissibility of coexistence equilibria $\mathbf{x}_4^*$ and $\mathbf{x}_5^*$ -/

private lemma coexistBranch_mem_fullDomain_of_bounds {ω : Fin 6 → ℝ} (hω : ω ∈ paramDomainOmega)
    (hμ : ω 3 ≤ 2 - 1 / ω 2) (hS_lt : Real.sqrt (fullEq45Disc ω) <
      paramDelta ω * (paramAlpha ω - paramBeta ω) + ω 5 * (paramAlpha ω - paramBeta ω / ω 4))
    {s : ℝ} (hs_abs : |s| ≤ Real.sqrt (fullEq45Disc ω)) :
    coexistBranch ω s ∈ fullDomain := by
  rcases coexist_signs hω hμ with ⟨_, hα_nonpos, _, hδ_neg, hαβ_neg, hP₁_neg, hM₀_neg⟩
  rcases (mem_paramDomainOmega_iff ω).mp hω with
    ⟨hk₀_pos, _, hk₁_pos, _, _, _, hμ_pos, hμ_lt, _, _, hε_pos⟩
  set S := paramDelta ω * (paramAlpha ω - paramBeta ω) + ω 5 * (paramAlpha ω - paramBeta ω / ω 4)
  set T := paramDelta ω * (paramAlpha ω - paramBeta ω) - ω 5 * (paramAlpha ω - paramBeta ω / ω 4)
  rcases abs_le.mp hs_abs with ⟨hs_ge, hs_le⟩
  have hεP₁ : ω 5 * (paramAlpha ω - paramBeta ω / ω 4) < 0 := mul_neg_of_pos_of_neg hε_pos hP₁_neg
  have hS_add_pos : 0 < S + s := by dsimp [S] at hS_lt ⊢; linarith
  have hT_add_pos : 0 < T + s := by dsimp [S, T] at hS_lt ⊢; linarith
  have hden2 : 2 * paramDelta ω * (paramAlpha ω + (1 - 2 * ω 2) * ω 5 - ω 2 * ω 1 * ω 3) *
      (paramAlpha ω - paramBeta ω) < 0 := by
    convert mul_neg_of_pos_of_neg (mul_pos two_pos (mul_pos_iff.mpr (Or.inr ⟨hδ_neg, hαβ_neg⟩)))
      hM₀_neg using 1; ring
  have hden3 : 2 * (ω 3 - 1) * (paramAlpha ω + (1 - 2 * ω 2) * ω 5 - ω 2 * ω 1 * ω 3) *
      (paramAlpha ω - paramBeta ω) < 0 := by
    convert mul_neg_of_pos_of_neg (mul_pos two_pos
      (mul_pos_iff.mpr (Or.inr ⟨sub_neg.mpr hμ_lt, hαβ_neg⟩))) hM₀_neg using 1; ring
  rw [mem_fullDomain_iff]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [coexistBranch, mkState4_zero]
    rw [show -paramAlpha ω * (paramDelta ω + ω 5) + paramBeta ω * (paramDelta ω + ω 5 / ω 4) - s =
      -(S + s) by dsimp [S]; ring]
    exact div_nonneg (mul_nonneg_of_nonpos_of_nonpos hα_nonpos (by linarith)) (le_of_lt
      (mul_pos_iff.mpr (Or.inr ⟨mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hk₀_pos hδ_neg)
        (by linarith), hαβ_neg⟩)))
  · simp only [coexistBranch, mkState4_one]
    rw [show paramAlpha ω * (paramDelta ω + ω 5) - paramBeta ω * (paramDelta ω + ω 5 / ω 4) + s =
      S + s by dsimp [S]; ring]
    exact le_of_lt (div_pos (mul_pos hμ_pos hS_add_pos) (mul_pos_iff.mpr (Or.inr
      ⟨mul_neg_of_pos_of_neg (by linarith) (sub_neg.mpr hμ_lt), hαβ_neg⟩)))
  · simp only [coexistBranch, mkState4_two]
    rw [show paramAlpha ω * (paramDelta ω - ω 5) - paramBeta ω * (paramDelta ω - ω 5 / ω 4) + s =
      T + s by dsimp [T]; ring]
    exact div_nonneg_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hα_nonpos (by linarith)) hden2.le
  · simp only [coexistBranch, mkState4_three]
    rw [show -paramAlpha ω * (paramDelta ω - ω 5) + paramBeta ω * (paramDelta ω - ω 5 / ω 4) - s =
      -(T + s) by dsimp [T]; ring]
    exact (div_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (mul_pos hk₁_pos hμ_pos)
      (by linarith)) hden3).le
  · rw [coexistBranch_sum_x hω hμ s]
    exact (div_le_one (by linarith : 0 < 2 * paramDelta ω * (paramAlpha ω - paramBeta ω))).mpr
      (by dsimp [S] at hS_lt ⊢; linarith)
  · rw [coexistBranch_sum_p hω hμ s, ← neg_div_neg_eq, div_le_one (neg_pos.mpr hden2)]
    have hM₀_gt : -(paramAlpha ω - ω 2 * ω 1 * ω 3) ≤
        -(paramAlpha ω + (1 - 2 * ω 2) * ω 5 - ω 2 * ω 1 * ω 3) := by
      linarith [mul_neg_of_neg_of_pos (by linarith : 1 - 2 * ω 2 < 0) hε_pos]
    convert mul_le_mul hM₀_gt (by dsimp [S, T] at hS_lt ⊢; linarith : T + s ≤ 2 * paramDelta ω *
      (paramAlpha ω - paramBeta ω)) hT_add_pos.le (neg_pos.mpr hM₀_neg).le using 1
      <;> [dsimp [T]; skip] <;> ring

/-- Admissibility of coexistence equilibria (Proposition 3): under
$\omega \in \Omega$, $\mu \le 2 - 1/\gamma$, and
$\varepsilon \le \varepsilon_{\max}^{\mathrm{coex}}(\omega)$, `0 ≤ fullEq45Disc ω` and
$\mathbf{x}_{4,5}^*(\omega) \in \mathcal{D}$. The paper's additional assumption
$k_1 r_1 \le k_0$ is omitted because $\mu \le 2 - 1/\gamma$ already implies $\alpha \le 0 < \beta$
on $\Omega$ (`zone5Point_admissible` verifies $k_1 r_1 \le k_0$ jointly). -/
theorem prop3_fullEq4_and_fullEq5_mem_fullDomain {ω : Fin 6 → ℝ}
    (hω : ω ∈ paramDomainOmega)
    (hμ : ω 3 ≤ 2 - 1 / ω 2) (hε : ω 5 ≤ fullEq45EpsThreshold ω) :
    0 ≤ fullEq45Disc ω ∧ fullEq4 ω ∈ fullDomain ∧ fullEq5 ω ∈ fullDomain := by
  rcases coexist_signs hω hμ with ⟨hγ_half, _, _, hδ_neg, hαβ_neg, _, _⟩
  rcases coexist_denoms_ne_zero hω hμ with ⟨_, _, hr₁_ne, _, _, _, _, _⟩
  rcases (mem_paramDomainOmega_iff ω).mp hω with ⟨_, _, _, _, _, _, _, _, _, _, hε_pos⟩
  set R := (1 - 2 * ω 2) * ω 2 * (1 - ω 3) *
    (ω 0 * (1 - 2 * ω 2 + ω 2 * ω 3) - ω 1 * ω 4 * ω 2 * ω 3)
  set U := (2 * ω 2 - 1) * (paramDelta ω * (paramAlpha ω - paramBeta ω))
  have hnum_eq : ω 2 * (1 - ω 3) * (ω 1 * ω 2 * ω 3 * ω 4 - ω 0 * (1 - 2 * ω 2 + ω 2 * ω 3)) =
      paramDelta ω * (paramAlpha ω - paramBeta ω) := by
    rw [paramAlpha_def, paramBeta_def, paramDelta_def]; ring
  have hlin_eq : ω 1 * ω 2 * ω 3 - ω 0 * (1 - 2 * ω 2 + ω 2 * ω 3) =
      -(paramAlpha ω - paramBeta ω / ω 4) := by
    rw [paramAlpha_def, paramBeta_def]; field_simp [hr₁_ne]; ring
  have hR_eq : R = U := by dsimp [R, U]; rw [paramAlpha_def, paramBeta_def, paramDelta_def]; ring
  have hR_pos : 0 < U := mul_pos (by linarith) (mul_pos_iff.mpr (Or.inr ⟨hδ_neg, hαβ_neg⟩))
  have hden_pos : 0 < ω 1 * ω 2 * ω 3 - ω 0 * (1 - 2 * ω 2 + ω 2 * ω 3) + 2 * Real.sqrt R := by
    linarith [Real.sqrt_nonneg R]
  rw [fullEq45EpsThreshold_def, le_div_iff₀ hden_pos, hnum_eq, hlin_eq] at hε
  change ω 5 * (-(paramAlpha ω - paramBeta ω / ω 4) + 2 * Real.sqrt R) ≤ _ at hε
  rw [hR_eq] at hε
  set S := paramDelta ω * (paramAlpha ω - paramBeta ω) + ω 5 * (paramAlpha ω - paramBeta ω / ω 4)
  have hS_bound : 2 * ω 5 * Real.sqrt U ≤ S := by dsimp [S]; linarith
  have hS_pos : 0 < S := by linarith [mul_pos (mul_pos two_pos hε_pos) (Real.sqrt_pos.mpr hR_pos)]
  have hsq_le : 4 * (ω 5) ^ 2 * U ≤ S ^ 2 := by
    have hpow := pow_le_pow_left₀ (by positivity) hS_bound 2
    rw [mul_pow, mul_pow, Real.sq_sqrt hR_pos.le] at hpow; linarith
  have hdisc : 0 ≤ fullEq45Disc ω := by
    rw [fullEq45Disc_def]; change 0 ≤ S ^ 2 - _; linarith [four_delta_eps_sq_pos hω hμ]
  have hS_lt : Real.sqrt (fullEq45Disc ω) < S := (Real.sqrt_lt_sqrt hdisc (by
    rw [fullEq45Disc_def]; change S ^ 2 - _ < S ^ 2
    linarith [four_delta_eps_sq_pos hω hμ])).trans_eq (Real.sqrt_sq hS_pos.le)
  exact ⟨hdisc,
    coexistBranch_mem_fullDomain_of_bounds hω hμ hS_lt (abs_of_nonneg (Real.sqrt_nonneg _)).le,
    coexistBranch_mem_fullDomain_of_bounds hω hμ hS_lt
      (by rw [abs_neg, abs_of_nonneg (Real.sqrt_nonneg _)])⟩

/-! ### Zone 5 non-vacuity witness and refutation of the printed $x_{1(4,5)}$ formula -/

/-- Representative Zone 5 parameter vector $(3/5, 1/2, 4/5, 3/10, 7/10, 1/10) \in \Omega$
(Table 1, `Turner_et_al_JMB.tex` L306) where $\mathbf{x}_4^*, \mathbf{x}_5^* \in \mathcal{D}$. -/
noncomputable def zone5Point : Fin 6 → ℝ :=
  mkParam6 (3 / 5) (1 / 2) (4 / 5) (3 / 10) (7 / 10) (1 / 10)

theorem zone5Point_def :
    zone5Point = mkParam6 (3 / 5) (1 / 2) (4 / 5) (3 / 10) (7 / 10) (1 / 10) := by rfl

/-- Joint non-vacuity of Proposition 3 (including $k_1 r_1 \le k_0$) and coexistence steady states
at `zone5Point`. -/
theorem zone5Point_admissible :
    zone5Point ∈ paramDomainOmega ∧ zone5Point 1 * zone5Point 4 ≤ zone5Point 0 ∧
      zone5Point 3 < 2 - 1 / zone5Point 2 ∧ zone5Point 5 ≤ fullEq45EpsThreshold zone5Point ∧
      0 ≤ fullEq45Disc zone5Point ∧ fullEq4 zone5Point ∈ fullDomain ∧
      fullEq5 zone5Point ∈ fullDomain ∧
      fullVectorField 1 (zone5Point 4) (zone5Point 3) (zone5Point 2)
        (zone5Point 0) (zone5Point 1) (zone5Point 5) (zone5Point 5) (fullEq4 zone5Point) = 0 ∧
      fullVectorField 1 (zone5Point 4) (zone5Point 3) (zone5Point 2)
        (zone5Point 0) (zone5Point 1) (zone5Point 5) (zone5Point 5) (fullEq5 zone5Point) = 0 := by
  have hω : zone5Point ∈ paramDomainOmega := by
    rw [zone5Point_def, mkParam6_mem_paramDomainOmega_iff]; norm_num
  have hk : zone5Point 1 * zone5Point 4 ≤ zone5Point 0 := by rw [zone5Point_def]; norm_num
  have hμ : zone5Point 3 < 2 - 1 / zone5Point 2 := by rw [zone5Point_def]; norm_num
  have hε : zone5Point 5 ≤ fullEq45EpsThreshold zone5Point := by
    rw [fullEq45EpsThreshold_def, zone5Point_def]
    simp only [mkParam6_zero, mkParam6_one, mkParam6_two, mkParam6_three, mkParam6_four,
      mkParam6_five]
    have hsqrt_le : Real.sqrt 63 / Real.sqrt 625 ≤ 1 / 2 := by
      rw [← Real.sqrt_div (by norm_num), Real.sqrt_le_iff]; norm_num
    norm_num; rw [le_div_iff₀ (by positivity)]; linarith
  rcases prop3_fullEq4_and_fullEq5_mem_fullDomain hω hμ.le hε with ⟨hdisc, h4mem, h5mem⟩
  exact ⟨hω, hk, hμ, hε, hdisc, h4mem, h5mem,
    fullVectorField_fullEq4_eq_zero hω hμ.le hdisc,
    fullVectorField_fullEq5_eq_zero hω hμ.le hdisc⟩

private lemma fullVectorField_printed_branch_ne_zero {ω : Fin 6 → ℝ}
    (hω : ω ∈ paramDomainOmega) (hμ : ω 3 ≤ 2 - 1 / ω 2) (s : ℝ) (hs : s ^ 2 = fullEq45Disc ω)
    {y : Fin 4 → ℝ} (hy0 : y 0 = coexistBranch ω s 0)
    (hy1 : y 1 = ω 3 * (paramAlpha ω * (paramDelta ω + ω 5) -
      paramBeta ω * (paramDelta ω - ω 5 / ω 4) + s) /
      ((4 * ω 2 - 2) * (ω 3 - 1) * (paramAlpha ω - paramBeta ω)))
    (hy2 : y 2 = coexistBranch ω s 2) (hy3 : y 3 = coexistBranch ω s 3) :
    fullVectorField 1 (ω 4) (ω 3) (ω 2) (ω 0) (ω 1) (ω 5) (ω 5) y ≠ 0 := by
  intro hF
  rcases coexist_signs hω hμ with ⟨_, _, hβ_pos, _, _, _, _⟩
  rcases coexist_denoms_ne_zero hω hμ with ⟨hk₀_ne, _, hr₁_ne, hδ_ne, h4γ_ne, hμ1_ne, hαβ_ne, _⟩
  rcases (mem_paramDomainOmega_iff ω).mp hω with ⟨_, _, hk₁_pos, _, _, _, hμ_pos, _, _, _, hε_pos⟩
  have hdiff_ne : y 1 - coexistBranch ω s 1 ≠ 0 := by
    rw [show y 1 - coexistBranch ω s 1 = 2 * ω 3 * paramBeta ω * (ω 5 / ω 4) /
        ((4 * ω 2 - 2) * (ω 3 - 1) * (paramAlpha ω - paramBeta ω)) by
      rw [hy1]; simp only [coexistBranch, mkState4_one]; rw [← sub_div]; congr 1; ring]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hμ_pos.ne') hβ_pos.ne')
      (div_ne_zero hε_pos.ne' hr₁_ne)) (mul_ne_zero (mul_ne_zero h4γ_ne hμ1_ne) hαβ_ne)
  have hFc := fullVectorField_coexistBranch_eq_zero hω hμ s hs
  by_cases hα : paramAlpha ω = 0
  · have hFc3 := congrFun hFc 3; have hFy3 := congrFun hF 3
    simp only [fullVectorField_three, Pi.zero_apply] at hFc3 hFy3; rw [hy2, hy3] at hFy3
    have h1p : 1 - coexistBranch ω s 2 - coexistBranch ω s 3 ≠ 0 := fun hp ↦ by
      have h2 : coexistBranch ω s 2 = 0 := by simp [coexistBranch, hα]
      rw [hp, mul_zero, zero_sub, show coexistBranch ω s 3 = 1 by linarith, mul_one,
        neg_eq_zero] at hFc3
      exact hε_pos.ne' hFc3
    exact absurd ((mul_eq_zero.mp ((mul_eq_zero.mp (by linear_combination hFy3 - hFc3 :
      ω 1 * (y 1 - coexistBranch ω s 1) * (1 - coexistBranch ω s 2 - coexistBranch ω s 3) =
        0)).resolve_right h1p)).resolve_left hk₁_pos.ne') hdiff_ne
  · have hS_ne : -paramAlpha ω * (paramDelta ω + ω 5) +
        paramBeta ω * (paramDelta ω + ω 5 / ω 4) - s ≠ 0 := fun h0 ↦ by
      set S := paramDelta ω * (paramAlpha ω - paramBeta ω) +
        ω 5 * (paramAlpha ω - paramBeta ω / ω 4)
      have hS2 : s ^ 2 = S ^ 2 := by rw [show s = -S by dsimp [S]; linear_combination -h0, neg_sq]
      rw [hs, fullEq45Disc_def] at hS2; change S ^ 2 - _ = S ^ 2 at hS2
      linarith [four_delta_eps_sq_pos hω hμ]
    have hy0_ne : y 0 ≠ 0 := by
      rw [hy0]; simp only [coexistBranch, mkState4_zero]
      exact div_ne_zero (mul_ne_zero hα hS_ne)
        (mul_ne_zero (mul_ne_zero (mul_ne_zero hk₀_ne hδ_ne) h4γ_ne) hαβ_ne)
    have hlin_y := invariantLinearForm_of_x0_ne_zero hω hy0_ne hF
    have hlin_c := invariantLinearForm_coexistBranch hω hμ s
    rw [invariantLinearForm_def] at hlin_y hlin_c; rw [hy0] at hlin_y
    exact absurd ((mul_eq_zero.mp (by linarith : (1 + ω 2 * (ω 3 - 2)) *
      (y 1 - coexistBranch ω s 1) = 0)).resolve_left
      (fun h0 ↦ hα (by rw [paramAlpha_def, h0, mul_zero]))) hdiff_ne

/-- Refutation (`Turner_et_al_JMB.tex` L212): `fullEq4Printed ω` is not a steady state. -/
theorem fullVectorField_fullEq4Printed_ne_zero {ω : Fin 6 → ℝ}
    (hω : ω ∈ paramDomainOmega) (hμ : ω 3 ≤ 2 - 1 / ω 2) (hdisc : 0 ≤ fullEq45Disc ω) :
    fullVectorField 1 (ω 4) (ω 3) (ω 2) (ω 0) (ω 1) (ω 5) (ω 5) (fullEq4Printed ω) ≠ 0 :=
  fullVectorField_printed_branch_ne_zero hω hμ (Real.sqrt (fullEq45Disc ω)) (Real.sq_sqrt hdisc)
    (fullEq4Printed_zero ω) (fullEq4Printed_one ω)
    (fullEq4Printed_two ω) (fullEq4Printed_three ω)

/-- Refutation (`Turner_et_al_JMB.tex` L212): `fullEq5Printed ω` is not a steady state. -/
theorem fullVectorField_fullEq5Printed_ne_zero {ω : Fin 6 → ℝ}
    (hω : ω ∈ paramDomainOmega) (hμ : ω 3 ≤ 2 - 1 / ω 2) (hdisc : 0 ≤ fullEq45Disc ω) :
    fullVectorField 1 (ω 4) (ω 3) (ω 2) (ω 0) (ω 1) (ω 5) (ω 5) (fullEq5Printed ω) ≠ 0 :=
  fullVectorField_printed_branch_ne_zero hω hμ (-Real.sqrt (fullEq45Disc ω))
    (by rw [neg_sq, Real.sq_sqrt hdisc]) (fullEq5Printed_zero ω)
    (by rw [fullEq5Printed_one, sub_eq_add_neg]) (fullEq5Printed_two ω) (fullEq5Printed_three ω)

/-- Zone 5 witness: `fullEq4Printed zone5Point` and `fullEq5Printed zone5Point` fail `= 0`. -/
theorem zone5Point_printed_not_equilibrium :
    fullVectorField 1 (zone5Point 4) (zone5Point 3) (zone5Point 2)
      (zone5Point 0) (zone5Point 1) (zone5Point 5) (zone5Point 5)
      (fullEq4Printed zone5Point) ≠ 0 ∧
    fullVectorField 1 (zone5Point 4) (zone5Point 3) (zone5Point 2)
      (zone5Point 0) (zone5Point 1) (zone5Point 5) (zone5Point 5)
      (fullEq5Printed zone5Point) ≠ 0 := by
  rcases zone5Point_admissible with ⟨hω, _, hμ, _, hdisc, _⟩
  exact ⟨fullVectorField_fullEq4Printed_ne_zero hω hμ.le hdisc,
    fullVectorField_fullEq5Printed_ne_zero hω hμ.le hdisc⟩

end Papers.arxiv_2609_13310

end
