module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jean-Christophe Mourrat and Adrien Schertzer, "On the local nature of the de Almeida-Thouless
line for mixed p-spin glasses", arXiv:2602.04383 (v1), https://arxiv.org/abs/2602.04383. Original
paper copyright (c) 2026 Jean-Christophe Mourrat and Adrien Schertzer, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Probability.SpinGlassConformalKPZ.PanchenkoParisi

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Mixed $p$-Spin Model, Parisi Functional, and Generalized AT Region (`arXiv:2602.04383v1`)

Formalizes the foundational objects and definitions of Sections 1.1–1.3 of Jean-Christophe Mourrat
and Adrien Schertzer, *"On the local nature of the de Almeida-Thouless line for mixed $p$-spin
glasses"* (`The_generalized_AT-line.tex`, `arXiv:2602.04383v1`):

1. **Mixed $p$-spin coefficients, covariance series, and free energy (Section 1.1)**:
   nonnegative finite-support coefficients `IsFiniteNonnegPSpinCoeffs`, covariance polynomial
   `xi0`, inverse-temperature scaling `xi`, the Sherrington–Kirkpatrick coefficients `skCoeffs`,
   Gaussian Hamiltonian covariance, and the uniform-hypercube partition function and quenched free
   energy `paperPartition` and `paperFreeEnergy`.
2. **Parisi functional and replica-symmetric region (Section 1.2)**:
   the Parisi PDE predicate `IsPaperParisiPDESol`, the paper's Parisi functional
   `paperParisiFunctional` and variational infimum `paperParisiInf`, bridge to
   `mixed_pSpin_parisi_formula`, Dirac measures `parisiDirac`, and the replica-symmetric phase
   `rsRegion`.
3. **Generalized de Almeida–Thouless line (Section 1.3)**:
   the overlap fixed-point set `atFixedPoints`, stability coefficient `atCoeff`, AT infimum `atInf`
   (shown to be an attained minimum on a nonempty compact set), the AT region `atRegion`, the
   literal-formula counterparts `atFixedPointsLiteral` / `atCoeffLiteral` / `atInfLiteral` /
   `atRegionLiteral`, and the $\xi_0''(0) = 0$ degeneracy check
   (`atRegion_inter_zero_field_of_c2_eq_zero`).

## Main declarations

- `Papers.arxiv_2602_04383.IsFiniteNonnegPSpinCoeffs`, `Papers.arxiv_2602_04383.pSpinWeight`,
  `Papers.arxiv_2602_04383.scaledPSpinWeight`, `Papers.arxiv_2602_04383.xi0`,
  `Papers.arxiv_2602_04383.xi0Deriv`, `Papers.arxiv_2602_04383.xi0SecondDeriv`,
  `Papers.arxiv_2602_04383.xi`, `Papers.arxiv_2602_04383.xiDeriv`,
  `Papers.arxiv_2602_04383.xiSecondDeriv`, `Papers.arxiv_2602_04383.skCoeffs`,
  `Papers.arxiv_2602_04383.paperPartition`, `Papers.arxiv_2602_04383.paperFreeEnergy`.
- `Papers.arxiv_2602_04383.IsPaperParisiPDESol`,
  `Papers.arxiv_2602_04383.paperParisiFunctional`, `Papers.arxiv_2602_04383.paperParisiInf`,
  `Papers.arxiv_2602_04383.parisiDirac`, `Papers.arxiv_2602_04383.IsUniqueMinimizer`,
  `Papers.arxiv_2602_04383.rsRegion`.
- `Papers.arxiv_2602_04383.atFixedPoints`, `Papers.arxiv_2602_04383.atCoeff`,
  `Papers.arxiv_2602_04383.atInf`, `Papers.arxiv_2602_04383.atRegion`,
  `Papers.arxiv_2602_04383.atFixedPointsLiteral`, `Papers.arxiv_2602_04383.atCoeffLiteral`,
  `Papers.arxiv_2602_04383.atInfLiteral`, `Papers.arxiv_2602_04383.atRegionLiteral`.

## Source correspondence

- `The_generalized_AT-line.tex` (`arXiv:2602.04383v1`):
  - Section 1.1 (lines 124–160): `IsFiniteNonnegPSpinCoeffs`, `xi0`, `skCoeffs`,
    `integral_pSpinHamiltonian_mul_xi0`, `paperPartition`, `paperFreeEnergy`.
  - Section 1.2 (lines 161–213): `IsPaperParisiPDESol`, `paperParisiFunctional`,
    `paperParisiInf`, `tendsto_paperFreeEnergy_eq_paperParisiInf`, `rsRegion`.
  - Section 1.3 (lines 214–243, 273–280): `atFixedPoints`, `atCoeff`, `atInf`, `atRegion`,
    `atRegion_inter_zero_field_of_c2_eq_zero`.

## Formalization notes

- In the unlabelled display in Section 1.3 (lines 217–229, preceding `\label{eq:ATdef}`)
  (lines 221 and 225 of `The_generalized_AT-line.tex`), the variance scaling inside $\tanh^2$ and
  $\sech^4$ is written as $\xi'(q) Z + h$ rather than $\sqrt{\xi'(q)} Z + h$ (as appears in the
  Parisi PDE and proof sections). Here `atFixedPoints`, `atCoeff`, `atInf`, and `atRegion`
  formalize the intended $\sqrt{\xi'(q)} Z + h$ scaling, while `atFixedPointsLiteral`,
  `atCoeffLiteral`, `atInfLiteral`, and `atRegionLiteral` record the literal expression for
  comparison.
-/

@[expose] public section

namespace Papers.arxiv_2602_04383

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

/-! ### Section 1.1: Finite-Support Nonnegative Mixed $p$-Spin Coefficients and Free Energy -/

section ModelAndCovariance

/-- Mixed $p$-spin coefficient sequence $(\beta_p)_{p \ge 2}$: nonnegative, vanishing for
$p < 2$, and with finite support. -/
def IsFiniteNonnegPSpinCoeffs (c : ℕ → ℝ) : Prop :=
  (∀ p : ℕ, 0 ≤ c p) ∧ (∀ p : ℕ, p < 2 → c p = 0) ∧ Set.Finite {p : ℕ | c p ≠ 0}

lemma isFiniteNonnegPSpinCoeffs_def (c : ℕ → ℝ) :
    IsFiniteNonnegPSpinCoeffs c =
      ((∀ p : ℕ, 0 ≤ c p) ∧ (∀ p : ℕ, p < 2 → c p = 0) ∧ Set.Finite {p : ℕ | c p ≠ 0}) :=
  rfl

@[simp, grind =] lemma isFiniteNonnegPSpinCoeffs_iff {c : ℕ → ℝ} :
    IsFiniteNonnegPSpinCoeffs c ↔
      (∀ p : ℕ, 0 ≤ c p) ∧ (∀ p : ℕ, p < 2 → c p = 0) ∧ Set.Finite {p : ℕ | c p ≠ 0} :=
  Iff.rfl

/-- Every entry of a `IsFiniteNonnegPSpinCoeffs` sequence is nonnegative. -/
theorem IsFiniteNonnegPSpinCoeffs.nonneg {c : ℕ → ℝ} (hc : IsFiniteNonnegPSpinCoeffs c)
    (p : ℕ) : 0 ≤ c p := hc.1 p

/-- Indices below $2$ vanish for a `IsFiniteNonnegPSpinCoeffs` sequence. -/
theorem IsFiniteNonnegPSpinCoeffs.eq_zero_of_lt_two {c : ℕ → ℝ} (hc : IsFiniteNonnegPSpinCoeffs c)
    {p : ℕ} (hp : p < 2) : c p = 0 := hc.2.1 p hp

/-- Finite support yields an explicit upper bound on all active spin degrees. -/
theorem IsFiniteNonnegPSpinCoeffs.exists_support_bound {c : ℕ → ℝ}
    (hc : IsFiniteNonnegPSpinCoeffs c) : ∃ P : ℕ, ∀ p : ℕ, P ≤ p → c p = 0 := by
  have hbdd : BddAbove {p : ℕ | c p ≠ 0} := hc.2.2.bddAbove
  rcases hbdd with ⟨M, hM⟩
  refine ⟨M + 1, fun p hp ↦ ?_⟩
  by_contra hne
  have := hM hne
  omega

/-- Square-root interaction weights $w_p = \sqrt{\beta_p}$ bridging covariance coefficients `c` to
`MixedPSpin` weights whose squared coefficients are `c p`. -/
noncomputable def pSpinWeight (c : ℕ → ℝ) (p : ℕ) : ℝ := Real.sqrt (c p)

lemma pSpinWeight_def (c : ℕ → ℝ) (p : ℕ) : pSpinWeight c p = Real.sqrt (c p) := rfl

@[grind =] lemma pSpinWeight_sq {c : ℕ → ℝ} (hc : IsFiniteNonnegPSpinCoeffs c) (p : ℕ) :
    (pSpinWeight c p) ^ 2 = c p := Real.sq_sqrt (hc.nonneg p)

/-- Inverse-temperature scaled interaction weights $\beta \sqrt{\beta_p}$. -/
noncomputable def scaledPSpinWeight (c : ℕ → ℝ) (β : ℝ) (p : ℕ) : ℝ := β * Real.sqrt (c p)

lemma scaledPSpinWeight_def (c : ℕ → ℝ) (β : ℝ) (p : ℕ) :
    scaledPSpinWeight c β p = β * Real.sqrt (c p) := rfl

@[simp, grind =] lemma scaledPSpinWeight_zero (c : ℕ → ℝ) (p : ℕ) :
    scaledPSpinWeight c 0 p = 0 := by simp [scaledPSpinWeight_def]

@[grind =] lemma scaledPSpinWeight_sq {c : ℕ → ℝ} (hc : IsFiniteNonnegPSpinCoeffs c)
    (β : ℝ) (p : ℕ) : (scaledPSpinWeight c β p) ^ 2 = β ^ 2 * c p := by
  rw [scaledPSpinWeight_def, mul_pow, Real.sq_sqrt (hc.nonneg p)]

/-- Finite-support nonnegative coefficients produce admissible weights `pSpinWeight c`. -/
theorem IsFiniteNonnegPSpinCoeffs.isAdmissiblePSpinWeights_sqrt {c : ℕ → ℝ}
    (hc : IsFiniteNonnegPSpinCoeffs c) : IsAdmissiblePSpinWeights (pSpinWeight c) := by
  obtain ⟨P, hP⟩ := hc.exists_support_bound
  rw [isAdmissiblePSpinWeights_iff]
  refine summable_of_ne_finset_zero (s := Finset.range P) fun k hk ↦ ?_
  have hge : P ≤ k + 2 := by
    have : ¬ k < P := by simpa using hk
    omega
  rw [pSpinWeight_sq hc, hP (k + 2) hge, mul_zero]

/-- Scaled weights `scaledPSpinWeight c β` are admissible for every `β : ℝ`. -/
theorem IsFiniteNonnegPSpinCoeffs.isAdmissiblePSpinWeights_mul_sqrt {c : ℕ → ℝ}
    (hc : IsFiniteNonnegPSpinCoeffs c) (β : ℝ) :
    IsAdmissiblePSpinWeights (scaledPSpinWeight c β) :=
  hc.isAdmissiblePSpinWeights_sqrt.const_mul β

/-- Base covariance series $\xi_0(r) = \sum_{p \ge 2} \beta_p r^p$. -/
noncomputable def xi0 (c : ℕ → ℝ) (r : ℝ) : ℝ := pSpinCovSeries (pSpinWeight c) r

lemma xi0_def (c : ℕ → ℝ) (r : ℝ) : xi0 c r = pSpinCovSeries (pSpinWeight c) r := rfl

/-- First derivative $\xi_0'(r) = \sum_{p \ge 2} p \beta_p r^{p-1}$. -/
noncomputable def xi0Deriv (c : ℕ → ℝ) (r : ℝ) : ℝ := pSpinCovDeriv (pSpinWeight c) r

lemma xi0Deriv_def (c : ℕ → ℝ) (r : ℝ) : xi0Deriv c r = pSpinCovDeriv (pSpinWeight c) r := rfl

/-- Second derivative $\xi_0''(r) = \sum_{p \ge 2} p(p - 1)\beta_p r^{p-2}$. -/
noncomputable def xi0SecondDeriv (c : ℕ → ℝ) (r : ℝ) : ℝ :=
  pSpinCovSecondDeriv (pSpinWeight c) r

lemma xi0SecondDeriv_def (c : ℕ → ℝ) (r : ℝ) :
    xi0SecondDeriv c r = pSpinCovSecondDeriv (pSpinWeight c) r := rfl

/-- Temperature-scaled covariance series $\xi(r) = \beta^2 \xi_0(r)$. -/
noncomputable def xi (c : ℕ → ℝ) (β r : ℝ) : ℝ := pSpinCovSeries (scaledPSpinWeight c β) r

lemma xi_def (c : ℕ → ℝ) (β r : ℝ) : xi c β r = pSpinCovSeries (scaledPSpinWeight c β) r := rfl

/-- Temperature-scaled first derivative $\xi'(r) = \beta^2 \xi_0'(r)$. -/
noncomputable def xiDeriv (c : ℕ → ℝ) (β r : ℝ) : ℝ := pSpinCovDeriv (scaledPSpinWeight c β) r

lemma xiDeriv_def (c : ℕ → ℝ) (β r : ℝ) :
    xiDeriv c β r = pSpinCovDeriv (scaledPSpinWeight c β) r := rfl

/-- Temperature-scaled second derivative $\xi''(r) = \beta^2 \xi_0''(r)$. -/
noncomputable def xiSecondDeriv (c : ℕ → ℝ) (β r : ℝ) : ℝ :=
  pSpinCovSecondDeriv (scaledPSpinWeight c β) r

lemma xiSecondDeriv_def (c : ℕ → ℝ) (β r : ℝ) :
    xiSecondDeriv c β r = pSpinCovSecondDeriv (scaledPSpinWeight c β) r := rfl

/-- Explicit finite-sum representation of `xi0 c r` valid for all `r : ℝ`. -/
theorem xi0_eq_sum {c : ℕ → ℝ} (hc : IsFiniteNonnegPSpinCoeffs c) {P : ℕ}
    (hP : ∀ p : ℕ, P ≤ p → c p = 0) (r : ℝ) :
    xi0 c r = ∑ k ∈ Finset.range P, c (k + 2) * r ^ (k + 2) := by
  rw [xi0_def, pSpinCovSeries_def]
  simp_rw [pSpinWeight_sq hc]
  exact tsum_eq_sum fun k hk ↦ by
    have : P ≤ k + 2 := by
      have : ¬ k < P := by simpa using hk
      omega
    rw [hP (k + 2) this, zero_mul]

/-- Explicit finite-sum representation of `xi0Deriv c r` valid for all `r : ℝ`. -/
theorem xi0Deriv_eq_sum {c : ℕ → ℝ} (hc : IsFiniteNonnegPSpinCoeffs c) {P : ℕ}
    (hP : ∀ p : ℕ, P ≤ p → c p = 0) (r : ℝ) :
    xi0Deriv c r = ∑ k ∈ Finset.range P, ((k + 2 : ℕ) : ℝ) * c (k + 2) * r ^ (k + 1) := by
  rw [xi0Deriv_def, pSpinCovDeriv_def]
  simp_rw [pSpinWeight_sq hc]
  exact tsum_eq_sum fun k hk ↦ by
    have : P ≤ k + 2 := by
      have : ¬ k < P := by simpa using hk
      omega
    rw [hP (k + 2) this, mul_zero, zero_mul]

/-- Explicit finite-sum representation of `xi0SecondDeriv c r` valid for all `r : ℝ`. -/
theorem xi0SecondDeriv_eq_sum {c : ℕ → ℝ} (hc : IsFiniteNonnegPSpinCoeffs c) {P : ℕ}
    (hP : ∀ p : ℕ, P ≤ p → c p = 0) (r : ℝ) :
    xi0SecondDeriv c r =
      ∑ k ∈ Finset.range P, ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * c (k + 2) * r ^ k := by
  rw [xi0SecondDeriv_def, pSpinCovSecondDeriv_def]
  simp_rw [pSpinWeight_sq hc]
  exact tsum_eq_sum fun k hk ↦ by
    have : P ≤ k + 2 := by
      have : ¬ k < P := by simpa using hk
      omega
    rw [hP (k + 2) this, mul_zero, zero_mul]

@[simp, grind =] lemma xi0_zero (c : ℕ → ℝ) : xi0 c 0 = 0 := by
  simp [xi0_def]

@[simp, grind =] lemma xi0Deriv_zero (c : ℕ → ℝ) : xi0Deriv c 0 = 0 := by
  simp [xi0Deriv_def]

@[grind =] lemma xi0SecondDeriv_zero {c : ℕ → ℝ} (hc : IsFiniteNonnegPSpinCoeffs c) :
    xi0SecondDeriv c 0 = 2 * c 2 := by
  rw [xi0SecondDeriv_def, pSpinCovSecondDeriv_zero_right, pSpinWeight_sq hc]

/-- Scaling relation $\xi(r) = \beta^2 \xi_0(r)$. -/
theorem xi_eq_sq_mul_xi0 (c : ℕ → ℝ) (β r : ℝ) : xi c β r = β ^ 2 * xi0 c r := by
  have heq : scaledPSpinWeight c β = β • pSpinWeight c := rfl
  rw [xi_def, heq, pSpinCovSeries_smul, xi0_def]

/-- Scaling relation $\xi'(r) = \beta^2 \xi_0'(r)$. -/
theorem xiDeriv_eq_sq_mul_xi0Deriv (c : ℕ → ℝ) (β r : ℝ) :
    xiDeriv c β r = β ^ 2 * xi0Deriv c r := by
  have heq : scaledPSpinWeight c β = β • pSpinWeight c := rfl
  rw [xiDeriv_def, heq, pSpinCovDeriv_smul, xi0Deriv_def]

/-- Scaling relation $\xi''(r) = \beta^2 \xi_0''(r)$. -/
theorem xiSecondDeriv_eq_sq_mul_xi0SecondDeriv (c : ℕ → ℝ) (β r : ℝ) :
    xiSecondDeriv c β r = β ^ 2 * xi0SecondDeriv c r := by
  have heq : scaledPSpinWeight c β = β • pSpinWeight c := rfl
  rw [xiSecondDeriv_def, heq, pSpinCovSecondDeriv_smul, xi0SecondDeriv_def]

@[simp, grind =] lemma xi_zero_left (c : ℕ → ℝ) (r : ℝ) : xi c 0 r = 0 := by
  simp [xi_eq_sq_mul_xi0]

@[simp, grind =] lemma xi_zero_right (c : ℕ → ℝ) (β : ℝ) : xi c β 0 = 0 := by
  simp [xi_eq_sq_mul_xi0]

@[simp, grind =] lemma xiDeriv_zero_left (c : ℕ → ℝ) (r : ℝ) : xiDeriv c 0 r = 0 := by
  simp [xiDeriv_eq_sq_mul_xi0Deriv]

@[simp, grind =] lemma xiDeriv_zero_right (c : ℕ → ℝ) (β : ℝ) : xiDeriv c β 0 = 0 := by
  simp [xiDeriv_eq_sq_mul_xi0Deriv]

@[simp, grind =] lemma xiSecondDeriv_zero_left (c : ℕ → ℝ) (r : ℝ) : xiSecondDeriv c 0 r = 0 := by
  simp [xiSecondDeriv_eq_sq_mul_xi0SecondDeriv]

@[grind =] lemma xiSecondDeriv_zero_right {c : ℕ → ℝ} (hc : IsFiniteNonnegPSpinCoeffs c)
    (β : ℝ) : xiSecondDeriv c β 0 = β ^ 2 * (2 * c 2) := by
  simp [xiSecondDeriv_eq_sq_mul_xi0SecondDeriv, xi0SecondDeriv_zero hc]

/-- Global differentiability $\frac{d}{dr}\xi_0(r) = \xi_0'(r)$ on all of $\mathbb{R}$. -/
theorem hasDerivAt_xi0 {c : ℕ → ℝ} (hc : IsFiniteNonnegPSpinCoeffs c) (r : ℝ) :
    HasDerivAt (xi0 c) (xi0Deriv c r) r := by
  obtain ⟨P, hP⟩ := hc.exists_support_bound
  have h1 : xi0 c = fun x ↦ ∑ k ∈ Finset.range P, c (k + 2) * x ^ (k + 2) :=
    funext (xi0_eq_sum hc hP)
  rw [h1, xi0Deriv_eq_sum hc hP]
  refine HasDerivAt.fun_sum fun k _ ↦ ?_
  convert ((hasDerivAt_pow (k + 2) r).const_mul (c (k + 2))) using 1
  push_cast; ring

/-- Global differentiability $\frac{d}{dr}\xi_0'(r) = \xi_0''(r)$ on all of $\mathbb{R}$. -/
theorem hasDerivAt_xi0Deriv {c : ℕ → ℝ} (hc : IsFiniteNonnegPSpinCoeffs c) (r : ℝ) :
    HasDerivAt (xi0Deriv c) (xi0SecondDeriv c r) r := by
  obtain ⟨P, hP⟩ := hc.exists_support_bound
  have h1 : xi0Deriv c =
      fun x ↦ ∑ k ∈ Finset.range P, ((k + 2 : ℕ) : ℝ) * c (k + 2) * x ^ (k + 1) :=
    funext (xi0Deriv_eq_sum hc hP)
  rw [h1, xi0SecondDeriv_eq_sum hc hP]
  refine HasDerivAt.fun_sum fun k _ ↦ ?_
  convert ((hasDerivAt_pow (k + 1) r).const_mul (((k + 2 : ℕ) : ℝ) * c (k + 2))) using 1
  push_cast; ring

/-- Continuity of `xi0 c` on $\mathbb{R}$. -/
@[fun_prop] theorem continuous_xi0 {c : ℕ → ℝ} (hc : IsFiniteNonnegPSpinCoeffs c) :
    Continuous (xi0 c) :=
  continuous_iff_continuousAt.mpr fun r ↦ (hasDerivAt_xi0 hc r).continuousAt

/-- Continuity of `xi0Deriv c` on $\mathbb{R}$. -/
@[fun_prop] theorem continuous_xi0Deriv {c : ℕ → ℝ} (hc : IsFiniteNonnegPSpinCoeffs c) :
    Continuous (xi0Deriv c) :=
  continuous_iff_continuousAt.mpr fun r ↦ (hasDerivAt_xi0Deriv hc r).continuousAt

/-- Continuity of `xi0SecondDeriv c` on $\mathbb{R}$. -/
@[fun_prop] theorem continuous_xi0SecondDeriv {c : ℕ → ℝ} (hc : IsFiniteNonnegPSpinCoeffs c) :
    Continuous (xi0SecondDeriv c) := by
  obtain ⟨P, hP⟩ := hc.exists_support_bound
  rw [show xi0SecondDeriv c = fun r ↦
      ∑ k ∈ Finset.range P, ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * c (k + 2) * r ^ k from
    funext (xi0SecondDeriv_eq_sum hc hP)]
  fun_prop

/-- Global differentiability $\frac{d}{dr}\xi(r) = \xi'(r)$ on $\mathbb{R}$. -/
theorem hasDerivAt_xi {c : ℕ → ℝ} (hc : IsFiniteNonnegPSpinCoeffs c) (β r : ℝ) :
    HasDerivAt (xi c β) (xiDeriv c β r) r := by
  rw [show xi c β = fun x ↦ β ^ 2 * xi0 c x from funext (xi_eq_sq_mul_xi0 c β),
    xiDeriv_eq_sq_mul_xi0Deriv]
  exact (hasDerivAt_xi0 hc r).const_mul (β ^ 2)

/-- Global differentiability $\frac{d}{dr}\xi'(r) = \xi''(r)$ on $\mathbb{R}$. -/
theorem hasDerivAt_xiDeriv {c : ℕ → ℝ} (hc : IsFiniteNonnegPSpinCoeffs c) (β r : ℝ) :
    HasDerivAt (xiDeriv c β) (xiSecondDeriv c β r) r := by
  rw [show xiDeriv c β = fun x ↦ β ^ 2 * xi0Deriv c x from
      funext (xiDeriv_eq_sq_mul_xi0Deriv c β),
    xiSecondDeriv_eq_sq_mul_xi0SecondDeriv]
  exact (hasDerivAt_xi0Deriv hc r).const_mul (β ^ 2)

@[fun_prop] theorem continuous_xi {c : ℕ → ℝ} (hc : IsFiniteNonnegPSpinCoeffs c) (β : ℝ) :
    Continuous (xi c β) := by
  rw [show xi c β = fun x ↦ β ^ 2 * xi0 c x from funext (xi_eq_sq_mul_xi0 c β)]
  exact continuous_const.mul (continuous_xi0 hc)

@[fun_prop] theorem continuous_xiDeriv {c : ℕ → ℝ} (hc : IsFiniteNonnegPSpinCoeffs c) (β : ℝ) :
    Continuous (xiDeriv c β) := by
  rw [show xiDeriv c β = fun x ↦ β ^ 2 * xi0Deriv c x from
      funext (xiDeriv_eq_sq_mul_xi0Deriv c β)]
  exact continuous_const.mul (continuous_xi0Deriv hc)

@[fun_prop] theorem continuous_xiSecondDeriv {c : ℕ → ℝ} (hc : IsFiniteNonnegPSpinCoeffs c)
    (β : ℝ) : Continuous (xiSecondDeriv c β) := by
  rw [show xiSecondDeriv c β = fun x ↦ β ^ 2 * xi0SecondDeriv c x from
      funext (xiSecondDeriv_eq_sq_mul_xi0SecondDeriv c β)]
  exact continuous_const.mul (continuous_xi0SecondDeriv hc)

lemma xi0_nonneg {c : ℕ → ℝ} {r : ℝ} (hr : 0 ≤ r) : 0 ≤ xi0 c r :=
  pSpinCovSeries_nonneg hr

lemma xi0Deriv_nonneg {c : ℕ → ℝ} {r : ℝ} (hr : 0 ≤ r) : 0 ≤ xi0Deriv c r :=
  pSpinCovDeriv_nonneg hr

lemma xi0SecondDeriv_nonneg {c : ℕ → ℝ} {r : ℝ} (hr : 0 ≤ r) : 0 ≤ xi0SecondDeriv c r :=
  pSpinCovSecondDeriv_nonneg hr

lemma xi_nonneg {c : ℕ → ℝ} {β r : ℝ} (hr : 0 ≤ r) : 0 ≤ xi c β r :=
  pSpinCovSeries_nonneg hr

lemma xiDeriv_nonneg {c : ℕ → ℝ} {β r : ℝ} (hr : 0 ≤ r) : 0 ≤ xiDeriv c β r :=
  pSpinCovDeriv_nonneg hr

lemma xiSecondDeriv_nonneg {c : ℕ → ℝ} {β r : ℝ} (hr : 0 ≤ r) : 0 ≤ xiSecondDeriv c β r :=
  pSpinCovSecondDeriv_nonneg hr

/-- Monotonicity of `xi0 c` on $[0, \infty)$. -/
theorem monotoneOn_xi0 {c : ℕ → ℝ} (hc : IsFiniteNonnegPSpinCoeffs c) :
    MonotoneOn (xi0 c) (Set.Ici 0) :=
  monotoneOn_of_deriv_nonneg (convex_Ici 0) (continuous_xi0 hc).continuousOn
    (fun r _ ↦ (hasDerivAt_xi0 hc r).differentiableAt.differentiableWithinAt)
    fun r hr ↦ by rw [(hasDerivAt_xi0 hc r).deriv]; exact xi0Deriv_nonneg (interior_subset hr)

/-- Monotonicity of `xi0Deriv c` on $[0, \infty)$. -/
theorem monotoneOn_xi0Deriv {c : ℕ → ℝ} (hc : IsFiniteNonnegPSpinCoeffs c) :
    MonotoneOn (xi0Deriv c) (Set.Ici 0) :=
  monotoneOn_of_deriv_nonneg (convex_Ici 0) (continuous_xi0Deriv hc).continuousOn
    (fun r _ ↦ (hasDerivAt_xi0Deriv hc r).differentiableAt.differentiableWithinAt)
    fun r hr ↦ by
      rw [(hasDerivAt_xi0Deriv hc r).deriv]; exact xi0SecondDeriv_nonneg (interior_subset hr)

/-- Monotonicity of `xiDeriv c β` on $[0, \infty)$. -/
theorem monotoneOn_xiDeriv {c : ℕ → ℝ} (hc : IsFiniteNonnegPSpinCoeffs c) (β : ℝ) :
    MonotoneOn (xiDeriv c β) (Set.Ici 0) := fun r hr s hs hrs ↦ by
  rw [xiDeriv_eq_sq_mul_xi0Deriv, xiDeriv_eq_sq_mul_xi0Deriv]
  exact mul_le_mul_of_nonneg_left (monotoneOn_xi0Deriv hc hr hs hrs) (sq_nonneg β)

/-- Convexity of `xi0 c` on $[0, \infty)$. -/
theorem convexOn_Ici_xi0 {c : ℕ → ℝ} (hc : IsFiniteNonnegPSpinCoeffs c) :
    ConvexOn ℝ (Set.Ici 0) (xi0 c) :=
  convexOn_of_hasDerivWithinAt2_nonneg (convex_Ici 0) (f' := xi0Deriv c) (f'' := xi0SecondDeriv c)
    (continuous_xi0 hc).continuousOn
    (fun r _ ↦ (hasDerivAt_xi0 hc r).hasDerivWithinAt)
    (fun r _ ↦ (hasDerivAt_xi0Deriv hc r).hasDerivWithinAt)
    fun _ hr ↦ xi0SecondDeriv_nonneg (interior_subset hr)

/-- Inequality $\xi'(q) \le q \xi''(q)$ for all $q \ge 0$. -/
theorem xiDeriv_le_mul_xiSecondDeriv {c : ℕ → ℝ} (hc : IsFiniteNonnegPSpinCoeffs c)
    (β : ℝ) {q : ℝ} (hq : 0 ≤ q) : xiDeriv c β q ≤ q * xiSecondDeriv c β q := by
  obtain ⟨P, hP⟩ := hc.exists_support_bound
  rw [xiDeriv_eq_sq_mul_xi0Deriv, xiSecondDeriv_eq_sq_mul_xi0SecondDeriv,
    xi0Deriv_eq_sum hc hP, xi0SecondDeriv_eq_sum hc hP, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg β)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have heq : q * (((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * c (k + 2) * q ^ k) =
      ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * c (k + 2) * q ^ (k + 1) := by
    rw [pow_succ]; ring
  rw [heq]
  have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
  have hc0 : 0 ≤ c (k + 2) := hc.nonneg (k + 2)
  have hqpow : 0 ≤ q ^ (k + 1) := pow_nonneg hq (k + 1)
  have hmul : ((k + 2 : ℕ) : ℝ) * c (k + 2) ≤
      ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * c (k + 2) := by
    rw [mul_assoc, mul_comm ((k + 1 : ℕ) : ℝ), ← mul_assoc]
    exact le_mul_of_one_le_right (mul_nonneg (Nat.cast_nonneg _) hc0) hk1
  exact mul_le_mul_of_nonneg_right hmul hqpow

/-- Quadratic upper bound $\xi_0(r) \le \xi_0(1) r^2$ for $|r| \le 1$. -/
theorem xi0_le_xi0_one_mul_sq {c : ℕ → ℝ} (hc : IsFiniteNonnegPSpinCoeffs c) {r : ℝ}
    (hr : |r| ≤ 1) : xi0 c r ≤ xi0 c 1 * r ^ 2 := by
  obtain ⟨P, hP⟩ := hc.exists_support_bound
  rw [xi0_eq_sum hc hP r, xi0_eq_sum hc hP 1, Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  simp only [one_pow, mul_one]
  have hrk : r ^ k ≤ 1 := by
    have habs : |r ^ k| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg r) hr
    exact (abs_le.mp habs).2
  have hrpow : r ^ (k + 2) ≤ r ^ 2 := by
    rw [pow_add, mul_comm (r ^ k)]
    exact mul_le_of_le_one_right (sq_nonneg r) hrk
  exact mul_le_mul_of_nonneg_left hrpow (hc.nonneg (k + 2))

/-- Positivity of $\xi_0''(q)$ for all $q \ge 0$ when $c_2 > 0$. -/
theorem IsFiniteNonnegPSpinCoeffs.xi0SecondDeriv_pos_of_two_pos {c : ℕ → ℝ}
    (hc : IsFiniteNonnegPSpinCoeffs c) (hc2 : 0 < c 2) {q : ℝ} (hq : 0 ≤ q) :
    0 < xi0SecondDeriv c q := by
  obtain ⟨P, hP⟩ := hc.exists_support_bound
  have hP0 : 0 < P := by
    by_contra h
    have h2 : P ≤ 2 := by omega
    linarith [hP 2 h2]
  rw [xi0SecondDeriv_eq_sum hc hP]
  have hle := Finset.single_le_sum (f := fun k : ℕ ↦
      ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * c (k + 2) * q ^ k)
    (fun k _ ↦ mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (hc.nonneg _)) (pow_nonneg hq _)) (Finset.mem_range.mpr hP0)
  have hterm : 0 < ((0 + 2 : ℕ) : ℝ) * ((0 + 1 : ℕ) : ℝ) * c (0 + 2) * q ^ 0 := by
    norm_num; exact hc2
  exact lt_of_lt_of_le hterm hle

/-- Positivity of $\xi_0(1)$ whenever $c_2 > 0$. -/
theorem IsFiniteNonnegPSpinCoeffs.xi0_one_pos_of_two_pos {c : ℕ → ℝ}
    (hc : IsFiniteNonnegPSpinCoeffs c) (hc2 : 0 < c 2) : 0 < xi0 c 1 := by
  obtain ⟨P, hP⟩ := hc.exists_support_bound
  have hP0 : 0 < P := by
    by_contra h
    have h2 : P ≤ 2 := by omega
    linarith [hP 2 h2]
  rw [xi0_eq_sum hc hP 1]
  have hle := Finset.single_le_sum (f := fun k : ℕ ↦ c (k + 2) * (1 : ℝ) ^ (k + 2))
    (fun k _ ↦ mul_nonneg (hc.nonneg _) (by positivity)) (Finset.mem_range.mpr hP0)
  have hterm : 0 < c (0 + 2) * (1 : ℝ) ^ (0 + 2) := by norm_num; exact hc2
  exact lt_of_lt_of_le hterm hle

/-- Positivity of $\xi_0'(q)$ for $q > 0$ whenever $\xi_0(1) > 0$. -/
theorem IsFiniteNonnegPSpinCoeffs.xi0Deriv_pos_of_pos {c : ℕ → ℝ}
    (hc : IsFiniteNonnegPSpinCoeffs c) (hpos : 0 < xi0 c 1) {q : ℝ} (hq : 0 < q) :
    0 < xi0Deriv c q := by
  obtain ⟨P, hP⟩ := hc.exists_support_bound
  have hex : ∃ k ∈ Finset.range P, 0 < c (k + 2) := by
    by_contra hall
    push Not at hall
    have hsum0 : xi0 c 1 = 0 := by
      rw [xi0_eq_sum hc hP 1]
      exact Finset.sum_eq_zero fun k hk ↦ by
        have := le_antisymm (hall k hk) (hc.nonneg (k + 2))
        simp [this]
    linarith
  obtain ⟨k₀, hk₀, hck₀⟩ := hex
  rw [xi0Deriv_eq_sum hc hP q]
  have hle := Finset.single_le_sum (f := fun k : ℕ ↦
      ((k + 2 : ℕ) : ℝ) * c (k + 2) * q ^ (k + 1))
    (fun k _ ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hc.nonneg _)) (pow_nonneg hq.le _)) hk₀
  have hterm : 0 < ((k₀ + 2 : ℕ) : ℝ) * c (k₀ + 2) * q ^ (k₀ + 1) := by positivity
  linarith

/-- Positivity of $\xi_0''(q)$ for $q > 0$ whenever $\xi_0(1) > 0$. -/
theorem IsFiniteNonnegPSpinCoeffs.xi0SecondDeriv_pos_of_pos {c : ℕ → ℝ}
    (hc : IsFiniteNonnegPSpinCoeffs c) (hpos : 0 < xi0 c 1) {q : ℝ} (hq : 0 < q) :
    0 < xi0SecondDeriv c q := by
  obtain ⟨P, hP⟩ := hc.exists_support_bound
  have hex : ∃ k ∈ Finset.range P, 0 < c (k + 2) := by
    by_contra hall
    push Not at hall
    have hsum0 : xi0 c 1 = 0 := by
      rw [xi0_eq_sum hc hP 1]
      exact Finset.sum_eq_zero fun k hk ↦ by
        have := le_antisymm (hall k hk) (hc.nonneg (k + 2))
        simp [this]
    linarith
  obtain ⟨k₀, hk₀, hck₀⟩ := hex
  rw [xi0SecondDeriv_eq_sum hc hP q]
  have hle := Finset.single_le_sum (f := fun k : ℕ ↦
      ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * c (k + 2) * q ^ k)
    (fun k _ ↦ mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (hc.nonneg _)) (pow_nonneg hq.le _)) hk₀
  have hterm : 0 < ((k₀ + 2 : ℕ) : ℝ) * ((k₀ + 1 : ℕ) : ℝ) * c (k₀ + 2) * q ^ k₀ := by
    positivity
  linarith

/-- Coefficients for the classical Sherrington–Kirkpatrick model $\xi_0(r) = \frac{1}{2} r^2$. -/
noncomputable def skCoeffs : ℕ → ℝ := Function.update (0 : ℕ → ℝ) 2 (1 / 2)

lemma skCoeffs_def : skCoeffs = Function.update (0 : ℕ → ℝ) 2 (1 / 2) := rfl

@[simp, grind =] lemma skCoeffs_two : skCoeffs 2 = 1 / 2 := by
  simp [skCoeffs_def]

@[simp, grind =] lemma skCoeffs_of_ne_two {p : ℕ} (hp : p ≠ 2) : skCoeffs p = 0 := by
  simp [skCoeffs_def, hp]

/-- `skCoeffs` satisfies `IsFiniteNonnegPSpinCoeffs`. -/
theorem isFiniteNonnegPSpinCoeffs_skCoeffs : IsFiniteNonnegPSpinCoeffs skCoeffs := by
  refine ⟨fun p ↦ ?_, fun p hp ↦ skCoeffs_of_ne_two (by omega), ?_⟩
  · by_cases hp : p = 2 <;> simp [skCoeffs_def, hp]
  · refine (Set.finite_singleton 2).subset fun p hp ↦ ?_
    by_contra hne
    exact hp (skCoeffs_of_ne_two hne)

@[simp, grind =] theorem xi0_skCoeffs (r : ℝ) : xi0 skCoeffs r = r ^ 2 / 2 := by
  rw [xi0_eq_sum isFiniteNonnegPSpinCoeffs_skCoeffs (P := 3)
    (fun p hp ↦ skCoeffs_of_ne_two (by omega))]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  norm_num [skCoeffs_two, skCoeffs_of_ne_two]
  ring

@[simp, grind =] theorem xi0Deriv_skCoeffs (r : ℝ) : xi0Deriv skCoeffs r = r := by
  rw [xi0Deriv_eq_sum isFiniteNonnegPSpinCoeffs_skCoeffs (P := 3)
    (fun p hp ↦ skCoeffs_of_ne_two (by omega))]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  norm_num [skCoeffs_two, skCoeffs_of_ne_two]

@[simp, grind =] theorem xi0SecondDeriv_skCoeffs (r : ℝ) : xi0SecondDeriv skCoeffs r = 1 := by
  rw [xi0SecondDeriv_eq_sum isFiniteNonnegPSpinCoeffs_skCoeffs (P := 3)
    (fun p hp ↦ skCoeffs_of_ne_two (by omega))]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  norm_num [skCoeffs_two, skCoeffs_of_ne_two]

/-- Covariance identity $\mathbb{E}[H_N(\sigma^1) H_N(\sigma^2)] = N \xi_0(R(\sigma^1, \sigma^2))$
matching Section 1.1 of `arXiv:2602.04383`. -/
theorem integral_pSpinHamiltonian_mul_xi0 {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {c : ℕ → ℝ} (hc : IsFiniteNonnegPSpinCoeffs c) {g : PSpinCouplingIndex N → Ω → ℝ}
    (hdis : IsStandardGaussianDisorder P g) (σ₁ σ₂ : Fin N → Bool) :
    ∫ ω, pSpinHamiltonian (pSpinWeight c) g σ₁ ω *
        pSpinHamiltonian (pSpinWeight c) g σ₂ ω ∂P =
      (N : ℝ) * xi0 c (pSpinOverlap σ₁ σ₂) :=
  integral_pSpinHamiltonian_mul hc.isAdmissiblePSpinWeights_sqrt hdis σ₁ σ₂

/-- Partition function $Z_N(\beta, h) = E_0 \exp(\beta H_N(\sigma) + h \sum_{i=1}^N \sigma_i)$
normalized by the uniform measure $E_0$ on $\{-1, 1\}^N$. -/
noncomputable def paperPartition {N : ℕ} {Ω : Type*} (c : ℕ → ℝ)
    (g : PSpinCouplingIndex N → Ω → ℝ) (β h : ℝ) (ω : Ω) : ℝ :=
  (1 / (2 : ℝ) ^ N) * pSpinPartition (scaledPSpinWeight c β) g h ω

lemma paperPartition_def {N : ℕ} {Ω : Type*} (c : ℕ → ℝ) (g : PSpinCouplingIndex N → Ω → ℝ)
    (β h : ℝ) (ω : Ω) :
    paperPartition c g β h ω =
      (1 / (2 : ℝ) ^ N) * pSpinPartition (scaledPSpinWeight c β) g h ω := rfl

theorem paperPartition_pos {N : ℕ} {Ω : Type*} (c : ℕ → ℝ) (g : PSpinCouplingIndex N → Ω → ℝ)
    (β h : ℝ) (ω : Ω) : 0 < paperPartition c g β h ω :=
  mul_pos (by positivity) (pSpinPartition_pos _ _ _ _)

/-- Quenched finite-volume free energy
$F_N(\beta, h) = \frac{1}{N} \mathbb{E}[\log Z_N(\beta, h)]$. -/
noncomputable def paperFreeEnergy {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (c : ℕ → ℝ) (g : PSpinCouplingIndex N → Ω → ℝ) (β h : ℝ) : ℝ :=
  (1 / (N : ℝ)) * ∫ ω, Real.log (paperPartition c g β h ω) ∂P

lemma paperFreeEnergy_def {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (c : ℕ → ℝ) (g : PSpinCouplingIndex N → Ω → ℝ) (β h : ℝ) :
    paperFreeEnergy P c g β h =
      (1 / (N : ℝ)) * ∫ ω, Real.log (paperPartition c g β h ω) ∂P := rfl

/-- Integrability of `ω ↦ Real.log (pSpinPartition w g h ω)` under admissible disorder. -/
theorem integrable_log_pSpinPartition_of_admissible {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {w : ℕ → ℝ} (hw : IsAdmissiblePSpinWeights w)
    {g : PSpinCouplingIndex N → Ω → ℝ} (hdis : IsStandardGaussianDisorder P g) (h : ℝ) :
    Integrable (fun ω ↦ Real.log (pSpinPartition w g h ω)) P := by
  have := hdis.1
  have haeZ : AEMeasurable (pSpinPartition w g h) P :=
    Finset.aemeasurable_fun_sum Finset.univ fun σ _ ↦
      Real.measurable_exp.comp_aemeasurable
        ((hasLaw_pSpinHamiltonian hw hdis σ).aemeasurable.add_const _)
  have hintH : ∀ σ : Fin N → Bool, Integrable (fun ω ↦ |pSpinHamiltonian w g σ ω|) P := fun σ ↦ by
    have hlaw := hasLaw_pSpinHamiltonian hw hdis σ
    have hm2 : MemLp (id : ℝ → ℝ) ((2 : ℝ≥0) : ℝ≥0∞)
        (gaussianReal 0 (((N : ℝ) * pSpinCovSeries w 1).toNNReal)) :=
      memLp_id_gaussianReal 2
    rw [← hlaw.map_eq] at hm2
    have hmH : MemLp (pSpinHamiltonian w g σ) 2 P := by
      simpa using hm2.comp_of_map hlaw.aemeasurable
    exact (hmH.integrable one_le_two).norm
  have hdom : Integrable (fun ω ↦ (N : ℝ) * Real.log 2 + |h| * (N : ℝ) +
      ∑ τ : Fin N → Bool, |pSpinHamiltonian w g τ ω|) P :=
    (integrable_const _).add (integrable_finsetSum Finset.univ fun τ _ ↦ hintH τ)
  refine hdom.mono' (Real.measurable_log.comp_aemeasurable haeZ).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_le]
  have hmag : ∀ σ : Fin N → Bool, |h * ∑ i : Fin N, isingSpin (σ i)| ≤ |h| * (N : ℝ) := fun σ ↦ by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left
      ((Finset.abs_sum_le_sum_abs _ _).trans_eq (by simp [abs_isingSpin])) (abs_nonneg _)
  have hHle : ∀ σ : Fin N → Bool,
      |pSpinHamiltonian w g σ ω| ≤ ∑ τ : Fin N → Bool, |pSpinHamiltonian w g τ ω| := fun σ ↦
    Finset.single_le_sum (f := fun τ ↦ |pSpinHamiltonian w g τ ω|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ σ)
  refine ⟨?_, ?_⟩
  · let σ₀ : Fin N → Bool := fun _ ↦ true
    have hlow : pSpinHamiltonian w g σ₀ ω + h * ∑ i : Fin N, isingSpin (σ₀ i) ≤
        Real.log (pSpinPartition w g h ω) :=
      (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _)
        (Finset.single_le_sum (f := fun σ ↦ Real.exp (pSpinHamiltonian w g σ ω +
          h * ∑ i : Fin N, isingSpin (σ i))) (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ σ₀)))
    have hlog2 : 0 ≤ (N : ℝ) * Real.log 2 :=
      mul_nonneg (Nat.cast_nonneg N) (Real.log_nonneg one_le_two)
    linarith [neg_abs_le (pSpinHamiltonian w g σ₀ ω),
      neg_abs_le (h * ∑ i : Fin N, isingSpin (σ₀ i)), hmag σ₀, hHle σ₀]
  · have hupZ : pSpinPartition w g h ω ≤
        (2 : ℝ) ^ N * Real.exp (|h| * (N : ℝ) + ∑ τ, |pSpinHamiltonian w g τ ω|) := by
      refine (Finset.sum_le_sum (g := fun _ ↦
        Real.exp (|h| * (N : ℝ) + ∑ τ, |pSpinHamiltonian w g τ ω|)) fun σ _ ↦
        Real.exp_le_exp.mpr ?_).trans_eq ?_
      · linarith [le_abs_self (pSpinHamiltonian w g σ ω),
          le_abs_self (h * ∑ i : Fin N, isingSpin (σ i)), hmag σ, hHle σ]
      · simp [Finset.card_univ, Fintype.card_pi, Fintype.card_bool]
    have hup := (Real.log_le_log (pSpinPartition_pos w g h ω) hupZ).trans_eq
      ((Real.log_mul (by positivity) (Real.exp_pos _).ne').trans
        (by rw [Real.log_pow, Real.log_exp]))
    linarith

/-- Exact shift relating `paperFreeEnergy` (with $2^{-N}$ normalization) to `pSpinFreeEnergy`. -/
theorem paperFreeEnergy_eq_pSpinFreeEnergy_sub_log_two {N : ℕ} (hN : 1 ≤ N) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {c : ℕ → ℝ} (hc : IsFiniteNonnegPSpinCoeffs c)
    {g : PSpinCouplingIndex N → Ω → ℝ} (hdis : IsStandardGaussianDisorder P g) (β h : ℝ) :
    paperFreeEnergy P c g β h =
      pSpinFreeEnergy P (scaledPSpinWeight c β) g h - Real.log 2 := by
  have := hdis.1
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hint := integrable_log_pSpinPartition_of_admissible
    (hc.isAdmissiblePSpinWeights_mul_sqrt β) hdis h
  have hpt : (fun ω ↦ Real.log (paperPartition c g β h ω)) =
      fun ω ↦ Real.log (pSpinPartition (scaledPSpinWeight c β) g h ω) - (N : ℝ) * Real.log 2 := by
    ext ω
    rw [paperPartition_def, one_div, Real.log_mul (by positivity) (pSpinPartition_pos _ _ _ _).ne',
      Real.log_inv, Real.log_pow]; ring
  rw [paperFreeEnergy_def, hpt, integral_sub hint (integrable_const _), integral_const,
    probReal_univ, one_smul, pSpinFreeEnergy_def, mul_sub]
  congr 1; field_simp [hN0]

/-- Infinite-temperature evaluation $F_N(0, h) = \log\cosh(h)$ for $N \ge 1$. -/
theorem paperFreeEnergy_zero_beta {N : ℕ} (hN : 1 ≤ N) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (c : ℕ → ℝ) (g : PSpinCouplingIndex N → Ω → ℝ)
    (h : ℝ) : paperFreeEnergy P c g 0 h = Real.log (Real.cosh h) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpart (ω : Ω) : paperPartition c g 0 h ω = (Real.cosh h) ^ N := by
    have hz : scaledPSpinWeight c 0 = 0 := funext (scaledPSpinWeight_zero c)
    rw [paperPartition_def, hz, pSpinPartition_zero_weights, mul_pow, one_div,
      ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  simp_rw [paperFreeEnergy_def, hpart, Real.log_pow, integral_const, probReal_univ, one_smul]
  field_simp [hN0]

/-- Annealed upper bound $F_N(\beta, h) \le \log\cosh(h) + \frac{1}{2}\xi(1)$ for $N \ge 1$. -/
theorem paperFreeEnergy_le_annealed {N : ℕ} (hN : 1 ≤ N) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {c : ℕ → ℝ} (hc : IsFiniteNonnegPSpinCoeffs c)
    {g : PSpinCouplingIndex N → Ω → ℝ} (hdis : IsStandardGaussianDisorder P g) (β h : ℝ) :
    paperFreeEnergy P c g β h ≤ Real.log (Real.cosh h) + (1 / 2) * xi c β 1 := by
  rw [paperFreeEnergy_eq_pSpinFreeEnergy_sub_log_two hN hc hdis]
  have hle := pSpinFreeEnergy_le_annealed (hc.isAdmissiblePSpinWeights_mul_sqrt β) hdis hN h
  rw [Real.log_mul two_ne_zero (Real.cosh_pos h).ne'] at hle
  rw [xi_def]; linarith

end ModelAndCovariance

/-! ### Section 1.2: Parisi Functional, PDE, and Replica-Symmetric Region -/

section ParisiAndRS

/-- Predicate asserting that $u : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$ solves the
backward Parisi PDE $\partial_r u + \frac{1}{2}\xi''(r)\bigl(\partial_{xx} u +
\mu([0, r])(\partial_x u)^2\bigr) = 0$ on $[0, 1) \times \mathbb{R}$ with terminal condition
$u(1, x) = \log\cosh(x)$ (supplying the $\frac{\xi''(r)}{2}$ factor omitted in line 184 of
`The_generalized_AT-line.tex`). -/
def IsPaperParisiPDESol (c : ℕ → ℝ) (β : ℝ) (μ : ParisiMeasure) (u : ℝ → ℝ → ℝ) : Prop :=
  (∀ x : ℝ, u 1 x = Real.log (Real.cosh x)) ∧
    ∀ r ∈ Set.Ico (0 : ℝ) 1, ∀ x : ℝ,
      DifferentiableAt ℝ (fun s ↦ u s x) r ∧
      DifferentiableAt ℝ (fun y ↦ u r y) x ∧
      DifferentiableAt ℝ (deriv (fun y ↦ u r y)) x ∧
      deriv (fun s ↦ u s x) r +
        (1 / 2) * xiSecondDeriv c β r *
          (deriv (deriv (fun y ↦ u r y)) x +
            parisiCDF μ r * (deriv (fun y ↦ u r y) x) ^ 2) = 0

lemma isPaperParisiPDESol_def (c : ℕ → ℝ) (β : ℝ) (μ : ParisiMeasure) (u : ℝ → ℝ → ℝ) :
    IsPaperParisiPDESol c β μ u =
      ((∀ x : ℝ, u 1 x = Real.log (Real.cosh x)) ∧
        ∀ r ∈ Set.Ico (0 : ℝ) 1, ∀ x : ℝ,
          DifferentiableAt ℝ (fun s ↦ u s x) r ∧
          DifferentiableAt ℝ (fun y ↦ u r y) x ∧
          DifferentiableAt ℝ (deriv (fun y ↦ u r y)) x ∧
          deriv (fun s ↦ u s x) r +
            (1 / 2) * xiSecondDeriv c β r *
              (deriv (deriv (fun y ↦ u r y)) x +
                parisiCDF μ r * (deriv (fun y ↦ u r y) x) ^ 2) = 0) := rfl

@[simp, grind =] lemma isPaperParisiPDESol_iff (c : ℕ → ℝ) (β : ℝ) (μ : ParisiMeasure)
    (u : ℝ → ℝ → ℝ) :
    IsPaperParisiPDESol c β μ u ↔
      (∀ x : ℝ, u 1 x = Real.log (Real.cosh x)) ∧
        ∀ r ∈ Set.Ico (0 : ℝ) 1, ∀ x : ℝ,
          DifferentiableAt ℝ (fun s ↦ u s x) r ∧
          DifferentiableAt ℝ (fun y ↦ u r y) x ∧
          DifferentiableAt ℝ (deriv (fun y ↦ u r y)) x ∧
          deriv (fun s ↦ u s x) r +
            (1 / 2) * xiSecondDeriv c β r *
              (deriv (deriv (fun y ↦ u r y)) x +
                parisiCDF μ r * (deriv (fun y ↦ u r y) x) ^ 2) = 0 := Iff.rfl

/-- Bridge between `IsPaperParisiPDESol` (terminal $\log\cosh x$) and `SatisfiesParisiPDE`
(terminal $\log(2\cosh x)$) via constant shift by $\log 2$. -/
theorem isPaperParisiPDESol_iff_satisfiesParisiPDE (c : ℕ → ℝ) (β : ℝ) (μ : ParisiMeasure)
    (u : ℝ → ℝ → ℝ) :
    IsPaperParisiPDESol c β μ u ↔
      SatisfiesParisiPDE (scaledPSpinWeight c β) μ (fun r x ↦ u r x + Real.log 2) := by
  have hlog2 (x : ℝ) : parisiTerminal x = Real.log (Real.cosh x) + Real.log 2 := by
    rw [parisiTerminal_def, Real.log_mul two_ne_zero (Real.cosh_pos x).ne', add_comm]
  have hdt (x r : ℝ) :
      (DifferentiableAt ℝ (fun s ↦ u s x + Real.log 2) r ↔
        DifferentiableAt ℝ (fun s ↦ u s x) r) ∧
      deriv (fun s ↦ u s x + Real.log 2) r = deriv (fun s ↦ u s x) r := by
    refine ⟨⟨fun hd ↦ by simpa using hd.sub_const (Real.log 2), fun hd ↦ hd.add_const _⟩, ?_⟩
    exact deriv_add_const (Real.log 2)
  have hdderiv (r : ℝ) :
      deriv (fun y ↦ u r y + Real.log 2) = deriv (fun y ↦ u r y) := by
    ext y; exact deriv_add_const (Real.log 2)
  simp only [isPaperParisiPDESol_iff, satisfiesParisiPDE_iff, hlog2, xiSecondDeriv_def]
  refine and_congr (forall_congr' fun x ↦ by constructor <;> intro h <;> linarith) ?_
  refine forall_congr' fun r ↦ forall_congr' fun _ ↦ forall_congr' fun x ↦ ?_
  rw [(hdt x r).1, (hdt x r).2, hdderiv r]
  refine and_congr Iff.rfl <| and_congr ?_ Iff.rfl
  constructor <;> intro hd
  · exact hd.add_const (Real.log 2)
  · simpa using hd.sub_const (Real.log 2)

/-- Paper Parisi variational functional $\mathcal{P}(\mu; \xi_0, \beta, h)$ on
`ParisiMeasure = ProbabilityMeasure (Set.Icc (0 : ℝ) 1)`. -/
noncomputable def paperParisiFunctional (c : ℕ → ℝ) (β h : ℝ) (μ : ParisiMeasure) : ℝ :=
  parisiFunctional (scaledPSpinWeight c β) h μ - Real.log 2

lemma paperParisiFunctional_def (c : ℕ → ℝ) (β h : ℝ) (μ : ParisiMeasure) :
    paperParisiFunctional c β h μ =
      parisiFunctional (scaledPSpinWeight c β) h μ - Real.log 2 := rfl

/-- Variational infimum $\inf_{\mu \in \mathcal{P}([0, 1])} \mathcal{P}(\mu; \xi_0, \beta, h)$. -/
noncomputable def paperParisiInf (c : ℕ → ℝ) (β h : ℝ) : ℝ :=
  sInf (Set.range (paperParisiFunctional c β h))

lemma paperParisiInf_def (c : ℕ → ℝ) (β h : ℝ) :
    paperParisiInf c β h = sInf (Set.range (paperParisiFunctional c β h)) := rfl

/-- Relationship `paperParisiInf c β h = parisiVariationalInf (scaledPSpinWeight c β) h - log 2`
for finite-support nonnegative coefficients `c`. -/
theorem paperParisiInf_eq_parisiVariationalInf_sub_log_two {c : ℕ → ℝ}
    (hc : IsFiniteNonnegPSpinCoeffs c) (β h : ℝ) :
    paperParisiInf c β h = parisiVariationalInf (scaledPSpinWeight c β) h - Real.log 2 := by
  have hcont : Continuous (parisiFunctional (scaledPSpinWeight c β) h) :=
    (mixed_pSpin_parisi_formula.{0} (hc.isAdmissiblePSpinWeights_mul_sqrt β) h).2.1.1
  obtain ⟨ζ₀, _, hmin⟩ := isCompact_univ.exists_isMinOn
    (⟨parisiDiracZero, mem_univ _⟩ : (Set.univ : Set ParisiMeasure).Nonempty) hcont.continuousOn
  have hbdd : BddBelow (Set.range (parisiFunctional (scaledPSpinWeight c β) h)) :=
    ⟨parisiFunctional (scaledPSpinWeight c β) h ζ₀, by rintro _ ⟨ζ, rfl⟩; exact hmin (mem_univ ζ)⟩
  have hne : (Set.range (parisiFunctional (scaledPSpinWeight c β) h)).Nonempty :=
    ⟨_, parisiDiracZero, rfl⟩
  rw [paperParisiInf_def, parisiVariationalInf_def]
  have hbdd2 : BddBelow (Set.range (paperParisiFunctional c β h)) := by
    refine ⟨parisiFunctional (scaledPSpinWeight c β) h ζ₀ - Real.log 2, ?_⟩
    rintro _ ⟨ζ, rfl⟩
    exact sub_le_sub_right (hmin (mem_univ ζ)) _
  refine le_antisymm ?_ ?_
  · refine le_sub_iff_add_le.mpr (le_csInf hne ?_)
    rintro _ ⟨ζ, rfl⟩
    have h1 := csInf_le hbdd2 (mem_range_self ζ)
    rw [paperParisiFunctional_def] at h1
    linarith
  · refine le_csInf ⟨_, parisiDiracZero, rfl⟩ ?_
    rintro _ ⟨ζ, rfl⟩
    rw [paperParisiFunctional_def]
    exact sub_le_sub_right (csInf_le hbdd (mem_range_self ζ)) _

/-- Exact evaluation $\mathcal{P}(\delta_0; \xi_0, \beta, h) = \log\cosh(h) + \frac{1}{2}\xi(1)$. -/
theorem paperParisiFunctional_diracZero {c : ℕ → ℝ} (hc : IsFiniteNonnegPSpinCoeffs c)
    (β h : ℝ) :
    paperParisiFunctional c β h parisiDiracZero = Real.log (Real.cosh h) + (1 / 2) * xi c β 1 := by
  rw [paperParisiFunctional_def,
    parisiFunctional_diracZero (hc.isAdmissiblePSpinWeights_mul_sqrt β) h,
    Real.log_mul two_ne_zero (Real.cosh_pos h).ne', xi_def]
  ring

/-- The Parisi variational formula for `paperFreeEnergy` (Equation `eq:ParisiVariational2`):
$\lim_{N \to \infty} F_N(\beta, h) = \inf_\mu \mathcal{P}(\mu; \xi_0, \beta, h)$. -/
theorem tendsto_paperFreeEnergy_eq_paperParisiInf.{u} {c : ℕ → ℝ}
    (hc : IsFiniteNonnegPSpinCoeffs c) (β h : ℝ)
    (Ω : ℕ → Type u) [∀ N, MeasurableSpace (Ω N)] (P : ∀ N, Measure (Ω N))
    (g : ∀ N, PSpinCouplingIndex N → Ω N → ℝ)
    (hdis : ∀ N, 1 ≤ N → IsStandardGaussianDisorder (P N) (g N)) :
    Tendsto (fun N : ℕ ↦ paperFreeEnergy (P N) c (g N) β h) atTop
      (𝓝 (paperParisiInf c β h)) := by
  have htend := (mixed_pSpin_parisi_formula.{u} (hc.isAdmissiblePSpinWeights_mul_sqrt β) h).2.2.1
    Ω P g hdis
  rw [paperParisiInf_eq_parisiVariationalInf_sub_log_two hc β h]
  refine (htend.sub_const (Real.log 2)).congr' ((eventually_ge_atTop 1).mono fun N hN ↦ ?_)
  exact (paperFreeEnergy_eq_pSpinFreeEnergy_sub_log_two hN hc (hdis N hN) β h).symm

/-- Variational upper bound $\inf_\nu \mathcal{P}(\nu; \xi_0, \beta, h) \le
\mathcal{P}(\mu; \xi_0, \beta, h)$ for every $\mu \in \mathcal{P}([0, 1])$. -/
theorem paperParisiInf_le_paperParisiFunctional {c : ℕ → ℝ} (hc : IsFiniteNonnegPSpinCoeffs c)
    (β h : ℝ) (μ : ParisiMeasure) :
    paperParisiInf c β h ≤ paperParisiFunctional c β h μ := by
  have hcont : Continuous (parisiFunctional (scaledPSpinWeight c β) h) :=
    (mixed_pSpin_parisi_formula.{0} (hc.isAdmissiblePSpinWeights_mul_sqrt β) h).2.1.1
  obtain ⟨ζ₀, _, hmin⟩ := isCompact_univ.exists_isMinOn
    (⟨parisiDiracZero, mem_univ _⟩ : (Set.univ : Set ParisiMeasure).Nonempty) hcont.continuousOn
  have hbdd : BddBelow (Set.range (paperParisiFunctional c β h)) := by
    refine ⟨paperParisiFunctional c β h ζ₀, ?_⟩
    rintro _ ⟨ν, rfl⟩
    rw [paperParisiFunctional_def, paperParisiFunctional_def]
    exact sub_le_sub_right (hmin (mem_univ ν)) _
  exact csInf_le hbdd (mem_range_self μ)

/-- Finite-volume Guerra upper bound $F_N(\beta, h) \le \mathcal{P}(\mu; \xi_0, \beta, h)$
whenever $\xi$ is convex on $[-1, 1]$. -/
theorem paperFreeEnergy_le_paperParisiFunctional.{u} {N : ℕ} (hN : 1 ≤ N) {Ω : Type u}
    [MeasurableSpace Ω] {P : Measure Ω} {c : ℕ → ℝ} (hc : IsFiniteNonnegPSpinCoeffs c)
    (β h : ℝ) (hconv : ConvexOn ℝ (Set.Icc (-1 : ℝ) 1) (xi c β))
    {g : PSpinCouplingIndex N → Ω → ℝ} (hdis : IsStandardGaussianDisorder P g)
    (μ : ParisiMeasure) :
    paperFreeEnergy P c g β h ≤ paperParisiFunctional c β h μ := by
  rw [paperFreeEnergy_eq_pSpinFreeEnergy_sub_log_two hN hc hdis, paperParisiFunctional_def]
  exact sub_le_sub_right
    ((mixed_pSpin_parisi_formula.{u} (hc.isAdmissiblePSpinWeights_mul_sqrt β) h).1
      hconv hN P g hdis μ) _

/-- Continuity of `paperParisiFunctional c β h` on `ParisiMeasure`. -/
theorem continuous_paperParisiFunctional {c : ℕ → ℝ} (hc : IsFiniteNonnegPSpinCoeffs c)
    (β h : ℝ) : Continuous (paperParisiFunctional c β h) :=
  (mixed_pSpin_parisi_formula.{0} (hc.isAdmissiblePSpinWeights_mul_sqrt β) h).2.1.1.sub
    continuous_const

/-- Existence and uniqueness of the Parisi minimizer whenever $\beta \ne 0$ and $\xi_0(1) > 0$. -/
theorem existsUnique_paperParisiMinimizer {c : ℕ → ℝ} (hc : IsFiniteNonnegPSpinCoeffs c)
    {β : ℝ} (hβ : β ≠ 0) (hxi : 0 < xi0 c 1) (h : ℝ) :
    ∃! μStar : ParisiMeasure, paperParisiFunctional c β h μStar = paperParisiInf c β h := by
  have hpos : 0 < pSpinCovSeries (scaledPSpinWeight c β) 1 := by
    rw [← xi_def, xi_eq_sq_mul_xi0]
    exact mul_pos (sq_pos_of_ne_zero hβ) hxi
  obtain ⟨μ₀, hμ₀, huniq'⟩ := existsUnique_parisiMinimizer (hc.isAdmissiblePSpinWeights_mul_sqrt β)
    hpos h
  have hmin0 : paperParisiFunctional c β h μ₀ = paperParisiInf c β h := by
    rw [paperParisiFunctional_def, paperParisiInf_eq_parisiVariationalInf_sub_log_two hc, hμ₀]
  refine ⟨μ₀, hmin0, fun μ hμ ↦ huniq' μ ?_⟩
  change paperParisiFunctional c β h μ = paperParisiInf c β h at hμ
  rw [paperParisiFunctional_def, paperParisiInf_eq_parisiVariationalInf_sub_log_two hc] at hμ
  linarith

/-- Attainment of the Parisi variational infimum for all finite-support nonnegative
coefficients `c` and all `(β, h) : ℝ × ℝ`. -/
theorem exists_paperParisiMinimizer {c : ℕ → ℝ} (hc : IsFiniteNonnegPSpinCoeffs c)
    (β h : ℝ) :
    ∃ μStar : ParisiMeasure, paperParisiFunctional c β h μStar = paperParisiInf c β h := by
  obtain ⟨μStar, _, hmin⟩ := isCompact_univ.exists_isMinOn
    (⟨parisiDiracZero, mem_univ _⟩ : (Set.univ : Set ParisiMeasure).Nonempty)
    (continuous_paperParisiFunctional hc β h).continuousOn
  have hlow : ∀ y ∈ Set.range (paperParisiFunctional c β h),
      paperParisiFunctional c β h μStar ≤ y := by
    rintro _ ⟨ν, rfl⟩
    exact hmin (mem_univ ν)
  refine ⟨μStar, le_antisymm ?_ ?_⟩
  · rw [paperParisiInf_def]
    exact le_csInf ⟨_, parisiDiracZero, rfl⟩ hlow
  · rw [paperParisiInf_def]
    exact csInf_le ⟨paperParisiFunctional c β h μStar, hlow⟩ (mem_range_self μStar)

/-- Dirac probability measure $\delta_q \in \mathcal{P}([0, 1])$ for $q \in [0, 1]$. -/
noncomputable def parisiDirac (q : ℝ) (hq : q ∈ Set.Icc (0 : ℝ) 1) : ParisiMeasure :=
  ⟨Measure.dirac ⟨q, hq⟩, Measure.dirac.isProbabilityMeasure⟩

lemma parisiDirac_def (q : ℝ) (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    parisiDirac q hq = ⟨Measure.dirac ⟨q, hq⟩, Measure.dirac.isProbabilityMeasure⟩ := rfl

@[simp, grind =] lemma coe_parisiDirac (q : ℝ) (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    (parisiDirac q hq : Measure (Set.Icc (0 : ℝ) 1)) = Measure.dirac ⟨q, hq⟩ := rfl

@[simp, grind =] lemma parisiDirac_zero :
    parisiDirac 0 ⟨le_rfl, zero_le_one⟩ = parisiDiracZero :=
  ProbabilityMeasure.toMeasure_injective rfl

@[simp, grind =] lemma parisiDirac_one :
    parisiDirac 1 ⟨zero_le_one, le_rfl⟩ = parisiDiracOne :=
  ProbabilityMeasure.toMeasure_injective rfl

/-- Injectivity of $q \mapsto \delta_q$ on $[0, 1]$. -/
theorem parisiDirac_inj {q₁ q₂ : ℝ} (hq₁ : q₁ ∈ Set.Icc (0 : ℝ) 1)
    (hq₂ : q₂ ∈ Set.Icc (0 : ℝ) 1) (h : parisiDirac q₁ hq₁ = parisiDirac q₂ hq₂) :
    q₁ = q₂ := by
  have heq := congr_arg
    (fun ζ : ParisiMeasure ↦ ∫ x : Set.Icc (0 : ℝ) 1, (x : ℝ) ∂(ζ : Measure _)) h
  simpa [coe_parisiDirac] using heq

/-- CDF evaluation $\alpha_{\delta_q}(t) = \mathbf{1}_{q \le t}$ for `parisiDirac q hq`. -/
theorem parisiCDF_parisiDirac {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) :
    parisiCDF (parisiDirac q hq) t = if q ≤ t then 1 else 0 := by
  have hmeas : MeasurableSet {u : Set.Icc (0 : ℝ) 1 | (u : ℝ) ≤ t} :=
    (isClosed_le continuous_subtype_val continuous_const).measurableSet
  rw [parisiCDF_def, coe_parisiDirac, Measure.real, Measure.dirac_apply' _ hmeas]
  by_cases hqt : q ≤ t
  · simp [Set.indicator, hqt]
  · simp [Set.indicator, hqt]

/-- Predicate asserting that `μ` is the unique global minimizer of `F : ParisiMeasure → ℝ`. -/
def IsUniqueMinimizer (F : ParisiMeasure → ℝ) (μ : ParisiMeasure) : Prop :=
  F μ = sInf (Set.range F) ∧ ∀ ν : ParisiMeasure, F ν = sInf (Set.range F) → ν = μ

lemma isUniqueMinimizer_def (F : ParisiMeasure → ℝ) (μ : ParisiMeasure) :
    IsUniqueMinimizer F μ =
      (F μ = sInf (Set.range F) ∧ ∀ ν : ParisiMeasure, F ν = sInf (Set.range F) → ν = μ) := rfl

@[simp, grind =] lemma isUniqueMinimizer_iff (F : ParisiMeasure → ℝ) (μ : ParisiMeasure) :
    IsUniqueMinimizer F μ ↔
      F μ = sInf (Set.range F) ∧ ∀ ν : ParisiMeasure, F ν = sInf (Set.range F) → ν = μ := Iff.rfl

/-- Replica-symmetric phase (`eq:RSdef`): pairs $(\beta, h)$ for which the unique Parisi
minimizer is a Dirac measure $\delta_q$ for some $q \in [0, 1]$. -/
def rsRegion (c : ℕ → ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | ∃ (q : ℝ) (hq : q ∈ Set.Icc (0 : ℝ) 1),
    IsUniqueMinimizer (paperParisiFunctional c p.1 p.2) (parisiDirac q hq)}

lemma rsRegion_def (c : ℕ → ℝ) :
    rsRegion c = {p : ℝ × ℝ | ∃ (q : ℝ) (hq : q ∈ Set.Icc (0 : ℝ) 1),
      IsUniqueMinimizer (paperParisiFunctional c p.1 p.2) (parisiDirac q hq)} := rfl

@[simp, grind =] lemma mem_rsRegion_iff (c : ℕ → ℝ) (β h : ℝ) :
    (β, h) ∈ rsRegion c ↔ ∃ (q : ℝ) (hq : q ∈ Set.Icc (0 : ℝ) 1),
      IsUniqueMinimizer (paperParisiFunctional c β h) (parisiDirac q hq) := Iff.rfl

/-- When $\beta \ne 0$ and $\xi_0(1) > 0$, $(\beta, h) \in \mathrm{RS}$ iff `parisiMinimizer`
is a Dirac measure $\delta_q$, equivalently iff some $\delta_q$ attains `paperParisiInf`. -/
theorem mem_rsRegion_iff_exists_attains {c : ℕ → ℝ} (hc : IsFiniteNonnegPSpinCoeffs c)
    {β : ℝ} (hβ : β ≠ 0) (hxi : 0 < xi0 c 1) (h : ℝ) :
    (β, h) ∈ rsRegion c ↔
      ∃ (q : ℝ) (hq : q ∈ Set.Icc (0 : ℝ) 1),
        paperParisiFunctional c β h (parisiDirac q hq) = paperParisiInf c β h := by
  obtain ⟨μStar, hmin, huniq⟩ := existsUnique_paperParisiMinimizer hc hβ hxi h
  constructor
  · rintro ⟨q, hq, hqmin, _⟩
    exact ⟨q, hq, hqmin⟩
  · rintro ⟨q, hq, hqmin⟩
    refine ⟨q, hq, hqmin, fun ν hν ↦ ?_⟩
    exact (huniq ν hν).trans (huniq (parisiDirac q hq) hqmin).symm

/-- Equivalence with `parisiMinimizer (scaledPSpinWeight c β) h = parisiDirac q hq` for
$\beta \ne 0$ and $\xi_0(1) > 0$. -/
theorem mem_rsRegion_iff_parisiMinimizer {c : ℕ → ℝ} (hc : IsFiniteNonnegPSpinCoeffs c)
    {β : ℝ} (hβ : β ≠ 0) (hxi : 0 < xi0 c 1) (h : ℝ) :
    (β, h) ∈ rsRegion c ↔
      ∃ (q : ℝ) (hq : q ∈ Set.Icc (0 : ℝ) 1),
        parisiMinimizer (scaledPSpinWeight c β) h = parisiDirac q hq := by
  have hpos : 0 < pSpinCovSeries (scaledPSpinWeight c β) 1 := by
    rw [← xi_def, xi_eq_sq_mul_xi0]; exact mul_pos (sq_pos_of_ne_zero hβ) hxi
  rw [mem_rsRegion_iff_exists_attains hc hβ hxi h]
  constructor
  · rintro ⟨q, hq, hmin⟩
    refine ⟨q, hq, ?_⟩
    symm
    refine parisiMinimizer_unique (hc.isAdmissiblePSpinWeights_mul_sqrt β) hpos h ?_
    rw [paperParisiFunctional_def, paperParisiInf_eq_parisiVariationalInf_sub_log_two hc] at hmin
    linarith
  · rintro ⟨q, hq, hpm⟩
    refine ⟨q, hq, ?_⟩
    rw [paperParisiFunctional_def, paperParisiInf_eq_parisiVariationalInf_sub_log_two hc, ← hpm,
      parisiFunctional_parisiMinimizer (hc.isAdmissiblePSpinWeights_mul_sqrt β) hpos h]

end ParisiAndRS

/-! ### Section 1.3: The Generalized de Almeida–Thouless Region -/

section GeneralizedAT

private lemma continuous_real_tanh : Continuous Real.tanh := by
  rw [show Real.tanh = fun x ↦ Real.sinh x / Real.cosh x from funext Real.tanh_eq_sinh_div_cosh]
  exact Real.continuous_sinh.div Real.continuous_cosh fun x ↦ (Real.cosh_pos x).ne'

/-- Hyperbolic tangent squared is strictly bounded by $1$ everywhere on $\mathbb{R}$. -/
theorem tanh_sq_lt_one (x : ℝ) : Real.tanh x ^ 2 < 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, div_pow, div_lt_one (sq_pos_of_pos (Real.cosh_pos x))]
  linarith [Real.cosh_sq_sub_sinh_sq x]

lemma sech4_le_one (x : ℝ) : (Real.cosh x)⁻¹ ^ 4 ≤ 1 := by
  have h1 : (Real.cosh x)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_cosh x)
  have h0 : 0 ≤ (Real.cosh x)⁻¹ := inv_nonneg.mpr (Real.cosh_pos x).le
  exact pow_le_one₀ h0 h1

/-- Self-consistency fixed-point set $Q^*(\beta, h) = \{q \in [0, 1] :
\mathbb{E}[\tanh^2(\sqrt{\xi'(q)} Z + h)] = q\}$. -/
noncomputable def atFixedPoints (c : ℕ → ℝ) (β h : ℝ) : Set ℝ :=
  {q ∈ Set.Icc (0 : ℝ) 1 |
    (∫ z, Real.tanh (Real.sqrt (xiDeriv c β q) * z + h) ^ 2 ∂gaussianReal 0 1) = q}

lemma atFixedPoints_def (c : ℕ → ℝ) (β h : ℝ) :
    atFixedPoints c β h = {q ∈ Set.Icc (0 : ℝ) 1 |
      (∫ z, Real.tanh (Real.sqrt (xiDeriv c β q) * z + h) ^ 2 ∂gaussianReal 0 1) = q} := rfl

@[simp, grind =] lemma mem_atFixedPoints_iff (c : ℕ → ℝ) (β h q : ℝ) :
    q ∈ atFixedPoints c β h ↔
      q ∈ Set.Icc (0 : ℝ) 1 ∧
        (∫ z, Real.tanh (Real.sqrt (xiDeriv c β q) * z + h) ^ 2 ∂gaussianReal 0 1) = q :=
  Iff.rfl

/-- AT stability coefficient $\alpha(q, \beta, h) =
\xi''(q)\,\mathbb{E}[\mathrm{sech}^4(\sqrt{\xi'(q)} Z + h)]$. -/
noncomputable def atCoeff (c : ℕ → ℝ) (q β h : ℝ) : ℝ :=
  xiSecondDeriv c β q *
    ∫ z, (Real.cosh (Real.sqrt (xiDeriv c β q) * z + h))⁻¹ ^ 4 ∂gaussianReal 0 1

lemma atCoeff_def (c : ℕ → ℝ) (q β h : ℝ) :
    atCoeff c q β h = xiSecondDeriv c β q *
      ∫ z, (Real.cosh (Real.sqrt (xiDeriv c β q) * z + h))⁻¹ ^ 4 ∂gaussianReal 0 1 := rfl

/-- Minimum AT stability value
$\alpha(\beta, h) = \inf_{q \in Q^*(\beta, h)} \alpha(q, \beta, h)$. -/
noncomputable def atInf (c : ℕ → ℝ) (β h : ℝ) : ℝ :=
  sInf ((fun q ↦ atCoeff c q β h) '' atFixedPoints c β h)

lemma atInf_def (c : ℕ → ℝ) (β h : ℝ) :
    atInf c β h = sInf ((fun q ↦ atCoeff c q β h) '' atFixedPoints c β h) := rfl

/-- Generalized de Almeida–Thouless region
$\mathrm{AT} = \{(\beta, h) : \alpha(\beta, h) \le 1\}$. -/
def atRegion (c : ℕ → ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | atInf c p.1 p.2 ≤ 1}

lemma atRegion_def (c : ℕ → ℝ) :
    atRegion c = {p : ℝ × ℝ | atInf c p.1 p.2 ≤ 1} := rfl

@[simp, grind =] lemma mem_atRegion_iff (c : ℕ → ℝ) (β h : ℝ) :
    (β, h) ∈ atRegion c ↔ atInf c β h ≤ 1 := Iff.rfl

/-- Literal fixed-point set matching the un-square-rooted expression $\tanh^2(\xi'(q)Z + h)$
in line 221 of `The_generalized_AT-line.tex`. -/
noncomputable def atFixedPointsLiteral (c : ℕ → ℝ) (β h : ℝ) : Set ℝ :=
  {q ∈ Set.Icc (0 : ℝ) 1 |
    (∫ z, Real.tanh (xiDeriv c β q * z + h) ^ 2 ∂gaussianReal 0 1) = q}

lemma atFixedPointsLiteral_def (c : ℕ → ℝ) (β h : ℝ) :
    atFixedPointsLiteral c β h = {q ∈ Set.Icc (0 : ℝ) 1 |
      (∫ z, Real.tanh (xiDeriv c β q * z + h) ^ 2 ∂gaussianReal 0 1) = q} := rfl

@[simp, grind =] lemma mem_atFixedPointsLiteral_iff (c : ℕ → ℝ) (β h q : ℝ) :
    q ∈ atFixedPointsLiteral c β h ↔
      q ∈ Set.Icc (0 : ℝ) 1 ∧
        (∫ z, Real.tanh (xiDeriv c β q * z + h) ^ 2 ∂gaussianReal 0 1) = q :=
  Iff.rfl

/-- Literal AT stability coefficient $\xi''(q)\,\mathbb{E}[\mathrm{sech}^4(\xi'(q) Z + h)]$
from line 225 of `The_generalized_AT-line.tex`. -/
noncomputable def atCoeffLiteral (c : ℕ → ℝ) (q β h : ℝ) : ℝ :=
  xiSecondDeriv c β q *
    ∫ z, (Real.cosh (xiDeriv c β q * z + h))⁻¹ ^ 4 ∂gaussianReal 0 1

lemma atCoeffLiteral_def (c : ℕ → ℝ) (q β h : ℝ) :
    atCoeffLiteral c q β h = xiSecondDeriv c β q *
      ∫ z, (Real.cosh (xiDeriv c β q * z + h))⁻¹ ^ 4 ∂gaussianReal 0 1 := rfl

/-- Literal AT infimum
$\min_{q \in Q^*_{\mathrm{lit}}(\beta, h)} \alpha_{\mathrm{lit}}(q, \beta, h)$. -/
noncomputable def atInfLiteral (c : ℕ → ℝ) (β h : ℝ) : ℝ :=
  sInf ((fun q ↦ atCoeffLiteral c q β h) '' atFixedPointsLiteral c β h)

lemma atInfLiteral_def (c : ℕ → ℝ) (β h : ℝ) :
    atInfLiteral c β h = sInf ((fun q ↦ atCoeffLiteral c q β h) '' atFixedPointsLiteral c β h) :=
  rfl

/-- Literal AT region $\{(\beta, h) : \alpha_{\mathrm{lit}}(\beta, h) \le 1\}$. -/
def atRegionLiteral (c : ℕ → ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | atInfLiteral c p.1 p.2 ≤ 1}

lemma atRegionLiteral_def (c : ℕ → ℝ) :
    atRegionLiteral c = {p : ℝ × ℝ | atInfLiteral c p.1 p.2 ≤ 1} := rfl

@[simp, grind =] lemma mem_atRegionLiteral_iff (c : ℕ → ℝ) (β h : ℝ) :
    (β, h) ∈ atRegionLiteral c ↔ atInfLiteral c β h ≤ 1 := Iff.rfl

/-- Continuity of the Gaussian $\tanh^2$ fixed-point expectation in $q \in \mathbb{R}$. -/
theorem continuous_integral_tanh_sq_sqrt {c : ℕ → ℝ} (hc : IsFiniteNonnegPSpinCoeffs c)
    (β h : ℝ) :
    Continuous (fun q : ℝ ↦
      ∫ z, Real.tanh (Real.sqrt (xiDeriv c β q) * z + h) ^ 2 ∂gaussianReal 0 1) := by
  refine continuous_of_dominated (F := fun q z ↦ Real.tanh (Real.sqrt (xiDeriv c β q) * z + h) ^ 2)
    (bound := fun _ ↦ (1 : ℝ)) ?_ ?_ (integrable_const 1) ?_
  · intro q
    exact ((continuous_real_tanh.comp ((continuous_const.mul continuous_id).add
      continuous_const)).pow 2).aestronglyMeasurable
  · intro q
    exact ae_of_all _ fun z ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact (tanh_sq_lt_one _).le
  · refine ae_of_all _ fun z ↦ ?_
    exact (continuous_real_tanh.comp
      (((continuous_xiDeriv hc β).sqrt.mul continuous_const).add continuous_const)).pow 2

/-- Continuity of the Gaussian $\mathrm{sech}^4$ expectation in $q \in \mathbb{R}$. -/
theorem continuous_integral_sech4_sqrt {c : ℕ → ℝ} (hc : IsFiniteNonnegPSpinCoeffs c)
    (β h : ℝ) :
    Continuous (fun q : ℝ ↦
      ∫ z, (Real.cosh (Real.sqrt (xiDeriv c β q) * z + h))⁻¹ ^ 4 ∂gaussianReal 0 1) := by
  refine continuous_of_dominated
    (F := fun q z ↦ (Real.cosh (Real.sqrt (xiDeriv c β q) * z + h))⁻¹ ^ 4)
    (bound := fun _ ↦ (1 : ℝ)) ?_ ?_ (integrable_const 1) ?_
  · intro q
    exact ((Real.continuous_cosh.comp ((continuous_const.mul continuous_id).add
      continuous_const)).inv₀ (fun z ↦ (Real.cosh_pos _).ne') |>.pow 4).aestronglyMeasurable
  · intro q
    exact ae_of_all _ fun z ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (inv_nonneg.mpr (Real.cosh_pos _).le) 4)]
      exact sech4_le_one _
  · refine ae_of_all _ fun z ↦ ?_
    exact ((Real.continuous_cosh.comp (((continuous_xiDeriv hc β).sqrt.mul continuous_const).add
      continuous_const)).inv₀ fun q ↦ (Real.cosh_pos _).ne').pow 4

/-- Continuity of `q ↦ atCoeff c q β h` on $\mathbb{R}$. -/
@[fun_prop] theorem continuous_atCoeff {c : ℕ → ℝ} (hc : IsFiniteNonnegPSpinCoeffs c)
    (β h : ℝ) : Continuous (fun q : ℝ ↦ atCoeff c q β h) :=
  (continuous_xiSecondDeriv hc β).mul (continuous_integral_sech4_sqrt hc β h)

/-- Continuity of the literal Gaussian $\tanh^2$ fixed-point expectation in $q \in \mathbb{R}$. -/
theorem continuous_integral_tanh_sq_literal {c : ℕ → ℝ} (hc : IsFiniteNonnegPSpinCoeffs c)
    (β h : ℝ) :
    Continuous (fun q : ℝ ↦ ∫ z, Real.tanh (xiDeriv c β q * z + h) ^ 2 ∂gaussianReal 0 1) := by
  refine continuous_of_dominated (F := fun q z ↦ Real.tanh (xiDeriv c β q * z + h) ^ 2)
    (bound := fun _ ↦ (1 : ℝ)) ?_ ?_ (integrable_const 1) ?_
  · intro q
    exact ((continuous_real_tanh.comp ((continuous_const.mul continuous_id).add
      continuous_const)).pow 2).aestronglyMeasurable
  · intro q
    exact ae_of_all _ fun z ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact (tanh_sq_lt_one _).le
  · refine ae_of_all _ fun z ↦ ?_
    exact (continuous_real_tanh.comp
      (((continuous_xiDeriv hc β).mul continuous_const).add continuous_const)).pow 2

/-- Continuity of `q ↦ atCoeffLiteral c q β h` on $\mathbb{R}$. -/
@[fun_prop] theorem continuous_atCoeffLiteral {c : ℕ → ℝ} (hc : IsFiniteNonnegPSpinCoeffs c)
    (β h : ℝ) : Continuous (fun q : ℝ ↦ atCoeffLiteral c q β h) := by
  have hsech : Continuous (fun q : ℝ ↦
      ∫ z, (Real.cosh (xiDeriv c β q * z + h))⁻¹ ^ 4 ∂gaussianReal 0 1) := by
    refine continuous_of_dominated
      (F := fun q z ↦ (Real.cosh (xiDeriv c β q * z + h))⁻¹ ^ 4)
      (bound := fun _ ↦ (1 : ℝ)) ?_ ?_ (integrable_const 1) ?_
    · intro q
      exact ((Real.continuous_cosh.comp ((continuous_const.mul continuous_id).add
        continuous_const)).inv₀ (fun z ↦ (Real.cosh_pos _).ne') |>.pow 4).aestronglyMeasurable
    · intro q
      exact ae_of_all _ fun z ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (inv_nonneg.mpr (Real.cosh_pos _).le) 4)]
        exact sech4_le_one _
    · refine ae_of_all _ fun z ↦ ?_
      exact ((Real.continuous_cosh.comp (((continuous_xiDeriv hc β).mul continuous_const).add
        continuous_const)).inv₀ fun q ↦ (Real.cosh_pos _).ne').pow 4
  exact (continuous_xiSecondDeriv hc β).mul hsech

/-- Nonnegativity of `atCoeff c q β h` for $q \ge 0$. -/
theorem atCoeff_nonneg (c : ℕ → ℝ) {q : ℝ} (hq : 0 ≤ q) (β h : ℝ) : 0 ≤ atCoeff c q β h :=
  mul_nonneg (xiSecondDeriv_nonneg hq) (integral_nonneg fun _ ↦ by positivity)

/-- Nonnegativity of `atCoeffLiteral c q β h` for $q \ge 0$. -/
theorem atCoeffLiteral_nonneg (c : ℕ → ℝ) {q : ℝ} (hq : 0 ≤ q) (β h : ℝ) :
    0 ≤ atCoeffLiteral c q β h :=
  mul_nonneg (xiSecondDeriv_nonneg hq) (integral_nonneg fun _ ↦ by positivity)

/-- At zero external field $h = 0$, $q = 0$ always belongs to $Q^*(\beta, 0)$. -/
theorem zero_mem_atFixedPoints_zero (c : ℕ → ℝ) (β : ℝ) : 0 ∈ atFixedPoints c β 0 := by
  refine ⟨⟨le_rfl, zero_le_one⟩, ?_⟩
  simp [Real.tanh_zero]

/-- At zero external field $h = 0$, $q = 0$ always belongs to $Q^*_{\mathrm{lit}}(\beta, 0)$. -/
theorem zero_mem_atFixedPointsLiteral_zero (c : ℕ → ℝ) (β : ℝ) :
    0 ∈ atFixedPointsLiteral c β 0 := by
  refine ⟨⟨le_rfl, zero_le_one⟩, ?_⟩
  simp [Real.tanh_zero]

/-- Exact evaluation $\alpha(0, \beta, 0) = \beta^2 \xi_0''(0) = 2 \beta^2 c_2$. -/
@[grind =] theorem atCoeff_zero_zero {c : ℕ → ℝ} (hc : IsFiniteNonnegPSpinCoeffs c)
    (β : ℝ) : atCoeff c 0 β 0 = β ^ 2 * (2 * c 2) := by
  simp [atCoeff_def, xiSecondDeriv_zero_right hc]

/-- Exact evaluation $\alpha_{\mathrm{lit}}(0, \beta, 0) = 2 \beta^2 c_2$. -/
@[grind =] theorem atCoeffLiteral_zero_zero {c : ℕ → ℝ} (hc : IsFiniteNonnegPSpinCoeffs c)
    (β : ℝ) : atCoeffLiteral c 0 β 0 = β ^ 2 * (2 * c 2) := by
  simp [atCoeffLiteral_def, xiSecondDeriv_zero_right hc]

private lemma integral_tanh_sq_lt_one (a b : ℝ) :
    ∫ z, Real.tanh (a * z + b) ^ 2 ∂gaussianReal 0 1 < 1 := by
  have hint : Integrable (fun z ↦ Real.tanh (a * z + b) ^ 2) (gaussianReal 0 1) :=
    Integrable.of_bound
      ((continuous_real_tanh.comp ((continuous_const.mul continuous_id).add continuous_const)).pow 2
        |>.aestronglyMeasurable)
      1 (ae_of_all _ fun z ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact (tanh_sq_lt_one _).le)
  have hpos : 0 < ∫ z, (1 - Real.tanh (a * z + b) ^ 2) ∂gaussianReal 0 1 := by
    have hintsub : Integrable (fun z ↦ 1 - Real.tanh (a * z + b) ^ 2) (gaussianReal 0 1) :=
      (integrable_const (1 : ℝ)).sub hint
    refine (integral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun z ↦
      show (0 : ℝ) ≤ 1 - Real.tanh (a * z + b) ^ 2 by
        linarith [tanh_sq_lt_one (a * z + b)]) hintsub).mpr ?_
    have heq : Function.support (fun z ↦ 1 - Real.tanh (a * z + b) ^ 2) = Set.univ := by
      ext z; simp [(sub_pos.mpr (tanh_sq_lt_one (a * z + b))).ne']
    rw [heq, measure_univ]; norm_num
  rw [integral_sub (integrable_const 1) hint, integral_const, probReal_univ, one_smul] at hpos
  linarith

/-- Nonemptiness of $Q^*(\beta, h)$ for every coefficient sequence `c` and all $(\beta, h)$. -/
theorem nonempty_atFixedPoints {c : ℕ → ℝ} (hc : IsFiniteNonnegPSpinCoeffs c) (β h : ℝ) :
    (atFixedPoints c β h).Nonempty := by
  let f : ℝ → ℝ := fun q ↦
    (∫ z, Real.tanh (Real.sqrt (xiDeriv c β q) * z + h) ^ 2 ∂gaussianReal 0 1) - q
  have hf_cont : ContinuousOn f (Set.Icc 0 1) :=
    ((continuous_integral_tanh_sq_sqrt hc β h).sub continuous_id).continuousOn
  have hf0 : 0 ≤ f 0 := by
    simp only [f, xiDeriv_zero_right, Real.sqrt_zero, zero_mul, zero_add, integral_const,
      probReal_univ, one_smul, sub_zero]
    exact sq_nonneg _
  have hf1 : f 1 ≤ 0 := sub_nonpos.mpr (integral_tanh_sq_lt_one _ _).le
  obtain ⟨q, hq, hfq⟩ := intermediate_value_Icc' zero_le_one hf_cont ⟨hf1, hf0⟩
  exact ⟨q, hq, sub_eq_zero.mp hfq⟩

/-- Nonemptiness of $Q^*_{\mathrm{lit}}(\beta, h)$ for every coefficient sequence `c` and
$(\beta, h)$. -/
theorem nonempty_atFixedPointsLiteral {c : ℕ → ℝ} (hc : IsFiniteNonnegPSpinCoeffs c) (β h : ℝ) :
    (atFixedPointsLiteral c β h).Nonempty := by
  let f : ℝ → ℝ := fun q ↦
    (∫ z, Real.tanh (xiDeriv c β q * z + h) ^ 2 ∂gaussianReal 0 1) - q
  have hf_cont : ContinuousOn f (Set.Icc 0 1) :=
    ((continuous_integral_tanh_sq_literal hc β h).sub continuous_id).continuousOn
  have hf0 : 0 ≤ f 0 := by
    simp only [f, xiDeriv_zero_right, zero_mul, zero_add, integral_const, probReal_univ, one_smul,
      sub_zero]
    exact sq_nonneg _
  have hf1 : f 1 ≤ 0 := sub_nonpos.mpr (integral_tanh_sq_lt_one _ _).le
  obtain ⟨q, hq, hfq⟩ := intermediate_value_Icc' zero_le_one hf_cont ⟨hf1, hf0⟩
  exact ⟨q, hq, sub_eq_zero.mp hfq⟩

/-- Compactness of $Q^*(\beta, h)$. -/
theorem isCompact_atFixedPoints {c : ℕ → ℝ} (hc : IsFiniteNonnegPSpinCoeffs c) (β h : ℝ) :
    IsCompact (atFixedPoints c β h) := by
  have hcl : IsClosed {q : ℝ |
      (∫ z, Real.tanh (Real.sqrt (xiDeriv c β q) * z + h) ^ 2 ∂gaussianReal 0 1) = q} :=
    isClosed_eq (continuous_integral_tanh_sq_sqrt hc β h) continuous_id
  exact isCompact_Icc.inter_right hcl

/-- Compactness of $Q^*_{\mathrm{lit}}(\beta, h)$. -/
theorem isCompact_atFixedPointsLiteral {c : ℕ → ℝ} (hc : IsFiniteNonnegPSpinCoeffs c) (β h : ℝ) :
    IsCompact (atFixedPointsLiteral c β h) := by
  have hcl : IsClosed {q : ℝ |
      (∫ z, Real.tanh (xiDeriv c β q * z + h) ^ 2 ∂gaussianReal 0 1) = q} :=
    isClosed_eq (continuous_integral_tanh_sq_literal hc β h) continuous_id
  exact isCompact_Icc.inter_right hcl

/-- Lower boundedness of the image of `atCoeff` on $Q^*(\beta, h)$ (guarding `sInf`). -/
theorem bddBelow_atCoeff_image (c : ℕ → ℝ) (β h : ℝ) :
    BddBelow ((fun q ↦ atCoeff c q β h) '' atFixedPoints c β h) :=
  ⟨0, by rintro _ ⟨q, hq, rfl⟩; exact atCoeff_nonneg c hq.1.1 β h⟩

/-- Lower boundedness of the image of `atCoeffLiteral` on $Q^*_{\mathrm{lit}}(\beta, h)$. -/
theorem bddBelow_atCoeffLiteral_image (c : ℕ → ℝ) (β h : ℝ) :
    BddBelow ((fun q ↦ atCoeffLiteral c q β h) '' atFixedPointsLiteral c β h) :=
  ⟨0, by rintro _ ⟨q, hq, rfl⟩; exact atCoeffLiteral_nonneg c hq.1.1 β h⟩

/-- Attainment of the minimum in
$\alpha(\beta, h) = \min_{q \in Q^*(\beta, h)} \alpha(q, \beta, h)$. -/
theorem exists_isMinOn_atFixedPoints {c : ℕ → ℝ} (hc : IsFiniteNonnegPSpinCoeffs c) (β h : ℝ) :
    ∃ q ∈ atFixedPoints c β h, atCoeff c q β h = atInf c β h := by
  obtain ⟨q, hq, hmin⟩ := (isCompact_atFixedPoints hc β h).exists_isMinOn
    (nonempty_atFixedPoints hc β h) (continuous_atCoeff hc β h).continuousOn
  refine ⟨q, hq, le_antisymm ?_ (csInf_le (bddBelow_atCoeff_image c β h) ⟨q, hq, rfl⟩)⟩
  exact le_csInf ⟨atCoeff c q β h, q, hq, rfl⟩ fun _ ⟨q', hq', heq⟩ ↦ heq ▸ hmin hq'

/-- Upper bound $\alpha(\beta, h) \le \alpha(q, \beta, h)$ for any $q \in Q^*(\beta, h)$. -/
theorem atInf_le_of_mem {c : ℕ → ℝ} {q β h : ℝ} (hq : q ∈ atFixedPoints c β h) :
    atInf c β h ≤ atCoeff c q β h :=
  csInf_le (bddBelow_atCoeff_image c β h) ⟨q, hq, rfl⟩

/-- Upper bound $\alpha_{\mathrm{lit}}(\beta, h) \le \alpha_{\mathrm{lit}}(q, \beta, h)$ for any
$q \in Q^*_{\mathrm{lit}}(\beta, h)$. -/
theorem atInfLiteral_le_of_mem {c : ℕ → ℝ} {q β h : ℝ} (hq : q ∈ atFixedPointsLiteral c β h) :
    atInfLiteral c β h ≤ atCoeffLiteral c q β h :=
  csInf_le (bddBelow_atCoeffLiteral_image c β h) ⟨q, hq, rfl⟩

/-- **Remark 3 (`r.pure.psin`) degeneracy**: if $\xi_0''(0) = 0$ (equivalently $c_2 = 0$), then
$\alpha(\beta, 0) = 0$ for all $\beta \in \mathbb{R}$, so $\mathrm{AT} \cap \{h = 0\} =
\mathbb{R} \times \{0\}$ (and likewise for $\mathrm{AT}_{\mathrm{lit}}$). -/
theorem atInf_zero_field_eq_zero_of_c2_eq_zero {c : ℕ → ℝ} (hc : IsFiniteNonnegPSpinCoeffs c)
    (hc2 : c 2 = 0) (β : ℝ) : atInf c β 0 = 0 := by
  refine le_antisymm ?_ (le_csInf ?_ ?_)
  · calc atInf c β 0 ≤ atCoeff c 0 β 0 := atInf_le_of_mem (zero_mem_atFixedPoints_zero c β)
      _ = 0 := by simp [atCoeff_zero_zero hc, hc2]
  · exact ⟨atCoeff c 0 β 0, 0, zero_mem_atFixedPoints_zero c β, rfl⟩
  · rintro _ ⟨q, hq, rfl⟩; exact atCoeff_nonneg c hq.1.1 β 0

/-- Intersection $\mathrm{AT} \cap \{h = 0\} = \mathbb{R} \times \{0\}$ whenever $\xi_0''(0) = 0$.
-/
theorem atRegion_inter_zero_field_of_c2_eq_zero {c : ℕ → ℝ} (hc : IsFiniteNonnegPSpinCoeffs c)
    (hc2 : c 2 = 0) :
    atRegion c ∩ {p : ℝ × ℝ | p.2 = 0} = {p : ℝ × ℝ | p.2 = 0} := by
  refine Set.inter_eq_right.mpr fun ⟨β, h⟩ hh ↦ ?_
  dsimp only [Set.mem_ofPred_eq] at hh
  subst hh
  rw [mem_atRegion_iff, atInf_zero_field_eq_zero_of_c2_eq_zero hc hc2 β]
  norm_num

/-- Literal-formula version of `atRegion_inter_zero_field_of_c2_eq_zero`. -/
theorem atRegionLiteral_inter_zero_field_of_c2_eq_zero {c : ℕ → ℝ}
    (hc : IsFiniteNonnegPSpinCoeffs c) (hc2 : c 2 = 0) :
    atRegionLiteral c ∩ {p : ℝ × ℝ | p.2 = 0} = {p : ℝ × ℝ | p.2 = 0} := by
  refine Set.inter_eq_right.mpr fun ⟨β, h⟩ hh ↦ ?_
  dsimp only [Set.mem_ofPred_eq] at hh
  subst hh
  rw [mem_atRegionLiteral_iff]
  calc atInfLiteral c β 0 ≤ atCoeffLiteral c 0 β 0 :=
        atInfLiteral_le_of_mem (zero_mem_atFixedPointsLiteral_zero c β)
    _ = 0 := by simp [atCoeffLiteral_zero_zero hc, hc2]
    _ ≤ 1 := zero_le_one

end GeneralizedAT

end Papers.arxiv_2602_04383
