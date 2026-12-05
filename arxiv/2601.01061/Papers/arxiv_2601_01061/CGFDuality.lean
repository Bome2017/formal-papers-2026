module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yajing Liu, Erkao Bao, Linqi Song, "A UCB
   Bandit Algorithm for General ML-Based Estimators", arXiv:2601.01061 (v1),
   https://arxiv.org/abs/2601.01061. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.SubGaussian

/-!
# Cumulant Generating Functions, Fenchel–Legendre Duality, and the Gaussian Closed Form

This module formalizes Section 4 (Definition 4.1 and Example 4.2) of Yajing Liu, Erkao Bao, and
Linqi Song, *"A UCB Bandit Algorithm for General ML-Based Estimators"* (`arXiv:2601.01061v1`),
built on Mathlib's canonical `ProbabilityTheory.mgf`, `ProbabilityTheory.cgf`,
`ProbabilityTheory.HasSubgaussianMGF`, and `ProbabilityTheory.gaussianReal` carriers:

1. **Centered CGF, CGF upper bounds, Fenchel–Legendre transform, and rate inversion**
   (`ml_ucb.tex`, Section 4, Definition 4.1):
   `centeredCGF`, `HasCGFUpperBound`, `fenchelLegendre`, `rateInv`, and `IsRegularRateFunction`.
2. **Gaussian CGF and convex conjugate** (`ml_ucb.tex`, Section 4, Example 4.2):
   `gaussianCGF`, `gaussianDual`, `centeredCGF_of_hasLaw_gaussianReal`,
   `hasCGFUpperBound_of_hasLaw_gaussianReal`, `fenchelLegendre_gaussianCGF`,
   `fenchelLegendre_centeredCGF_of_hasLaw_gaussianReal`, `isRegularRateFunction_gaussianDual`,
   and `rateInv_gaussianDual`.

## Main declarations

* `Papers.arxiv_2601_01061.centeredCGF`
* `Papers.arxiv_2601_01061.HasCGFUpperBound`
* `Papers.arxiv_2601_01061.fenchelLegendre`
* `Papers.arxiv_2601_01061.rateInv`
* `Papers.arxiv_2601_01061.IsRegularRateFunction`
* `Papers.arxiv_2601_01061.gaussianCGF`
* `Papers.arxiv_2601_01061.gaussianDual`
* `Papers.arxiv_2601_01061.centeredCGF_of_hasLaw_gaussianReal`
* `Papers.arxiv_2601_01061.fenchelLegendre_gaussianCGF`
* `Papers.arxiv_2601_01061.rateInv_gaussianDual`

## Source correspondence

* `ml_ucb.tex` (`arXiv:2601.01061v1`):
  - Section 4, Definition 4.1 (lines 255–263): `centeredCGF`, `HasCGFUpperBound`,
    `fenchelLegendre`, `rateInv`.
  - Section 4, Example 4.2 (lines 265–268): `gaussianCGF`, `gaussianDual`,
    `centeredCGF_of_hasLaw_gaussianReal`, `fenchelLegendre_gaussianCGF`,
    `fenchelLegendre_centeredCGF_of_hasLaw_gaussianReal`, `rateInv_gaussianDual`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2601_01061

/-! ### 1. Centered Cumulant Generating Function and CGF Upper Bounds -/

section CenteredCGF

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ}

/-- The centered cumulant generating function $\psi_X(\lambda) = \log \mathbb{E}[e^{\lambda (X -
\mathbb{E}[X])}]$ of a real random variable $X$ under measure $\mu$, defined via
`ProbabilityTheory.cgf`. -/
def centeredCGF (X : Ω → ℝ) (μ : Measure Ω) (t : ℝ) : ℝ :=
  cgf (fun ω ↦ X ω - μ[X]) μ t

/-- Definitional unfolding of `centeredCGF`. -/
lemma centeredCGF_def (X : Ω → ℝ) (μ : Measure Ω) (t : ℝ) :
    centeredCGF X μ t = cgf (fun ω ↦ X ω - μ[X]) μ t := rfl

/-- At $t = 0$, the centered CGF vanishes under any zero or probability measure. -/
@[simp, grind =]
lemma centeredCGF_zero [IsZeroOrProbabilityMeasure μ] : centeredCGF X μ 0 = 0 := by
  simp [centeredCGF_def]

/-- Under the zero measure, the centered CGF vanishes identically. -/
@[simp, grind =]
lemma centeredCGF_zero_measure (t : ℝ) : centeredCGF X (0 : Measure Ω) t = 0 := by
  simp [centeredCGF_def]

/-- For a constant random variable under a probability measure, `centeredCGF` is identically `0`. -/
@[simp]
lemma centeredCGF_const [IsProbabilityMeasure μ] (c t : ℝ) :
    centeredCGF (fun _ : Ω ↦ c) μ t = 0 := by
  simp [centeredCGF_def]

/-- Negating a random variable reflects the argument of `centeredCGF`. -/
@[simp, grind =]
lemma centeredCGF_neg (X : Ω → ℝ) (μ : Measure Ω) (t : ℝ) :
    centeredCGF (-X) μ t = centeredCGF X μ (-t) := by
  have hsub : (fun ω ↦ (-X) ω - μ[-X]) = -(fun ω ↦ X ω - μ[X]) := by
    ext ω
    simp only [Pi.neg_apply, integral_neg]
    ring
  rw [centeredCGF_def, hsub, cgf_neg, centeredCGF_def]

/-- Scaling a random variable by a constant $c \in \mathbb{R}$ scales the argument of
`centeredCGF` by $c$. -/
lemma centeredCGF_const_mul (c : ℝ) (X : Ω → ℝ) (μ : Measure Ω) (t : ℝ) :
    centeredCGF (fun ω ↦ c * X ω) μ t = centeredCGF X μ (c * t) := by
  have hsub : (fun ω ↦ c * X ω - μ[fun ω' ↦ c * X ω']) = fun ω ↦ c * (X ω - μ[X]) := by
    ext ω
    rw [integral_const_mul]
    ring
  rw [centeredCGF_def, hsub, cgf, mgf_const_mul, ← cgf, centeredCGF_def]

/-- Relation between `centeredCGF X μ t` and `cgf X μ t - t * μ[X]` when `exp (t * X)` is
`μ`-integrable. -/
lemma centeredCGF_eq_cgf_sub [IsProbabilityMeasure μ] {t : ℝ}
    (h_int : Integrable (fun ω ↦ exp (t * X ω)) μ) :
    centeredCGF X μ t = cgf X μ t - t * μ[X] := by
  have hsub : (fun ω ↦ X ω - μ[X]) = fun ω ↦ X ω + (-μ[X]) := by
    ext ω; ring
  rw [centeredCGF_def, hsub, cgf, mgf_add_const,
    log_mul (mgf_pos h_int).ne' (exp_pos _).ne', log_exp, ← cgf]
  ring

/-- Identically distributed random variables have equal centered cumulant generating functions. -/
lemma IdentDistrib.centeredCGF_eq {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'}
    {Y : Ω' → ℝ} (h : IdentDistrib X Y μ μ') :
    centeredCGF X μ = centeredCGF Y μ' := by
  ext t
  rw [centeredCGF_def, centeredCGF_def, cgf, cgf]
  have hsub : IdentDistrib (fun ω ↦ X ω - μ[X]) (fun ω ↦ Y ω - μ'[Y]) μ μ' := by
    rw [h.integral_eq]
    exact h.comp (measurable_id.sub_const _)
  rw [mgf_congr_of_identDistrib _ _ hsub t]

/-- A symmetric cumulant-generating-function upper bound $\psi : \mathbb{R} \to \mathbb{R}$ for a
real random variable $X$ under $\mu$ (`ml_ucb.tex`, Definition 4.1):
$\exp(t (X - \mathbb{E}[X]))$ is integrable for all $t \in \mathbb{R}$, $\psi(-t) = \psi(t)$, and
$\max(\psi_X(t), \psi_{-X}(t)) \le \psi(t)$ for all $t \in \mathbb{R}$. -/
structure HasCGFUpperBound (X : Ω → ℝ) (ψ : ℝ → ℝ) (μ : Measure Ω) : Prop where
  /-- Exponential integrability of the centered random variable $X - \mathbb{E}[X]$ for every tilt
  $t \in \mathbb{R}$. -/
  integrable_exp_mul : ∀ t : ℝ, Integrable (fun ω ↦ exp (t * (X ω - μ[X]))) μ
  /-- Symmetry $\psi(-t) = \psi(t)$ of the CGF upper bound. -/
  symm : ∀ t : ℝ, ψ (-t) = ψ t
  /-- Two-sided CGF domination $\max(\psi_X(t), \psi_{-X}(t)) \le \psi(t)$. -/
  max_centeredCGF_le : ∀ t : ℝ, max (centeredCGF X μ t) (centeredCGF (-X) μ t) ≤ ψ t

namespace HasCGFUpperBound

/-- Upper bound $\psi_X(t) \le \psi(t)$ on the centered CGF of $X$. -/
lemma centeredCGF_le {ψ : ℝ → ℝ} (h : HasCGFUpperBound X ψ μ) (t : ℝ) :
    centeredCGF X μ t ≤ ψ t :=
  (le_max_left _ _).trans (h.max_centeredCGF_le t)

/-- Upper bound $\psi_{-X}(t) \le \psi(t)$ on the centered CGF of $-X$. -/
lemma centeredCGF_neg_le {ψ : ℝ → ℝ} (h : HasCGFUpperBound X ψ μ) (t : ℝ) :
    centeredCGF (-X) μ t ≤ ψ t :=
  (le_max_right _ _).trans (h.max_centeredCGF_le t)

/-- At $t = 0$, any CGF upper bound $\psi$ under a probability measure satisfies $0 \le \psi(0)$. -/
lemma nonneg_at_zero {ψ : ℝ → ℝ} [IsZeroOrProbabilityMeasure μ] (h : HasCGFUpperBound X ψ μ) :
    0 ≤ ψ 0 := by
  have h0 := h.centeredCGF_le 0
  rwa [centeredCGF_zero] at h0

/-- Negation invariance: if $X$ has CGF upper bound $\psi$, then $-X$ also has CGF upper bound
$\psi$. -/
lemma neg {ψ : ℝ → ℝ} (h : HasCGFUpperBound X ψ μ) : HasCGFUpperBound (-X) ψ μ where
  integrable_exp_mul t := by
    have hsub : (fun ω ↦ exp (t * ((-X) ω - μ[-X]))) =
        fun ω ↦ exp ((-t) * (X ω - μ[X])) := by
      ext ω
      simp only [Pi.neg_apply, integral_neg]
      ring_nf
    rw [hsub]
    exact h.integrable_exp_mul (-t)
  symm := h.symm
  max_centeredCGF_le t := by
    rw [neg_neg, max_comm]
    exact h.max_centeredCGF_le t

/-- Equivalent characterization of `HasCGFUpperBound` using $\psi_X(t) \le \psi(t)$ and
$\psi(-t) = \psi(t)$. -/
lemma of_centeredCGF_le {ψ : ℝ → ℝ}
    (h_int : ∀ t : ℝ, Integrable (fun ω ↦ exp (t * (X ω - μ[X]))) μ)
    (h_symm : ∀ t : ℝ, ψ (-t) = ψ t)
    (h_le : ∀ t : ℝ, centeredCGF X μ t ≤ ψ t) :
    HasCGFUpperBound X ψ μ where
  integrable_exp_mul := h_int
  symm := h_symm
  max_centeredCGF_le t := by
    rw [centeredCGF_neg]
    exact max_le (h_le t) ((h_le (-t)).trans_eq (h_symm t))

end HasCGFUpperBound

/-- Unfolding equivalence for `HasCGFUpperBound`. -/
@[simp, grind =]
lemma hasCGFUpperBound_iff {ψ : ℝ → ℝ} :
    HasCGFUpperBound X ψ μ ↔
      (∀ t : ℝ, Integrable (fun ω ↦ exp (t * (X ω - μ[X]))) μ) ∧
      (∀ t : ℝ, ψ (-t) = ψ t) ∧
      (∀ t : ℝ, max (centeredCGF X μ t) (centeredCGF (-X) μ t) ≤ ψ t) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- Any centered sub-Gaussian random variable (`ProbabilityTheory.HasSubgaussianMGF (X - μ[X]) c μ`)
satisfies `HasCGFUpperBound` with quadratic bound $\psi(t) = c t^2 / 2$. -/
lemma HasSubgaussianMGF.hasCGFUpperBound {c : ℝ≥0}
    (h : HasSubgaussianMGF (fun ω ↦ X ω - μ[X]) c μ) :
    HasCGFUpperBound X (fun t ↦ (c : ℝ) * t ^ 2 / 2) μ := by
  refine HasCGFUpperBound.of_centeredCGF_le h.integrable_exp_mul (fun t ↦ by ring) (fun t ↦ ?_)
  exact h.cgf_le t

end CenteredCGF

/-! ### 2. Fenchel–Legendre Transform and Generalized Rate Function Inverse -/

section FenchelLegendre

/-- The Fenchel–Legendre transform (convex conjugate)
$\psi^*(\epsilon) = \sup_{\lambda \in \mathbb{R}} (\epsilon \lambda - \psi(\lambda))$ of a function
$\psi : \mathbb{R} \to \mathbb{R}$ (`ml_ucb.tex`, Definition 4.1). -/
def fenchelLegendre (ψ : ℝ → ℝ) (ε : ℝ) : ℝ :=
  sSup (range fun t : ℝ ↦ ε * t - ψ t)

/-- Definitional unfolding of `fenchelLegendre`. -/
lemma fenchelLegendre_def (ψ : ℝ → ℝ) (ε : ℝ) :
    fenchelLegendre ψ ε = sSup (range fun t : ℝ ↦ ε * t - ψ t) := rfl

/-- Pointwise Fenchel–Young inequality $\epsilon t - \psi(t) \le \psi^*(\epsilon)$ whenever the
conjugate range at $\epsilon$ is bounded above. -/
lemma sub_le_fenchelLegendre {ψ : ℝ → ℝ} {ε : ℝ}
    (hbdd : BddAbove (range fun t : ℝ ↦ ε * t - ψ t)) (t : ℝ) :
    ε * t - ψ t ≤ fenchelLegendre ψ ε :=
  le_csSup hbdd ⟨t, rfl⟩

/-- If $\psi(0) \le 0$ and the conjugate range at $\epsilon$ is bounded above, then
$0 \le \psi^*(\epsilon)$. -/
lemma fenchelLegendre_nonneg_of_nonpos_zero {ψ : ℝ → ℝ} {ε : ℝ}
    (h0 : ψ 0 ≤ 0) (hbdd : BddAbove (range fun t : ℝ ↦ ε * t - ψ t)) :
    0 ≤ fenchelLegendre ψ ε := by
  have hle := sub_le_fenchelLegendre hbdd 0
  linarith

/-- For a symmetric function $\psi(-t) = \psi(t)$, the Fenchel–Legendre conjugate is also symmetric:
$\psi^*(-\epsilon) = \psi^*(\epsilon)$. -/
lemma fenchelLegendre_neg_of_symm {ψ : ℝ → ℝ} (hsymm : ∀ t : ℝ, ψ (-t) = ψ t) (ε : ℝ) :
    fenchelLegendre ψ (-ε) = fenchelLegendre ψ ε := by
  rw [fenchelLegendre_def, fenchelLegendre_def]
  congr 1
  ext y
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨-t, ?_⟩
    dsimp
    rw [hsymm t]
    ring
  · rintro ⟨t, rfl⟩
    refine ⟨-t, ?_⟩
    dsimp
    rw [hsymm t]
    ring

/-- Perspective scaling of the Fenchel–Legendre transform: for $c > 0$, the conjugate of
$t \mapsto c \cdot \psi(t / c)$ is $\epsilon \mapsto c \cdot \psi^*(\epsilon)$. -/
lemma fenchelLegendre_perspective {ψ : ℝ → ℝ} {c : ℝ} (hc : 0 < c) (ε : ℝ) :
    fenchelLegendre (fun t ↦ c * ψ (t / c)) ε = c * fenchelLegendre ψ ε := by
  rw [fenchelLegendre_def, fenchelLegendre_def]
  have hsmul := (Real.sSup_smul_of_nonneg hc.le (range fun t : ℝ ↦ ε * t - ψ t)).symm
  rw [smul_eq_mul] at hsmul
  rw [hsmul]
  congr 1
  ext y
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨ε * (t / c) - ψ (t / c), ⟨t / c, rfl⟩, ?_⟩
    simp only [smul_eq_mul]
    field_simp
  · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
    refine ⟨c * u, ?_⟩
    simp only [smul_eq_mul, mul_div_cancel_left₀ u hc.ne']
    ring

/-- The generalized inverse $(\phi)^{-1}(y) = \inf \{\epsilon \ge 0 \mid y \le \phi(\epsilon)\}$ of
a rate function $\phi : \mathbb{R} \to \mathbb{R}$ on $[0, \infty)$, used to convert a confidence
level $y = 3 \log t$ into an exploration bonus (`ml_ucb.tex`, Sections 2, 4, and 6). -/
def rateInv (φ : ℝ → ℝ) (y : ℝ) : ℝ :=
  sInf {ε : ℝ | 0 ≤ ε ∧ y ≤ φ ε}

/-- Definitional unfolding of `rateInv`. -/
lemma rateInv_def (φ : ℝ → ℝ) (y : ℝ) :
    rateInv φ y = sInf {ε : ℝ | 0 ≤ ε ∧ y ≤ φ ε} := rfl

/-- The superlevel set $\{\epsilon \ge 0 \mid y \le \phi(\epsilon)\}$ is bounded below by $0$. -/
lemma bddBelow_rateInv_set (φ : ℝ → ℝ) (y : ℝ) :
    BddBelow {ε : ℝ | 0 ≤ ε ∧ y ≤ φ ε} :=
  ⟨0, fun _ h ↦ h.1⟩

/-- `rateInv φ y` is always nonnegative. -/
lemma rateInv_nonneg (φ : ℝ → ℝ) (y : ℝ) : 0 ≤ rateInv φ y := by
  rw [rateInv_def]
  by_cases hne : ({ε : ℝ | 0 ≤ ε ∧ y ≤ φ ε}).Nonempty
  · exact le_csInf hne fun _ h ↦ h.1
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sInf_empty]

/-- Upper bound property of `rateInv`: if $0 \le \epsilon$ and $y \le \phi(\epsilon)$, then
$\phi^{-1}(y) \le \epsilon$ (`ml_ucb.tex:428–431`). -/
lemma rateInv_le {φ : ℝ → ℝ} {y ε : ℝ} (hε : 0 ≤ ε) (hy : y ≤ φ ε) :
    rateInv φ y ≤ ε :=
  csInf_le (bddBelow_rateInv_set φ y) ⟨hε, hy⟩

/-- Pointwise dominance of rate functions reverses `rateInv`: if $\phi_1(\epsilon) \le
\phi_2(\epsilon)$ for all $\epsilon \ge 0$ and $\phi_1$ attains $y$ at some $\epsilon \ge 0$, then
$\phi_2^{-1}(y) \le \phi_1^{-1}(y)$. -/
lemma rateInv_anti_of_le {φ₁ φ₂ : ℝ → ℝ} {y : ℝ}
    (hle : ∀ ε ≥ 0, φ₁ ε ≤ φ₂ ε)
    (hne : ({ε : ℝ | 0 ≤ ε ∧ y ≤ φ₁ ε}).Nonempty) :
    rateInv φ₂ y ≤ rateInv φ₁ y := by
  refine csInf_le_csInf (bddBelow_rateInv_set φ₂ y) hne ?_
  rintro ε ⟨hε, hy⟩
  exact ⟨hε, hy.trans (hle ε hε)⟩

/-- Scaling identity for `rateInv`: for any $c > 0$, the inverse of $c \cdot \phi$ at $y$ equals
the inverse of $\phi$ at $y / c$ (`ml_ucb.tex`, Theorem 4.3). -/
lemma rateInv_const_mul {φ : ℝ → ℝ} {c : ℝ} (hc : 0 < c) (y : ℝ) :
    rateInv (fun ε ↦ c * φ ε) y = rateInv φ (y / c) := by
  rw [rateInv_def, rateInv_def]
  congr 1
  ext ε
  simp only [mem_ofPred_eq, div_le_iff₀' hc]

/-- A rate function $\phi : \mathbb{R} \to \mathbb{R}$ is regular on $[0, \infty)$ if it is
continuous on $[0, \infty)$ and unbounded above on $[0, \infty)$. -/
structure IsRegularRateFunction (φ : ℝ → ℝ) : Prop where
  /-- Continuity of $\phi$ on $[0, \infty)$. -/
  continuousOn : ContinuousOn φ (Ici 0)
  /-- Coercivity / unboundedness above of $\phi$ on $[0, \infty)$. -/
  exists_ge : ∀ y : ℝ, ∃ ε ≥ 0, y ≤ φ ε

namespace IsRegularRateFunction

/-- For a regular rate function $\phi$, the superlevel set $\{\epsilon \ge 0 \mid y \le
\phi(\epsilon)\}$ is nonempty for every $y \in \mathbb{R}$. -/
lemma nonempty_superlevel {φ : ℝ → ℝ} (hφ : IsRegularRateFunction φ) (y : ℝ) :
    ({ε : ℝ | 0 ≤ ε ∧ y ≤ φ ε}).Nonempty := by
  obtain ⟨ε, hε, hy⟩ := hφ.exists_ge y
  exact ⟨ε, hε, hy⟩

/-- For a regular rate function $\phi$, the superlevel set $\{\epsilon \ge 0 \mid y \le
\phi(\epsilon)\}$ is closed. -/
lemma isClosed_superlevel {φ : ℝ → ℝ} (hφ : IsRegularRateFunction φ) (y : ℝ) :
    IsClosed {ε : ℝ | 0 ≤ ε ∧ y ≤ φ ε} := by
  have heq : {ε : ℝ | 0 ≤ ε ∧ y ≤ φ ε} = Ici 0 ∩ φ ⁻¹' Ici y := rfl
  rw [heq]
  exact hφ.continuousOn.preimage_isClosed_of_isClosed isClosed_Ici isClosed_Ici

/-- Attainment of the target confidence level: for a regular rate function $\phi$ and any
$y \in \mathbb{R}$, $y \le \phi(\phi^{-1}(y))$. -/
lemma le_apply_rateInv {φ : ℝ → ℝ} (hφ : IsRegularRateFunction φ) (y : ℝ) :
    y ≤ φ (rateInv φ y) :=
  ((hφ.isClosed_superlevel y).csInf_mem (hφ.nonempty_superlevel y) (bddBelow_rateInv_set φ y)).2

/-- Strict upper bound for `rateInv`: if $\phi$ is a regular rate function, $0 < \delta$, and
$y < \phi(\delta)$, then $\phi^{-1}(y) < \delta$ (`ml_ucb.tex:397, 428–431`). -/
lemma rateInv_lt_of_lt {φ : ℝ → ℝ} (hφ : IsRegularRateFunction φ) {y δ : ℝ}
    (hδ : 0 < δ) (hy : y < φ δ) :
    rateInv φ y < δ := by
  have hcont : ContinuousWithinAt φ (Ici 0) δ := hφ.continuousOn δ (le_of_lt hδ)
  rw [Metric.continuousWithinAt_iff] at hcont
  obtain ⟨r, hr, hball⟩ := hcont (φ δ - y) (sub_pos.mpr hy)
  let x : ℝ := max 0 (δ - r / 2)
  have hx0 : 0 ≤ x := le_max_left 0 _
  have hxd : x < δ := max_lt hδ (by linarith)
  have hdist : dist x δ < r := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hxd)]
    have hle : δ - r / 2 ≤ x := le_max_right 0 _
    linarith
  have hφx : dist (φ x) (φ δ) < φ δ - y := hball hx0 hdist
  rw [Real.dist_eq] at hφx
  have hyx : y ≤ φ x := by linarith [(abs_lt.mp hφx).1]
  exact (rateInv_le hx0 hyx).trans_lt hxd

/-- Scaling a regular rate function by a positive constant $c > 0$ preserves regularity. -/
lemma const_mul {φ : ℝ → ℝ} (hφ : IsRegularRateFunction φ) {c : ℝ} (hc : 0 < c) :
    IsRegularRateFunction (fun ε ↦ c * φ ε) where
  continuousOn := continuousOn_const.mul hφ.continuousOn
  exists_ge y := by
    obtain ⟨ε, hε, hy⟩ := hφ.exists_ge (y / c)
    exact ⟨ε, hε, (div_le_iff₀' hc).mp hy⟩

end IsRegularRateFunction

end FenchelLegendre

/-! ### 3. Example 4.2: CGF and Fenchel–Legendre Transform of a Gaussian Distribution -/

section GaussianExample

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ}

/-- The cumulant generating function $\psi(\lambda) = \frac{\lambda^2 \sigma^2}{2}$ of a centered
Gaussian distribution $\mathcal{N}(0, \sigma^2)$ (`ml_ucb.tex`, Example 4.2). -/
def gaussianCGF (σ t : ℝ) : ℝ :=
  t ^ 2 * σ ^ 2 / 2

/-- Definitional unfolding of `gaussianCGF`. -/
lemma gaussianCGF_def (σ t : ℝ) : gaussianCGF σ t = t ^ 2 * σ ^ 2 / 2 := rfl

/-- The Fenchel–Legendre dual $\psi^*(\epsilon) = \frac{\epsilon^2}{2 \sigma^2}$ of a centered
Gaussian distribution $\mathcal{N}(0, \sigma^2)$ (`ml_ucb.tex`, Example 4.2). -/
def gaussianDual (σ ε : ℝ) : ℝ :=
  ε ^ 2 / (2 * σ ^ 2)

/-- Definitional unfolding of `gaussianDual`. -/
lemma gaussianDual_def (σ ε : ℝ) : gaussianDual σ ε = ε ^ 2 / (2 * σ ^ 2) := rfl

/-- Symmetry $\psi(-t) = \psi(t)$ of `gaussianCGF`. -/
@[simp, grind =]
lemma gaussianCGF_neg (σ t : ℝ) : gaussianCGF σ (-t) = gaussianCGF σ t := by
  simp [gaussianCGF_def]

/-- `gaussianCGF σ 0 = 0`. -/
@[simp, grind =]
lemma gaussianCGF_zero (σ : ℝ) : gaussianCGF σ 0 = 0 := by
  simp [gaussianCGF_def]

/-- If $X$ has Gaussian law $\mathcal{N}(m, \sigma^2)$ (`ProbabilityTheory.gaussianReal`), then its
centered CGF is $\psi_X(\lambda) = \frac{\lambda^2 \sigma^2}{2}$ (`ml_ucb.tex`, Example 4.2). -/
theorem centeredCGF_of_hasLaw_gaussianReal {m σ : ℝ}
    (hX : HasLaw X (gaussianReal m ⟨σ ^ 2, sq_nonneg σ⟩) μ) (t : ℝ) :
    centeredCGF X μ t = gaussianCGF σ t := by
  have hmean : μ[X] = m := by
    calc μ[X]
        = ∫ x, x ∂(μ.map X) :=
          (integral_map hX.aemeasurable measurable_id'.aestronglyMeasurable).symm
      _ = ∫ x, x ∂(gaussianReal m ⟨σ ^ 2, sq_nonneg σ⟩) := by rw [hX.map_eq]
      _ = m := integral_id_gaussianReal
  have hsub : HasLaw (fun ω ↦ X ω - μ[X]) (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) μ := by
    simpa only [hmean, sub_self] using gaussianReal_sub_const hX m
  rw [centeredCGF_def, cgf_gaussianReal hsub t, gaussianCGF_def]
  simp only [zero_mul, zero_add, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, div_left_inj₀]
  exact mul_comm _ _

/-- A Gaussian random variable $X \sim \mathcal{N}(m, \sigma^2)$ satisfies `HasCGFUpperBound` with
$\psi = \mathrm{gaussianCGF}(\sigma)$ (`ml_ucb.tex`, Example 4.2). -/
theorem hasCGFUpperBound_of_hasLaw_gaussianReal {m σ : ℝ}
    (hX : HasLaw X (gaussianReal m ⟨σ ^ 2, sq_nonneg σ⟩) μ) :
    HasCGFUpperBound X (gaussianCGF σ) μ := by
  have hmean : μ[X] = m := by
    calc μ[X]
        = ∫ x, x ∂(μ.map X) :=
          (integral_map hX.aemeasurable measurable_id'.aestronglyMeasurable).symm
      _ = ∫ x, x ∂(gaussianReal m ⟨σ ^ 2, sq_nonneg σ⟩) := by rw [hX.map_eq]
      _ = m := integral_id_gaussianReal
  have hsub : HasLaw (fun ω ↦ X ω - μ[X]) (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) μ := by
    simpa only [hmean, sub_self] using gaussianReal_sub_const hX m
  refine HasCGFUpperBound.of_centeredCGF_le (fun t ↦ ?_) (gaussianCGF_neg σ) (fun t ↦ ?_)
  · have hint : Integrable (fun x : ℝ ↦ exp (t * x)) (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) :=
      integrable_exp_mul_gaussianReal t
    rw [← hsub.map_eq] at hint
    exact (integrable_map_measure hint.aestronglyMeasurable hsub.aemeasurable).mp hint
  · rw [centeredCGF_of_hasLaw_gaussianReal hX t]

/-- Pointwise quadratic completion bound $\epsilon \lambda - \frac{\lambda^2 \sigma^2}{2} \le
\frac{\epsilon^2}{2 \sigma^2}$ for $\sigma > 0$. -/
lemma sub_gaussianCGF_le_gaussianDual {σ : ℝ} (hσ : 0 < σ) (ε t : ℝ) :
    ε * t - gaussianCGF σ t ≤ gaussianDual σ ε := by
  have hsq : 0 ≤ (t * σ ^ 2 - ε) ^ 2 / (2 * σ ^ 2) := by positivity
  have hid : gaussianDual σ ε - (ε * t - gaussianCGF σ t) =
      (t * σ ^ 2 - ε) ^ 2 / (2 * σ ^ 2) := by
    rw [gaussianDual_def, gaussianCGF_def]
    field_simp
    ring
  linarith

/-- The Legendre range $\{\epsilon \lambda - \frac{\lambda^2 \sigma^2}{2} \mid \lambda \in
\mathbb{R}\}$ is bounded above by $\frac{\epsilon^2}{2 \sigma^2}$ when $\sigma > 0$. -/
lemma bddAbove_gaussianCGF_legendre {σ : ℝ} (hσ : 0 < σ) (ε : ℝ) :
    BddAbove (range fun t : ℝ ↦ ε * t - gaussianCGF σ t) := by
  refine ⟨gaussianDual σ ε, ?_⟩
  rintro _ ⟨t, rfl⟩
  exact sub_gaussianCGF_le_gaussianDual hσ ε t

/-- For $\sigma > 0$, the Fenchel–Legendre transform of $\psi(\lambda) = \frac{\lambda^2
\sigma^2}{2}$ is $\psi^*(\epsilon) = \frac{\epsilon^2}{2 \sigma^2}$ (`ml_ucb.tex`, Example 4.2). -/
@[simp, grind =]
theorem fenchelLegendre_gaussianCGF {σ : ℝ} (hσ : 0 < σ) (ε : ℝ) :
    fenchelLegendre (gaussianCGF σ) ε = gaussianDual σ ε := by
  rw [fenchelLegendre_def]
  refine le_antisymm (csSup_le (range_nonempty _) ?_) ?_
  · rintro _ ⟨t, rfl⟩
    exact sub_gaussianCGF_le_gaussianDual hσ ε t
  · refine le_csSup_of_le (bddAbove_gaussianCGF_legendre hσ ε) ⟨ε / σ ^ 2, rfl⟩ ?_
    dsimp
    rw [gaussianCGF_def, gaussianDual_def]
    field_simp
    linarith

/-- For $X \sim \mathcal{N}(0, \sigma^2)$ with $\sigma > 0$, the Fenchel–Legendre transform of
$\psi_X$ is $\psi_X^*(\epsilon) = \frac{\epsilon^2}{2 \sigma^2}$ (`ml_ucb.tex`, Example 4.2). -/
theorem fenchelLegendre_centeredCGF_of_hasLaw_gaussianReal {σ : ℝ} (hσ : 0 < σ)
    (hX : HasLaw X (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) μ) (ε : ℝ) :
    fenchelLegendre (centeredCGF X μ) ε = ε ^ 2 / (2 * σ ^ 2) := by
  have heq : centeredCGF X μ = gaussianCGF σ := by
    ext t; exact centeredCGF_of_hasLaw_gaussianReal hX t
  rw [heq, fenchelLegendre_gaussianCGF hσ, gaussianDual_def]

/-- For $\sigma > 0$, `gaussianDual σ` is a regular rate function on $[0, \infty)$. -/
theorem isRegularRateFunction_gaussianDual {σ : ℝ} (hσ : 0 < σ) :
    IsRegularRateFunction (gaussianDual σ) where
  continuousOn := by
    unfold gaussianDual
    fun_prop
  exists_ge y := by
    refine ⟨σ * √(2 * max y 0), by positivity, ?_⟩
    rw [gaussianDual_def, mul_pow, Real.sq_sqrt (by positivity)]
    have hle : y ≤ max y 0 := le_max_left y 0
    have hEq : σ ^ 2 * (2 * max y 0) / (2 * σ ^ 2) = max y 0 := by
      field_simp
    linarith

/-- For $\sigma > 0$ and $y \ge 0$, the inverse of the Gaussian Fenchel–Legendre rate function is
$(\psi^*)^{-1}(y) = \sigma \sqrt{2 y}$. -/
theorem rateInv_gaussianDual {σ : ℝ} (hσ : 0 < σ) {y : ℝ} (hy : 0 ≤ y) :
    rateInv (gaussianDual σ) y = σ * √(2 * y) := by
  refine le_antisymm ?_ ?_
  · refine rateInv_le (by positivity) ?_
    rw [gaussianDual_def, mul_pow, Real.sq_sqrt (by positivity)]
    field_simp
    exact le_rfl
  · have hmem := (isRegularRateFunction_gaussianDual hσ).le_apply_rateInv y
    have hnn := rateInv_nonneg (gaussianDual σ) y
    rw [gaussianDual_def, le_div_iff₀ (by positivity)] at hmem
    have hsqrt : √(y * (2 * σ ^ 2)) ≤ rateInv (gaussianDual σ) y := by
      rw [← Real.sqrt_sq hnn]
      exact Real.sqrt_le_sqrt hmem
    have hsimpl : √(y * (2 * σ ^ 2)) = σ * √(2 * y) := by
      calc √(y * (2 * σ ^ 2))
          = √(σ ^ 2 * (2 * y)) := by ring_nf
        _ = √(σ ^ 2) * √(2 * y) := Real.sqrt_mul (sq_nonneg σ) (2 * y)
        _ = σ * √(2 * y) := by rw [Real.sqrt_sq hσ.le]
    linarith

end GaussianExample

end Papers.arxiv_2601_01061
