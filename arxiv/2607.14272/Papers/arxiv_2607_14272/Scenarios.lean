module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingdong Zhang, Xinze Li, Yize Jiang, Luan
   Yang, Minkai Xu, Junhong Liu, "Lyapunov Guidance: A Unified Framework for Stabilizing
   Generative Flows", arXiv:2607.14272 (v1), https://arxiv.org/abs/2607.14272. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_14272.LyapunovEquivalence
public import Papers.arxiv_2607_14272.PseudoProjection

/-!
# Explicit-Prior and Few-Shot Implicit-Prior Guidance Scenarios (`arXiv:2607.14272v1`)

Formalization of the two practical guidance scenarios in Section IV-C of Jingdong Zhang, Xinze Li,
Yize Jiang, Luan Yang, Minkai Xu, and Junhong Liu, *Lyapunov Guidance: A Unified Framework for
Stabilizing Generative Flows* (`arXiv:2607.14272v1`):

1. **Scenario 1 (Explicit Prior Knowledge)**: score-based candidate guidance `c(x) = -k • ∇ V x`,
   its effective gain `effectiveGradientGain` under `pseudoProjection`, nonnegativity, clamping and
   monotonicity properties, closed-form collapse onto `-effectiveGradientGain • ∇ V x`, and
   admissibility in `lyapunovControllerSet`.
2. **Scenario 2 (Implicit Prior Knowledge via Few-Shot Learning)**: empirical regression loss
   `empiricalLyapunovLoss`, low-energy softmax importance weights `softmaxImportanceWeight` with
   positivity, simplex normalization, and anti-monotonicity in target energy, importance-weighted
   and gradient-regularized regression losses `weightedLyapunovLoss` and
   `regularizedWeightedLyapunovLoss`, and pointwise control synthesis (unconstrained unboundedness,
   closed-ball norm-constrained synthesis, and minimum-deviation feasible synthesis via
   `pseudoProjection`).

## Main declarations

- **Scenario 1 (Explicit Prior Knowledge)**:
  - `gradientCandidate`, `gradientCandidate_def`, `gradientCandidate_apply`,
    `gradientCandidateTime`, `gradientCandidateTime_def`, `gradientCandidateTime_apply`.
  - `effectiveGradientGain`, `effectiveGradientGain_def`, `effectiveGradientGain_apply`,
    `effectiveGradientGain_nonneg`, `effectiveGradientGain_eq_self`,
    `effectiveGradientGain_eq_div`, `effectiveGradientGain_eq_max`, `effectiveGradientGain_mono`.
  - `pseudoProjection_gradientCandidate_eq`, `pseudoProjection_gradientCandidate_eq_zero`,
    `pseudoProjection_gradientCandidate_mem_lyapunovControllerSet`,
    `pseudoProjection_gradientCandidate_mem_lyapunovControllerSet_of_ne_zero`.
- **Scenario 2 (Implicit Prior Knowledge via Few-Shot Learning)**:
  - `empiricalLyapunovLoss`, `empiricalLyapunovLoss_def`, `empiricalLyapunovLoss_apply`,
    `empiricalLyapunovLoss_nonneg`, `empiricalLyapunovLoss_eq_zero_iff`.
  - `softmaxImportanceWeight`, `softmaxImportanceWeight_def`, `softmaxImportanceWeight_apply`,
    `softmaxImportanceWeight_nonneg`, `softmaxImportanceWeight_pos`,
    `softmaxImportanceWeight_le_one`, `sum_softmaxImportanceWeight_eq_one`,
    `softmaxImportanceWeight_anti`, `softmaxImportanceWeight_strictAnti`,
    `softmaxImportanceWeight_zero`.
  - `weightedLyapunovLoss`, `weightedLyapunovLoss_def`, `weightedLyapunovLoss_apply`,
    `weightedLyapunovLoss_nonneg`, `weightedLyapunovLoss_le_empiricalLyapunovLoss`,
    `weightedLyapunovLoss_eq_zero_iff`.
  - `regularizedWeightedLyapunovLoss`, `regularizedWeightedLyapunovLoss_def`,
    `regularizedWeightedLyapunovLoss_apply`, `regularizedWeightedLyapunovLoss_nonneg`,
    `weightedLyapunovLoss_le_regularizedWeightedLyapunovLoss`.
  - `controlSynthesisObjective`, `controlSynthesisObjective_def`,
    `controlSynthesisObjective_apply`, `not_bddBelow_controlSynthesisObjective`,
    `isMinOn_controlSynthesisObjective_closedBall`, `controlSynthesisFeasible`,
    `controlSynthesisFeasible_def`, `mem_controlSynthesisFeasible_iff`,
    `pseudoProjection_mem_controlSynthesisFeasible`,
    `pseudoProjection_isMinOn_controlSynthesisFeasible`.

## Source correspondence

- `main.tex` (`arXiv:2607.14272v1`):
  - Section IV-C1 (`\label{sec sce 1}`, lines 432–442): `gradientCandidate`,
    `gradientCandidateTime`, `effectiveGradientGain`, `pseudoProjection_gradientCandidate_eq`,
    `pseudoProjection_gradientCandidate_eq_zero`,
    `pseudoProjection_gradientCandidate_mem_lyapunovControllerSet`.
  - Section IV-C2 (`\label{sec sce 2}`, Eq. `\eqref{eq sce 2 loss}`, lines 445–478):
    `empiricalLyapunovLoss`, `softmaxImportanceWeight`, `weightedLyapunovLoss`,
    `regularizedWeightedLyapunovLoss`, `controlSynthesisObjective`,
    `not_bddBelow_controlSynthesisObjective`, `isMinOn_controlSynthesisObjective_closedBall`,
    `controlSynthesisFeasible`, `pseudoProjection_isMinOn_controlSynthesisFeasible`.

## Formalization Notes

In Section IV-C2 (line 471), the unconstrained linear control synthesis display
`\arg\min_{\vc} \nabla V(\vx) \cdot (\vu_t(\vx) + \vc(\vx, t)) + \delta V(\vx)` is unbounded below
whenever `\nabla V(\vx) \ne 0` (`not_bddBelow_controlSynthesisObjective`); imposing a norm budget
`\|v\| \le R` yields the closed-form minimizer `-(R / \|\nabla V(\vx)\|) \nabla V(\vx)`
(`isMinOn_controlSynthesisObjective_closedBall`), while minimizing deviation `\|\vc(\vx) - v\|`
over the Lyapunov-feasible half-space yields `pseudoProjection`
(`pseudoProjection_isMinOn_controlSynthesisFeasible`).
-/

public section

noncomputable section

namespace Papers.arxiv_2607_14272

open Filter Metric Set Topology
open scoped Gradient InnerProductSpace

/-! ### 1. Scenario 1: Explicit Prior Knowledge -/

section Scenario1

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Score-based candidate guidance controller `c(x) = -k • ∇ V x` derived from an explicit
Lyapunov potential `V` and gain parameter `k`. -/
def gradientCandidate (V : E → ℝ) (k : ℝ) (x : E) : E :=
  (-k) • ∇ V x

/-- Definitional equation for `gradientCandidate` as a vector field on `E`. -/
theorem gradientCandidate_def (V : E → ℝ) (k : ℝ) :
    gradientCandidate V k = fun x ↦ (-k) • ∇ V x := by
  rfl

@[simp, grind =]
theorem gradientCandidate_apply (V : E → ℝ) (k : ℝ) (x : E) :
    gradientCandidate V k x = (-k) • ∇ V x := by
  rfl

/-- Time-dependent score-based candidate guidance controller `c_t(x) = -k(t) • ∇ V x`. -/
def gradientCandidateTime (V : E → ℝ) (k : ℝ → ℝ) (t : ℝ) (x : E) : E :=
  gradientCandidate V (k t) x

/-- Definitional equation for `gradientCandidateTime`. -/
theorem gradientCandidateTime_def (V : E → ℝ) (k : ℝ → ℝ) :
    gradientCandidateTime V k = fun t x ↦ gradientCandidate V (k t) x := by
  rfl

@[simp, grind =]
theorem gradientCandidateTime_apply (V : E → ℝ) (k : ℝ → ℝ) (t : ℝ) (x : E) :
    gradientCandidateTime V k t x = gradientCandidate V (k t) x := by
  rfl

/-- Effective gradient gain induced by applying `pseudoProjection` to the score-based candidate
`gradientCandidate V k` against base drift `u`, potential `V`, and decay rate `δ`. -/
def effectiveGradientGain (u : E → E) (V : E → ℝ) (δ k : ℝ) (x : E) : ℝ :=
  k + max 0 (⟪∇ V x, u x⟫_ℝ - k * ‖∇ V x‖ ^ 2 + δ * V x) / ‖∇ V x‖ ^ 2

/-- Definitional equation for `effectiveGradientGain` as a scalar function on `E`. -/
theorem effectiveGradientGain_def (u : E → E) (V : E → ℝ) (δ k : ℝ) :
    effectiveGradientGain u V δ k = fun x ↦
      k + max 0 (⟪∇ V x, u x⟫_ℝ - k * ‖∇ V x‖ ^ 2 + δ * V x) / ‖∇ V x‖ ^ 2 := by
  rfl

@[simp, grind =]
theorem effectiveGradientGain_apply (u : E → E) (V : E → ℝ) (δ k : ℝ) (x : E) :
    effectiveGradientGain u V δ k x =
      k + max 0 (⟪∇ V x, u x⟫_ℝ - k * ‖∇ V x‖ ^ 2 + δ * V x) / ‖∇ V x‖ ^ 2 := by
  rfl

/-- Nonnegativity of `effectiveGradientGain` whenever the nominal gain `k` is nonnegative. -/
theorem effectiveGradientGain_nonneg {u : E → E} {V : E → ℝ} {δ k : ℝ} {x : E} (hk : 0 ≤ k) :
    0 ≤ effectiveGradientGain u V δ k x := by
  rw [effectiveGradientGain_apply]
  exact add_nonneg hk (div_nonneg (le_max_left 0 _) (sq_nonneg _))

/-- When the nominal gain `k` already satisfies `⟪∇ V x, u x⟫_ℝ + δ * V x ≤ k * ‖∇ V x‖ ^ 2`,
the pseudo-projection is inactive and `effectiveGradientGain u V δ k x = k`. -/
theorem effectiveGradientGain_eq_self {u : E → E} {V : E → ℝ} {δ k : ℝ} {x : E}
    (h : ⟪∇ V x, u x⟫_ℝ + δ * V x ≤ k * ‖∇ V x‖ ^ 2) :
    effectiveGradientGain u V δ k x = k := by
  have hle : ⟪∇ V x, u x⟫_ℝ - k * ‖∇ V x‖ ^ 2 + δ * V x ≤ 0 := by linarith
  rw [effectiveGradientGain_apply, max_eq_left hle, zero_div, add_zero]

/-- At any non-critical point `∇ V x ≠ 0` where `k * ‖∇ V x‖ ^ 2 ≤ ⟪∇ V x, u x⟫_ℝ + δ * V x`,
the effective gradient gain saturates at `(⟪∇ V x, u x⟫_ℝ + δ * V x) / ‖∇ V x‖ ^ 2`. -/
theorem effectiveGradientGain_eq_div {u : E → E} {V : E → ℝ} {δ k : ℝ} {x : E}
    (hg : ∇ V x ≠ 0) (h : k * ‖∇ V x‖ ^ 2 ≤ ⟪∇ V x, u x⟫_ℝ + δ * V x) :
    effectiveGradientGain u V δ k x = (⟪∇ V x, u x⟫_ℝ + δ * V x) / ‖∇ V x‖ ^ 2 := by
  have hge : 0 ≤ ⟪∇ V x, u x⟫_ℝ - k * ‖∇ V x‖ ^ 2 + δ * V x := by linarith
  have hg2 : ‖∇ V x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hg)
  rw [effectiveGradientGain_apply, max_eq_right hge]
  nth_rw 1 [← mul_div_cancel_right₀ k hg2]
  rw [← add_div]
  congr 1
  ring

/-- Clamping characterization of `effectiveGradientGain` at any non-critical point `∇ V x ≠ 0`:
`effectiveGradientGain u V δ k x = max k ((⟪∇ V x, u x⟫_ℝ + δ * V x) / ‖∇ V x‖ ^ 2)`. -/
theorem effectiveGradientGain_eq_max {u : E → E} {V : E → ℝ} {δ k : ℝ} {x : E}
    (hg : ∇ V x ≠ 0) :
    effectiveGradientGain u V δ k x =
      max k ((⟪∇ V x, u x⟫_ℝ + δ * V x) / ‖∇ V x‖ ^ 2) := by
  have hg2_pos : 0 < ‖∇ V x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hg)
  rcases le_total (⟪∇ V x, u x⟫_ℝ + δ * V x) (k * ‖∇ V x‖ ^ 2) with hle | hge
  · rw [effectiveGradientGain_eq_self hle, max_eq_left ((div_le_iff₀ hg2_pos).mpr hle)]
  · rw [effectiveGradientGain_eq_div hg hge, max_eq_right ((le_div_iff₀ hg2_pos).mpr hge)]

/-- Monotonicity of `effectiveGradientGain` with respect to the nominal gain parameter `k`. -/
theorem effectiveGradientGain_mono {u : E → E} {V : E → ℝ} {δ k₁ k₂ : ℝ} {x : E}
    (hk : k₁ ≤ k₂) :
    effectiveGradientGain u V δ k₁ x ≤ effectiveGradientGain u V δ k₂ x := by
  rcases eq_or_ne (∇ V x) 0 with h0 | hg
  · simp [h0, hk]
  · rw [effectiveGradientGain_eq_max hg, effectiveGradientGain_eq_max hg]
    exact max_le_max hk le_rfl

/-- Closed-form collapse of the pseudo-projection of a gradient-based candidate controller
`gradientCandidate V k` onto `(-effectiveGradientGain u V δ k x) • ∇ V x`. -/
theorem pseudoProjection_gradientCandidate_eq (u : E → E) (V : E → ℝ) (δ k : ℝ) (x : E) :
    pseudoProjection u (gradientCandidate V k) V δ x =
      (-effectiveGradientGain u V δ k x) • ∇ V x := by
  rw [pseudoProjection_apply, gradientCandidate_apply, effectiveGradientGain_apply]
  have hinner : ⟪∇ V x, u x + (-k) • ∇ V x⟫_ℝ + δ * V x =
      ⟪∇ V x, u x⟫_ℝ - k * ‖∇ V x‖ ^ 2 + δ * V x := by
    rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    ring
  rw [hinner]
  module

/-- At any critical point `∇ V x = 0`, applying `pseudoProjection` to `gradientCandidate V k`
returns `0`. -/
theorem pseudoProjection_gradientCandidate_eq_zero {u : E → E} {V : E → ℝ} {δ k : ℝ} {x : E}
    (h : ∇ V x = 0) :
    pseudoProjection u (gradientCandidate V k) V δ x = 0 := by
  rw [pseudoProjection_of_gradient_eq_zero h, gradientCandidate_apply, h, smul_zero]

/-- Membership of `pseudoProjection u (gradientCandidate V k) V δ` in
`lyapunovControllerSet u V δ U` under critical-point compatibility on `U`. -/
theorem pseudoProjection_gradientCandidate_mem_lyapunovControllerSet
    {u : E → E} {V : E → ℝ} {δ k : ℝ} {U : Set E}
    (hcrit : ∀ x ∈ U, ∇ V x = 0 → δ * V x ≤ 0) :
    pseudoProjection u (gradientCandidate V k) V δ ∈ lyapunovControllerSet u V δ U :=
  pseudoProjection_mem_lyapunovControllerSet hcrit

/-- Membership of `pseudoProjection u (gradientCandidate V k) V δ` in
`lyapunovControllerSet u V δ U` whenever `∇ V` does not vanish on `U`. -/
theorem pseudoProjection_gradientCandidate_mem_lyapunovControllerSet_of_ne_zero
    {u : E → E} {V : E → ℝ} {δ k : ℝ} {U : Set E}
    (hgrad : ∀ x ∈ U, ∇ V x ≠ 0) :
    pseudoProjection u (gradientCandidate V k) V δ ∈ lyapunovControllerSet u V δ U :=
  pseudoProjection_mem_lyapunovControllerSet_of_ne_zero hgrad

end Scenario1

/-! ### 2. Scenario 2: Implicit Prior Knowledge via Few-Shot Learning -/

section Scenario2Losses

/-- Unweighted empirical mean-squared regression loss for learning a candidate Lyapunov potential
`Vhat` from finite preference data-score pairs `(x i, target i)` indexed by `i ∈ s`. -/
def empiricalLyapunovLoss {ι E : Type*} (Vhat : E → ℝ) (x : ι → E) (target : ι → ℝ)
    (s : Finset ι) : ℝ :=
  (∑ i ∈ s, (Vhat (x i) - target i) ^ 2) / (s.card : ℝ)

/-- Definitional equation for `empiricalLyapunovLoss`. -/
theorem empiricalLyapunovLoss_def {ι E : Type*} (Vhat : E → ℝ) (x : ι → E) (target : ι → ℝ)
    (s : Finset ι) :
    empiricalLyapunovLoss Vhat x target s =
      (∑ i ∈ s, (Vhat (x i) - target i) ^ 2) / (s.card : ℝ) := by
  rfl

@[simp, grind =]
theorem empiricalLyapunovLoss_apply {ι E : Type*} (Vhat : E → ℝ) (x : ι → E) (target : ι → ℝ)
    (s : Finset ι) :
    empiricalLyapunovLoss Vhat x target s =
      (∑ i ∈ s, (Vhat (x i) - target i) ^ 2) / (s.card : ℝ) := by
  rfl

/-- Nonnegativity of `empiricalLyapunovLoss`. -/
theorem empiricalLyapunovLoss_nonneg {ι E : Type*} (Vhat : E → ℝ) (x : ι → E) (target : ι → ℝ)
    (s : Finset ι) :
    0 ≤ empiricalLyapunovLoss Vhat x target s :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _)

/-- On any nonempty finite sample set `s`, `empiricalLyapunovLoss Vhat x target s = 0` if and only
if `Vhat (x i) = target i` for every `i ∈ s`. -/
theorem empiricalLyapunovLoss_eq_zero_iff {ι E : Type*} {Vhat : E → ℝ} {x : ι → E}
    {target : ι → ℝ} {s : Finset ι} (hs : s.Nonempty) :
    empiricalLyapunovLoss Vhat x target s = 0 ↔ ∀ i ∈ s, Vhat (x i) = target i := by
  have hcard : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.card_pos.ne'
  rw [empiricalLyapunovLoss_apply, div_eq_zero_iff, or_iff_left hcard,
    Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg (Vhat (x i) - target i)]
  simp [sub_eq_zero]

/-- Softmax importance weight `w_i = exp (-α * target i) / ∑ j ∈ s, exp (-α * target j)`
concentrating weight on low-energy samples when `α > 0`. -/
def softmaxImportanceWeight {ι : Type*} (target : ι → ℝ) (s : Finset ι) (α : ℝ) (i : ι) : ℝ :=
  Real.exp (-α * target i) / ∑ j ∈ s, Real.exp (-α * target j)

/-- Definitional equation for `softmaxImportanceWeight` as a function on `ι`. -/
theorem softmaxImportanceWeight_def {ι : Type*} (target : ι → ℝ) (s : Finset ι) (α : ℝ) :
    softmaxImportanceWeight target s α = fun i ↦
      Real.exp (-α * target i) / ∑ j ∈ s, Real.exp (-α * target j) := by
  rfl

@[simp, grind =]
theorem softmaxImportanceWeight_apply {ι : Type*} (target : ι → ℝ) (s : Finset ι) (α : ℝ)
    (i : ι) :
    softmaxImportanceWeight target s α i =
      Real.exp (-α * target i) / ∑ j ∈ s, Real.exp (-α * target j) := by
  rfl

/-- Nonnegativity of `softmaxImportanceWeight`. -/
theorem softmaxImportanceWeight_nonneg {ι : Type*} (target : ι → ℝ) (s : Finset ι) (α : ℝ)
    (i : ι) :
    0 ≤ softmaxImportanceWeight target s α i :=
  div_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le)

/-- Strict positivity of `softmaxImportanceWeight` on any nonempty finite sample set `s`. -/
theorem softmaxImportanceWeight_pos {ι : Type*} {target : ι → ℝ} {s : Finset ι}
    (hs : s.Nonempty) (α : ℝ) (i : ι) :
    0 < softmaxImportanceWeight target s α i :=
  div_pos (Real.exp_pos _) (Finset.sum_pos' (fun _ _ ↦ (Real.exp_pos _).le)
    (let ⟨j, hj⟩ := hs; ⟨j, hj, Real.exp_pos _⟩))

/-- Every in-sample softmax importance weight is at most `1`. -/
theorem softmaxImportanceWeight_le_one {ι : Type*} {target : ι → ℝ} {s : Finset ι} (α : ℝ)
    {i : ι} (hi : i ∈ s) :
    softmaxImportanceWeight target s α i ≤ 1 := by
  have hden : 0 < ∑ j ∈ s, Real.exp (-α * target j) :=
    Finset.sum_pos' (fun _ _ ↦ (Real.exp_pos _).le) ⟨i, hi, Real.exp_pos _⟩
  exact div_le_one_of_le₀
    (Finset.single_le_sum (fun j _ ↦ (Real.exp_pos (-α * target j)).le) hi) hden.le

/-- Normalization of `softmaxImportanceWeight` over any nonempty finite sample set `s`:
`∑ i ∈ s, softmaxImportanceWeight target s α i = 1`. -/
theorem sum_softmaxImportanceWeight_eq_one {ι : Type*} {target : ι → ℝ} {s : Finset ι}
    (hs : s.Nonempty) (α : ℝ) :
    ∑ i ∈ s, softmaxImportanceWeight target s α i = 1 := by
  have hden : (∑ j ∈ s, Real.exp (-α * target j)) ≠ 0 :=
    (Finset.sum_pos' (fun _ _ ↦ (Real.exp_pos _).le)
      (let ⟨j, hj⟩ := hs; ⟨j, hj, Real.exp_pos _⟩)).ne'
  simp only [softmaxImportanceWeight_apply, ← Finset.sum_div, div_self hden]

/-- Anti-monotonicity of `softmaxImportanceWeight` in the target energy when `0 ≤ α`: higher
target energy yields smaller or equal importance weight. -/
theorem softmaxImportanceWeight_anti {ι : Type*} {target : ι → ℝ} {s : Finset ι} {α : ℝ}
    {i j : ι} (hα : 0 ≤ α) (hij : target i ≤ target j) :
    softmaxImportanceWeight target s α j ≤ softmaxImportanceWeight target s α i := by
  rw [softmaxImportanceWeight_apply, softmaxImportanceWeight_apply]
  refine div_le_div_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le)
  exact Real.exp_le_exp.mpr
    (by simpa only [neg_mul] using neg_le_neg (mul_le_mul_of_nonneg_left hij hα))

/-- Strict anti-monotonicity of `softmaxImportanceWeight` in the target energy on any nonempty
sample set when `0 < α`: strictly lower target energy yields strictly larger importance weight. -/
theorem softmaxImportanceWeight_strictAnti {ι : Type*} {target : ι → ℝ} {s : Finset ι} {α : ℝ}
    {i j : ι} (hs : s.Nonempty) (hα : 0 < α) (hij : target i < target j) :
    softmaxImportanceWeight target s α j < softmaxImportanceWeight target s α i := by
  have hden : 0 < ∑ k ∈ s, Real.exp (-α * target k) :=
    Finset.sum_pos' (fun _ _ ↦ (Real.exp_pos _).le)
      (let ⟨k, hk⟩ := hs; ⟨k, hk, Real.exp_pos _⟩)
  rw [softmaxImportanceWeight_apply, softmaxImportanceWeight_apply]
  exact div_lt_div_of_pos_right
    (Real.exp_lt_exp.mpr
      (by simpa only [neg_mul] using neg_lt_neg (mul_lt_mul_of_pos_left hij hα))) hden

/-- At inverse temperature `α = 0`, `softmaxImportanceWeight` reduces to the uniform weight
`1 / (s.card : ℝ)`. -/
theorem softmaxImportanceWeight_zero {ι : Type*} (target : ι → ℝ) (s : Finset ι) (i : ι) :
    softmaxImportanceWeight target s 0 i = 1 / (s.card : ℝ) := by
  rw [softmaxImportanceWeight_apply]
  simp only [neg_zero, zero_mul, Real.exp_zero, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- Local-minima-aware importance-weighted empirical Lyapunov regression loss:
`(∑ i ∈ s, softmaxImportanceWeight target s α i * (Vhat (x i) - target i) ^ 2) / (s.card : ℝ)`. -/
def weightedLyapunovLoss {ι E : Type*} (Vhat : E → ℝ) (x : ι → E) (target : ι → ℝ)
    (s : Finset ι) (α : ℝ) : ℝ :=
  (∑ i ∈ s, softmaxImportanceWeight target s α i * (Vhat (x i) - target i) ^ 2) / (s.card : ℝ)

/-- Definitional equation for `weightedLyapunovLoss`. -/
theorem weightedLyapunovLoss_def {ι E : Type*} (Vhat : E → ℝ) (x : ι → E) (target : ι → ℝ)
    (s : Finset ι) (α : ℝ) :
    weightedLyapunovLoss Vhat x target s α =
      (∑ i ∈ s, softmaxImportanceWeight target s α i * (Vhat (x i) - target i) ^ 2) /
        (s.card : ℝ) := by
  rfl

@[simp, grind =]
theorem weightedLyapunovLoss_apply {ι E : Type*} (Vhat : E → ℝ) (x : ι → E) (target : ι → ℝ)
    (s : Finset ι) (α : ℝ) :
    weightedLyapunovLoss Vhat x target s α =
      (∑ i ∈ s, softmaxImportanceWeight target s α i * (Vhat (x i) - target i) ^ 2) /
        (s.card : ℝ) := by
  rfl

/-- Nonnegativity of `weightedLyapunovLoss`. -/
theorem weightedLyapunovLoss_nonneg {ι E : Type*} (Vhat : E → ℝ) (x : ι → E) (target : ι → ℝ)
    (s : Finset ι) (α : ℝ) :
    0 ≤ weightedLyapunovLoss Vhat x target s α :=
  div_nonneg
    (Finset.sum_nonneg fun i _ ↦
      mul_nonneg (softmaxImportanceWeight_nonneg target s α i) (sq_nonneg _))
    (Nat.cast_nonneg _)

/-- Because every in-sample softmax weight satisfies `w_i ≤ 1`, `weightedLyapunovLoss` is bounded
above by the unweighted `empiricalLyapunovLoss`. -/
theorem weightedLyapunovLoss_le_empiricalLyapunovLoss {ι E : Type*} (Vhat : E → ℝ) (x : ι → E)
    (target : ι → ℝ) (s : Finset ι) (α : ℝ) :
    weightedLyapunovLoss Vhat x target s α ≤ empiricalLyapunovLoss Vhat x target s := by
  rw [weightedLyapunovLoss_apply, empiricalLyapunovLoss_apply]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg s.card)
  refine Finset.sum_le_sum fun i hi ↦ ?_
  calc softmaxImportanceWeight target s α i * (Vhat (x i) - target i) ^ 2
      ≤ 1 * (Vhat (x i) - target i) ^ 2 :=
        mul_le_mul_of_nonneg_right (softmaxImportanceWeight_le_one α hi) (sq_nonneg _)
    _ = (Vhat (x i) - target i) ^ 2 := one_mul _

/-- On any nonempty finite sample set `s`, `weightedLyapunovLoss Vhat x target s α = 0` if and only
if `Vhat (x i) = target i` for every `i ∈ s`. -/
theorem weightedLyapunovLoss_eq_zero_iff {ι E : Type*} {Vhat : E → ℝ} {x : ι → E}
    {target : ι → ℝ} {s : Finset ι} {α : ℝ} (hs : s.Nonempty) :
    weightedLyapunovLoss Vhat x target s α = 0 ↔ ∀ i ∈ s, Vhat (x i) = target i := by
  have hcard : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.card_pos.ne'
  rw [weightedLyapunovLoss_apply, div_eq_zero_iff, or_iff_left hcard,
    Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      mul_nonneg (softmaxImportanceWeight_nonneg target s α i) (sq_nonneg (Vhat (x i) - target i))]
  refine forall₂_congr fun i _ ↦ ?_
  rw [mul_eq_zero, or_iff_right (softmaxImportanceWeight_pos hs α i).ne', sq_eq_zero_iff,
    sub_eq_zero]

end Scenario2Losses

section Scenario2Control

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Importance-weighted Lyapunov regression loss augmented with an empirical gradient-norm squared
smoothness regularizer `lam * ((∑ i ∈ s, ‖∇ Vhat (x i)‖ ^ 2) / (s.card : ℝ))`. -/
def regularizedWeightedLyapunovLoss {ι : Type*} (Vhat : E → ℝ) (x : ι → E) (target : ι → ℝ)
    (s : Finset ι) (α lam : ℝ) : ℝ :=
  weightedLyapunovLoss Vhat x target s α +
    lam * ((∑ i ∈ s, ‖∇ Vhat (x i)‖ ^ 2) / (s.card : ℝ))

/-- Definitional equation for `regularizedWeightedLyapunovLoss`. -/
theorem regularizedWeightedLyapunovLoss_def {ι : Type*} (Vhat : E → ℝ) (x : ι → E)
    (target : ι → ℝ) (s : Finset ι) (α lam : ℝ) :
    regularizedWeightedLyapunovLoss Vhat x target s α lam =
      weightedLyapunovLoss Vhat x target s α +
        lam * ((∑ i ∈ s, ‖∇ Vhat (x i)‖ ^ 2) / (s.card : ℝ)) := by
  rfl

@[simp, grind =]
theorem regularizedWeightedLyapunovLoss_apply {ι : Type*} (Vhat : E → ℝ) (x : ι → E)
    (target : ι → ℝ) (s : Finset ι) (α lam : ℝ) :
    regularizedWeightedLyapunovLoss Vhat x target s α lam =
      weightedLyapunovLoss Vhat x target s α +
        lam * ((∑ i ∈ s, ‖∇ Vhat (x i)‖ ^ 2) / (s.card : ℝ)) := by
  rfl

/-- Nonnegativity of `regularizedWeightedLyapunovLoss` for any nonnegative regularization weight
`0 ≤ lam`. -/
theorem regularizedWeightedLyapunovLoss_nonneg {ι : Type*} (Vhat : E → ℝ) (x : ι → E)
    (target : ι → ℝ) (s : Finset ι) (α : ℝ) {lam : ℝ} (hlam : 0 ≤ lam) :
    0 ≤ regularizedWeightedLyapunovLoss Vhat x target s α lam :=
  add_nonneg (weightedLyapunovLoss_nonneg Vhat x target s α)
    (mul_nonneg hlam (div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _)))

/-- For any nonnegative regularization weight `0 ≤ lam`, `weightedLyapunovLoss` is bounded above by
`regularizedWeightedLyapunovLoss`. -/
theorem weightedLyapunovLoss_le_regularizedWeightedLyapunovLoss {ι : Type*} (Vhat : E → ℝ)
    (x : ι → E) (target : ι → ℝ) (s : Finset ι) (α : ℝ) {lam : ℝ} (hlam : 0 ≤ lam) :
    weightedLyapunovLoss Vhat x target s α ≤
      regularizedWeightedLyapunovLoss Vhat x target s α lam :=
  le_add_of_nonneg_right
    (mul_nonneg hlam (div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _)))

/-- Pointwise Lyapunov control synthesis residual `⟪∇ V x, u x + v⟫_ℝ + δ * V x` at state `x`
and control value `v`. -/
@[expose]
def controlSynthesisObjective (V : E → ℝ) (u : E → E) (δ : ℝ) (x v : E) : ℝ :=
  ⟪∇ V x, u x + v⟫_ℝ + δ * V x

/-- Definitional equation for `controlSynthesisObjective`. -/
theorem controlSynthesisObjective_def (V : E → ℝ) (u : E → E) (δ : ℝ) (x v : E) :
    controlSynthesisObjective V u δ x v = ⟪∇ V x, u x + v⟫_ℝ + δ * V x := by
  rfl

@[simp, grind =]
theorem controlSynthesisObjective_apply (V : E → ℝ) (u : E → E) (δ : ℝ) (x v : E) :
    controlSynthesisObjective V u δ x v = ⟪∇ V x, u x + v⟫_ℝ + δ * V x := by
  rfl

/-- At any non-critical point `∇ V x ≠ 0`, the unconstrained linear control synthesis objective
`v ↦ controlSynthesisObjective V u δ x v` is unbounded below on `E`. -/
theorem not_bddBelow_controlSynthesisObjective {V : E → ℝ} {u : E → E} {δ : ℝ} {x : E}
    (hg : ∇ V x ≠ 0) :
    ¬ BddBelow (range (controlSynthesisObjective V u δ x)) := by
  rintro ⟨B, hB⟩
  have hpos : 0 < ‖∇ V x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hg)
  let t : ℝ := (|⟪∇ V x, u x⟫_ℝ + δ * V x - B| + 1) / ‖∇ V x‖ ^ 2
  have hle : B ≤ controlSynthesisObjective V u δ x ((-t) • ∇ V x) :=
    hB (mem_range_self _)
  rw [controlSynthesisObjective_apply, inner_add_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq] at hle
  have hmul : (-t) * ‖∇ V x‖ ^ 2 = -(|⟪∇ V x, u x⟫_ℝ + δ * V x - B| + 1) := by
    dsimp only [t]
    field_simp [hpos.ne']
  rw [hmul] at hle
  linarith [le_abs_self (⟪∇ V x, u x⟫_ℝ + δ * V x - B)]

/-- Norm-constrained control synthesis on `Metric.closedBall (0 : E) R` (`0 ≤ R`): the steepest
descent vector `-(R / ‖∇ V x‖) • ∇ V x` lies in `Metric.closedBall 0 R` and minimizes
`controlSynthesisObjective V u δ x` over `Metric.closedBall 0 R`. -/
theorem isMinOn_controlSynthesisObjective_closedBall (V : E → ℝ) (u : E → E) (δ : ℝ) (x : E)
    {R : ℝ} (hR : 0 ≤ R) :
    -(R / ‖∇ V x‖) • ∇ V x ∈ Metric.closedBall (0 : E) R ∧
      IsMinOn (controlSynthesisObjective V u δ x) (Metric.closedBall (0 : E) R)
        (-(R / ‖∇ V x‖) • ∇ V x) := by
  rcases eq_or_ne (∇ V x) 0 with h0 | hg
  · simp [h0, hR, IsMinOn, IsMinFilter]
  · have hnorm_pos : 0 < ‖∇ V x‖ := norm_pos_iff.mpr hg
    refine ⟨?_, fun v hv ↦ ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right, neg_smul, norm_neg, norm_smul,
        Real.norm_of_nonneg (div_nonneg hR hnorm_pos.le), div_mul_cancel₀ _ hnorm_pos.ne']
    · have hv_norm : ‖v‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hv
      change controlSynthesisObjective V u δ x (-(R / ‖∇ V x‖) • ∇ V x) ≤
        controlSynthesisObjective V u δ x v
      rw [controlSynthesisObjective_apply, controlSynthesisObjective_apply, inner_add_right,
        inner_add_right, neg_smul, inner_neg_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq]
      have hmul : R / ‖∇ V x‖ * ‖∇ V x‖ ^ 2 = R * ‖∇ V x‖ := by
        rw [sq, ← mul_assoc, div_mul_cancel₀ _ hnorm_pos.ne']
      have hcs : -⟪∇ V x, v⟫_ℝ ≤ R * ‖∇ V x‖ := by
        have h1 : |⟪∇ V x, v⟫_ℝ| ≤ ‖∇ V x‖ * ‖v‖ := abs_real_inner_le_norm (∇ V x) v
        have h2 : ‖∇ V x‖ * ‖v‖ ≤ R * ‖∇ V x‖ := by
          rw [mul_comm R]
          exact mul_le_mul_of_nonneg_left hv_norm hnorm_pos.le
        linarith [(abs_le.mp h1).1]
      linarith

/-- Pointwise admissible control fiber `{v | controlSynthesisObjective V u δ x v ≤ 0}` at state
`x` for learned or explicit potential `V`, base drift `u`, and decay rate `δ`. -/
@[expose]
def controlSynthesisFeasible (V : E → ℝ) (u : E → E) (δ : ℝ) (x : E) : Set E :=
  {v | controlSynthesisObjective V u δ x v ≤ 0}

/-- Definitional equation for `controlSynthesisFeasible`. -/
theorem controlSynthesisFeasible_def (V : E → ℝ) (u : E → E) (δ : ℝ) (x : E) :
    controlSynthesisFeasible V u δ x = {v | controlSynthesisObjective V u δ x v ≤ 0} := by
  rfl

@[simp, grind =]
theorem mem_controlSynthesisFeasible_iff {V : E → ℝ} {u : E → E} {δ : ℝ} {x v : E} :
    v ∈ controlSynthesisFeasible V u δ x ↔ controlSynthesisObjective V u δ x v ≤ 0 := by
  rfl

/-- At any non-critical point `∇ V x ≠ 0`, `pseudoProjection u c V δ x` belongs to the feasible
control synthesis fiber `controlSynthesisFeasible V u δ x`. -/
theorem pseudoProjection_mem_controlSynthesisFeasible {V : E → ℝ} {u c : E → E} {δ : ℝ} {x : E}
    (h : ∇ V x ≠ 0) :
    pseudoProjection u c V δ x ∈ controlSynthesisFeasible V u δ x :=
  inner_gradient_add_pseudoProjection_le h

/-- At any non-critical point `∇ V x ≠ 0`, `pseudoProjection u c V δ x` minimizes the Euclidean
deviation `fun v ↦ ‖c x - v‖` over `controlSynthesisFeasible V u δ x`. -/
theorem pseudoProjection_isMinOn_controlSynthesisFeasible {V : E → ℝ} {u c : E → E} {δ : ℝ}
    {x : E} (h : ∇ V x ≠ 0) :
    IsMinOn (fun v ↦ ‖c x - v‖) (controlSynthesisFeasible V u δ x)
      (pseudoProjection u c V δ x) := by
  intro v hv
  have hpyth := pseudoProjection_pythagorean (u := u) (c := c) (V := V) (δ := δ) h hv
  have hsq : ‖c x - pseudoProjection u c V δ x‖ ^ 2 ≤ ‖c x - v‖ ^ 2 := by
    rw [norm_sub_rev (c x) (pseudoProjection u c V δ x), norm_sub_rev (c x) v]
    linarith [sq_nonneg ‖v - pseudoProjection u c V δ x‖]
  exact le_of_sq_le_sq hsq (norm_nonneg _)

end Scenario2Control

end Papers.arxiv_2607_14272

end
