module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qipei Chen, Wenye Li, Yule Sun, Ke Wei,
   "Fast Regularized Policy Mirror Descent with One-Step TD Updates", arXiv:2609.39837 (v1),
   https://arxiv.org/abs/2609.39837. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_39837.OffPolicyConvergence
public import Papers.arxiv_2609_39837.TwoStateExample

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Off-Policy $\epsilon$-Accuracy, Sample Complexity, and Joint Non-Vacuity

Formalization of Corollary 4.1:
$\epsilon$-accuracy, explicit $\widetilde{\mathcal{O}}([(1 - \gamma)^5 \widetilde{\sigma}_b
\epsilon]^{-1})$ total transition complexity, and a concrete two-state joint non-vacuity witness
for Qipei Chen, Wenye Li, Yule Sun, and Ke Wei,
*Fast Regularized Policy Mirror Descent with One-Step TD Updates* (`arXiv:2609.39837v1`), proved
under standard Lean axioms.

## Main declarations

- **Parameter prescriptions**: `epsStepsize`,
  `epsOuterIters`,
  `epsBatchLength`, `epsTotalSamples`.
- **Three-term bounds & stability**: `offPolicyC2_le`, `offPolicyC2_mul_epsStepsize_le`,
  `epsStepsize_le_stability`, `epsStepsize_mul_tau_lt_one`, `ceil_log_two_le_epsOuterIters`,
  `offPolicyC1_div_le`, `offPolicyC3_mul_le`.
- **Main corollary & sample complexity**: `offPolicy_eps_value_gap_le`,
  `initVertexBregmanMax`, `bregmanDistDiv_le_initVertexBregmanMax`, `sampleComplexityConst`,
  `offPolicy_eps_sample_complexity_le`.
- **Joint non-vacuity witness**: `lazyTwoStateP`, `uniformBehaviorPi`,
  `isErgodicBehavior_lazyTwoStateP`, `offPolicy_joint_nonvacuity`.

## Source correspondence

Corresponds to `off-policy-TD-PMD.tex` and `appendix.tex`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2609_39837

open Filter Finset MeasureTheory Optimization ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ENNReal Matrix NNReal Topology

/-! ### 1. Prescribed Stepsize, Outer Iterations, and Batch Length -/

section Parameters

variable {S A : Type*} [Fintype S] [DecidableEq S] [Nonempty S] [Fintype A] [Nonempty A]

/-- Prescribed policy stepsize $\eta_\epsilon$. -/
def epsStepsize (P : S → A → PMF S) (π_b : S → PMF A) (hErg : IsErgodicBehavior P π_b)
    (h : (A → ℝ) → EReal) (π₀ : S → PMF A) (lam τ γ α ε : ℝ) : ℝ :=
  ε * lam * α * (1 - γ) ^ 5 * behaviorSigmaMin P π_b hErg /
    (12 * (1 + lam * τ * (1 + τ * simplexMirrorBound h)) *
      (1 + τ * γ * simplexMirrorBound h + τ * (1 - γ) * trajLipschitz h π₀ τ γ) *
      (9 * (1 + τ * γ * simplexMirrorBound h) + τ * (1 - γ) * trajLipschitz h π₀ τ γ))

lemma epsStepsize_def (P : S → A → PMF S) (π_b : S → PMF A) (hErg : IsErgodicBehavior P π_b)
    (h : (A → ℝ) → EReal) (π₀ : S → PMF A) (lam τ γ α ε : ℝ) :
    epsStepsize P π_b hErg h π₀ lam τ γ α ε =
      ε * lam * α * (1 - γ) ^ 5 * behaviorSigmaMin P π_b hErg /
        (12 * (1 + lam * τ * (1 + τ * simplexMirrorBound h)) *
          (1 + τ * γ * simplexMirrorBound h + τ * (1 - γ) * trajLipschitz h π₀ τ γ) *
          (9 * (1 + τ * γ * simplexMirrorBound h) + τ * (1 - γ) * trajLipschitz h π₀ τ γ)) := by
  unfold epsStepsize; rfl

theorem epsStepsize_pos {P : S → A → PMF S} {π_b : S → PMF A} (hErg : IsErgodicBehavior P π_b)
    {h : (A → ℝ) → EReal} (hh : IsSimplexMirror h) (π₀ : S → PMF A) {lam τ γ α ε : ℝ}
    (hlam : 0 < lam) (hτ : 0 < τ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hα₀ : 0 < α) (hε₀ : 0 < ε) :
    0 < epsStepsize P π_b hErg h π₀ lam τ γ α ε := by
  rw [epsStepsize_def]
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hσ := behaviorSigmaMin_pos P π_b hErg
  have hH := hh.mirrorBound_nonneg
  have hL := trajLipschitz_nonneg hh π₀ hτ hγ₁
  positivity

/-- Prescribed outer iteration count $K_\epsilon$. -/
def epsOuterIters (P : S → A → PMF S) (π_b : S → PMF A) (hErg : IsErgodicBehavior P π_b)
    (r : S → A → ℝ) {h : (A → ℝ) → EReal} (hh : IsSimplexMirror h) (π₀ : S → PMF A)
    {lam τ γ α ε : ℝ} (hτ : 0 ≤ τ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (μ : PMF S) : ℕ :=
  ⌈(2 / (epsStepsize P π_b hErg h π₀ lam τ γ α ε * τ)) *
    Real.log (1 + max 1 ((3 / ε) *
      (τ * bregmanDistDiv h π₀ (regOptPolicy P r hh hτ hγ₀ hγ₁)
          (optDiscountedVisitation P r hh hτ hγ₀ hγ₁ μ) / (1 - γ) +
        4 * (1 + τ * γ * simplexMirrorBound h) / (1 - γ) ^ 2)))⌉₊

lemma epsOuterIters_def (P : S → A → PMF S) (π_b : S → PMF A) (hErg : IsErgodicBehavior P π_b)
    (r : S → A → ℝ) {h : (A → ℝ) → EReal} (hh : IsSimplexMirror h) (π₀ : S → PMF A)
    {lam τ γ α ε : ℝ} (hτ : 0 ≤ τ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (μ : PMF S) :
    epsOuterIters P π_b hErg r hh π₀ (lam := lam) (α := α) (ε := ε) hτ hγ₀ hγ₁ μ =
      ⌈(2 / (epsStepsize P π_b hErg h π₀ lam τ γ α ε * τ)) *
        Real.log (1 + max 1 ((3 / ε) *
          (τ * bregmanDistDiv h π₀ (regOptPolicy P r hh hτ hγ₀ hγ₁)
              (optDiscountedVisitation P r hh hτ hγ₀ hγ₁ μ) / (1 - γ) +
            4 * (1 + τ * γ * simplexMirrorBound h) / (1 - γ) ^ 2)))⌉₊ := by
  unfold epsOuterIters; rfl

theorem epsOuterIters_pos {P : S → A → PMF S} {π_b : S → PMF A} (hErg : IsErgodicBehavior P π_b)
    (r : S → A → ℝ) {h : (A → ℝ) → EReal} (hh : IsSimplexMirror h) (π₀ : S → PMF A)
    {lam τ γ α ε : ℝ} (hlam : 0 < lam) (hτ : 0 < τ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hα₀ : 0 < α)
    (hε₀ : 0 < ε) (μ : PMF S) :
    0 < epsOuterIters P π_b hErg r hh π₀ (lam := lam) (α := α) (ε := ε) hτ.le hγ₀ hγ₁ μ := by
  rw [epsOuterIters_def]
  refine Nat.ceil_pos.mpr (mul_pos ?_ ?_)
  · exact div_pos zero_lt_two (mul_pos (epsStepsize_pos hErg hh π₀ hlam hτ hγ₀ hγ₁ hα₀ hε₀) hτ)
  · exact Real.log_pos (by linarith [le_max_left (1 : ℝ) ((3 / ε) *
      (τ * bregmanDistDiv h π₀ (regOptPolicy P r hh hτ.le hγ₀ hγ₁)
          (optDiscountedVisitation P r hh hτ.le hγ₀ hγ₁ μ) / (1 - γ) +
        4 * (1 + τ * γ * simplexMirrorBound h) / (1 - γ) ^ 2))])

/-- Prescribed batch length $B_\epsilon$. -/
def epsBatchLength (P : S → A → PMF S) (π_b : S → PMF A) (hErg : IsErgodicBehavior P π_b)
    (h : (A → ℝ) → EReal) (τ γ ϑ m_b κ_b ε : ℝ) : ℕ :=
  max 1 ⌈Real.log (max 1 (12 * m_b * (1 + τ * γ * simplexMirrorBound h) /
      (ε * (1 - γ) ^ 3 * behaviorSigmaMin P π_b hErg * (κ_b - ϑ)))) /
    Real.log (1 / κ_b)⌉₊

lemma epsBatchLength_def (P : S → A → PMF S) (π_b : S → PMF A) (hErg : IsErgodicBehavior P π_b)
    (h : (A → ℝ) → EReal) (τ γ ϑ m_b κ_b ε : ℝ) :
    epsBatchLength P π_b hErg h τ γ ϑ m_b κ_b ε =
      max 1 ⌈Real.log (max 1 (12 * m_b * (1 + τ * γ * simplexMirrorBound h) /
          (ε * (1 - γ) ^ 3 * behaviorSigmaMin P π_b hErg * (κ_b - ϑ)))) /
        Real.log (1 / κ_b)⌉₊ := by
  unfold epsBatchLength; rfl

theorem one_le_epsBatchLength (P : S → A → PMF S) (π_b : S → PMF A) (hErg : IsErgodicBehavior P π_b)
    (h : (A → ℝ) → EReal) (τ γ ϑ m_b κ_b ε : ℝ) :
    1 ≤ epsBatchLength P π_b hErg h τ γ ϑ m_b κ_b ε := by
  rw [epsBatchLength_def]; exact le_max_left _ _

/-- Total number of observed Markov transitions $N_\epsilon := K_\epsilon B_\epsilon$. -/
def epsTotalSamples (P : S → A → PMF S) (π_b : S → PMF A) (hErg : IsErgodicBehavior P π_b)
    (r : S → A → ℝ) {h : (A → ℝ) → EReal} (hh : IsSimplexMirror h) (π₀ : S → PMF A)
    {lam τ γ α ϑ m_b κ_b ε : ℝ} (hτ : 0 ≤ τ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (μ : PMF S) : ℕ :=
  epsOuterIters P π_b hErg r hh π₀ (lam := lam) (α := α) (ε := ε) hτ hγ₀ hγ₁ μ *
    epsBatchLength P π_b hErg h τ γ ϑ m_b κ_b ε

lemma epsTotalSamples_def (P : S → A → PMF S) (π_b : S → PMF A) (hErg : IsErgodicBehavior P π_b)
    (r : S → A → ℝ) {h : (A → ℝ) → EReal} (hh : IsSimplexMirror h) (π₀ : S → PMF A)
    {lam τ γ α ϑ m_b κ_b ε : ℝ} (hτ : 0 ≤ τ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (μ : PMF S) :
    epsTotalSamples P π_b hErg r hh π₀ (lam := lam) (α := α) (ϑ := ϑ) (m_b := m_b) (κ_b := κ_b)
        (ε := ε) hτ hγ₀ hγ₁ μ =
      epsOuterIters P π_b hErg r hh π₀ (lam := lam) (α := α) (ε := ε) hτ hγ₀ hγ₁ μ *
        epsBatchLength P π_b hErg h τ γ ϑ m_b κ_b ε := by
  unfold epsTotalSamples; rfl

end Parameters

/-! ### 2. Three-Term Bounds, Stability, and Corollary 4.6 -/

section AccuracyCorollary

variable {S A : Type*} [Fintype S] [DecidableEq S] [Nonempty S] [Fintype A] [Nonempty A]

private lemma offPolicySetupBounds {P : S → A → PMF S} {π_b : S → PMF A}
    (hErg : IsErgodicBehavior P π_b) {h : (A → ℝ) → EReal} (hh : IsSimplexMirror h)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    0 < 1 - γ ∧ 1 - γ ≤ 1 ∧ 0 < behaviorSigmaMin P π_b hErg ∧
      behaviorSigmaMin P π_b hErg ≤ 1 ∧ 0 ≤ simplexMirrorBound h :=
  ⟨sub_pos.mpr hγ₁, by linarith, behaviorSigmaMin_pos P π_b hErg,
    behaviorSigmaMin_le_one P π_b hErg, hh.mirrorBound_nonneg⟩

private lemma log_one_add_ge_half {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) :
    x / 2 ≤ Real.log (1 + x) := by
  have hpos : (0 : ℝ) < 1 + x := by linarith
  have h1 := Real.one_sub_inv_le_log_of_pos hpos
  have h2 : x / 2 ≤ 1 - (1 + x)⁻¹ := by
    have h3 : 1 - (1 + x)⁻¹ = x / (1 + x) := by field_simp [hpos.ne']; ring
    rw [h3, div_le_div_iff₀ zero_lt_two hpos]
    nlinarith
  exact h2.trans h1

/-- Upper bound on $C_2$ in the proof of Corollary
. -/
theorem offPolicyC2_le {P : S → A → PMF S} {π_b : S → PMF A} (hErg : IsErgodicBehavior P π_b)
    {h : (A → ℝ) → EReal} (hh : IsSimplexMirror h) (π₀ : S → PMF A) {lam τ γ α : ℝ}
    (hlam : 0 < lam) (hτ : 0 < τ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hα₀ : 0 < α) (hα₁ : α ≤ 1) :
    offPolicyC2 P π_b hErg h π₀ lam τ γ α ≤
      4 * (1 + lam * τ * (1 + τ * simplexMirrorBound h)) *
        (1 + τ * γ * simplexMirrorBound h + τ * (1 - γ) * trajLipschitz h π₀ τ γ) *
        (9 * (1 + τ * γ * simplexMirrorBound h) + τ * (1 - γ) * trajLipschitz h π₀ τ γ) /
        (lam * α * (1 - γ) ^ 5 * behaviorSigmaMin P π_b hErg) := by
  set A_c := 1 + τ * γ * simplexMirrorBound h
  set R_c := τ * (1 - γ) * trajLipschitz h π₀ τ γ
  set G_c := (A_c + R_c) * (9 * A_c + R_c)
  set D_c := lam * α * (1 - γ) ^ 5 * behaviorSigmaMin P π_b hErg
  obtain ⟨h1γ, h1γ_le, hσ, hσ_le, hH⟩ := offPolicySetupBounds hErg hh hγ₀ hγ₁
  have hL := trajLipschitz_nonneg hh π₀ hτ hγ₁
  have hA : 1 ≤ A_c := by dsimp only [A_c]; nlinarith [mul_nonneg hτ.le (mul_nonneg hγ₀ hH)]
  have hR : 0 ≤ R_c := by dsimp only [R_c]; positivity
  have hG_ge_9A2 : 9 * A_c ^ 2 ≤ G_c := by dsimp only [G_c]; nlinarith
  have hG_ge_9 : 9 ≤ G_c := by nlinarith
  have hD_pos : 0 < D_c := by dsimp only [D_c]; positivity
  have ha_le : α * (1 - γ) * behaviorSigmaMin P π_b hErg ≤ 1 := by
    have h1 : α * (1 - γ) ≤ 1 := by nlinarith
    nlinarith
  have ht1 : 4 * τ * (1 + τ * simplexMirrorBound h) / (1 - γ) ^ 2 ≤
      4 * lam * τ * (1 + τ * simplexMirrorBound h) * G_c / D_c := by
    rw [div_le_div_iff₀ (by positivity) hD_pos]
    have hpow : (1 - γ) ^ 5 = (1 - γ) ^ 2 * (1 - γ) ^ 3 := by ring
    have h1γ2_le : (1 - γ) ^ 2 ≤ 1 := by nlinarith
    have hfac : α * (1 - γ) ^ 3 * behaviorSigmaMin P π_b hErg ≤ 1 := by
      have : α * (1 - γ) ^ 3 * behaviorSigmaMin P π_b hErg =
          (α * (1 - γ) * behaviorSigmaMin P π_b hErg) * (1 - γ) ^ 2 := by ring
      rw [this]; nlinarith
    have hpos : 0 ≤ 4 * lam * τ * (1 + τ * simplexMirrorBound h) * (1 - γ) ^ 2 := by positivity
    have hcmp : α * (1 - γ) ^ 3 * behaviorSigmaMin P π_b hErg ≤ G_c := by linarith
    calc 4 * τ * (1 + τ * simplexMirrorBound h) * D_c
        = (4 * lam * τ * (1 + τ * simplexMirrorBound h) * (1 - γ) ^ 2) *
            (α * (1 - γ) ^ 3 * behaviorSigmaMin P π_b hErg) := by dsimp only [D_c]; ring
      _ ≤ (4 * lam * τ * (1 + τ * simplexMirrorBound h) * (1 - γ) ^ 2) * G_c :=
            mul_le_mul_of_nonneg_left hcmp hpos
      _ = 4 * lam * τ * (1 + τ * simplexMirrorBound h) * G_c * (1 - γ) ^ 2 := by ring
  have ht2 : 2 * A_c ^ 2 / (lam * (1 - γ) ^ 4) ≤ G_c / D_c := by
    rw [div_le_div_iff₀ (by positivity) hD_pos]
    have h1 : 2 * A_c ^ 2 * (α * (1 - γ) * behaviorSigmaMin P π_b hErg) ≤ G_c := by nlinarith
    have hpos : 0 ≤ lam * (1 - γ) ^ 4 := by positivity
    calc 2 * A_c ^ 2 * D_c
        = (lam * (1 - γ) ^ 4) * (2 * A_c ^ 2 * (α * (1 - γ) * behaviorSigmaMin P π_b hErg)) := by
            dsimp only [D_c]; ring
      _ ≤ (lam * (1 - γ) ^ 4) * G_c := mul_le_mul_of_nonneg_left h1 hpos
      _ = G_c * (lam * (1 - γ) ^ 4) := by ring
  have ht3 : 2 * A_c * (A_c + R_c) / (lam * α * (1 - γ) ^ 4 * behaviorSigmaMin P π_b hErg) ≤
      G_c / D_c := by
    rw [div_le_div_iff₀ (by positivity) hD_pos]
    have h1 : 2 * A_c * (A_c + R_c) * (1 - γ) ≤ G_c := by
      have : 2 * A_c * (A_c + R_c) ≤ G_c := by dsimp only [G_c]; nlinarith
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * A_c) (by linarith : (0 : ℝ) ≤ A_c + R_c)]
    have hpos : 0 ≤ lam * α * (1 - γ) ^ 4 * behaviorSigmaMin P π_b hErg := by positivity
    calc 2 * A_c * (A_c + R_c) * D_c
        = (lam * α * (1 - γ) ^ 4 * behaviorSigmaMin P π_b hErg) *
            (2 * A_c * (A_c + R_c) * (1 - γ)) := by dsimp only [D_c]; ring
      _ ≤ (lam * α * (1 - γ) ^ 4 * behaviorSigmaMin P π_b hErg) * G_c :=
            mul_le_mul_of_nonneg_left h1 hpos
      _ = G_c * (lam * α * (1 - γ) ^ 4 * behaviorSigmaMin P π_b hErg) := by ring
  have ht4 : 2 * γ * G_c / D_c ≤ 2 * G_c / D_c :=
    div_le_div_of_nonneg_right (by nlinarith) hD_pos.le
  rw [offPolicyC2_def]
  have hsum :
      4 * lam * τ * (1 + τ * simplexMirrorBound h) * G_c / D_c + G_c / D_c + G_c / D_c +
        2 * G_c / D_c =
      4 * (1 + lam * τ * (1 + τ * simplexMirrorBound h)) * (A_c + R_c) * (9 * A_c + R_c) / D_c := by
    dsimp only [G_c]; ring
  have hcomb :
      4 * τ * (1 + τ * simplexMirrorBound h) / (1 - γ) ^ 2 +
        2 * A_c ^ 2 / (lam * (1 - γ) ^ 4) +
        2 * A_c * (A_c + R_c) / (lam * α * (1 - γ) ^ 4 * behaviorSigmaMin P π_b hErg) +
        2 * γ * G_c / D_c ≤
      4 * (1 + lam * τ * (1 + τ * simplexMirrorBound h)) * (A_c + R_c) * (9 * A_c + R_c) / D_c := by
    linarith [ht1, ht2, ht3, ht4, hsum]
  simpa only [A_c, R_c, G_c, D_c, mul_assoc] using hcomb

/-- Constant-stepsize bias term $C_2 \eta_\epsilon \le \epsilon / 3$. -/
theorem offPolicyC2_mul_epsStepsize_le {P : S → A → PMF S} {π_b : S → PMF A}
    (hErg : IsErgodicBehavior P π_b) {h : (A → ℝ) → EReal} (hh : IsSimplexMirror h)
    (π₀ : S → PMF A) {lam τ γ α ε : ℝ} (hlam : 0 < lam) (hτ : 0 < τ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hε₀ : 0 < ε) :
    offPolicyC2 P π_b hErg h π₀ lam τ γ α * epsStepsize P π_b hErg h π₀ lam τ γ α ε ≤ ε / 3 := by
  have hη := epsStepsize_pos hErg hh π₀ hlam hτ hγ₀ hγ₁ hα₀ hε₀
  have hC2 := offPolicyC2_le hErg hh π₀ hlam hτ hγ₀ hγ₁ hα₀ hα₁
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hσ := behaviorSigmaMin_pos P π_b hErg
  have hH := hh.mirrorBound_nonneg
  have hL := trajLipschitz_nonneg hh π₀ hτ hγ₁
  have hden1 : 0 < 1 + lam * τ * (1 + τ * simplexMirrorBound h) := by positivity
  have hden2 : 0 < 1 + τ * γ * simplexMirrorBound h + τ * (1 - γ) * trajLipschitz h π₀ τ γ := by
    positivity
  have hden3 : 0 < 9 * (1 + τ * γ * simplexMirrorBound h) +
      τ * (1 - γ) * trajLipschitz h π₀ τ γ := by positivity
  calc offPolicyC2 P π_b hErg h π₀ lam τ γ α * epsStepsize P π_b hErg h π₀ lam τ γ α ε
      ≤ (4 * (1 + lam * τ * (1 + τ * simplexMirrorBound h)) *
            (1 + τ * γ * simplexMirrorBound h + τ * (1 - γ) * trajLipschitz h π₀ τ γ) *
            (9 * (1 + τ * γ * simplexMirrorBound h) + τ * (1 - γ) * trajLipschitz h π₀ τ γ) /
            (lam * α * (1 - γ) ^ 5 * behaviorSigmaMin P π_b hErg)) *
          epsStepsize P π_b hErg h π₀ lam τ γ α ε := mul_le_mul_of_nonneg_right hC2 hη.le
    _ = ε / 3 := by
        rw [epsStepsize_def]
        field_simp [hlam.ne', hα₀.ne', h1γ.ne', hσ.ne', hden1.ne', hden2.ne', hden3.ne']
        ring

/-- Stability check: $\eta_\epsilon \tau (2 - a) / a < 1$, whence $\eta_\epsilon$ satisfies the
stepsize condition of Theorem  and
$\eta_\epsilon \tau < 1$. -/
theorem epsStepsize_le_stability {P : S → A → PMF S} {π_b : S → PMF A}
    (hErg : IsErgodicBehavior P π_b) {h : (A → ℝ) → EReal} (hh : IsSimplexMirror h)
    (π₀ : S → PMF A) {lam τ γ α ε : ℝ} (hlam : 0 < lam) (hτ : 0 < τ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) :
    epsStepsize P π_b hErg h π₀ lam τ γ α ε <
      α * (1 - γ) * behaviorSigmaMin P π_b hErg /
        (τ * (2 - α * (1 - γ) * behaviorSigmaMin P π_b hErg)) := by
  set a := α * (1 - γ) * behaviorSigmaMin P π_b hErg
  set A_c := 1 + τ * γ * simplexMirrorBound h
  set R_c := τ * (1 - γ) * trajLipschitz h π₀ τ γ
  set G_c := (A_c + R_c) * (9 * A_c + R_c)
  obtain ⟨h1γ, h1γ_le, hσ, hσ_le, hH⟩ := offPolicySetupBounds hErg hh hγ₀ hγ₁
  have hL := trajLipschitz_nonneg hh π₀ hτ hγ₁
  have ha_pos : 0 < a := by dsimp only [a]; positivity
  have ha_le : a ≤ 1 := by
    have h1 : α * (1 - γ) ≤ 1 := by nlinarith
    dsimp only [a]; nlinarith
  have h2a_pos : 0 < 2 - a := by linarith
  have hA : 1 ≤ A_c := by dsimp only [A_c]; nlinarith [mul_nonneg hτ.le (mul_nonneg hγ₀ hH)]
  have hR : 0 ≤ R_c := by dsimp only [R_c]; positivity
  have hG_ge_9 : 9 ≤ G_c := by dsimp only [G_c]; nlinarith
  have hden_pos : 0 < 12 * (1 + lam * τ * (1 + τ * simplexMirrorBound h)) * G_c := by
    have : 0 < 1 + lam * τ * (1 + τ * simplexMirrorBound h) := by positivity
    positivity
  rw [epsStepsize_def]
  change ε * lam * α * (1 - γ) ^ 5 * behaviorSigmaMin P π_b hErg /
      (12 * (1 + lam * τ * (1 + τ * simplexMirrorBound h)) * (A_c + R_c) * (9 * A_c + R_c)) <
    a / (τ * (2 - a))
  rw [mul_assoc (12 * (1 + lam * τ * (1 + τ * simplexMirrorBound h))) (A_c + R_c) (9 * A_c + R_c)]
  change ε * lam * α * (1 - γ) ^ 5 * behaviorSigmaMin P π_b hErg /
      (12 * (1 + lam * τ * (1 + τ * simplexMirrorBound h)) * G_c) < a / (τ * (2 - a))
  rw [div_lt_div_iff₀ hden_pos (mul_pos hτ h2a_pos)]
  have h1γ4_le : (1 - γ) ^ 4 ≤ 1 := pow_le_one₀ h1γ.le h1γ_le
  have hε_fac : ε * (1 - γ) ^ 4 * (2 - a) < 2 := by
    have h1 : ε * (1 - γ) ^ 4 ≤ 1 := by nlinarith [pow_nonneg h1γ.le 4]
    nlinarith
  have hlt : 2 * lam * τ < 12 * (1 + lam * τ * (1 + τ * simplexMirrorBound h)) * G_c := by
    have h1 : lam * τ ≤ lam * τ * (1 + τ * simplexMirrorBound h) := by
      nlinarith [mul_pos hlam hτ, mul_nonneg hτ.le hH]
    nlinarith [mul_pos hlam hτ]
  have hleft : ε * lam * α * (1 - γ) ^ 5 * behaviorSigmaMin P π_b hErg * (τ * (2 - a)) =
      a * ((ε * (1 - γ) ^ 4 * (2 - a)) * (lam * τ)) := by dsimp only [a]; ring
  rw [hleft]
  exact mul_lt_mul_of_pos_left (by nlinarith [mul_pos hlam hτ]) ha_pos

theorem epsStepsize_mul_tau_lt_one {P : S → A → PMF S} {π_b : S → PMF A}
    (hErg : IsErgodicBehavior P π_b) {h : (A → ℝ) → EReal} (hh : IsSimplexMirror h)
    (π₀ : S → PMF A) {lam τ γ α ε : ℝ} (hlam : 0 < lam) (hτ : 0 < τ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) :
    epsStepsize P π_b hErg h π₀ lam τ γ α ε * τ < 1 := by
  have hstab := epsStepsize_le_stability hErg hh π₀ hlam hτ hγ₀ hγ₁ hα₀ hα₁ hε₀ hε₁
  set a := α * (1 - γ) * behaviorSigmaMin P π_b hErg
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hσ := behaviorSigmaMin_pos P π_b hErg
  have hσ_le : behaviorSigmaMin P π_b hErg ≤ 1 := behaviorSigmaMin_le_one P π_b hErg
  have ha_le : a ≤ 1 := by
    have h1 : α * (1 - γ) ≤ 1 := by nlinarith
    dsimp only [a]; nlinarith
  have h2a_pos : 0 < 2 - a := by linarith
  have hmul : epsStepsize P π_b hErg h π₀ lam τ γ α ε * τ < a / (2 - a) := by
    have h := (lt_div_iff₀ (mul_pos hτ h2a_pos)).mp hstab
    rw [lt_div_iff₀ h2a_pos]; linarith
  have hle1 : a / (2 - a) ≤ 1 := (div_le_one h2a_pos).mpr (by linarith)
  exact hmul.trans_le hle1

/-- Lower bound $(1 + \eta_\epsilon \tau)^{K_\epsilon} - 1 \ge \max\{1, \frac{3}{\epsilon}
[\frac{\tau D_{\pi_0}^{\pi_\tau^*}(d_\mu^*)}{1 - \gamma} + \frac{4 (1 + \tau \gamma H_h)}
{(1 - \gamma)^2}]\}$. -/
theorem inv_pmdContraction_pow_epsOuterIters_sub_one_ge {P : S → A → PMF S} {π_b : S → PMF A}
    (hErg : IsErgodicBehavior P π_b) (r : S → A → ℝ) {h : (A → ℝ) → EReal} (hh : IsSimplexMirror h)
    (π₀ : S → PMF A) {lam τ γ α ε : ℝ} (hlam : 0 < lam) (hτ : 0 < τ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) (μ : PMF S) :
    max 1 ((3 / ε) *
        (τ * bregmanDistDiv h π₀ (regOptPolicy P r hh hτ.le hγ₀ hγ₁)
            (optDiscountedVisitation P r hh hτ.le hγ₀ hγ₁ μ) / (1 - γ) +
          4 * (1 + τ * γ * simplexMirrorBound h) / (1 - γ) ^ 2)) ≤
      (pmdContraction (epsStepsize P π_b hErg h π₀ lam τ γ α ε) τ)⁻¹ ^
        epsOuterIters P π_b hErg r hh π₀ (lam := lam) (α := α) (ε := ε) hτ.le hγ₀ hγ₁ μ - 1 := by
  set η := epsStepsize P π_b hErg h π₀ lam τ γ α ε
  set K := epsOuterIters P π_b hErg r hh π₀ (lam := lam) (α := α) (ε := ε) hτ.le hγ₀ hγ₁ μ
  set M := max (1 : ℝ) ((3 / ε) *
    (τ * bregmanDistDiv h π₀ (regOptPolicy P r hh hτ.le hγ₀ hγ₁)
        (optDiscountedVisitation P r hh hτ.le hγ₀ hγ₁ μ) / (1 - γ) +
      4 * (1 + τ * γ * simplexMirrorBound h) / (1 - γ) ^ 2))
  have hη : 0 < η := epsStepsize_pos hErg hh π₀ hlam hτ hγ₀ hγ₁ hα₀ hε₀
  have hητ_lt : η * τ < 1 := epsStepsize_mul_tau_lt_one hErg hh π₀ hlam hτ hγ₀ hγ₁ hα₀ hα₁ hε₀ hε₁
  have hητ_pos : 0 < η * τ := mul_pos hη hτ
  have hlog_ge : η * τ / 2 ≤ Real.log (1 + η * τ) := log_one_add_ge_half hητ_pos.le hητ_lt.le
  have hM_ge_one : 1 ≤ M := le_max_left _ _
  have hlogM_pos : 0 < Real.log (1 + M) := Real.log_pos (by linarith)
  have hK_ge : (2 / (η * τ)) * Real.log (1 + M) ≤ (K : ℝ) := by
    dsimp only [K]; rw [epsOuterIters_def]; exact Nat.le_ceil _
  have hmul : Real.log (1 + M) ≤ (K : ℝ) * Real.log (1 + η * τ) := by
    calc Real.log (1 + M)
        = ((2 / (η * τ)) * Real.log (1 + M)) * (η * τ / 2) := by
            field_simp [hητ_pos.ne']
      _ ≤ (K : ℝ) * Real.log (1 + η * τ) :=
            mul_le_mul hK_ge hlog_ge (by positivity) (Nat.cast_nonneg K)
  have hexp := Real.exp_le_exp.mpr hmul
  rw [Real.exp_log (by linarith : 0 < 1 + M), Real.exp_nat_mul,
    Real.exp_log (by linarith : 0 < 1 + η * τ)] at hexp
  rw [inv_pmdContraction]; linarith

/-- The prescribed outer iteration count satisfies $K_\epsilon \ge \lceil \log 2 /
\log(\rho_\epsilon^{-1}) \rceil$. -/
theorem ceil_log_two_le_epsOuterIters {P : S → A → PMF S} {π_b : S → PMF A}
    (hErg : IsErgodicBehavior P π_b) (r : S → A → ℝ) {h : (A → ℝ) → EReal} (hh : IsSimplexMirror h)
    (π₀ : S → PMF A) {lam τ γ α ε : ℝ} (hlam : 0 < lam) (hτ : 0 < τ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) (μ : PMF S) :
    ⌈Real.log 2 / Real.log (pmdContraction (epsStepsize P π_b hErg h π₀ lam τ γ α ε) τ)⁻¹⌉₊ ≤
      epsOuterIters P π_b hErg r hh π₀ (lam := lam) (α := α) (ε := ε) hτ.le hγ₀ hγ₁ μ := by
  set η := epsStepsize P π_b hErg h π₀ lam τ γ α ε
  set K := epsOuterIters P π_b hErg r hh π₀ (lam := lam) (α := α) (ε := ε) hτ.le hγ₀ hγ₁ μ
  have hη : 0 < η := epsStepsize_pos hErg hh π₀ hlam hτ hγ₀ hγ₁ hα₀ hε₀
  have hrInv_gt : 1 < (pmdContraction η τ)⁻¹ := by rw [inv_pmdContraction]; nlinarith
  have hlog_pos : 0 < Real.log (pmdContraction η τ)⁻¹ := Real.log_pos hrInv_gt
  have hge2 : 2 ≤ (pmdContraction η τ)⁻¹ ^ K := by
    have hge := inv_pmdContraction_pow_epsOuterIters_sub_one_ge hErg r hh π₀ hlam hτ hγ₀ hγ₁ hα₀
      hα₁ hε₀ hε₁ μ
    linarith [le_max_left (1 : ℝ) ((3 / ε) *
      (τ * bregmanDistDiv h π₀ (regOptPolicy P r hh hτ.le hγ₀ hγ₁)
          (optDiscountedVisitation P r hh hτ.le hγ₀ hγ₁ μ) / (1 - γ) +
        4 * (1 + τ * γ * simplexMirrorBound h) / (1 - γ) ^ 2))]
  have hlog2 := Real.log_le_log zero_lt_two hge2
  rw [Real.log_pow] at hlog2
  exact Nat.ceil_le.mpr ((div_le_iff₀ hlog_pos).mpr hlog2)

/-- Optimization error term $C_1 / (\rho_\epsilon^{-K_\epsilon} - 1) \le \epsilon / 3$. -/
theorem offPolicyC1_div_le {P : S → A → PMF S} {π_b : S → PMF A} (hErg : IsErgodicBehavior P π_b)
    (r : S → A → ℝ) {h : (A → ℝ) → EReal} (hh : IsSimplexMirror h) {π₀ : S → PMF A}
    (hπ₀ : IsPolicyInteriorDom h π₀) {lam τ γ α ε : ℝ} (hlam : 0 < lam) (hτ : 0 < τ)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hε₀ : 0 < ε) (hε₁ : ε ≤ 1)
    (μ : PMF S) :
    offPolicyC1 P π_b hErg r hh π₀ hτ.le hγ₀ hγ₁ (epsStepsize P π_b hErg h π₀ lam τ γ α ε) α μ /
        ((pmdContraction (epsStepsize P π_b hErg h π₀ lam τ γ α ε) τ)⁻¹ ^
          epsOuterIters P π_b hErg r hh π₀ (lam := lam) (α := α) (ε := ε) hτ.le hγ₀ hγ₁ μ - 1) ≤
      ε / 3 := by
  set η := epsStepsize P π_b hErg h π₀ lam τ γ α ε
  set K := epsOuterIters P π_b hErg r hh π₀ (lam := lam) (α := α) (ε := ε) hτ.le hγ₀ hγ₁ μ
  set a := α * (1 - γ) * behaviorSigmaMin P π_b hErg
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hσ := behaviorSigmaMin_pos P π_b hErg
  have hσ_le : behaviorSigmaMin P π_b hErg ≤ 1 := behaviorSigmaMin_le_one P π_b hErg
  have hH := hh.mirrorBound_nonneg
  have hη : 0 < η := epsStepsize_pos hErg hh π₀ hlam hτ hγ₀ hγ₁ hα₀ hε₀
  have ha_pos : 0 < a := by dsimp only [a]; positivity
  have ha_le : a ≤ 1 := by
    have h1 : α * (1 - γ) ≤ 1 := by nlinarith
    dsimp only [a]; nlinarith
  have h2a_ge : 1 ≤ 2 - a := by linarith
  have hητ_le_a : η * τ ≤ a := by
    have hstab := epsStepsize_le_stability hErg hh π₀ hlam hτ hγ₀ hγ₁ hα₀ hα₁ hε₀ hε₁
    have h1 : η * τ * (2 - a) < a := by
      have h := (lt_div_iff₀ (mul_pos hτ (by linarith : 0 < 2 - a))).mp hstab
      linarith
    nlinarith [mul_pos hη hτ]
  have hC1_le : offPolicyC1 P π_b hErg r hh π₀ hτ.le hγ₀ hγ₁ η α μ ≤
      τ * bregmanDistDiv h π₀ (regOptPolicy P r hh hτ.le hγ₀ hγ₁)
          (optDiscountedVisitation P r hh hτ.le hγ₀ hγ₁ μ) / (1 - γ) +
        4 * (1 + τ * γ * simplexMirrorBound h) / (1 - γ) ^ 2 := by
    rw [offPolicyC1_def]
    refine add_le_add le_rfl ?_
    have heq : 4 * η * τ * (1 + τ * γ * simplexMirrorBound h) /
        (α * (1 - γ) ^ 3 * behaviorSigmaMin P π_b hErg) =
        (η * τ / a) * (4 * (1 + τ * γ * simplexMirrorBound h) / (1 - γ) ^ 2) := by
      dsimp only [a]; field_simp [hα₀.ne', h1γ.ne', hσ.ne']
    rw [heq]
    have hfrac : η * τ / a ≤ 1 := (div_le_one ha_pos).mpr hητ_le_a
    have hpos : 0 ≤ 4 * (1 + τ * γ * simplexMirrorBound h) / (1 - γ) ^ 2 := by positivity
    nlinarith
  have hpow_ge := inv_pmdContraction_pow_epsOuterIters_sub_one_ge hErg r hh π₀ hlam hτ hγ₀ hγ₁
    hα₀ hα₁ hε₀ hε₁ μ
  have hden_pos : 0 < (pmdContraction η τ)⁻¹ ^ K - 1 := by
    have h1 := (le_max_left (1 : ℝ) _).trans hpow_ge; linarith
  have h3C1 : (3 / ε) * offPolicyC1 P π_b hErg r hh π₀ hτ.le hγ₀ hγ₁ η α μ ≤
      (pmdContraction η τ)⁻¹ ^ K - 1 := by
    calc (3 / ε) * offPolicyC1 P π_b hErg r hh π₀ hτ.le hγ₀ hγ₁ η α μ
        ≤ (3 / ε) * (τ * bregmanDistDiv h π₀ (regOptPolicy P r hh hτ.le hγ₀ hγ₁)
              (optDiscountedVisitation P r hh hτ.le hγ₀ hγ₁ μ) / (1 - γ) +
            4 * (1 + τ * γ * simplexMirrorBound h) / (1 - γ) ^ 2) :=
          mul_le_mul_of_nonneg_left hC1_le (by positivity)
      _ ≤ (pmdContraction η τ)⁻¹ ^ K - 1 := (le_max_right _ _).trans hpow_ge
  have hC1_nonneg : 0 ≤ offPolicyC1 P π_b hErg r hh π₀ hτ.le hγ₀ hγ₁ η α μ := by
    rw [offPolicyC1_def]
    have hD := bregmanDistDiv_nonneg hh hπ₀ (regOptPolicy P r hh hτ.le hγ₀ hγ₁)
      (optDiscountedVisitation P r hh hτ.le hγ₀ hγ₁ μ)
    positivity
  rw [div_le_div_iff₀ hden_pos (by norm_num : (0 : ℝ) < 3)]
  have h3 : 3 * offPolicyC1 P π_b hErg r hh π₀ hτ.le hγ₀ hγ₁ η α μ ≤
      ε * ((pmdContraction η τ)⁻¹ ^ K - 1) := by
    have h := mul_le_mul_of_nonneg_left h3C1 hε₀.le
    rw [← mul_assoc, mul_div_cancel₀ _ hε₀.ne'] at h
    exact h
  linarith

/-- Mixing error term $C_3 \kappa_b^{B_\epsilon} / (\kappa_b - \vartheta) \le \epsilon / 3$. -/
theorem offPolicyC3_mul_le {P : S → A → PMF S} {π_b : S → PMF A} (hErg : IsErgodicBehavior P π_b)
    {h : (A → ℝ) → EReal} (hh : IsSimplexMirror h) {τ γ ϑ m_b κ_b ε : ℝ} (hτ : 0 ≤ τ)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hϑ : 0 ≤ ϑ) (hϑκ : ϑ < κ_b) (hm_b : 0 < m_b) (hκ₁ : κ_b < 1)
    (hε₀ : 0 < ε) :
    offPolicyC3 P π_b hErg h τ γ m_b *
        (κ_b ^ epsBatchLength P π_b hErg h τ γ ϑ m_b κ_b ε / (κ_b - ϑ)) ≤ ε / 3 := by
  set B := epsBatchLength P π_b hErg h τ γ ϑ m_b κ_b ε
  set Q := 12 * m_b * (1 + τ * γ * simplexMirrorBound h) /
    (ε * (1 - γ) ^ 3 * behaviorSigmaMin P π_b hErg * (κ_b - ϑ))
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hσ := behaviorSigmaMin_pos P π_b hErg
  have hH := hh.mirrorBound_nonneg
  have hκ₀ : 0 < κ_b := lt_of_le_of_lt hϑ hϑκ
  have hdiff : 0 < κ_b - ϑ := sub_pos.mpr hϑκ
  have hinv_gt : 1 < 1 / κ_b := (one_lt_div hκ₀).mpr hκ₁
  have hlog_pos : 0 < Real.log (1 / κ_b) := Real.log_pos hinv_gt
  have hB_ge : Real.log (max 1 Q) / Real.log (1 / κ_b) ≤ (B : ℝ) := by
    have h1 : ⌈Real.log (max 1 Q) / Real.log (1 / κ_b)⌉₊ ≤ B := by
      dsimp only [B]; rw [epsBatchLength_def]; exact le_max_right _ _
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr h1)
  have hlog_le : Real.log (max 1 Q) ≤ (B : ℝ) * Real.log (1 / κ_b) :=
    (div_le_iff₀ hlog_pos).mp hB_ge
  have hexp := Real.exp_le_exp.mpr hlog_le
  rw [Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _)), Real.exp_nat_mul,
    Real.exp_log (by positivity : (0 : ℝ) < 1 / κ_b), one_div, inv_pow] at hexp
  have hQ_le : Q ≤ (κ_b ^ B)⁻¹ := (le_max_right _ _).trans hexp
  have hQ_pos : 0 < Q := by dsimp only [Q]; positivity
  have hpow_le : κ_b ^ B ≤ Q⁻¹ := by
    have h := inv_anti₀ hQ_pos hQ_le
    rwa [inv_inv] at h
  rw [offPolicyC3_def]
  have hC3_nonneg : 0 ≤ 4 * m_b * (1 + τ * γ * simplexMirrorBound h) /
      ((1 - γ) ^ 3 * behaviorSigmaMin P π_b hErg) := by positivity
  calc 4 * m_b * (1 + τ * γ * simplexMirrorBound h) / ((1 - γ) ^ 3 * behaviorSigmaMin P π_b hErg) *
          (κ_b ^ B / (κ_b - ϑ))
      ≤ 4 * m_b * (1 + τ * γ * simplexMirrorBound h) /
            ((1 - γ) ^ 3 * behaviorSigmaMin P π_b hErg) * (Q⁻¹ / (κ_b - ϑ)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hpow_le hdiff.le) hC3_nonneg
    _ = ε / 3 := by
        dsimp only [Q]
        have hA_pos : 0 < 1 + τ * γ * simplexMirrorBound h := by positivity
        field_simp [h1γ.ne', hσ.ne', hdiff.ne', hm_b.ne', hA_pos.ne', hε₀.ne']
        ring

/-- **$\epsilon$-accuracy guarantee**:
Under the conditions of Theorem , for any
$0 < \epsilon \le 1$, choosing $\eta = \eta_\epsilon$, $K = K_\epsilon$, and $B = B_\epsilon$
ensures $\mathbb{E}[V_\tau^*(\mu) - V_\tau^{\pi_{\widehat{K_\epsilon}}}(\mu)] \le \epsilon$. -/
theorem offPolicy_eps_value_gap_le {P : S → A → PMF S} {π_b : S → PMF A}
    (hErg : IsErgodicBehavior P π_b) (s₀ : S) {r : S → A → ℝ} (hr : IsNormalizedReward r)
    {h : (A → ℝ) → EReal} (hh : IsSimplexMirror h) {lam : ℝ}
    (hsc : IsSimplexStrongConvex h lam) {π₀ : S → PMF A} (hπ₀ : IsPolicyInteriorDom h π₀)
    {τ γ α ϑ m_b κ_b ε : ℝ} (hτ : 0 < τ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hα₀ : 0 < α)
    (hα₁ : α ≤ 1) (hϑ : 0 ≤ ϑ) (hϑκ : ϑ < κ_b) (hm_b : 0 < m_b) (hκ₁ : κ_b < 1)
    (hmix : ∀ (t : ℕ) (s : S), tvDistVec (fun s' ↦ (stateTransitionMatrix P π_b ^ t) s s')
      (behaviorStatState P π_b hErg) ≤ m_b * κ_b ^ t)
    (μ : PMF S) (hε₀ : 0 < ε) (hε₁ : ε ≤ 1)
    (hη : 0 < epsStepsize P π_b hErg h π₀ lam τ γ α ε :=
      epsStepsize_pos hErg hh π₀ (isSimplexStrongConvex_iff.mp hsc).1 hτ hγ₀ hγ₁ hα₀ hε₀)
    (hK : 0 < epsOuterIters P π_b hErg r hh π₀ (lam := lam) (α := α) (ε := ε) hτ.le hγ₀ hγ₁ μ :=
      epsOuterIters_pos hErg r hh π₀ (isSimplexStrongConvex_iff.mp hsc).1 hτ hγ₀ hγ₁ hα₀ hε₀ μ) :
    ∫ p : BehaviorPath A S × Fin (epsOuterIters P π_b hErg r hh π₀
          (lam := lam) (α := α) (ε := ε) hτ.le hγ₀ hγ₁ μ),
        (regPolicyDistValue P r h τ hγ₀ hγ₁ (regOptPolicy P r hh hτ.le hγ₀ hγ₁) μ -
          regPolicyDistValue P r h τ hγ₀ hγ₁
            (stochPolicy P r h hh τ γ hτ.le π₀ (epsStepsize P π_b hErg h π₀ lam τ γ α ε) hη
              (fun _ ↦ epsBatchLength P π_b hErg h τ γ ϑ m_b κ_b ε)
              (expBatchWeights ϑ (epsBatchLength P π_b hErg h τ γ ϑ m_b κ_b ε)) α
              p.2.1 p.1) μ)
        ∂(offPolicyProdMeasure P π_b s₀
          (epsOuterIters P π_b hErg r hh π₀ (lam := lam) (α := α) (ε := ε) hτ.le hγ₀ hγ₁ μ)
          hK hη hτ) ≤ ε := by
  have hlam : 0 < lam := (isSimplexStrongConvex_iff.mp hsc).1
  have hmain := offPolicy_expected_value_gap_le hErg s₀ hr hh hsc hπ₀ hτ hγ₀ hγ₁ hη hα₀ hα₁
    hϑ hϑκ (one_le_epsBatchLength P π_b hErg h τ γ ϑ m_b κ_b ε) hmix
    (epsStepsize_le_stability hErg hh π₀ hlam hτ hγ₀ hγ₁ hα₀ hα₁ hε₀ hε₁).le μ
    (ceil_log_two_le_epsOuterIters hErg r hh π₀ hlam hτ hγ₀ hγ₁ hα₀ hα₁ hε₀ hε₁ μ) hK
  have h1 := offPolicyC1_div_le hErg r hh hπ₀ hlam hτ hγ₀ hγ₁ hα₀ hα₁ hε₀ hε₁ μ
  have h2 := offPolicyC2_mul_epsStepsize_le hErg hh π₀ hlam hτ hγ₀ hγ₁ hα₀ hα₁ hε₀
  have h3 := offPolicyC3_mul_le hErg hh hτ.le hγ₀ hγ₁ hϑ hϑκ hm_b hκ₁ hε₀
  linarith

end AccuracyCorollary

/-! ### 3. Explicit Quantitative Sample Complexity Bound -/

section SampleComplexity

section VertexBregman

variable {S A : Type*} [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]

/-- Maximum vertex Bregman divergence $\max_{s \in \mathcal{S}, a \in \mathcal{A}}
D_h(e_a \| \pi_0(\cdot \mid s))$ appearing in Corollary
. -/
def initVertexBregmanMax (h : (A → ℝ) → EReal) (π₀ : S → PMF A) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun sa : S × A ↦
    bregmanDivergence (fun z ↦ (h z).toReal) (simplexUnitVec sa.2) (π₀ sa.1).toProbDist

lemma initVertexBregmanMax_def (h : (A → ℝ) → EReal) (π₀ : S → PMF A) :
    initVertexBregmanMax h π₀ = Finset.univ.sup' Finset.univ_nonempty fun sa : S × A ↦
      bregmanDivergence (fun z ↦ (h z).toReal) (simplexUnitVec sa.2) (π₀ sa.1).toProbDist := by
  unfold initVertexBregmanMax; rfl

theorem initVertexBregmanMax_nonneg {h : (A → ℝ) → EReal} (hh : IsSimplexMirror h)
    {π₀ : S → PMF A} (hπ₀ : IsPolicyInteriorDom h π₀) : 0 ≤ initVertexBregmanMax h π₀ := by
  obtain ⟨s₀⟩ := ‹Nonempty S›
  obtain ⟨a₀⟩ := ‹Nonempty A›
  rw [initVertexBregmanMax_def]
  exact (hh.bregmanDivergence_nonneg (hh.mem_effDom_of_isProbDist (isProbDist_simplexUnitVec a₀))
    (isPolicyInteriorDom_iff.mp hπ₀ s₀)).trans
    (Finset.le_sup' (fun sa : S × A ↦ bregmanDivergence (fun z ↦ (h z).toReal)
      (simplexUnitVec sa.2) (π₀ sa.1).toProbDist) (Finset.mem_univ (s₀, a₀)))

/-- Convexity bound: for any policy $\pi$ and state distribution $d$,
$D_{\pi_0}^{\pi}(d) \le \max_{s, a} D_h(e_a \| \pi_0(\cdot \mid s))$. -/
theorem bregmanDistDiv_le_initVertexBregmanMax {h : (A → ℝ) → EReal} (hh : IsSimplexMirror h)
    (π₀ π : S → PMF A) (d : PMF S) :
    bregmanDistDiv h π₀ π d ≤ initVertexBregmanMax h π₀ := by
  set hReal : (A → ℝ) → ℝ := fun z ↦ (h z).toReal
  have hstate (s : S) : bregmanDivergence hReal (π s).toProbDist (π₀ s).toProbDist ≤
      initVertexBregmanMax h π₀ := by
    set p := (π s).toProbDist
    set q := (π₀ s).toProbDist
    have hp : IsProbDist p := (π s).isProbDist_toProbDist
    have hconv := hh.convexOn_toReal.map_sum_le (fun a _ ↦ hp.nonneg a) hp.sum_eq_one
      (fun a _ ↦ hh.mem_effDom_of_isProbDist (isProbDist_simplexUnitVec a))
    rw [sum_smul_simplexUnitVec p] at hconv
    have hq_sum : hReal q = ∑ a : A, p a * hReal q := by
      rw [← Finset.sum_mul, hp.sum_eq_one, one_mul]
    have hlin : fderiv ℝ hReal q (p - q) =
        ∑ a : A, p a * fderiv ℝ hReal q (simplexUnitVec a - q) := by
      have hdecomp : p - q = ∑ a : A, p a • (simplexUnitVec a - q) := by
        simp_rw [smul_sub, Finset.sum_sub_distrib, sum_smul_simplexUnitVec, ← Finset.sum_smul,
          hp.sum_eq_one, one_smul]
      rw [hdecomp, map_sum]
      exact Finset.sum_congr rfl fun a _ ↦ by rw [map_smul, smul_eq_mul]
    have hle_vert (a : A) :
        bregmanDivergence hReal (simplexUnitVec a) q ≤ initVertexBregmanMax h π₀ := by
      rw [initVertexBregmanMax_def]
      exact Finset.le_sup' (fun sa : S × A ↦
        bregmanDivergence hReal (simplexUnitVec sa.2) (π₀ sa.1).toProbDist) (Finset.mem_univ (s, a))
    calc bregmanDivergence hReal p q
        = hReal p - hReal q - fderiv ℝ hReal q (p - q) := bregmanDivergence_def _ _ _
      _ ≤ (∑ a : A, p a * hReal (simplexUnitVec a)) - (∑ a : A, p a * hReal q) -
            (∑ a : A, p a * fderiv ℝ hReal q (simplexUnitVec a - q)) := by
          rw [← hq_sum, ← hlin]; simp only [smul_eq_mul] at hconv; linarith
      _ = ∑ a : A, p a * bregmanDivergence hReal (simplexUnitVec a) q := by
          rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun a _ ↦ by rw [bregmanDivergence_def]; ring
      _ ≤ ∑ a : A, p a * initVertexBregmanMax h π₀ :=
          Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (hle_vert a) (hp.nonneg a)
      _ = initVertexBregmanMax h π₀ := by rw [← Finset.sum_mul, hp.sum_eq_one, one_mul]
  rw [bregmanDistDiv_def]
  simp_rw [bregmanStateDiv_apply]
  calc ∑ s : S, (d s).toReal * bregmanDivergence hReal (π s).toProbDist (π₀ s).toProbDist
      ≤ ∑ s : S, (d s).toReal * initVertexBregmanMax h π₀ :=
        Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (hstate s) ENNReal.toReal_nonneg
    _ = initVertexBregmanMax h π₀ := by
          simp_rw [← PMF.toProbDist_apply]
          rw [← Finset.sum_mul, d.isProbDist_toProbDist.sum_eq_one, one_mul]

/-- Uniform $\gamma$-independent upper bound on $R = \tau (1 - \gamma) L_h$ matching
`appendix.tex` §B.7. -/
theorem tau_mul_one_sub_gamma_mul_trajLipschitz_le {h : (A → ℝ) → EReal} (hh : IsSimplexMirror h)
    {π₀ : S → PMF A} (hπ₀ : IsPolicyInteriorDom h π₀) {τ γ : ℝ} (hτ : 0 < τ) (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) :
    τ * (1 - γ) * trajLipschitz h π₀ τ γ ≤
      τ * simplexMirrorBound h +
        max ((τ / 2) * initVertexBregmanMax h π₀) (1 + τ * simplexMirrorBound h) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hH := hh.mirrorBound_nonneg
  have hD := initVertexBregmanMax_nonneg hh hπ₀
  rw [trajLipschitz_def, ← initVertexBregmanMax_def, mul_add]
  have h1 : τ * (1 - γ) * simplexMirrorBound h ≤ τ * simplexMirrorBound h := by
    have : τ * (1 - γ) ≤ τ := by nlinarith
    exact mul_le_mul_of_nonneg_right this hH
  have h2 : τ * (1 - γ) * ((1 / 2 : ℝ) *
        max (initVertexBregmanMax h π₀) (2 * (1 + τ * simplexMirrorBound h) / (τ * (1 - γ)))) ≤
      max ((τ / 2) * initVertexBregmanMax h π₀) (1 + τ * simplexMirrorBound h) := by
    rw [← mul_assoc, mul_max_of_nonneg _ _ (by positivity)]
    refine max_le_max ?_ ?_
    · have : τ * (1 - γ) * (1 / 2 : ℝ) ≤ τ / 2 := by nlinarith
      exact mul_le_mul_of_nonneg_right this hD
    · exact le_of_eq (by field_simp [hτ.ne', h1γ.ne'])
  linarith

end VertexBregman

/-- Explicit constant $C_{\mathrm{sc}}(\alpha, \tau, \lambda, H_h, D_{\max}, m_b, \kappa_b,
\vartheta)$ depending only on the problem parameters held fixed in Corollary
 (independent of $\epsilon$, $\gamma$,
$\widetilde{\sigma}_b$, $P$, $r$, $\mu$). -/
def sampleComplexityConst (lam τ α H_h D_max m_b κ_b ϑ : ℝ) : ℝ :=
  let A_bar := 1 + τ * H_h
  let R_bar := τ * H_h + max ((τ / 2) * D_max) (1 + τ * H_h)
  let G_bar := (A_bar + R_bar) * (9 * A_bar + R_bar)
  let C_K := 1 + (24 * (1 + lam * τ * A_bar) * G_bar / (lam * α * τ)) *
    (1 + Real.log (1 + 3 * (τ * D_max + 4 * A_bar)))
  let C_B := 1 + (1 + Real.log (max 1 (12 * m_b * A_bar / (κ_b - ϑ)))) / Real.log (1 / κ_b)
  C_K * C_B

lemma sampleComplexityConst_def (lam τ α H_h D_max m_b κ_b ϑ : ℝ) :
    sampleComplexityConst lam τ α H_h D_max m_b κ_b ϑ =
      (1 + (24 * (1 + lam * τ * (1 + τ * H_h)) *
          ((1 + τ * H_h + (τ * H_h + max ((τ / 2) * D_max) (1 + τ * H_h))) *
            (9 * (1 + τ * H_h) + (τ * H_h + max ((τ / 2) * D_max) (1 + τ * H_h)))) /
          (lam * α * τ)) * (1 + Real.log (1 + 3 * (τ * D_max + 4 * (1 + τ * H_h))))) *
      (1 + (1 + Real.log (max 1 (12 * m_b * (1 + τ * H_h) / (κ_b - ϑ)))) /
        Real.log (1 / κ_b)) := by
  unfold sampleComplexityConst; rfl

section TotalComplexity

variable {S A : Type*} [Fintype S] [DecidableEq S] [Nonempty S] [Fintype A] [Nonempty A]

private lemma epsOuterIters_le_bound {P : S → A → PMF S} {π_b : S → PMF A}
    (hErg : IsErgodicBehavior P π_b) (r : S → A → ℝ) {h : (A → ℝ) → EReal} (hh : IsSimplexMirror h)
    {π₀ : S → PMF A} (hπ₀ : IsPolicyInteriorDom h π₀) {lam τ γ α ε : ℝ} (hlam : 0 < lam)
    (hτ : 0 < τ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hα₀ : 0 < α) (μ : PMF S) (hε₀ : 0 < ε)
    (hε₁ : ε ≤ 1) :
    (epsOuterIters P π_b hErg r hh π₀ (lam := lam) (α := α) (ε := ε) hτ.le hγ₀ hγ₁ μ : ℝ) ≤
      (1 + (24 * (1 + lam * τ * (1 + τ * simplexMirrorBound h)) *
          ((1 + τ * simplexMirrorBound h +
              (τ * simplexMirrorBound h +
                max ((τ / 2) * initVertexBregmanMax h π₀) (1 + τ * simplexMirrorBound h))) *
            (9 * (1 + τ * simplexMirrorBound h) +
              (τ * simplexMirrorBound h +
                max ((τ / 2) * initVertexBregmanMax h π₀) (1 + τ * simplexMirrorBound h)))) /
          (lam * α * τ)) *
        (1 + Real.log (1 + 3 * (τ * initVertexBregmanMax h π₀ +
          4 * (1 + τ * simplexMirrorBound h))))) *
      (1 / (ε * (1 - γ) ^ 5 * behaviorSigmaMin P π_b hErg)) *
      (1 + Real.log (1 / (ε * (1 - γ) ^ 2))) := by
  obtain ⟨h1γ, h1γ_le, hσ, hσ_le, hH⟩ := offPolicySetupBounds hErg hh hγ₀ hγ₁
  have hD := initVertexBregmanMax_nonneg hh hπ₀
  have hL := trajLipschitz_nonneg hh π₀ hτ hγ₁
  set A_c := 1 + τ * γ * simplexMirrorBound h
  set A_bar := 1 + τ * simplexMirrorBound h
  set R_c := τ * (1 - γ) * trajLipschitz h π₀ τ γ
  set R_bar := τ * simplexMirrorBound h +
    max ((τ / 2) * initVertexBregmanMax h π₀) (1 + τ * simplexMirrorBound h)
  set G_c := (A_c + R_c) * (9 * A_c + R_c)
  set G_bar := (A_bar + R_bar) * (9 * A_bar + R_bar)
  set X5 := 1 / (ε * (1 - γ) ^ 5 * behaviorSigmaMin P π_b hErg)
  set X2 := 1 / (ε * (1 - γ) ^ 2)
  have hA_le : A_c ≤ A_bar := by dsimp only [A_c, A_bar]; nlinarith [mul_nonneg hτ.le hH]
  have hR_le : R_c ≤ R_bar := tau_mul_one_sub_gamma_mul_trajLipschitz_le hh hπ₀ hτ hγ₀ hγ₁
  have hG_le : G_c ≤ G_bar := by
    have hA0 : 0 ≤ A_c := by dsimp only [A_c]; positivity
    have hR0 : 0 ≤ R_c := by dsimp only [R_c]; positivity
    exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have hX5_ge : 1 ≤ X5 := (one_le_div (by positivity)).mpr (by
    have h1 : (1 - γ) ^ 5 ≤ 1 := pow_le_one₀ h1γ.le h1γ_le
    have h2 : ε * (1 - γ) ^ 5 ≤ 1 := by nlinarith [pow_nonneg h1γ.le 5]
    nlinarith)
  have hX2_ge : 1 ≤ X2 := (one_le_div (by positivity)).mpr (by
    have h1 : (1 - γ) ^ 2 ≤ 1 := pow_le_one₀ h1γ.le h1γ_le
    nlinarith [pow_nonneg h1γ.le 2])
  have hlogX2_nonneg : 0 ≤ Real.log X2 := Real.log_nonneg hX2_ge
  set η := epsStepsize P π_b hErg h π₀ lam τ γ α ε
  set argK := 1 + max (1 : ℝ) ((3 / ε) *
    (τ * bregmanDistDiv h π₀ (regOptPolicy P r hh hτ.le hγ₀ hγ₁)
        (optDiscountedVisitation P r hh hτ.le hγ₀ hγ₁ μ) / (1 - γ) +
      4 * A_c / (1 - γ) ^ 2))
  have hη_pos : 0 < η := epsStepsize_pos hErg hh π₀ hlam hτ hγ₀ hγ₁ hα₀ hε₀
  have hargK_ge2 : 2 ≤ argK := by
    dsimp only [argK]; linarith [le_max_left (1 : ℝ) ((3 / ε) *
      (τ * bregmanDistDiv h π₀ (regOptPolicy P r hh hτ.le hγ₀ hγ₁)
          (optDiscountedVisitation P r hh hτ.le hγ₀ hγ₁ μ) / (1 - γ) + 4 * A_c / (1 - γ) ^ 2))]
  have hceil_lt : (epsOuterIters P π_b hErg r hh π₀ (lam := lam) (α := α) (ε := ε)
      hτ.le hγ₀ hγ₁ μ : ℝ) ≤ (2 / (η * τ)) * Real.log argK + 1 := by
    rw [epsOuterIters_def]
    exact (Nat.ceil_lt_add_one (mul_nonneg (by positivity) (Real.log_nonneg (by linarith)))).le
  have hinvη : 2 / (η * τ) ≤ (24 * (1 + lam * τ * A_bar) * G_bar / (lam * α * τ)) * X5 := by
    have heq : 2 / (η * τ) = (24 * (1 + lam * τ * A_bar) * G_c / (lam * α * τ)) * X5 := by
      dsimp only [η, A_bar, G_c, A_c, R_c, X5]
      rw [epsStepsize_def]
      field_simp [hlam.ne', hα₀.ne', hτ.ne', h1γ.ne', hσ.ne', hε₀.ne']
      ring
    rw [heq]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hG_le (by positivity)) (by positivity)) (by positivity)
  have hargK_le : argK ≤ (1 + 3 * (τ * initVertexBregmanMax h π₀ + 4 * A_bar)) * X2 := by
    have hD_bd := bregmanDistDiv_le_initVertexBregmanMax hh π₀ (regOptPolicy P r hh hτ.le hγ₀ hγ₁)
      (optDiscountedVisitation P r hh hτ.le hγ₀ hγ₁ μ)
    have h1 : τ * bregmanDistDiv h π₀ (regOptPolicy P r hh hτ.le hγ₀ hγ₁)
          (optDiscountedVisitation P r hh hτ.le hγ₀ hγ₁ μ) / (1 - γ) ≤
        τ * initVertexBregmanMax h π₀ / (1 - γ) ^ 2 := by
      have hnum := mul_le_mul_of_nonneg_left hD_bd hτ.le
      have hpow : (1 - γ) ^ 2 ≤ 1 - γ := by nlinarith
      exact (div_le_div_of_nonneg_right hnum h1γ.le).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hpow)
    have h2 : 4 * A_c / (1 - γ) ^ 2 ≤ 4 * A_bar / (1 - γ) ^ 2 :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    have hterm_le : (3 / ε) * (τ * bregmanDistDiv h π₀ (regOptPolicy P r hh hτ.le hγ₀ hγ₁)
          (optDiscountedVisitation P r hh hτ.le hγ₀ hγ₁ μ) / (1 - γ) +
        4 * A_c / (1 - γ) ^ 2) ≤ 3 * (τ * initVertexBregmanMax h π₀ + 4 * A_bar) * X2 := by
      have h3 : (3 / ε) * (τ * initVertexBregmanMax h π₀ / (1 - γ) ^ 2 + 4 * A_bar / (1 - γ) ^ 2) =
          3 * (τ * initVertexBregmanMax h π₀ + 4 * A_bar) * X2 := by
        dsimp only [X2]; field_simp [hε₀.ne', h1γ.ne']
      exact (mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity)).trans_eq h3
    have h3ge : 1 ≤ 3 * (τ * initVertexBregmanMax h π₀ + 4 * A_bar) * X2 := by
      have : 1 ≤ 3 * (τ * initVertexBregmanMax h π₀ + 4 * A_bar) := by
        dsimp only [A_bar]; nlinarith [mul_nonneg hτ.le hH, mul_nonneg hτ.le hD]
      nlinarith
    have hmax_le : max 1 ((3 / ε) * (τ * bregmanDistDiv h π₀ (regOptPolicy P r hh hτ.le hγ₀ hγ₁)
          (optDiscountedVisitation P r hh hτ.le hγ₀ hγ₁ μ) / (1 - γ) + 4 * A_c / (1 - γ) ^ 2)) ≤
        3 * (τ * initVertexBregmanMax h π₀ + 4 * A_bar) * X2 := max_le h3ge hterm_le
    dsimp only [argK]; linarith
  have hC_ge1 : 1 ≤ 1 + 3 * (τ * initVertexBregmanMax h π₀ + 4 * A_bar) := by
    dsimp only [A_bar]; nlinarith [mul_nonneg hτ.le hH, mul_nonneg hτ.le hD]
  have hlogK_le : Real.log argK ≤
      (1 + Real.log (1 + 3 * (τ * initVertexBregmanMax h π₀ + 4 * A_bar))) * (1 + Real.log X2) := by
    have h1 := Real.log_le_log (by linarith : 0 < argK) hargK_le
    rw [Real.log_mul (by linarith) (by linarith)] at h1
    have hlogC : 0 ≤ Real.log (1 + 3 * (τ * initVertexBregmanMax h π₀ + 4 * A_bar)) :=
      Real.log_nonneg hC_ge1
    nlinarith
  have hprod_le : (2 / (η * τ)) * Real.log argK ≤
      (24 * (1 + lam * τ * A_bar) * G_bar / (lam * α * τ)) *
        (1 + Real.log (1 + 3 * (τ * initVertexBregmanMax h π₀ + 4 * A_bar))) *
        X5 * (1 + Real.log X2) := by
    calc (2 / (η * τ)) * Real.log argK
        ≤ ((24 * (1 + lam * τ * A_bar) * G_bar / (lam * α * τ)) * X5) *
            ((1 + Real.log (1 + 3 * (τ * initVertexBregmanMax h π₀ + 4 * A_bar))) *
              (1 + Real.log X2)) :=
          mul_le_mul hinvη hlogK_le (Real.log_nonneg (by linarith))
            (by have : 0 ≤ G_bar := by dsimp only [G_bar, A_bar, R_bar]; positivity
                positivity)
      _ = _ := by ring
  have h1_le : (1 : ℝ) ≤ X5 * (1 + Real.log X2) := by
    have : (1 : ℝ) ≤ 1 + Real.log X2 := by linarith
    exact one_le_mul_of_one_le_of_one_le hX5_ge this
  have hfinal : (2 / (η * τ)) * Real.log argK + 1 ≤
      (1 + (24 * (1 + lam * τ * A_bar) * G_bar / (lam * α * τ)) *
        (1 + Real.log (1 + 3 * (τ * initVertexBregmanMax h π₀ + 4 * A_bar)))) *
        X5 * (1 + Real.log X2) :=
    (add_le_add hprod_le h1_le).trans_eq (by ring)
  exact hceil_lt.trans hfinal

private lemma epsBatchLength_le_bound {P : S → A → PMF S} {π_b : S → PMF A}
    (hErg : IsErgodicBehavior P π_b) {h : (A → ℝ) → EReal} (hh : IsSimplexMirror h)
    {τ γ ϑ m_b κ_b ε : ℝ} (hτ : 0 < τ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hϑ : 0 ≤ ϑ) (hϑκ : ϑ < κ_b)
    (hm_b : 0 < m_b) (hκ₁ : κ_b < 1) (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) :
    (epsBatchLength P π_b hErg h τ γ ϑ m_b κ_b ε : ℝ) ≤
      (1 + (1 + Real.log (max 1 (12 * m_b * (1 + τ * simplexMirrorBound h) / (κ_b - ϑ)))) /
        Real.log (1 / κ_b)) *
      (1 + Real.log (1 / (ε * (1 - γ) ^ 3 * behaviorSigmaMin P π_b hErg))) := by
  obtain ⟨h1γ, h1γ_le, hσ, hσ_le, hH⟩ := offPolicySetupBounds hErg hh hγ₀ hγ₁
  have hκ₀ : 0 < κ_b := lt_of_le_of_lt hϑ hϑκ
  have hdiff : 0 < κ_b - ϑ := sub_pos.mpr hϑκ
  have hlogκ_pos : 0 < Real.log (1 / κ_b) := Real.log_pos ((one_lt_div hκ₀).mpr hκ₁)
  set A_c := 1 + τ * γ * simplexMirrorBound h
  set A_bar := 1 + τ * simplexMirrorBound h
  set X3 := 1 / (ε * (1 - γ) ^ 3 * behaviorSigmaMin P π_b hErg)
  set Q_c := 12 * m_b * A_c / (ε * (1 - γ) ^ 3 * behaviorSigmaMin P π_b hErg * (κ_b - ϑ))
  set Q_bar := max (1 : ℝ) (12 * m_b * A_bar / (κ_b - ϑ))
  set v := Real.log (max 1 Q_c) / Real.log (1 / κ_b)
  have hA_le : A_c ≤ A_bar := by dsimp only [A_c, A_bar]; nlinarith [mul_nonneg hτ.le hH]
  have hX3_ge : 1 ≤ X3 := (one_le_div (by positivity)).mpr (by
    have h1 : (1 - γ) ^ 3 ≤ 1 := pow_le_one₀ h1γ.le h1γ_le
    have h2 : ε * (1 - γ) ^ 3 ≤ 1 := by nlinarith [pow_nonneg h1γ.le 3]
    nlinarith)
  have hlogX3_nonneg : 0 ≤ Real.log X3 := Real.log_nonneg hX3_ge
  have hv_nonneg : 0 ≤ v := div_nonneg (Real.log_nonneg (le_max_left _ _)) hlogκ_pos.le
  have hB_le_v : (epsBatchLength P π_b hErg h τ γ ϑ m_b κ_b ε : ℝ) ≤ v + 1 := by
    rw [epsBatchLength_def, Nat.cast_max, Nat.cast_one]
    exact max_le (by linarith) (Nat.ceil_lt_add_one hv_nonneg).le
  have hQbar_ge : 1 ≤ Q_bar := le_max_left _ _
  have hmax_le : max 1 Q_c ≤ Q_bar * X3 := by
    refine max_le (one_le_mul_of_one_le_of_one_le hQbar_ge hX3_ge) ?_
    have hQ_eq : Q_c = (12 * m_b * A_c / (κ_b - ϑ)) * X3 := by
      dsimp only [Q_c, X3]; field_simp [hε₀.ne', h1γ.ne', hσ.ne', hdiff.ne']
    rw [hQ_eq]
    exact mul_le_mul_of_nonneg_right
      ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hA_le (by positivity)) hdiff.le).trans
        (le_max_right _ _)) (by linarith)
  have hlogQ_le : Real.log (max 1 Q_c) ≤ (1 + Real.log Q_bar) * (1 + Real.log X3) := by
    have h1 := Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hmax_le
    rw [Real.log_mul (by linarith) (by linarith)] at h1
    have hlogQb : 0 ≤ Real.log Q_bar := Real.log_nonneg hQbar_ge
    nlinarith
  have hv_le : v ≤ ((1 + Real.log Q_bar) / Real.log (1 / κ_b)) * (1 + Real.log X3) := by
    dsimp only [v]
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hlogQ_le hlogκ_pos.le
  exact hB_le_v.trans ((add_le_add hv_le (by linarith : (1 : ℝ) ≤ 1 + Real.log X3)).trans_eq
    (by ring))

/-- **Explicit $\widetilde{\mathcal{O}}([(1 - \gamma)^5 \widetilde{\sigma}_b \epsilon]^{-1})$
sample complexity**:
with $(\alpha, \tau, \lambda, H_h, \max_{s,a} D_h(e_a \| \pi_0(\cdot \mid s)), m_b, \kappa_b,
\vartheta)$ held fixed, the total transition count $N_\epsilon = K_\epsilon B_\epsilon$ is bounded
by $C_{\mathrm{sc}} \cdot [\epsilon (1 - \gamma)^5 \widetilde{\sigma}_b]^{-1} \cdot
(1 + \log([\epsilon (1 - \gamma)^2]^{-1})) \cdot
(1 + \log([\epsilon (1 - \gamma)^3 \widetilde{\sigma}_b]^{-1}))$. -/
theorem offPolicy_eps_sample_complexity_le {P : S → A → PMF S} {π_b : S → PMF A}
    (hErg : IsErgodicBehavior P π_b) (r : S → A → ℝ) {h : (A → ℝ) → EReal} (hh : IsSimplexMirror h)
    {π₀ : S → PMF A} (hπ₀ : IsPolicyInteriorDom h π₀) {lam τ γ α ϑ m_b κ_b ε : ℝ} (hlam : 0 < lam)
    (hτ : 0 < τ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hα₀ : 0 < α) (hϑ : 0 ≤ ϑ) (hϑκ : ϑ < κ_b)
    (hm_b : 0 < m_b) (hκ₁ : κ_b < 1) (μ : PMF S) (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) :
    (epsTotalSamples P π_b hErg r hh π₀ (lam := lam) (α := α) (ϑ := ϑ) (m_b := m_b) (κ_b := κ_b)
        (ε := ε) hτ.le hγ₀ hγ₁ μ : ℝ) ≤
      sampleComplexityConst lam τ α (simplexMirrorBound h) (initVertexBregmanMax h π₀) m_b κ_b ϑ *
        (1 / (ε * (1 - γ) ^ 5 * behaviorSigmaMin P π_b hErg)) *
        (1 + Real.log (1 / (ε * (1 - γ) ^ 2))) *
        (1 + Real.log (1 / (ε * (1 - γ) ^ 3 * behaviorSigmaMin P π_b hErg))) := by
  have hK := epsOuterIters_le_bound hErg r hh hπ₀ hlam hτ hγ₀ hγ₁ hα₀ μ hε₀ hε₁
  have hB := epsBatchLength_le_bound hErg hh hτ hγ₀ hγ₁ hϑ hϑκ hm_b hκ₁ hε₀ hε₁
  have hK_nonneg : (0 : ℝ) ≤ (epsOuterIters P π_b hErg r hh π₀ (lam := lam) (α := α) (ε := ε)
      hτ.le hγ₀ hγ₁ μ : ℝ) := Nat.cast_nonneg _
  have hB_nonneg : (0 : ℝ) ≤ (epsBatchLength P π_b hErg h τ γ ϑ m_b κ_b ε : ℝ) :=
    Nat.cast_nonneg _
  rw [epsTotalSamples_def, Nat.cast_mul, sampleComplexityConst_def]
  exact (mul_le_mul hK hB hB_nonneg (hK_nonneg.trans hK)).trans_eq (by ring)

end TotalComplexity

end SampleComplexity

/-! ### 4. Concrete Two-State Joint Non-Vacuity Witness -/

section NonVacuity

/-- Lazy uniform two-state transition kernel on `Fin 2`: every `(s, a)` transitions uniformly to
`(1/2, 1/2)`. -/
def lazyTwoStateP (_ : Fin 2) (_ : Fin 2) : PMF (Fin 2) := twoStateMu

lemma lazyTwoStateP_def : lazyTwoStateP = fun _ _ ↦ twoStateMu := by unfold lazyTwoStateP; rfl

@[simp, grind =] lemma lazyTwoStateP_apply (s a : Fin 2) : lazyTwoStateP s a = twoStateMu := by
  unfold lazyTwoStateP; rfl

/-- Uniform full-support behavior policy on `Fin 2`. -/
def uniformBehaviorPi (_ : Fin 2) : PMF (Fin 2) := twoStateMu

lemma uniformBehaviorPi_def : uniformBehaviorPi = fun _ ↦ twoStateMu := by
  unfold uniformBehaviorPi; rfl

@[simp, grind =] lemma uniformBehaviorPi_apply (s : Fin 2) : uniformBehaviorPi s = twoStateMu := by
  unfold uniformBehaviorPi; rfl

/-- The induced behavior chain of `(lazyTwoStateP, uniformBehaviorPi)` coincides with
`swapMatrixFinTwo.lazyChain` (every entry is `1/2`). -/
theorem stateTransitionMatrix_lazyTwoStateP_eq :
    stateTransitionMatrix lazyTwoStateP uniformBehaviorPi = swapMatrixFinTwo.lazyChain := by
  ext i j
  rw [stateTransitionMatrix_apply, Matrix.lazyChain_apply]
  fin_cases i <;> fin_cases j <;>
    simp [lazyTwoStateP_apply, uniformBehaviorPi_apply, twoStateMu_toReal,
      swapMatrixFinTwo_apply]

/-- `(lazyTwoStateP, uniformBehaviorPi)` satisfies Assumption :
full-support behavior policy and irreducible, aperiodic behavior Markov chain. -/
theorem isErgodicBehavior_lazyTwoStateP : IsErgodicBehavior lazyTwoStateP uniformBehaviorPi := by
  rw [isErgodicBehavior_iff, isFullSupportBehavior_iff]
  refine ⟨fun s a ↦ by simp [uniformBehaviorPi_apply, twoStateMu_toReal], ?_, ?_⟩
  · rw [stateTransitionMatrix_lazyTwoStateP_eq]
    exact Matrix.isPrimitive_lazyChain_swapMatrixFinTwo.isIrreducible
  · rw [stateTransitionMatrix_lazyTwoStateP_eq]
    exact Matrix.isAperiodic_lazyChain_swapMatrixFinTwo

/-- **Joint non-vacuity witness** for Theorem  and
Corollary : on the two-state, two-action
lazy MDP `(lazyTwoStateP, twoStateR)` with quadratic mirror map `halfSqNormMirror`
($\lambda = 1/2$), uniform behavior/initial policy `uniformBehaviorPi`, $\tau = 1$, $\gamma = 1/2$,
$\alpha = 1/2$, $\vartheta = 0$, and $\epsilon = 1/2$, all standing and local hypotheses hold
jointly and produce expected value gap $\le 1/2$. -/
theorem offPolicy_joint_nonvacuity :
    ∃ (m_b κ_b : ℝ), 0 < m_b ∧ κ_b ∈ Set.Ioo (0 : ℝ) 1 ∧
      let hErg := isErgodicBehavior_lazyTwoStateP
      let hh := isSimplexMirror_halfSqNormMirror (A := Fin 2)
      let η := epsStepsize lazyTwoStateP uniformBehaviorPi hErg (halfSqNormMirror (A := Fin 2))
        uniformBehaviorPi (1 / 2) 1 (1 / 2) (1 / 2) (1 / 2)
      let hη := epsStepsize_pos hErg hh uniformBehaviorPi (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      let K := epsOuterIters lazyTwoStateP uniformBehaviorPi hErg twoStateR hh uniformBehaviorPi
        (lam := 1 / 2) (τ := 1) (γ := 1 / 2) (α := 1 / 2) (ε := 1 / 2) (by norm_num) (by norm_num)
        (by norm_num) twoStateMu
      let hK := epsOuterIters_pos hErg twoStateR hh uniformBehaviorPi (lam := 1 / 2) (τ := 1)
        (γ := 1 / 2) (α := 1 / 2) (ε := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) twoStateMu
      let B := epsBatchLength lazyTwoStateP uniformBehaviorPi hErg (halfSqNormMirror (A := Fin 2))
        1 (1 / 2) 0 m_b κ_b (1 / 2)
      ∫ p : BehaviorPath (Fin 2) (Fin 2) × Fin K,
          (regPolicyDistValue lazyTwoStateP twoStateR (halfSqNormMirror (A := Fin 2)) 1
              (γ := 1 / 2) (by norm_num) (by norm_num)
              (regOptPolicy lazyTwoStateP twoStateR hh (τ := 1) (γ := 1 / 2) (by norm_num)
                (by norm_num) (by norm_num))
              twoStateMu -
            regPolicyDistValue lazyTwoStateP twoStateR (halfSqNormMirror (A := Fin 2)) 1
              (γ := 1 / 2) (by norm_num) (by norm_num)
              (stochPolicy lazyTwoStateP twoStateR (halfSqNormMirror (A := Fin 2)) hh 1 (1 / 2)
                (by norm_num) uniformBehaviorPi η hη (fun _ ↦ B) (expBatchWeights 0 B) (1 / 2)
                p.2.1 p.1) twoStateMu)
          ∂(offPolicyProdMeasure lazyTwoStateP uniformBehaviorPi 0 K hK hη (τ := 1)
            (by norm_num)) ≤ 1 / 2 := by
  obtain ⟨m_b, κ_b, hm_b, ⟨hκ₀, hκ₁⟩, hmix⟩ :=
    exists_behavior_exp_mixing lazyTwoStateP uniformBehaviorPi isErgodicBehavior_lazyTwoStateP
  refine ⟨m_b, κ_b, hm_b, ⟨hκ₀, hκ₁⟩, ?_⟩
  exact offPolicy_eps_value_gap_le isErgodicBehavior_lazyTwoStateP 0 isNormalizedReward_twoStateR
    (isSimplexMirror_halfSqNormMirror (A := Fin 2)) isSimplexStrongConvex_halfSqNormMirror_fin2
    (isPolicyInteriorDom_halfSqNormMirror uniformBehaviorPi) (τ := 1) (γ := 1 / 2) (α := 1 / 2)
    (ϑ := 0) (ε := 1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    le_rfl hκ₀ hm_b hκ₁ hmix twoStateMu (by norm_num) (by norm_num)

end NonVacuity

end Papers.arxiv_2609_39837

end
end
