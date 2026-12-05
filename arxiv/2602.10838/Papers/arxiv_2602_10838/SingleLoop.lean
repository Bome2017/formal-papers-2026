module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Denis Zorba, David Šiška, Lukasz Szpruch,
   "Mirror descent actor-critic methods for entropy regularised MDPs in general spaces:
   stability and convergence", arXiv:2602.10838, https://arxiv.org/abs/2602.10838. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_10838.Defs
public import Papers.arxiv_2602_10838.OccupancyAndKL
public import Papers.arxiv_2602_10838.MirrorDescentTools
public import Papers.arxiv_2602_10838.BellmanAndDPP
public import Papers.arxiv_2602_10838.MirrorDescentAndTD

/-!
# Single-Loop Actor-Critic Stability and Convergence (`arXiv:2602.10838`)

Formalization of Section 3 and Appendix Section 8 of `arXiv:2602.10838`:
Algorithm 1 (`algo:single_loop_ac`), the coupled critic parameter norm recursion
(`lemma:theta_recursion_1`), boundedness from uniform KL bounds (`lemma:everyhing_bdd_if_KL_bdd`
Part 3), finite action-space stability (`cor:finite_action_space`), normalized log-density
recursion (`lemma:log_recursion`), small-discount stability in general action spaces
(`thm:KL_BDD_small_gamma`), repaired Q-value continuity (`thm:lipschitz_holder`), critic tracking
error recursions, and uniform-in-`(h, λ)` sublinear convergence (`thm:single_loop_conv`) for
both the small-`γ` and finite-action regimes under standard Lean axioms.

## Main declarations

* `singleLoopStep`, `singleLoopState`, `singleLoopTheta`, `singleLoopPolicy`:
  Algorithm 1 critic and actor updates.
* `singleLoopAlpha`, `singleLoop_theta_norm_sq_step`, `lemma_theta_recursion_1`,
  `lemma_theta_recursion_1_iSup`, `lemma_everything_bdd_if_KL_bdd_part3`:
  critic norm recursion and uniform critic boundedness
  (`\label{lemma:everyhing_bdd_if_KL_bdd}` Part 3).
* `cor_finite_action_space_uniform`, `cor_finite_action_space`:
  stability for finite action spaces.
* `singleLoop_log_recursion`:
  repaired normalized log-density recursion.
* `singleLoop_small_gamma_log_theta_bounds`, `thm_KL_BDD_small_gamma`:
  KL and critic stability in the small-discount regime.
* `thm_lipschitz_holder_repaired_uniform`, `thm_lipschitz_holder_repaired`,
  `thm_lipschitz_holder_repaired_iSup`: repaired two-step Q-value continuity under uniform
  normalized log-density bounds.
* `singleLoop_theta_error_step`, `singleLoop_theta_error_recursion`,
  `thm_single_loop_conv_small_gamma_three_const`, `thm_single_loop_conv_small_gamma`,
  `thm_single_loop_conv_finite_action_three_const`, `thm_single_loop_conv_finite_action`:
  critic tracking error bounds and uniform-in-`(h, lam)` convergence rates.

## Source correspondence

* `arxiv_11_02-3.tex`: Section 3 (`algo:single_loop_ac` at
  L272-283, `lemma:theta_recursion_1` at L309-319, `cor:finite_action_space` at L324-329,
  `lemma:log_recursion` at L332-338, `thm:KL_BDD_small_gamma` at L344-353,
  `thm:lipschitz_holder` at L364-368, `thm:single_loop_conv` at L371-380), Appendix B
  (`lemma:everyhing_bdd_if_KL_bdd` Part 3 at L638-664), and Appendix C (L771-1102).

## Formalization Notes

* `lemma:log_recursion` (`L332-338`, `L860-863`): omits `|·|` around `1 - τ * lam`; fails when
  `τ * lam > 1` (`Errata.lean`), so `singleLoop_log_recursion` requires `0 ≤ 1 - τ * lam` and
  `0 ≤ lam` (see `norm_normalizedLogDensityBB_mdNextPolicy_le_abs` for `|1 - τ * lam|`).
* `thm:KL_BDD_small_gamma` (`L877-953`): the appendix proof squares the log-density recursion
  with `KL ≤ 2 ‖l_n‖` (yielding `32 γ^2` in L926, L939 instead of `16 γ^2` in L347). Using
  `KL ≤ ‖l_n‖` directly yields the exact statement of `L344-353` verbatim.
* `thm:lipschitz_holder` (`L364-368`, `L954-995`): `L994` requires a uniform bound on
  `‖l_n‖_{B_b(S×A)}`, which fails under `KL(π^n | μ) ≤ R` alone (`Errata.lean`); the repaired
  statement assumes `∀ n, ‖(piSeq n).normalizedLogDensityBB‖ ≤ R`.
* `thm:single_loop_conv` (`L370-380`, `L998-1102`): to obtain a constant `C` independent of
  `(h, λ)` matching the timescale-separation statement (`L370`) and proof (`L1030-1102`), the
  theorem requires `IsQRealizable` (`as:linearmdp`), `0 < τ * lam < 1` in the finite-action
  branch, `0 < n` guarding `min_{0 ≤ r ≤ n-1}`, and the `C₀ / (lam * n)` initial-KL term at
  `L1098` (omissions refuted in `SingleLoopConvCounterexample.lean`). The proof also replaces
  `L1005`/`L1057-1058` by `toReal_klDiv_mdNextPolicy_self_le_sq`, fixes `2(1+γ)^2 h^2` to
  `2(1+γ) h^2` (`L1044`), aligns `n` vs `n + 1` (`L1049`), and drops the extra `1 / n`
  factor (`L1098`).
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2602_10838

section SingleLoopAlgorithm

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] {N : ℕ}

/-- One iteration of Single-Loop Actor-Critic (`\label{algo:single_loop_ac}`, `L272-283`):
updates the critic parameter by one TD semi-gradient step `θ' = θ - h g(θ, π)` and updates the
actor policy via exact mirror descent `π' = mdNextPolicy φ hφ τ lam θ' π`. -/
noncomputable def singleLoopStep (P : Kernel (S × A) S)
    (c : BoundedBorelMap (S × A) ℝ) (μ : Measure A) [IsProbabilityMeasure μ]
    (β : Measure (S × A)) (γ τ h lam : ℝ)
    {φ : S × A → EuclideanSpace ℝ (Fin N)} (hφ : HasBoundedFeatures φ)
    (state : EuclideanSpace ℝ (Fin N) × AdmissiblePolicy S A μ) :
    EuclideanSpace ℝ (Fin N) × AdmissiblePolicy S A μ :=
  let θNext := state.1 - h • semiGradient P c μ β γ τ hφ state.1 state.2.toKernel
  (θNext, mdNextPolicy φ hφ τ lam θNext state.2)

theorem singleLoopStep_def (P : Kernel (S × A) S)
    (c : BoundedBorelMap (S × A) ℝ) (μ : Measure A) [IsProbabilityMeasure μ]
    (β : Measure (S × A)) (γ τ h lam : ℝ)
    {φ : S × A → EuclideanSpace ℝ (Fin N)} (hφ : HasBoundedFeatures φ)
    (state : EuclideanSpace ℝ (Fin N) × AdmissiblePolicy S A μ) :
    singleLoopStep P c μ β γ τ h lam hφ state =
      let θNext := state.1 - h • semiGradient P c μ β γ τ hφ state.1 state.2.toKernel
      (θNext, mdNextPolicy φ hφ τ lam θNext state.2) := by rfl

/-- Joint iterate `(θ^n, π^n)` of Algorithm `algo:single_loop_ac` starting from `(θ₀, pi₀)`. -/
noncomputable def singleLoopState (P : Kernel (S × A) S)
    (c : BoundedBorelMap (S × A) ℝ) (μ : Measure A) [IsProbabilityMeasure μ]
    (β : Measure (S × A)) (γ τ h lam : ℝ)
    {φ : S × A → EuclideanSpace ℝ (Fin N)} (hφ : HasBoundedFeatures φ)
    (θ₀ : EuclideanSpace ℝ (Fin N)) (pi₀ : AdmissiblePolicy S A μ) (n : ℕ) :
    EuclideanSpace ℝ (Fin N) × AdmissiblePolicy S A μ :=
  Nat.rec (θ₀, pi₀) (fun _ st ↦ singleLoopStep P c μ β γ τ h lam hφ st) n

theorem singleLoopState_def (P : Kernel (S × A) S)
    (c : BoundedBorelMap (S × A) ℝ) (μ : Measure A) [IsProbabilityMeasure μ]
    (β : Measure (S × A)) (γ τ h lam : ℝ)
    {φ : S × A → EuclideanSpace ℝ (Fin N)} (hφ : HasBoundedFeatures φ)
    (θ₀ : EuclideanSpace ℝ (Fin N)) (pi₀ : AdmissiblePolicy S A μ) (n : ℕ) :
    singleLoopState P c μ β γ τ h lam hφ θ₀ pi₀ n =
      Nat.rec (θ₀, pi₀) (fun _ st ↦ singleLoopStep P c μ β γ τ h lam hφ st) n := by rfl

@[simp]
theorem singleLoopState_zero (P : Kernel (S × A) S)
    (c : BoundedBorelMap (S × A) ℝ) (μ : Measure A) [IsProbabilityMeasure μ]
    (β : Measure (S × A)) (γ τ h lam : ℝ)
    {φ : S × A → EuclideanSpace ℝ (Fin N)} (hφ : HasBoundedFeatures φ)
    (θ₀ : EuclideanSpace ℝ (Fin N)) (pi₀ : AdmissiblePolicy S A μ) :
    singleLoopState P c μ β γ τ h lam hφ θ₀ pi₀ 0 = (θ₀, pi₀) := by rfl

@[simp]
theorem singleLoopState_succ (P : Kernel (S × A) S)
    (c : BoundedBorelMap (S × A) ℝ) (μ : Measure A) [IsProbabilityMeasure μ]
    (β : Measure (S × A)) (γ τ h lam : ℝ)
    {φ : S × A → EuclideanSpace ℝ (Fin N)} (hφ : HasBoundedFeatures φ)
    (θ₀ : EuclideanSpace ℝ (Fin N)) (pi₀ : AdmissiblePolicy S A μ) (n : ℕ) :
    singleLoopState P c μ β γ τ h lam hφ θ₀ pi₀ (n + 1) =
      singleLoopStep P c μ β γ τ h lam hφ
        (singleLoopState P c μ β γ τ h lam hφ θ₀ pi₀ n) := by rfl

/-- Critic parameter iterate `θ^n` of Algorithm `algo:single_loop_ac`. -/
noncomputable def singleLoopTheta (P : Kernel (S × A) S)
    (c : BoundedBorelMap (S × A) ℝ) (μ : Measure A) [IsProbabilityMeasure μ]
    (β : Measure (S × A)) (γ τ h lam : ℝ)
    {φ : S × A → EuclideanSpace ℝ (Fin N)} (hφ : HasBoundedFeatures φ)
    (θ₀ : EuclideanSpace ℝ (Fin N)) (pi₀ : AdmissiblePolicy S A μ) (n : ℕ) :
    EuclideanSpace ℝ (Fin N) :=
  (singleLoopState P c μ β γ τ h lam hφ θ₀ pi₀ n).1

theorem singleLoopTheta_def (P : Kernel (S × A) S)
    (c : BoundedBorelMap (S × A) ℝ) (μ : Measure A) [IsProbabilityMeasure μ]
    (β : Measure (S × A)) (γ τ h lam : ℝ)
    {φ : S × A → EuclideanSpace ℝ (Fin N)} (hφ : HasBoundedFeatures φ)
    (θ₀ : EuclideanSpace ℝ (Fin N)) (pi₀ : AdmissiblePolicy S A μ) (n : ℕ) :
    singleLoopTheta P c μ β γ τ h lam hφ θ₀ pi₀ n =
      (singleLoopState P c μ β γ τ h lam hφ θ₀ pi₀ n).1 := by rfl

/-- Actor policy iterate `π^n` of Algorithm `algo:single_loop_ac`. -/
noncomputable def singleLoopPolicy (P : Kernel (S × A) S)
    (c : BoundedBorelMap (S × A) ℝ) (μ : Measure A) [IsProbabilityMeasure μ]
    (β : Measure (S × A)) (γ τ h lam : ℝ)
    {φ : S × A → EuclideanSpace ℝ (Fin N)} (hφ : HasBoundedFeatures φ)
    (θ₀ : EuclideanSpace ℝ (Fin N)) (pi₀ : AdmissiblePolicy S A μ) (n : ℕ) :
    AdmissiblePolicy S A μ :=
  (singleLoopState P c μ β γ τ h lam hφ θ₀ pi₀ n).2

theorem singleLoopPolicy_def (P : Kernel (S × A) S)
    (c : BoundedBorelMap (S × A) ℝ) (μ : Measure A) [IsProbabilityMeasure μ]
    (β : Measure (S × A)) (γ τ h lam : ℝ)
    {φ : S × A → EuclideanSpace ℝ (Fin N)} (hφ : HasBoundedFeatures φ)
    (θ₀ : EuclideanSpace ℝ (Fin N)) (pi₀ : AdmissiblePolicy S A μ) (n : ℕ) :
    singleLoopPolicy P c μ β γ τ h lam hφ θ₀ pi₀ n =
      (singleLoopState P c μ β γ τ h lam hφ θ₀ pi₀ n).2 := by rfl

@[simp]
theorem singleLoopTheta_zero (P : Kernel (S × A) S)
    (c : BoundedBorelMap (S × A) ℝ) (μ : Measure A) [IsProbabilityMeasure μ]
    (β : Measure (S × A)) (γ τ h lam : ℝ)
    {φ : S × A → EuclideanSpace ℝ (Fin N)} (hφ : HasBoundedFeatures φ)
    (θ₀ : EuclideanSpace ℝ (Fin N)) (pi₀ : AdmissiblePolicy S A μ) :
    singleLoopTheta P c μ β γ τ h lam hφ θ₀ pi₀ 0 = θ₀ := by rfl

@[simp]
theorem singleLoopTheta_succ (P : Kernel (S × A) S)
    (c : BoundedBorelMap (S × A) ℝ) (μ : Measure A) [IsProbabilityMeasure μ]
    (β : Measure (S × A)) (γ τ h lam : ℝ)
    {φ : S × A → EuclideanSpace ℝ (Fin N)} (hφ : HasBoundedFeatures φ)
    (θ₀ : EuclideanSpace ℝ (Fin N)) (pi₀ : AdmissiblePolicy S A μ) (n : ℕ) :
    singleLoopTheta P c μ β γ τ h lam hφ θ₀ pi₀ (n + 1) =
      singleLoopTheta P c μ β γ τ h lam hφ θ₀ pi₀ n -
        h • semiGradient P c μ β γ τ hφ
          (singleLoopTheta P c μ β γ τ h lam hφ θ₀ pi₀ n)
          (singleLoopPolicy P c μ β γ τ h lam hφ θ₀ pi₀ n).toKernel := by rfl

@[simp]
theorem singleLoopPolicy_zero (P : Kernel (S × A) S)
    (c : BoundedBorelMap (S × A) ℝ) (μ : Measure A) [IsProbabilityMeasure μ]
    (β : Measure (S × A)) (γ τ h lam : ℝ)
    {φ : S × A → EuclideanSpace ℝ (Fin N)} (hφ : HasBoundedFeatures φ)
    (θ₀ : EuclideanSpace ℝ (Fin N)) (pi₀ : AdmissiblePolicy S A μ) :
    singleLoopPolicy P c μ β γ τ h lam hφ θ₀ pi₀ 0 = pi₀ := by rfl

@[simp]
theorem singleLoopPolicy_succ (P : Kernel (S × A) S)
    (c : BoundedBorelMap (S × A) ℝ) (μ : Measure A) [IsProbabilityMeasure μ]
    (β : Measure (S × A)) (γ τ h lam : ℝ)
    {φ : S × A → EuclideanSpace ℝ (Fin N)} (hφ : HasBoundedFeatures φ)
    (θ₀ : EuclideanSpace ℝ (Fin N)) (pi₀ : AdmissiblePolicy S A μ) (n : ℕ) :
    singleLoopPolicy P c μ β γ τ h lam hφ θ₀ pi₀ (n + 1) =
      mdNextPolicy φ hφ τ lam
        (singleLoopTheta P c μ β γ τ h lam hφ θ₀ pi₀ (n + 1))
        (singleLoopPolicy P c μ β γ τ h lam hφ θ₀ pi₀ n) := by rfl

end SingleLoopAlgorithm

section StabilityThetaRecursion

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] {N : ℕ}

/-- Amplification factor `α(h) = (3 h + 2 / Γ) / (Γ - 3 h (1 + γ)^2)` appearing in
`lemma:theta_recursion_1` (`L315-316`) and `lemma:everyhing_bdd_if_KL_bdd` (`L657`). -/
noncomputable def singleLoopAlpha (γ : ℝ) (φ : S × A → EuclideanSpace ℝ (Fin N))
    (β : Measure (S × A)) (h : ℝ) : ℝ :=
  (3 * h + 2 / gammaConst γ φ β) / (gammaConst γ φ β - 3 * h * (1 + γ) ^ 2)

theorem singleLoopAlpha_def (γ : ℝ) (φ : S × A → EuclideanSpace ℝ (Fin N))
    (β : Measure (S × A)) (h : ℝ) :
    singleLoopAlpha γ φ β h =
      (3 * h + 2 / gammaConst γ φ β) / (gammaConst γ φ β - 3 * h * (1 + γ) ^ 2) := by rfl

theorem singleLoopAlpha_nonneg {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {φ : S × A → EuclideanSpace ℝ (Fin N)} {β : Measure (S × A)}
    (hβ : HasPositiveFeatureCov φ β) {h : ℝ} (hh₀ : 0 ≤ h)
    (hh₁ : 3 * h * (1 + γ) ^ 2 < gammaConst γ φ β) :
    0 ≤ singleLoopAlpha γ φ β h := by
  have hG : 0 < gammaConst γ φ β := gammaConst_pos hγ₀ hγ₁ hβ
  rw [singleLoopAlpha_def]
  exact div_nonneg (by positivity) (sub_pos.mpr hh₁).le

theorem singleLoopAlpha_mono {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {φ : S × A → EuclideanSpace ℝ (Fin N)} {β : Measure (S × A)}
    (hβ : HasPositiveFeatureCov φ β) {h₁ h₂ : ℝ} (hh₁ : 0 ≤ h₁) (hle : h₁ ≤ h₂)
    (hh₂ : 3 * h₂ * (1 + γ) ^ 2 < gammaConst γ φ β) :
    singleLoopAlpha γ φ β h₁ ≤ singleLoopAlpha γ φ β h₂ := by
  have hG : 0 < gammaConst γ φ β := gammaConst_pos hγ₀ hγ₁ hβ
  have h0 : 0 ≤ 3 * h₂ + 2 / gammaConst γ φ β := by
    have : 0 < 2 / gammaConst γ φ β := div_pos (by norm_num) hG
    linarith
  rw [singleLoopAlpha_def, singleLoopAlpha_def]
  refine div_le_div₀ h0 (by linarith) (sub_pos.mpr hh₂) ?_
  have hsq : 0 ≤ (1 + γ) ^ 2 := sq_nonneg _
  nlinarith

private theorem affine_seq_le {a B : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a < 1) (hB : 0 ≤ B)
    {x : ℕ → ℝ} (hx₀ : 0 ≤ x 0) (n : ℕ) (hstep : ∀ r ≤ n, x (r + 1) ≤ a * x r + B) :
    x (n + 1) ≤ x 0 + B / (1 - a) := by
  have h1a : 0 < 1 - a := sub_pos.mpr ha₁
  have hbound : ∀ k ≤ n + 1, x k ≤ a ^ k * x 0 + ((1 - a ^ k) / (1 - a)) * B := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hk_le : k ≤ n := Nat.succ_le_succ_iff.mp hk
      have ihk := ih (Nat.le_succ_of_le hk_le)
      calc x (k + 1)
          ≤ a * x k + B := hstep k hk_le
        _ ≤ a * (a ^ k * x 0 + ((1 - a ^ k) / (1 - a)) * B) + B := by gcongr
        _ = a ^ (k + 1) * x 0 + ((1 - a ^ (k + 1)) / (1 - a)) * B := by
            have hne : 1 - a ≠ 0 := h1a.ne'
            field_simp [hne]; ring
  have hn := hbound (n + 1) le_rfl
  have hpow0 : 0 ≤ a ^ (n + 1) := pow_nonneg ha₀ (n + 1)
  have hpow1 : a ^ (n + 1) ≤ 1 := pow_le_one₀ ha₀ ha₁.le
  have h1 : a ^ (n + 1) * x 0 ≤ x 0 := mul_le_of_le_one_left hx₀ hpow1
  have h2 : ((1 - a ^ (n + 1)) / (1 - a)) * B ≤ B / (1 - a) := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_left hB (by linarith)) h1a.le
  linarith

private theorem prefixSup_mono {a : ℕ → ℝ} {k n : ℕ} (hkn : k ≤ n) :
    prefixSup a k ≤ prefixSup a n :=
  prefixSup_le_iff.mpr fun _ hr ↦ le_prefixSup (hr.trans hkn)

/-- One-step critic norm-squared recursion (`L790-793`) under a uniform KL bound `M ≥ 0` at
iteration `n`. -/
theorem singleLoop_theta_norm_sq_step (P : Kernel (S × A) S) [IsMarkovKernel P]
    (c : BoundedBorelMap (S × A) ℝ) (μ : Measure A) [IsProbabilityMeasure μ]
    (β : Measure (S × A)) [IsProbabilityMeasure β] {γ τ h lam M : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hτ : 0 ≤ τ) (hh₀ : 0 ≤ h) (hM : 0 ≤ M)
    {φ : S × A → EuclideanSpace ℝ (Fin N)} (hφ : HasBoundedFeatures φ)
    (hβ : HasPositiveFeatureCov φ β) (θ₀ : EuclideanSpace ℝ (Fin N))
    (pi₀ : AdmissiblePolicy S A μ) (n : ℕ)
    (hkl : ∀ s : S,
      (klDiv ((singleLoopPolicy P c μ β γ τ h lam hφ θ₀ pi₀ n).toKernel s) μ).toReal ≤ M) :
    ‖singleLoopTheta P c μ β γ τ h lam hφ θ₀ pi₀ (n + 1)‖ ^ 2 ≤
      (1 + 3 * h ^ 2 * (1 + γ) ^ 2 - h * gammaConst γ φ β) *
          ‖singleLoopTheta P c μ β γ τ h lam hφ θ₀ pi₀ n‖ ^ 2 +
        (3 * h ^ 2 * τ ^ 2 * γ ^ 2 + 2 * h * τ ^ 2 * γ ^ 2 / gammaConst γ φ β) * M ^ 2 +
        ‖c‖ ^ 2 * (3 * h ^ 2 + 2 * h / gammaConst γ φ β) := by
  let θ := singleLoopTheta P c μ β γ τ h lam hφ θ₀ pi₀ n
  let pi := singleLoopPolicy P c μ β γ τ h lam hφ θ₀ pi₀ n
  let g := semiGradient P c μ β γ τ hφ θ pi.toKernel
  have hnorm_eq :
      ‖singleLoopTheta P c μ β γ τ h lam hφ θ₀ pi₀ (n + 1)‖ ^ 2 =
        ‖θ‖ ^ 2 + h ^ 2 * ‖g‖ ^ 2 + 2 * h * (-inner ℝ g θ) := by
    rw [singleLoopTheta_succ]
    change ‖θ - h • g‖ ^ 2 = _
    rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_comm g θ]
    ring
  have hneg := neg_inner_semiGradient_self_le P c μ β hγ₀ hγ₁ hτ hM hφ hβ pi hkl θ
  have hgsq := norm_semiGradient_sq_le P c μ β hγ₀ hγ₁ hτ hφ pi hkl θ
  have hmul1 : h ^ 2 * ‖g‖ ^ 2 ≤
      h ^ 2 * (3 * (1 + γ) ^ 2 * ‖θ‖ ^ 2 + 3 * ‖c‖ ^ 2 + 3 * τ ^ 2 * γ ^ 2 * M ^ 2) :=
    mul_le_mul_of_nonneg_left hgsq (sq_nonneg h)
  have hmul2 : 2 * h * (-inner ℝ g θ) ≤
      2 * h * (-(gammaConst γ φ β / 2) * ‖θ‖ ^ 2 +
        (τ ^ 2 * γ ^ 2 / gammaConst γ φ β) * M ^ 2 + ‖c‖ ^ 2 / gammaConst γ φ β) :=
    mul_le_mul_of_nonneg_left hneg (by linarith)
  rw [hnorm_eq]
  change ‖θ‖ ^ 2 + h ^ 2 * ‖g‖ ^ 2 + 2 * h * (-inner ℝ g θ) ≤ _
  linarith [show ‖θ‖ ^ 2 +
      h ^ 2 * (3 * (1 + γ) ^ 2 * ‖θ‖ ^ 2 + 3 * ‖c‖ ^ 2 + 3 * τ ^ 2 * γ ^ 2 * M ^ 2) +
      2 * h * (-(gammaConst γ φ β / 2) * ‖θ‖ ^ 2 +
        (τ ^ 2 * γ ^ 2 / gammaConst γ φ β) * M ^ 2 + ‖c‖ ^ 2 / gammaConst γ φ β) =
      (1 + 3 * h ^ 2 * (1 + γ) ^ 2 - h * gammaConst γ φ β) * ‖θ‖ ^ 2 +
        (3 * h ^ 2 * τ ^ 2 * γ ^ 2 + 2 * h * τ ^ 2 * γ ^ 2 / gammaConst γ φ β) * M ^ 2 +
        ‖c‖ ^ 2 * (3 * h ^ 2 + 2 * h / gammaConst γ φ β) by ring]

/-- Critic norm recursion (`\label{lemma:theta_recursion_1}`, `L309-319`, `L772-809`) stated for
any nonnegative sequence `K` upper-bounding `KL(π^r(·|s) | μ)`. Holds on the full range
`0 < h < Γ / (3 * (1 + γ)^2)`. -/
theorem lemma_theta_recursion_1 (P : Kernel (S × A) S) [IsMarkovKernel P]
    (c : BoundedBorelMap (S × A) ℝ) (μ : Measure A) [IsProbabilityMeasure μ]
    (β : Measure (S × A)) [IsProbabilityMeasure β] {γ τ h lam : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hτ : 0 ≤ τ) (hh₀ : 0 < h)
    {φ : S × A → EuclideanSpace ℝ (Fin N)} (hφ : HasBoundedFeatures φ)
    (hβ : HasPositiveFeatureCov φ β)
    (hh₁ : h < gammaConst γ φ β / (3 * (1 + γ) ^ 2))
    (θ₀ : EuclideanSpace ℝ (Fin N)) (pi₀ : AdmissiblePolicy S A μ)
    (K : ℕ → ℝ) (hK_nn : ∀ r : ℕ, 0 ≤ K r)
    (hK : ∀ (r : ℕ) (s : S),
      (klDiv ((singleLoopPolicy P c μ β γ τ h lam hφ θ₀ pi₀ r).toKernel s) μ).toReal ≤ K r)
    (n : ℕ) :
    ‖singleLoopTheta P c μ β γ τ h lam hφ θ₀ pi₀ (n + 1)‖ ^ 2 ≤
      ‖θ₀‖ ^ 2 +
        τ ^ 2 * γ ^ 2 * singleLoopAlpha γ φ β h * (prefixSup K n) ^ 2 +
        ‖c‖ ^ 2 * singleLoopAlpha γ φ β h := by
  let Γ := gammaConst γ φ β
  have hG_pos : 0 < Γ := gammaConst_pos hγ₀ hγ₁ hβ
  have hG_le : Γ ≤ 1 := (gammaConst_le_one_sub_sqrt hγ₀ hγ₁ hφ hβ).trans
    (sub_le_self 1 (Real.sqrt_nonneg γ))
  have h1γ_sq : 1 ≤ (1 + γ) ^ 2 := by nlinarith
  have hden_pos : 0 < 3 * (1 + γ) ^ 2 := by positivity
  have h3h : 3 * h * (1 + γ) ^ 2 < Γ := by
    have := (lt_div_iff₀ hden_pos).mp hh₁
    linarith [show 3 * h * (1 + γ) ^ 2 = h * (3 * (1 + γ) ^ 2) by ring]
  have hh_lt : h < 1 / 3 := by nlinarith
  let a : ℝ := 1 + 3 * h ^ 2 * (1 + γ) ^ 2 - h * Γ
  have ha₀ : 0 ≤ a := by dsimp [a]; nlinarith [sq_nonneg h, h1γ_sq]
  have ha₁ : a < 1 := by dsimp [a]; nlinarith
  let M : ℝ := prefixSup K n
  have hM : 0 ≤ M := prefixSup_nonneg hK_nn n
  let B : ℝ := (3 * h ^ 2 * τ ^ 2 * γ ^ 2 + 2 * h * τ ^ 2 * γ ^ 2 / Γ) * M ^ 2 +
    ‖c‖ ^ 2 * (3 * h ^ 2 + 2 * h / Γ)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hstep : ∀ r ≤ n,
      ‖singleLoopTheta P c μ β γ τ h lam hφ θ₀ pi₀ (r + 1)‖ ^ 2 ≤
        a * ‖singleLoopTheta P c μ β γ τ h lam hφ θ₀ pi₀ r‖ ^ 2 + B := by
    intro r hr
    have hkl_r : ∀ s : S,
        (klDiv ((singleLoopPolicy P c μ β γ τ h lam hφ θ₀ pi₀ r).toKernel s) μ).toReal ≤ M :=
      fun s ↦ (hK r s).trans (le_prefixSup hr)
    exact (singleLoop_theta_norm_sq_step P c μ β hγ₀ hγ₁ hτ hh₀.le hM hφ hβ θ₀ pi₀ r
      hkl_r).trans_eq (by dsimp [a, B]; ring)
  have hrec := affine_seq_le (x := fun r ↦ ‖singleLoopTheta P c μ β γ τ h lam hφ θ₀ pi₀ r‖ ^ 2)
    ha₀ ha₁ hB (sq_nonneg ‖θ₀‖) n hstep
  have h1a : 1 - a = h * (Γ - 3 * h * (1 + γ) ^ 2) := by dsimp [a]; ring
  have hdiv : B / (1 - a) =
      τ ^ 2 * γ ^ 2 * singleLoopAlpha γ φ β h * M ^ 2 + ‖c‖ ^ 2 * singleLoopAlpha γ φ β h := by
    rw [h1a, singleLoopAlpha_def]
    have hGne : Γ ≠ 0 := hG_pos.ne'
    have hne1 : Γ - 3 * h * (1 + γ) ^ 2 ≠ 0 := (sub_pos.mpr h3h).ne'
    have hhne : h ≠ 0 := hh₀.ne'
    dsimp [B, Γ]
    field_simp [hGne, hne1, hhne]
  rw [singleLoopTheta_zero] at hrec
  linarith [hrec, hdiv]

/-- Exact `iSup`-form of `lemma:theta_recursion_1` (`L309-319`). -/
theorem lemma_theta_recursion_1_iSup (P : Kernel (S × A) S) [IsMarkovKernel P]
    (c : BoundedBorelMap (S × A) ℝ) (μ : Measure A) [IsProbabilityMeasure μ]
    (β : Measure (S × A)) [IsProbabilityMeasure β] {γ τ h lam : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hτ : 0 ≤ τ) (hh₀ : 0 < h)
    {φ : S × A → EuclideanSpace ℝ (Fin N)} (hφ : HasBoundedFeatures φ)
    (hβ : HasPositiveFeatureCov φ β)
    (hh₁ : h < gammaConst γ φ β / (3 * (1 + γ) ^ 2))
    (θ₀ : EuclideanSpace ℝ (Fin N)) (pi₀ : AdmissiblePolicy S A μ) (n : ℕ) :
    ‖singleLoopTheta P c μ β γ τ h lam hφ θ₀ pi₀ (n + 1)‖ ^ 2 ≤
      ‖θ₀‖ ^ 2 +
        τ ^ 2 * γ ^ 2 * singleLoopAlpha γ φ β h *
          (prefixSup (fun r ↦ ⨆ s : S,
            (klDiv ((singleLoopPolicy P c μ β γ τ h lam hφ θ₀ pi₀ r).toKernel s) μ).toReal)
            n) ^ 2 +
        ‖c‖ ^ 2 * singleLoopAlpha γ φ β h := by
  let K : ℕ → ℝ := fun r ↦ ⨆ s : S,
    (klDiv ((singleLoopPolicy P c μ β γ τ h lam hφ θ₀ pi₀ r).toKernel s) μ).toReal
  have hK_bdd (r : ℕ) : BddAbove (Set.range fun s : S ↦
      (klDiv ((singleLoopPolicy P c μ β γ τ h lam hφ θ₀ pi₀ r).toKernel s) μ).toReal) :=
    ⟨2 * ‖(singleLoopPolicy P c μ β γ τ h lam hφ θ₀ pi₀ r).potential‖,
      fun _ ⟨s, hs⟩ ↦ hs ▸
        (singleLoopPolicy P c μ β γ τ h lam hφ θ₀ pi₀ r).toReal_klDiv_toKernel_le_two_mul_norm s⟩
  have hK_nn (r : ℕ) : 0 ≤ K r := by
    by_cases hS : Nonempty S
    · obtain ⟨s₀⟩ := hS
      exact ENNReal.toReal_nonneg.trans (le_ciSup (hK_bdd r) s₀)
    · have : IsEmpty S := not_nonempty_iff.mp hS
      simp [K]
  have hK (r : ℕ) (s : S) :
      (klDiv ((singleLoopPolicy P c μ β γ τ h lam hφ θ₀ pi₀ r).toKernel s) μ).toReal ≤ K r :=
    le_ciSup (hK_bdd r) s
  exact lemma_theta_recursion_1 P c μ β hγ₀ hγ₁ hτ hh₀ hφ hβ hh₁ θ₀ pi₀ K hK_nn hK n

/-- Boundedness of critic iterates from a uniform KL bound (`lemma:everyhing_bdd_if_KL_bdd`
Part 3, `L638-641`): the explicit upper bound `R̃` is independent of `h` and `lam`. -/
theorem lemma_everything_bdd_if_KL_bdd_part3 (P : Kernel (S × A) S) [IsMarkovKernel P]
    (c : BoundedBorelMap (S × A) ℝ) (μ : Measure A) [IsProbabilityMeasure μ]
    (β : Measure (S × A)) [IsProbabilityMeasure β] {γ τ h lam R : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hτ : 0 ≤ τ) (hR : 0 ≤ R) (hh₀ : 0 < h)
    {φ : S × A → EuclideanSpace ℝ (Fin N)} (hφ : HasBoundedFeatures φ)
    (hβ : HasPositiveFeatureCov φ β)
    (hh₁ : h ≤ gammaConst γ φ β / (6 * (1 + γ) ^ 2))
    (θ₀ : EuclideanSpace ℝ (Fin N)) (pi₀ : AdmissiblePolicy S A μ)
    (hkl : ∀ (n : ℕ) (s : S),
      (klDiv ((singleLoopPolicy P c μ β γ τ h lam hφ θ₀ pi₀ n).toKernel s) μ).toReal ≤ R)
    (n : ℕ) :
    ‖singleLoopTheta P c μ β γ τ h lam hφ θ₀ pi₀ n‖ ^ 2 ≤
      ‖θ₀‖ ^ 2 + (τ ^ 2 * γ ^ 2 * R ^ 2 + ‖c‖ ^ 2) *
        singleLoopAlpha γ φ β (gammaConst γ φ β / (6 * (1 + γ) ^ 2)) := by
  let hbar : ℝ := gammaConst γ φ β / (6 * (1 + γ) ^ 2)
  have hG_pos : 0 < gammaConst γ φ β := gammaConst_pos hγ₀ hγ₁ hβ
  have hden_pos : 0 < (1 + γ) ^ 2 := by positivity
  have hbar_nn : 0 ≤ hbar := div_nonneg hG_pos.le (by positivity)
  have h3hbar : 3 * hbar * (1 + γ) ^ 2 < gammaConst γ φ β := by
    have : 3 * hbar * (1 + γ) ^ 2 = gammaConst γ φ β / 2 := by
      dsimp [hbar]; field_simp [hden_pos.ne']; ring
    linarith
  have hbar_lt : hbar < gammaConst γ φ β / (3 * (1 + γ) ^ 2) :=
    (lt_div_iff₀ (by positivity)).mpr
      (by linarith [show hbar * (3 * (1 + γ) ^ 2) = 3 * hbar * (1 + γ) ^ 2 by ring])
  have hh_lt : h < gammaConst γ φ β / (3 * (1 + γ) ^ 2) := (hh₁ : h ≤ hbar).trans_lt hbar_lt
  have halpha_le : singleLoopAlpha γ φ β h ≤ singleLoopAlpha γ φ β hbar :=
    singleLoopAlpha_mono hγ₀ hγ₁ hβ hh₀.le hh₁ h3hbar
  have halpha_nn : 0 ≤ singleLoopAlpha γ φ β hbar :=
    singleLoopAlpha_nonneg hγ₀ hγ₁ hβ hbar_nn h3hbar
  cases n with
  | zero =>
    rw [singleLoopTheta_zero]
    exact le_add_of_nonneg_right (mul_nonneg (by positivity) halpha_nn)
  | succ k =>
    have hrec := lemma_theta_recursion_1 P c μ β hγ₀ hγ₁ hτ hh₀ hφ hβ hh_lt θ₀ pi₀
      (fun _ ↦ R) (fun _ ↦ hR) hkl k
    have hsup : prefixSup (fun _ : ℕ ↦ R) k = R := by
      refine le_antisymm (prefixSup_le_iff.mpr fun _ _ ↦ le_rfl)
        (le_prefixSup (a := fun _ : ℕ ↦ R) (Nat.zero_le k))
    rw [hsup] at hrec
    have hmul1 : τ ^ 2 * γ ^ 2 * singleLoopAlpha γ φ β h * R ^ 2 ≤
        τ ^ 2 * γ ^ 2 * singleLoopAlpha γ φ β hbar * R ^ 2 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left halpha_le (by positivity)) (sq_nonneg R)
    have hmul2 : ‖c‖ ^ 2 * singleLoopAlpha γ φ β h ≤ ‖c‖ ^ 2 * singleLoopAlpha γ φ β hbar :=
      mul_le_mul_of_nonneg_left halpha_le (sq_nonneg _)
    linarith

end StabilityThetaRecursion

section FiniteActionStability

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] {N : ℕ}

/-- Uniform-in-`(h, lam)` stability for finite action spaces (`\label{cor:finite_action_space}`,
`L324-329`, `L817-826`): `R₁ > 0` is independent of `h`, `lam`, and `n`. -/
theorem cor_finite_action_space_uniform [Finite A] [MeasurableSingletonClass A]
    (P : Kernel (S × A) S) [IsMarkovKernel P] (c : BoundedBorelMap (S × A) ℝ)
    (μ : Measure A) [IsProbabilityMeasure μ] (hμ_pos : ∀ a : A, 0 < μ.real {a})
    (β : Measure (S × A)) [IsProbabilityMeasure β] {γ τ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hτ : 0 ≤ τ)
    {φ : S × A → EuclideanSpace ℝ (Fin N)} (hφ : HasBoundedFeatures φ)
    (hβ : HasPositiveFeatureCov φ β) (θ₀ : EuclideanSpace ℝ (Fin N))
    (pi₀ : AdmissiblePolicy S A μ) :
    ∃ R₁ > 0, ∀ {h lam : ℝ}, 0 < h → h ≤ gammaConst γ φ β / (6 * (1 + γ) ^ 2) →
      ∀ n : ℕ, ‖singleLoopTheta P c μ β γ τ h lam hφ θ₀ pi₀ n‖ ≤ R₁ := by
  have : Fintype A := Fintype.ofFinite A
  have hne : Nonempty A := nonempty_of_isProbabilityMeasure μ
  let m : ℝ := Finset.univ.inf' (Finset.univ_nonempty_iff.mpr hne) fun a ↦ μ.real {a}
  have hm_pos : 0 < m := (Finset.lt_inf'_iff _).mpr fun a _ ↦ hμ_pos a
  have hm_le : m ≤ 1 := by
    obtain ⟨a₀⟩ := hne
    exact (Finset.inf'_le (fun a ↦ μ.real {a}) (Finset.mem_univ a₀)).trans measureReal_le_one
  let R : ℝ := -Real.log m
  have hR_nn : 0 ≤ R := neg_nonneg.mpr (Real.log_nonpos hm_pos.le hm_le)
  let Rtilde : ℝ := ‖θ₀‖ ^ 2 + (τ ^ 2 * γ ^ 2 * R ^ 2 + ‖c‖ ^ 2) *
    singleLoopAlpha γ φ β (gammaConst γ φ β / (6 * (1 + γ) ^ 2))
  refine ⟨Real.sqrt Rtilde + 1, by positivity, fun {h lam} hh₀ hh₁ n ↦ ?_⟩
  have hkl (k : ℕ) (s : S) :
      (klDiv ((singleLoopPolicy P c μ β γ τ h lam hφ θ₀ pi₀ k).toKernel s) μ).toReal ≤ R :=
    toReal_klDiv_le_neg_log_inf_singleton hμ_pos _
  have hsq := lemma_everything_bdd_if_KL_bdd_part3 P c μ β hγ₀ hγ₁ hτ hR_nn hh₀ hφ hβ hh₁ θ₀
    pi₀ hkl n
  exact ((Real.sqrt_sq (norm_nonneg _)).symm.le.trans (Real.sqrt_le_sqrt hsq)).trans (by linarith)

/-- Finite action-space stability (`\label{cor:finite_action_space}`, `L324-329`). -/
theorem cor_finite_action_space [Finite A] [MeasurableSingletonClass A]
    (P : Kernel (S × A) S) [IsMarkovKernel P] (c : BoundedBorelMap (S × A) ℝ)
    (μ : Measure A) [IsProbabilityMeasure μ] (hμ_pos : ∀ a : A, 0 < μ.real {a})
    (β : Measure (S × A)) [IsProbabilityMeasure β] {γ τ h lam : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hτ : 0 ≤ τ) (hh₀ : 0 < h)
    {φ : S × A → EuclideanSpace ℝ (Fin N)} (hφ : HasBoundedFeatures φ)
    (hβ : HasPositiveFeatureCov φ β)
    (hh₁ : h ≤ gammaConst γ φ β / (6 * (1 + γ) ^ 2))
    (θ₀ : EuclideanSpace ℝ (Fin N)) (pi₀ : AdmissiblePolicy S A μ) :
    ∃ R₁ > 0, ∀ n : ℕ, ‖singleLoopTheta P c μ β γ τ h lam hφ θ₀ pi₀ n‖ ≤ R₁ := by
  obtain ⟨R₁, hR₁, hbound⟩ :=
    cor_finite_action_space_uniform P c μ hμ_pos β hγ₀ hγ₁ hτ hφ hβ θ₀ pi₀
  exact ⟨R₁, hR₁, hbound hh₀ hh₁⟩

end FiniteActionStability

section LogDensityAndSmallGammaStability

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] {N : ℕ}

/-- Repaired normalized log-density recursion along Algorithm `algo:single_loop_ac`
(`\label{lemma:log_recursion}`, `L332-338`, `L860-863`), assuming `0 ≤ 1 - τ * lam` and
`0 ≤ lam`. -/
theorem singleLoop_log_recursion (P : Kernel (S × A) S)
    (c : BoundedBorelMap (S × A) ℝ) (μ : Measure A) [IsProbabilityMeasure μ]
    (β : Measure (S × A)) (γ τ h lam : ℝ) {φ : S × A → EuclideanSpace ℝ (Fin N)}
    (hφ : HasBoundedFeatures φ) (hτlam : 0 ≤ 1 - τ * lam) (hlam : 0 ≤ lam)
    (θ₀ : EuclideanSpace ℝ (Fin N)) (pi₀ : AdmissiblePolicy S A μ) (n : ℕ) :
    ‖(singleLoopPolicy P c μ β γ τ h lam hφ θ₀ pi₀ (n + 1)).normalizedLogDensityBB‖ ≤
      (1 - τ * lam) *
          ‖(singleLoopPolicy P c μ β γ τ h lam hφ θ₀ pi₀ n).normalizedLogDensityBB‖ +
        2 * lam * ‖singleLoopTheta P c μ β γ τ h lam hφ θ₀ pi₀ (n + 1)‖ := by
  simpa only [singleLoopPolicy_succ] using
    norm_normalizedLogDensityBB_mdNextPolicy_le φ hφ hτlam hlam
      (singleLoopTheta P c μ β γ τ h lam hφ θ₀ pi₀ (n + 1))
      (singleLoopPolicy P c μ β γ τ h lam hφ θ₀ pi₀ n)

private theorem log_iter_sum_bound {a b : ℕ → ℝ} {q lam : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q < 1)
    (hlam : 0 ≤ lam) (ha₀ : 0 ≤ a 0)
    (hstep : ∀ k : ℕ, a (k + 1) ≤ q * a k + 2 * lam * b (k + 1))
    {B : ℝ} (hB : 0 ≤ B) (n : ℕ) (hb : ∀ k ≤ n, b (k + 1) ≤ B) :
    a (n + 1) ≤ a 0 + 2 * lam * B / (1 - q) := by
  have haff := affine_seq_le hq₀ hq₁ (by positivity : 0 ≤ 2 * lam * B) ha₀ n fun r hr ↦
    (hstep r).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hb r hr) (by linarith)))
  simpa only [mul_div_assoc'] using haff

private theorem sqrt_add_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.sqrt (x + y) ≤ Real.sqrt x + Real.sqrt y := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [add_sq, Real.sq_sqrt hx, Real.sq_sqrt hy]
  nlinarith [Real.sqrt_nonneg x, Real.sqrt_nonneg y]

/-- Uniform-in-`(h, lam, n)` bounds on both normalized log-densities `‖l_n‖` and critic
parameters `‖θ^n‖` in the small-`γ` regime of `thm:KL_BDD_small_gamma` (`L344-353`). -/
theorem singleLoop_small_gamma_log_theta_bounds (P : Kernel (S × A) S) [IsMarkovKernel P]
    (c : BoundedBorelMap (S × A) ℝ) (μ : Measure A) [IsProbabilityMeasure μ]
    (β : Measure (S × A)) [IsProbabilityMeasure β] {γ τ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hτ : 0 < τ)
    {φ : S × A → EuclideanSpace ℝ (Fin N)} (hφ : HasBoundedFeatures φ)
    (hβ : HasPositiveFeatureCov φ β)
    (h_small_gamma : 32 * γ ^ 2 / (gammaConst γ φ β) ^ 2 < 1)
    (θ₀ : EuclideanSpace ℝ (Fin N)) (pi₀ : AdmissiblePolicy S A μ) :
    ∃ Rl ≥ 0, ∃ Rtheta ≥ 0,
      ∀ {h lam : ℝ}, 0 < h →
        h ≤ (1 / 2) * min (gammaConst γ φ β / (3 * (1 + γ) ^ 2))
          (((gammaConst γ φ β) ^ 2 - 16 * γ ^ 2) /
            (gammaConst γ φ β * (24 * γ ^ 2 + 3 * (1 + γ) ^ 2))) →
        0 < lam → τ * lam < 1 →
        (∀ n : ℕ,
          ‖(singleLoopPolicy P c μ β γ τ h lam hφ θ₀ pi₀ n).normalizedLogDensityBB‖ ≤ Rl) ∧
        (∀ n : ℕ, ‖singleLoopTheta P c μ β γ τ h lam hφ θ₀ pi₀ n‖ ≤ Rtheta) := by
  let Γ := gammaConst γ φ β
  have hG_pos : 0 < Γ := gammaConst_pos hγ₀ hγ₁ hβ
  have h32 : 32 * γ ^ 2 < Γ ^ 2 := (div_lt_one (sq_pos_of_pos hG_pos)).mp h_small_gamma
  have hnum_pos : 0 < Γ ^ 2 - 16 * γ ^ 2 := by nlinarith [sq_nonneg γ]
  have hden2_pos : 0 < Γ * (24 * γ ^ 2 + 3 * (1 + γ) ^ 2) := by positivity
  let hbar : ℝ := (1 / 2) * min (Γ / (3 * (1 + γ) ^ 2))
    ((Γ ^ 2 - 16 * γ ^ 2) / (Γ * (24 * γ ^ 2 + 3 * (1 + γ) ^ 2)))
  have hbar_pos : 0 < hbar := by dsimp [hbar]; positivity
  have hbar_le1 : hbar ≤ Γ / (6 * (1 + γ) ^ 2) := by
    have hne : (1 + γ) ^ 2 ≠ 0 := by positivity
    exact (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)).trans_eq
      (by field_simp [hne]; ring)
  have h3hbar : 3 * hbar * (1 + γ) ^ 2 < Γ := by
    have hmul : 3 * hbar * (1 + γ) ^ 2 ≤ 3 * (Γ / (6 * (1 + γ) ^ 2)) * (1 + γ) ^ 2 := by gcongr
    have heq : 3 * (Γ / (6 * (1 + γ) ^ 2)) * (1 + γ) ^ 2 = Γ / 2 := by
      have hne : (1 + γ) ^ 2 ≠ 0 := by positivity
      field_simp [hne]; ring
    linarith
  have hbar_lt1 : hbar < Γ / (3 * (1 + γ) ^ 2) :=
    (lt_div_iff₀ (by positivity)).mpr
      (by linarith [show hbar * (3 * (1 + γ) ^ 2) = 3 * hbar * (1 + γ) ^ 2 by ring])
  have hbar_lt2 : hbar < (Γ ^ 2 - 16 * γ ^ 2) / (Γ * (24 * γ ^ 2 + 3 * (1 + γ) ^ 2)) := by
    have hle : hbar ≤ (1 / 2) * ((Γ ^ 2 - 16 * γ ^ 2) / (Γ * (24 * γ ^ 2 + 3 * (1 + γ) ^ 2))) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
    linarith [div_pos hnum_pos hden2_pos]
  have hcontr_sq : 4 * γ ^ 2 * singleLoopAlpha γ φ β hbar < 1 := by
    have hlt_num : hbar * (Γ * (24 * γ ^ 2 + 3 * (1 + γ) ^ 2)) < Γ ^ 2 - 16 * γ ^ 2 :=
      (lt_div_iff₀ hden2_pos).mp hbar_lt2
    have hlt1 : hbar * Γ * (12 * γ ^ 2 + 3 * (1 + γ) ^ 2) < Γ ^ 2 - 8 * γ ^ 2 := by
      nlinarith [sq_nonneg γ, hbar_pos, hG_pos]
    have hlt2 : 4 * γ ^ 2 * (3 * hbar + 2 / Γ) < Γ - 3 * hbar * (1 + γ) ^ 2 := by
      rw [← sub_pos] at hlt1 ⊢
      have heq : Γ - 3 * hbar * (1 + γ) ^ 2 - 4 * γ ^ 2 * (3 * hbar + 2 / Γ) =
          (Γ ^ 2 - 8 * γ ^ 2 - hbar * Γ * (12 * γ ^ 2 + 3 * (1 + γ) ^ 2)) / Γ := by
        field_simp [hG_pos.ne']; ring
      exact heq ▸ div_pos hlt1 hG_pos
    rw [singleLoopAlpha_def, mul_div_assoc']
    exact (div_lt_one (sub_pos.mpr h3hbar)).mpr hlt2
  have halpha_bar_nn : 0 ≤ singleLoopAlpha γ φ β hbar :=
    singleLoopAlpha_nonneg hγ₀ hγ₁ hβ hbar_pos.le h3hbar
  let κ : ℝ := 2 * γ * Real.sqrt (singleLoopAlpha γ φ β hbar)
  have hκ₀ : 0 ≤ κ := by positivity
  have hκ_sq : κ ^ 2 < 1 := by
    have heq : κ ^ 2 = 4 * γ ^ 2 * singleLoopAlpha γ φ β hbar := by
      dsimp [κ]; rw [mul_pow, mul_pow, Real.sq_sqrt halpha_bar_nn]; ring
    linarith
  have hκ₁ : κ < 1 := by nlinarith [hκ₀]
  let C_const : ℝ := Real.sqrt (‖θ₀‖ ^ 2 + ‖c‖ ^ 2 * singleLoopAlpha γ φ β hbar)
  let c_add : ℝ := ‖pi₀.normalizedLogDensityBB‖ + (2 / τ) * C_const
  have hc_add : 0 ≤ c_add := by positivity
  let Rl : ℝ := ‖pi₀.normalizedLogDensityBB‖ + c_add / (1 - κ)
  have hRl_nn : 0 ≤ Rl := add_nonneg (norm_nonneg _) (div_nonneg hc_add (sub_pos.mpr hκ₁).le)
  let Rtheta : ℝ :=
    Real.sqrt (‖θ₀‖ ^ 2 + (τ ^ 2 * γ ^ 2 * Rl ^ 2 + ‖c‖ ^ 2) * singleLoopAlpha γ φ β hbar)
  refine ⟨Rl, hRl_nn, Rtheta, Real.sqrt_nonneg _, fun {h lam} hh₀ hh_le hlam hτlam ↦ ?_⟩
  change h ≤ hbar at hh_le
  have hh_lt : h < Γ / (3 * (1 + γ) ^ 2) := hh_le.trans_lt hbar_lt1
  have halpha_le : singleLoopAlpha γ φ β h ≤ singleLoopAlpha γ φ β hbar :=
    singleLoopAlpha_mono hγ₀ hγ₁ hβ hh₀.le hh_le h3hbar
  let lNorm : ℕ → ℝ := fun n ↦
    ‖(singleLoopPolicy P c μ β γ τ h lam hφ θ₀ pi₀ n).normalizedLogDensityBB‖
  let thetaNorm : ℕ → ℝ := fun n ↦ ‖singleLoopTheta P c μ β γ τ h lam hφ θ₀ pi₀ n‖
  have hl_rec : ∀ n : ℕ, lNorm (n + 1) ≤ κ * prefixSup lNorm n + c_add := by
    intro n
    let L := prefixSup lNorm n
    have hL_nn : 0 ≤ L := prefixSup_nonneg (fun _ ↦ norm_nonneg _) n
    let B := τ * γ * Real.sqrt (singleLoopAlpha γ φ β hbar) * L + C_const
    have hθ_bnd : ∀ k ≤ n, thetaNorm (k + 1) ≤ B := by
      intro k hk
      have hrec := lemma_theta_recursion_1 P c μ β hγ₀ hγ₁ hτ.le hh₀ hφ hβ hh_lt θ₀ pi₀ lNorm
        (fun _ ↦ norm_nonneg _) (fun r s ↦
          (singleLoopPolicy P c μ β γ τ h lam hφ θ₀ pi₀
            r).toReal_klDiv_toKernel_le_norm_normalizedLogDensityBB s) k
      have hLk_sq : (prefixSup lNorm k) ^ 2 ≤ L ^ 2 :=
        pow_le_pow_left₀ (prefixSup_nonneg (fun _ ↦ norm_nonneg _) k) (prefixSup_mono hk) 2
      have hm1 : τ ^ 2 * γ ^ 2 * singleLoopAlpha γ φ β h * (prefixSup lNorm k) ^ 2 ≤
          τ ^ 2 * γ ^ 2 * singleLoopAlpha γ φ β hbar * L ^ 2 :=
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left halpha_le (by positivity))
          (sq_nonneg _)).trans (mul_le_mul_of_nonneg_left hLk_sq (by positivity))
      have hm2 : ‖c‖ ^ 2 * singleLoopAlpha γ φ β h ≤ ‖c‖ ^ 2 * singleLoopAlpha γ φ β hbar :=
        mul_le_mul_of_nonneg_left halpha_le (sq_nonneg _)
      have hsq_le : thetaNorm (k + 1) ^ 2 ≤
          τ ^ 2 * γ ^ 2 * singleLoopAlpha γ φ β hbar * L ^ 2 +
            (‖θ₀‖ ^ 2 + ‖c‖ ^ 2 * singleLoopAlpha γ φ β hbar) := by linarith
      have hsqrt_prod :
          Real.sqrt (τ ^ 2 * γ ^ 2 * singleLoopAlpha γ φ β hbar * L ^ 2) =
            τ * γ * Real.sqrt (singleLoopAlpha γ φ β hbar) * L := by
        rw [show τ ^ 2 * γ ^ 2 * singleLoopAlpha γ φ β hbar * L ^ 2 =
            (τ * γ * L) ^ 2 * singleLoopAlpha γ φ β hbar by ring,
          Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
        ring
      exact ((Real.sqrt_sq (norm_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt hsq_le)).trans
        ((sqrt_add_le (by positivity) (by positivity)).trans_eq (by rw [hsqrt_prod]))
    have hq₀ : 0 ≤ 1 - τ * lam := sub_nonneg.mpr hτlam.le
    have hsum := log_iter_sum_bound (a := lNorm) (b := thetaNorm) hq₀
      (by linarith [mul_pos hτ hlam]) hlam.le (norm_nonneg _ : 0 ≤ lNorm 0)
      (singleLoop_log_recursion P c μ β γ τ h lam hφ hq₀ hlam.le θ₀ pi₀)
      (by positivity) n hθ_bnd
    have h0 : lNorm 0 = ‖pi₀.normalizedLogDensityBB‖ := by simp [lNorm]
    have hfrac : 2 * lam * B / (1 - (1 - τ * lam)) = κ * L + (2 / τ) * C_const := by
      rw [show 1 - (1 - τ * lam) = τ * lam by ring]; dsimp [B, κ]; field_simp [hlam.ne', hτ.ne']
    linarith [hsum, h0, hfrac]
  have hl_bnd : ∀ n : ℕ, lNorm n ≤ Rl :=
    seq_le_of_sup_sequence_bound (fun _ ↦ norm_nonneg _) hc_add hκ₀ hκ₁ hl_rec
  refine ⟨hl_bnd, fun n ↦ ?_⟩
  cases n with
  | zero =>
    rw [singleLoopTheta_zero]
    exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le
      (Real.sqrt_le_sqrt (le_add_of_nonneg_right (mul_nonneg (by positivity) halpha_bar_nn)))
  | succ k =>
    have hrec := lemma_theta_recursion_1 P c μ β hγ₀ hγ₁ hτ.le hh₀ hφ hβ hh_lt θ₀ pi₀
      (fun _ ↦ Rl) (fun _ ↦ hRl_nn) (fun r s ↦
        (AdmissiblePolicy.toReal_klDiv_toKernel_le_norm_normalizedLogDensityBB
          (singleLoopPolicy P c μ β γ τ h lam hφ θ₀ pi₀ r) s).trans (hl_bnd r)) k
    have hsup : prefixSup (fun _ : ℕ ↦ Rl) k = Rl := le_antisymm
      (prefixSup_le_iff.mpr fun _ _ ↦ le_rfl) (le_prefixSup (a := fun _ : ℕ ↦ Rl) (Nat.zero_le k))
    rw [hsup] at hrec
    have hm1 : τ ^ 2 * γ ^ 2 * singleLoopAlpha γ φ β h * Rl ^ 2 ≤
        τ ^ 2 * γ ^ 2 * singleLoopAlpha γ φ β hbar * Rl ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left halpha_le (by positivity)) (sq_nonneg _)
    have hm2 : ‖c‖ ^ 2 * singleLoopAlpha γ φ β h ≤ ‖c‖ ^ 2 * singleLoopAlpha γ φ β hbar :=
      mul_le_mul_of_nonneg_left halpha_le (sq_nonneg _)
    exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt (by linarith))

/-- Small-discount KL and critic parameter stability for Algorithm `algo:single_loop_ac` in
general action spaces (`\label{thm:KL_BDD_small_gamma}`, `L344-353`). -/
theorem thm_KL_BDD_small_gamma (P : Kernel (S × A) S) [IsMarkovKernel P]
    (c : BoundedBorelMap (S × A) ℝ) (μ : Measure A) [IsProbabilityMeasure μ]
    (β : Measure (S × A)) [IsProbabilityMeasure β] {γ τ h lam : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hτ : 0 < τ) (hlam : 0 < lam) (hτlam : τ * lam < 1)
    {φ : S × A → EuclideanSpace ℝ (Fin N)} (hφ : HasBoundedFeatures φ)
    (hβ : HasPositiveFeatureCov φ β)
    (h_small_gamma : 32 * γ ^ 2 / (gammaConst γ φ β) ^ 2 < 1)
    (hh₀ : 0 < h)
    (hh₁ : h ≤ (1 / 2) * min (gammaConst γ φ β / (3 * (1 + γ) ^ 2))
      (((gammaConst γ φ β) ^ 2 - 16 * γ ^ 2) /
        (gammaConst γ φ β * (24 * γ ^ 2 + 3 * (1 + γ) ^ 2))))
    (θ₀ : EuclideanSpace ℝ (Fin N)) (pi₀ : AdmissiblePolicy S A μ) :
    ∃ R₂ ≥ 0, ∀ (n : ℕ) (s : S),
      (klDiv ((singleLoopPolicy P c μ β γ τ h lam hφ θ₀ pi₀ n).toKernel s) μ).toReal +
        ‖singleLoopTheta P c μ β γ τ h lam hφ θ₀ pi₀ n‖ ≤ R₂ := by
  obtain ⟨Rl, hRl, Rtheta, hRtheta, hbounds⟩ :=
    singleLoop_small_gamma_log_theta_bounds P c μ β hγ₀ hγ₁ hτ hφ hβ h_small_gamma θ₀ pi₀
  obtain ⟨hl, htheta⟩ := hbounds hh₀ hh₁ hlam hτlam
  refine ⟨Rl + Rtheta, add_nonneg hRl hRtheta, fun n s ↦ add_le_add ?_ (htheta n)⟩
  exact (AdmissiblePolicy.toReal_klDiv_toKernel_le_norm_normalizedLogDensityBB
    (singleLoopPolicy P c μ β γ τ h lam hφ θ₀ pi₀ n) s).trans (hl n)

end LogDensityAndSmallGammaStability

section LipschitzAndConvergence

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] {N : ℕ}

/-- Uniform-in-sequence repaired Q-value continuity (`\label{thm:lipschitz_holder}`, `L364-368`):
for any uniform normalized log-density bound `R ≥ 0`, there exist sequence-independent
constants `α₁, α₂ > 0` yielding the Hölder-Lipschitz `Q`-value bound for every admissible
policy sequence bounded by `R`. -/
theorem thm_lipschitz_holder_repaired_uniform (P : Kernel (S × A) S) [IsMarkovKernel P]
    (c : BoundedBorelMap (S × A) ℝ) (μ : Measure A) [IsProbabilityMeasure μ]
    {γ τ R : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hτ : 0 ≤ τ) (hR : 0 ≤ R) :
    ∃ α₁ > 0, ∃ α₂ > 0, ∀ (piSeq : ℕ → AdmissiblePolicy S A μ),
      (∀ n : ℕ, ‖(piSeq n).normalizedLogDensityBB‖ ≤ R) →
      ∀ (D : ℕ → ℝ), (∀ n : ℕ, 0 ≤ D n) →
      (∀ (n : ℕ) (s : S),
        (klDiv ((piSeq (n + 1)).toKernel s) ((piSeq n).toKernel s)).toReal ≤ D n) →
      ∀ n : ℕ,
        ‖policyQValueBB P c μ γ τ hγ₀ hγ₁ (piSeq (n + 1)) -
            policyQValueBB P c μ γ τ hγ₀ hγ₁ (piSeq n)‖ ≤
          α₁ * Real.sqrt (D n) + α₂ * D n := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  let Qbnd : ℝ := (‖c‖ + τ * γ * R) / (1 - γ)
  have hQbnd : 0 ≤ Qbnd := div_nonneg (by positivity) h1γ.le
  let α₁ : ℝ := (γ / (1 - γ)) * Qbnd * Real.sqrt 2 + (τ * γ / (1 - γ)) * R * Real.sqrt 2 + 1
  let α₂ : ℝ := τ * γ / (1 - γ) + 1
  refine ⟨α₁, by positivity, α₂, by positivity, fun piSeq hnorm D hD_nn hD n ↦ ?_⟩
  have hkl_mu (s : S) : (klDiv ((piSeq n).toKernel s) μ).toReal ≤ R :=
    ((piSeq n).toReal_klDiv_toKernel_le_norm_normalizedLogDensityBB s).trans (hnorm n)
  have hQ_le := norm_policyQValueBB_le_of_kl_bound P c μ γ τ hγ₀ hγ₁ hτ hR (piSeq n) hkl_mu
  have hsub := norm_policyQValueBB_sub_le P c μ γ τ hγ₀ hγ₁ hτ (hD_nn n) (piSeq (n + 1))
    (piSeq n) (hD n)
  have hsqrt_eq : Real.sqrt (2 * D n) = Real.sqrt 2 * Real.sqrt (D n) :=
    Real.sqrt_mul (by norm_num) (D n)
  have hsqrt_nn : 0 ≤ Real.sqrt (D n) := Real.sqrt_nonneg _
  have hterm1 :
      (γ / (1 - γ)) * ‖policyQValueBB P c μ γ τ hγ₀ hγ₁ (piSeq n)‖ * Real.sqrt (2 * D n) ≤
        ((γ / (1 - γ)) * Qbnd * Real.sqrt 2) * Real.sqrt (D n) := by
    rw [hsqrt_eq]
    have hmul : (γ / (1 - γ)) * ‖policyQValueBB P c μ γ τ hγ₀ hγ₁ (piSeq n)‖ *
          (Real.sqrt 2 * Real.sqrt (D n)) ≤
        (γ / (1 - γ)) * Qbnd * (Real.sqrt 2 * Real.sqrt (D n)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQ_le (div_nonneg hγ₀ h1γ.le))
        (by positivity)
    exact hmul.trans_eq (by ring)
  have hterm2 :
      (τ * γ / (1 - γ)) * (D n + ‖(piSeq n).normalizedLogDensityBB‖ * Real.sqrt (2 * D n)) ≤
        (τ * γ / (1 - γ)) * D n + ((τ * γ / (1 - γ)) * R * Real.sqrt 2) * Real.sqrt (D n) := by
    rw [hsqrt_eq, mul_add]
    refine add_le_add le_rfl ?_
    have hmul : (τ * γ / (1 - γ)) * (‖(piSeq n).normalizedLogDensityBB‖ *
          (Real.sqrt 2 * Real.sqrt (D n))) ≤
        (τ * γ / (1 - γ)) * (R * (Real.sqrt 2 * Real.sqrt (D n))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hnorm n) (by positivity))
        (div_nonneg (mul_nonneg hτ hγ₀) h1γ.le)
    exact hmul.trans_eq (by ring)
  exact hsub.trans (by have hD_le := hD_nn n; nlinarith)

/-- Repaired Q-value continuity (`\label{thm:lipschitz_holder}`, `L364-368`): under a uniform
bound `∀ n, ‖(piSeq n).normalizedLogDensityBB‖ ≤ R`, `‖Q^{n+1} - Q^n‖` is Hölder-Lipschitz
bounded in `sup_s KL(π^{n+1}(·|s) | π^n(·|s))`. -/
theorem thm_lipschitz_holder_repaired (P : Kernel (S × A) S) [IsMarkovKernel P]
    (c : BoundedBorelMap (S × A) ℝ) (μ : Measure A) [IsProbabilityMeasure μ]
    {γ τ R : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hτ : 0 ≤ τ) (hR : 0 ≤ R)
    (piSeq : ℕ → AdmissiblePolicy S A μ)
    (hnorm : ∀ n : ℕ, ‖(piSeq n).normalizedLogDensityBB‖ ≤ R) :
    ∃ α₁ > 0, ∃ α₂ > 0, ∀ (D : ℕ → ℝ), (∀ n : ℕ, 0 ≤ D n) →
      (∀ (n : ℕ) (s : S),
        (klDiv ((piSeq (n + 1)).toKernel s) ((piSeq n).toKernel s)).toReal ≤ D n) →
      ∀ n : ℕ,
        ‖policyQValueBB P c μ γ τ hγ₀ hγ₁ (piSeq (n + 1)) -
            policyQValueBB P c μ γ τ hγ₀ hγ₁ (piSeq n)‖ ≤
          α₁ * Real.sqrt (D n) + α₂ * D n := by
  obtain ⟨α₁, hα₁, α₂, hα₂, hbound⟩ :=
    thm_lipschitz_holder_repaired_uniform P c μ hγ₀ hγ₁ hτ hR
  exact ⟨α₁, hα₁, α₂, hα₂, hbound piSeq hnorm⟩

private theorem toReal_klDiv_admissible_le_two_norm {μ : Measure A} [IsProbabilityMeasure μ]
    (pi₁ pi₂ : AdmissiblePolicy S A μ) (s : S) :
    (klDiv (pi₁.toKernel s) (pi₂.toKernel s)).toReal ≤
      2 * ‖pi₁.potential‖ + 2 * ‖pi₂.potential‖ := by
  rw [pi₁.toReal_klDiv_toKernel_toKernel_eq pi₂ s]
  have hint : Integrable (fun a ↦ pi₁.logDensity s a - pi₂.logDensity s a) (pi₁.toKernel s) :=
    ((pi₁.logDensityBB - pi₂.logDensityBB).compL (fun a ↦ (s, a))
      measurable_prodMk_left).integrable (pi₁.toKernel s) |>.congr
      (ae_of_all _ fun a ↦ by simp [BoundedBorelMap.compL_apply])
  calc ∫ a, (pi₁.logDensity s a - pi₂.logDensity s a) ∂(pi₁.toKernel s)
      ≤ ∫ _ : A, (2 * ‖pi₁.potential‖ + 2 * ‖pi₂.potential‖) ∂(pi₁.toKernel s) :=
        integral_mono hint (integrable_const _) fun a ↦
          (le_abs_self _).trans ((abs_sub _ _).trans
            (add_le_add (pi₁.abs_logDensity_le s a) (pi₂.abs_logDensity_le s a)))
    _ = 2 * ‖pi₁.potential‖ + 2 * ‖pi₂.potential‖ := by
        rw [integral_const, probReal_univ, smul_eq_mul, one_mul]

/-- Exact `iSup`-form of repaired `thm:lipschitz_holder`. -/
theorem thm_lipschitz_holder_repaired_iSup (P : Kernel (S × A) S) [IsMarkovKernel P]
    (c : BoundedBorelMap (S × A) ℝ) (μ : Measure A) [IsProbabilityMeasure μ]
    {γ τ R : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hτ : 0 ≤ τ) (hR : 0 ≤ R)
    (piSeq : ℕ → AdmissiblePolicy S A μ)
    (hnorm : ∀ n : ℕ, ‖(piSeq n).normalizedLogDensityBB‖ ≤ R) :
    ∃ α₁ > 0, ∃ α₂ > 0, ∀ n : ℕ,
      ‖policyQValueBB P c μ γ τ hγ₀ hγ₁ (piSeq (n + 1)) -
          policyQValueBB P c μ γ τ hγ₀ hγ₁ (piSeq n)‖ ≤
        α₁ * Real.sqrt (⨆ s : S,
            (klDiv ((piSeq (n + 1)).toKernel s) ((piSeq n).toKernel s)).toReal) +
          α₂ * ⨆ s : S,
            (klDiv ((piSeq (n + 1)).toKernel s) ((piSeq n).toKernel s)).toReal := by
  obtain ⟨α₁, hα₁, α₂, hα₂, hbound⟩ :=
    thm_lipschitz_holder_repaired P c μ hγ₀ hγ₁ hτ hR piSeq hnorm
  let D : ℕ → ℝ := fun n ↦ ⨆ s : S,
    (klDiv ((piSeq (n + 1)).toKernel s) ((piSeq n).toKernel s)).toReal
  have hD_bdd (n : ℕ) : BddAbove (Set.range fun s : S ↦
      (klDiv ((piSeq (n + 1)).toKernel s) ((piSeq n).toKernel s)).toReal) :=
    ⟨2 * ‖(piSeq (n + 1)).potential‖ + 2 * ‖(piSeq n).potential‖,
      fun _ ⟨s, hs⟩ ↦ hs ▸ toReal_klDiv_admissible_le_two_norm (piSeq (n + 1)) (piSeq n) s⟩
  have hD_nn (n : ℕ) : 0 ≤ D n := by
    by_cases hS : Nonempty S
    · obtain ⟨s₀⟩ := hS
      exact ENNReal.toReal_nonneg.trans (le_ciSup (hD_bdd n) s₀)
    · have : IsEmpty S := not_nonempty_iff.mp hS
      simp [D]
  exact ⟨α₁, hα₁, α₂, hα₂, hbound D hD_nn fun n s ↦ le_ciSup (hD_bdd n) s⟩

/-- Single-step critic error contraction (`L1037-1046`): for `0 ≤ h ≤ Γ / (2 * (1 + γ))`,
`‖θ^{n+1} - θ_{π^n}‖^2 ≤ (1 - h * Γ) * ‖θ^n - θ_{π^n}‖^2`. -/
theorem singleLoop_theta_error_step (P : Kernel (S × A) S) [IsMarkovKernel P]
    (c : BoundedBorelMap (S × A) ℝ) (μ : Measure A) [IsProbabilityMeasure μ]
    (β : Measure (S × A)) [IsProbabilityMeasure β] {γ τ h lam : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {φ : S × A → EuclideanSpace ℝ (Fin N)} (hφ : HasBoundedFeatures φ)
    (hh₀ : 0 ≤ h) (hh₁ : h ≤ gammaConst γ φ β / (2 * (1 + γ)))
    (θ₀ : EuclideanSpace ℝ (Fin N)) (pi₀ : AdmissiblePolicy S A μ) (n : ℕ)
    (θPi : EuclideanSpace ℝ (Fin N))
    (hθPi : ∀ sa : S × A,
      policyQValueBB P c μ γ τ hγ₀ hγ₁
        (singleLoopPolicy P c μ β γ τ h lam hφ θ₀ pi₀ n) sa = linearQApprox φ θPi sa) :
    ‖singleLoopTheta P c μ β γ τ h lam hφ θ₀ pi₀ (n + 1) - θPi‖ ^ 2 ≤
      (1 - h * gammaConst γ φ β) *
        ‖singleLoopTheta P c μ β γ τ h lam hφ θ₀ pi₀ n - θPi‖ ^ 2 := by
  let θ := singleLoopTheta P c μ β γ τ h lam hφ θ₀ pi₀ n
  let pi := singleLoopPolicy P c μ β γ τ h lam hφ θ₀ pi₀ n
  let g := semiGradient P c μ β γ τ hφ θ pi.toKernel
  have hnorm_eq :
      ‖singleLoopTheta P c μ β γ τ h lam hφ θ₀ pi₀ (n + 1) - θPi‖ ^ 2 =
        ‖θ - θPi‖ ^ 2 + h ^ 2 * ‖g‖ ^ 2 + 2 * h * (-inner ℝ g (θ - θPi)) := by
    rw [show singleLoopTheta P c μ β γ τ h lam hφ θ₀ pi₀ (n + 1) - θPi = (θ - θPi) - h • g by
        rw [singleLoopTheta_succ]; dsimp [θ, pi, g]; abel,
      norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_comm g (θ - θPi)]
    ring
  have hgsq := lemma_bound_g_squared P c μ β hγ₀ hγ₁ τ hφ pi θ θPi hθPi
  have hneg := neg_inner_semiGradient_sub_le P c μ β hγ₀ hγ₁ τ hφ pi θ θPi hθPi
  have hmul1 : h ^ 2 * ‖g‖ ^ 2 ≤ h ^ 2 * (2 * (1 + γ) * ‖θ - θPi‖ ^ 2) :=
    mul_le_mul_of_nonneg_left hgsq (sq_nonneg h)
  have hmul2 : 2 * h * (-inner ℝ g (θ - θPi)) ≤ 2 * h * (-gammaConst γ φ β * ‖θ - θPi‖ ^ 2) :=
    mul_le_mul_of_nonneg_left hneg (by linarith)
  have hden : 0 < 2 * (1 + γ) := by positivity
  have hstep_neg : 2 * (1 + γ) * h ^ 2 - h * gammaConst γ φ β ≤ 0 := by
    have h2 : h * (2 * (1 + γ)) ≤ gammaConst γ φ β := (le_div_iff₀ hden).mp hh₁
    nlinarith
  have heq : ‖θ - θPi‖ ^ 2 + h ^ 2 * (2 * (1 + γ) * ‖θ - θPi‖ ^ 2) +
      2 * h * (-gammaConst γ φ β * ‖θ - θPi‖ ^ 2) =
      (1 - h * gammaConst γ φ β) * ‖θ - θPi‖ ^ 2 +
        (2 * (1 + γ) * h ^ 2 - h * gammaConst γ φ β) * ‖θ - θPi‖ ^ 2 := by ring
  rw [hnorm_eq]
  have hnonpos : (2 * (1 + γ) * h ^ 2 - h * gammaConst γ φ β) * ‖θ - θPi‖ ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hstep_neg (sq_nonneg _)
  linarith

private theorem norm_add_sq_le_young {E : Type*} [NormedAddCommGroup E] (u v : E) {ε : ℝ}
    (hε : 0 < ε) :
    ‖u + v‖ ^ 2 ≤ (1 + ε) * ‖u‖ ^ 2 + (1 + 1 / ε) * ‖v‖ ^ 2 := by
  have htri : ‖u + v‖ ^ 2 ≤ (‖u‖ + ‖v‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u v) 2
  have hyoung : 2 * ‖u‖ * ‖v‖ ≤ ε * ‖u‖ ^ 2 + (1 / ε) * ‖v‖ ^ 2 := by
    have hsq : 0 ≤ (ε * ‖u‖ - ‖v‖) ^ 2 / ε := div_nonneg (sq_nonneg _) hε.le
    have hid : ε * ‖u‖ ^ 2 + (1 / ε) * ‖v‖ ^ 2 - 2 * ‖u‖ * ‖v‖ =
        (ε * ‖u‖ - ‖v‖) ^ 2 / ε := by
      field_simp [hε.ne']; ring
    linarith
  linarith [show (‖u‖ + ‖v‖) ^ 2 = ‖u‖ ^ 2 + 2 * ‖u‖ * ‖v‖ + ‖v‖ ^ 2 by ring]

/-- Critic tracking-error recursion (`L1047-1054`) indexed at `n + 1` vs `n` for all `n : ℕ`. -/
theorem singleLoop_theta_error_recursion (P : Kernel (S × A) S) [IsMarkovKernel P]
    (c : BoundedBorelMap (S × A) ℝ) (μ : Measure A) [IsProbabilityMeasure μ]
    (β : Measure (S × A)) [IsProbabilityMeasure β] {γ τ h lam : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {φ : S × A → EuclideanSpace ℝ (Fin N)} (hφ : HasBoundedFeatures φ)
    (hβ : HasPositiveFeatureCov φ β) (hh₀ : 0 < h)
    (hh₁ : h ≤ gammaConst γ φ β / (6 * (1 + γ) ^ 2))
    (θ₀ : EuclideanSpace ℝ (Fin N)) (pi₀ : AdmissiblePolicy S A μ)
    (θPi : ℕ → EuclideanSpace ℝ (Fin N))
    (hθPi : ∀ (k : ℕ) (sa : S × A),
      policyQValueBB P c μ γ τ hγ₀ hγ₁
        (singleLoopPolicy P c μ β γ τ h lam hφ θ₀ pi₀ k) sa = linearQApprox φ (θPi k) sa)
    (n : ℕ) :
    ‖singleLoopTheta P c μ β γ τ h lam hφ θ₀ pi₀ (n + 2) - θPi (n + 1)‖ ^ 2 ≤
      (1 - h * gammaConst γ φ β / 2) *
          ‖singleLoopTheta P c μ β γ τ h lam hφ θ₀ pi₀ (n + 1) - θPi n‖ ^ 2 +
        (2 / (h * gammaConst γ φ β)) * ‖θPi (n + 1) - θPi n‖ ^ 2 := by
  let Γ := gammaConst γ φ β
  have hG_pos : 0 < Γ := gammaConst_pos hγ₀ hγ₁ hβ
  have hG_le : Γ ≤ 1 := (gammaConst_le_one_sub_sqrt hγ₀ hγ₁ hφ hβ).trans
    (sub_le_self 1 (Real.sqrt_nonneg γ))
  have hh_half : h ≤ Γ / (2 * (1 + γ)) := by
    refine hh₁.trans (div_le_div_of_nonneg_left hG_pos.le (by positivity) ?_)
    nlinarith
  have h1γ_sq : 1 ≤ (1 + γ) ^ 2 := by nlinarith
  have hh_le_sixth : h ≤ 1 / 6 := by
    calc h ≤ Γ / (6 * (1 + γ) ^ 2) := hh₁
      _ ≤ 1 / (6 * 1) := div_le_div₀ (by norm_num) hG_le (by norm_num) (by nlinarith)
      _ = 1 / 6 := by norm_num
  have hhG_pos : 0 < h * Γ := mul_pos hh₀ hG_pos
  have hhG_lt : h * Γ < 1 := by nlinarith
  have h1hG_pos : 0 < 1 - h * Γ := sub_pos.mpr hhG_lt
  have hstep := singleLoop_theta_error_step P c μ β hγ₀ hγ₁ hφ hh₀.le hh_half θ₀ pi₀
    (n + 1) (θPi (n + 1)) (hθPi (n + 1))
  let u := singleLoopTheta P c μ β γ τ h lam hφ θ₀ pi₀ (n + 1) - θPi n
  let v := θPi n - θPi (n + 1)
  have huv : singleLoopTheta P c μ β γ τ h lam hφ θ₀ pi₀ (n + 1) - θPi (n + 1) = u + v := by
    dsimp [u, v]; abel
  let ε : ℝ := h * Γ / (2 * (1 - h * Γ))
  have hε_pos : 0 < ε := by positivity
  have hyoung := norm_add_sq_le_young u v hε_pos
  rw [← huv, norm_sub_rev (θPi n) (θPi (n + 1))] at hyoung
  have hmul := mul_le_mul_of_nonneg_left hyoung h1hG_pos.le
  have hc1 : (1 - h * Γ) * (1 + ε) = 1 - h * Γ / 2 := by
    dsimp [ε]; field_simp [h1hG_pos.ne']; ring
  have hc2 : (1 - h * Γ) * (1 + 1 / ε) ≤ 2 / (h * Γ) := by
    have heq : (1 - h * Γ) * (1 + 1 / ε) = (2 - h * Γ) * (1 - h * Γ) / (h * Γ) := by
      dsimp [ε]; field_simp [h1hG_pos.ne', hhG_pos.ne']; ring
    rw [heq]
    refine div_le_div_of_nonneg_right ?_ hhG_pos.le
    nlinarith
  calc ‖singleLoopTheta P c μ β γ τ h lam hφ θ₀ pi₀ (n + 2) - θPi (n + 1)‖ ^ 2
      ≤ (1 - h * Γ) * ‖u + v‖ ^ 2 := by rw [← huv]; exact hstep
    _ ≤ (1 - h * Γ) * ((1 + ε) * ‖u‖ ^ 2 + (1 + 1 / ε) * ‖θPi (n + 1) - θPi n‖ ^ 2) := by
          rw [← huv]; exact hmul
    _ = (1 - h * Γ) * (1 + ε) * ‖u‖ ^ 2 +
          (1 - h * Γ) * (1 + 1 / ε) * ‖θPi (n + 1) - θPi n‖ ^ 2 := by ring
    _ ≤ (1 - h * Γ / 2) * ‖u‖ ^ 2 + (2 / (h * Γ)) * ‖θPi (n + 1) - θPi n‖ ^ 2 :=
        add_le_add (by rw [hc1]) (mul_le_mul_of_nonneg_right hc2 (sq_nonneg _))

private theorem sq_sum_range_le_mul_sum_sq (e : ℕ → ℝ) (n : ℕ) :
    (∑ k ∈ Finset.range n, e k) ^ 2 ≤ (n : ℝ) * ∑ k ∈ Finset.range n, e k ^ 2 := by
  have hnonneg : 0 ≤ ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, (e i - e j) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  have hexp : ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, (e i - e j) ^ 2 =
      2 * (n : ℝ) * ∑ i ∈ Finset.range n, e i ^ 2 - 2 * (∑ i ∈ Finset.range n, e i) ^ 2 := by
    have h1 : ∀ i : ℕ, ∑ j ∈ Finset.range n, (e i - e j) ^ 2 =
        (n : ℝ) * e i ^ 2 - (2 * ∑ j ∈ Finset.range n, e j) * e i +
          ∑ j ∈ Finset.range n, e j ^ 2 := fun i ↦ by
      simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum]; ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  linarith

private theorem error_sum_avg_bound {e : ℕ → ℝ} (he_nn : ∀ k, 0 ≤ e k)
    {e₀_bnd M_move h Γ lam : ℝ} (he₀_nn : 0 ≤ e₀_bnd) (he₀ : e 0 ≤ e₀_bnd)
    (hM : 0 ≤ M_move) (hh : 0 < h) (hG : 0 < Γ) (hhG : h * Γ < 1) (hlam : 0 ≤ lam)
    (hrec : ∀ m : ℕ,
      e (m + 1) ^ 2 ≤ (1 - h * Γ / 2) * e m ^ 2 + (2 / (h * Γ)) * (M_move * lam) ^ 2)
    {n : ℕ} (hn : 0 < n) :
    (1 / (n : ℝ)) * ∑ k ∈ Finset.range n, e k ≤
      (Real.sqrt (2 / Γ) * e₀_bnd) * (1 / Real.sqrt (n * h)) + (2 * M_move / Γ) * (lam / h) := by
  let q : ℝ := 1 - h * Γ / 2
  let B : ℝ := (2 / (h * Γ)) * (M_move * lam) ^ 2
  have hq₀ : 0 ≤ q := by dsimp [q]; linarith
  have hq₁ : q < 1 := by dsimp [q]; linarith [mul_pos hh hG]
  have h1q : 0 < 1 - q := sub_pos.mpr hq₁
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hk_bnd (k : ℕ) : e k ^ 2 ≤ q ^ k * e₀_bnd ^ 2 + B / (1 - q) := by
    have hpow : e k ^ 2 ≤ q ^ k * e 0 ^ 2 + ((1 - q ^ k) / (1 - q)) * B := by
      induction k with
      | zero => simp
      | succ k ih =>
        calc e (k + 1) ^ 2 ≤ q * e k ^ 2 + B := hrec k
          _ ≤ q * (q ^ k * e 0 ^ 2 + ((1 - q ^ k) / (1 - q)) * B) + B := by gcongr
          _ = q ^ (k + 1) * e 0 ^ 2 + ((1 - q ^ (k + 1)) / (1 - q)) * B := by
              field_simp [h1q.ne']; ring
    have h1 : q ^ k * e 0 ^ 2 ≤ q ^ k * e₀_bnd ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (he_nn 0) he₀ 2) (pow_nonneg hq₀ _)
    have h2 : ((1 - q ^ k) / (1 - q)) * B ≤ B / (1 - q) := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right
        (mul_le_of_le_one_left hB (sub_le_self 1 (pow_nonneg hq₀ _))) h1q.le
    linarith
  have hB_eq : B / (1 - q) = (2 * M_move * lam / (h * Γ)) ^ 2 := by
    rw [show 1 - q = h * Γ / 2 by dsimp [q]; ring]; dsimp [B]; field_simp [hh.ne', hG.ne']
  have hgeom : ∑ k ∈ Finset.range n, q ^ k ≤ 2 / (h * Γ) := by
    rw [geom_sum_eq hq₁.ne, ← neg_div_neg_eq, neg_sub, neg_sub,
      show 1 - q = h * Γ / 2 by dsimp [q]; ring]
    exact (div_le_div_of_nonneg_right (sub_le_self 1 (pow_nonneg hq₀ _)) (by positivity)).trans_eq
      (by ring)
  have hsum_sq : ∑ k ∈ Finset.range n, e k ^ 2 ≤
      e₀_bnd ^ 2 * (2 / (h * Γ)) + (n : ℝ) * (2 * M_move * lam / (h * Γ)) ^ 2 := by
    calc ∑ k ∈ Finset.range n, e k ^ 2
        ≤ ∑ k ∈ Finset.range n, (q ^ k * e₀_bnd ^ 2 + B / (1 - q)) :=
          Finset.sum_le_sum fun k _ ↦ hk_bnd k
      _ = e₀_bnd ^ 2 * (∑ k ∈ Finset.range n, q ^ k) + (n : ℝ) * (B / (1 - q)) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_range,
            nsmul_eq_mul]; ring
      _ ≤ e₀_bnd ^ 2 * (2 / (h * Γ)) + (n : ℝ) * (2 * M_move * lam / (h * Γ)) ^ 2 := by
          rw [hB_eq]; exact add_le_add (mul_le_mul_of_nonneg_left hgeom (sq_nonneg e₀_bnd)) le_rfl
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let x : ℝ := (1 / (n : ℝ)) * ∑ k ∈ Finset.range n, e k
  let u : ℝ := Real.sqrt (2 / Γ) * e₀_bnd * (1 / Real.sqrt (n * h))
  let v : ℝ := (2 * M_move / Γ) * (lam / h)
  have hx_le : x ^ 2 ≤ (1 / (n : ℝ)) * ∑ k ∈ Finset.range n, e k ^ 2 := by
    dsimp [x]; rw [mul_pow, one_div_pow, one_div, inv_mul_le_iff₀ (sq_pos_of_pos hn_pos)]
    exact (sq_sum_range_le_mul_sum_sq e n).trans_eq (by field_simp [hn_pos.ne'])
  have hrhs1 : (1 / (n : ℝ)) * (e₀_bnd ^ 2 * (2 / (h * Γ)) +
      (n : ℝ) * (2 * M_move * lam / (h * Γ)) ^ 2) = u ^ 2 + v ^ 2 := by
    have hu_sq : u ^ 2 = (2 / Γ) * e₀_bnd ^ 2 / (n * h) := by
      dsimp [u]
      rw [mul_pow, mul_pow, one_div_pow, Real.sq_sqrt (by positivity),
        Real.sq_sqrt (mul_pos hn_pos hh).le]; ring
    have hv_sq : v ^ 2 = (2 * M_move * lam / (h * Γ)) ^ 2 := by dsimp [v]; ring
    rw [hu_sq, hv_sq]; field_simp [hn_pos.ne', hh.ne', hG.ne']
  have hx_sq : x ^ 2 ≤ u ^ 2 + v ^ 2 :=
    hx_le.trans ((mul_le_mul_of_nonneg_left hsum_sq (one_div_nonneg.mpr hn_pos.le)).trans_eq hrhs1)
  have hu_nn : 0 ≤ u := by positivity
  have hv_nn : 0 ≤ v := by positivity
  exact le_of_sq_le_sq (by nlinarith [mul_nonneg hu_nn hv_nn]) (add_nonneg hu_nn hv_nn)

private theorem singleLoop_conv_of_uniform_bounds (P : Kernel (S × A) S) [IsMarkovKernel P]
    (c : BoundedBorelMap (S × A) ℝ) (μ : Measure A) [IsProbabilityMeasure μ]
    (β : Measure (S × A)) [IsProbabilityMeasure β] {γ τ Rl Rtheta : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hτ : 0 < τ)
    {φ : S × A → EuclideanSpace ℝ (Fin N)} (hφ : HasBoundedFeatures φ)
    (hβ : HasPositiveFeatureCov φ β) (hreal : IsQRealizable P c μ γ τ hγ₀ hγ₁ φ)
    (θ₀ : EuclideanSpace ℝ (Fin N)) (pi₀ : AdmissiblePolicy S A μ)
    (hRl_nn : 0 ≤ Rl) (hRtheta_nn : 0 ≤ Rtheta)
    (StepCond : ℝ → ℝ → Prop)
    (hStep_ok : ∀ {h lam : ℝ}, StepCond h lam →
      0 < h ∧ h ≤ gammaConst γ φ β / (6 * (1 + γ) ^ 2) ∧ 0 < lam ∧ τ * lam < 1)
    (hl_bnd : ∀ {h lam : ℝ}, StepCond h lam → ∀ n : ℕ,
      ‖(singleLoopPolicy P c μ β γ τ h lam hφ θ₀ pi₀ n).normalizedLogDensityBB‖ ≤ Rl)
    (htheta_bnd : ∀ {h lam : ℝ}, StepCond h lam → ∀ n : ℕ,
      ‖singleLoopTheta P c μ β γ τ h lam hφ θ₀ pi₀ n‖ ≤ Rtheta) :
    ∃ C₀ ≥ 0, ∃ C₁ ≥ 0, ∃ C₂ ≥ 0, ∀ {h lam : ℝ}, StepCond h lam →
      ∀ (ρ : Measure S) [IsProbabilityMeasure ρ] {n : ℕ} (hn : 0 < n),
        Finset.inf' (Finset.range n) (Finset.nonempty_range_iff.mpr hn.ne')
            (fun r ↦ ∫ s : S, policyVValueBB P c μ γ τ hγ₀ hγ₁
                (singleLoopPolicy P c μ β γ τ h lam hφ θ₀ pi₀ r) s ∂ρ -
              ∫ s : S, policyVValueBB P c μ γ τ hγ₀ hγ₁
                (optPolicy P c μ γ τ hγ₀ hγ₁ hτ) s ∂ρ) ≤
          C₀ / (lam * n) + C₁ / Real.sqrt (n * h) + C₂ * (lam / h) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hlamB : 0 < lambdaBeta φ β := hasPositiveFeatureCov_iff.mp hβ
  let Γ := gammaConst γ φ β
  have hG_pos : 0 < Γ := gammaConst_pos hγ₀ hγ₁ hβ
  have hG_le : Γ ≤ 1 := (gammaConst_le_one_sub_sqrt hγ₀ hγ₁ hφ hβ).trans
    (sub_le_self 1 (Real.sqrt_nonneg γ))
  obtain ⟨α₁, hα₁, α₂, hα₂, hQ_lip⟩ :=
    thm_lipschitz_holder_repaired_uniform P c μ hγ₀ hγ₁ hτ.le hRl_nn
  let D_coeff : ℝ := 2 * (Rtheta + τ * Rl) ^ 2
  have hD_coeff_nn : 0 ≤ D_coeff := by positivity
  let M_move : ℝ :=
    (1 / lambdaBeta φ β) * (α₁ * Real.sqrt D_coeff + α₂ * D_coeff * (1 / τ))
  have hM_move_nn : 0 ≤ M_move := by positivity
  let e₀_bnd : ℝ := Rtheta + (1 / ((1 - γ) * lambdaBeta φ β)) * (‖c‖ + τ * γ * Rl)
  have he₀_nn : 0 ≤ e₀_bnd := by positivity
  let piStar := optPolicy P c μ γ τ hγ₀ hγ₁ hτ
  let C_kl : ℝ := 2 * ‖piStar.potential‖ + 2 * ‖pi₀.potential‖
  let C_v : ℝ := ‖policyVValueBB P c μ γ τ hγ₀ hγ₁ pi₀‖ +
    ‖policyVValueBB P c μ γ τ hγ₀ hγ₁ piStar‖
  let C_td1 : ℝ := Real.sqrt (2 / Γ) * e₀_bnd
  let C_td2 : ℝ := 2 * M_move / Γ
  let C₀ : ℝ := C_kl / (1 - γ)
  let C₁ : ℝ := C_v / (1 - γ) + ((2 + 2 / (1 - γ)) / (1 - γ)) * C_td1
  let C₂ : ℝ := ((2 + 2 / (1 - γ)) / (1 - γ)) * C_td2
  refine ⟨C₀, by positivity, C₁, by positivity, C₂, by positivity,
    fun {h lam} hStep ρ hρ {n} hn ↦ ?_⟩
  obtain ⟨hh₀, hh₁, hlam, hτlam⟩ := hStep_ok hStep
  have hl_bnd' := hl_bnd hStep
  have htheta_bnd' := htheta_bnd hStep
  let piSeq := singleLoopPolicy P c μ β γ τ h lam hφ θ₀ pi₀
  let θSeq := singleLoopTheta P c μ β γ τ h lam hφ θ₀ pi₀
  let θPi : ℕ → EuclideanSpace ℝ (Fin N) := fun k ↦
    Classical.choose (((isQRealizable_iff P c μ γ τ hγ₀ hγ₁ φ).mp hreal) (piSeq k))
  have hθPi : ∀ (k : ℕ) (sa : S × A),
      policyQValueBB P c μ γ τ hγ₀ hγ₁ (piSeq k) sa = linearQApprox φ (θPi k) sa :=
    fun k ↦ Classical.choose_spec (((isQRealizable_iff P c μ γ τ hγ₀ hγ₁ φ).mp hreal) (piSeq k))
  have h1γ_sq : 1 ≤ (1 + γ) ^ 2 := by nlinarith
  have hh_le_sixth : h ≤ 1 / 6 := by
    calc h ≤ Γ / (6 * (1 + γ) ^ 2) := hh₁
      _ ≤ 1 / (6 * 1) := div_le_div₀ (by norm_num) hG_le (by norm_num) (by nlinarith)
      _ = 1 / 6 := by norm_num
  have hh_le_one : h ≤ 1 := hh_le_sixth.trans (by norm_num)
  have hhG_lt : h * Γ < 1 := by nlinarith
  let D : ℕ → ℝ := fun _ ↦ D_coeff * lam ^ 2
  have hD_nn (m : ℕ) : 0 ≤ D m := by dsimp [D]; positivity
  have hD_kl (m : ℕ) (s : S) :
      (klDiv ((piSeq (m + 1)).toKernel s) ((piSeq m).toKernel s)).toReal ≤ D m := by
    have hsq := toReal_klDiv_mdNextPolicy_self_le_sq φ hφ τ hlam (θSeq (m + 1)) (piSeq m) s
    rw [← singleLoopPolicy_succ] at hsq
    have hsum_le :
        ‖θSeq (m + 1)‖ + |τ| * ‖(piSeq m).normalizedLogDensityBB‖ ≤ Rtheta + τ * Rl := by
      rw [abs_of_pos hτ]
      exact add_le_add (htheta_bnd' (m + 1)) (mul_le_mul_of_nonneg_left (hl_bnd' m) hτ.le)
    have hsq_le := pow_le_pow_left₀ (by positivity) hsum_le 2
    exact hsq.trans ((mul_le_mul_of_nonneg_left hsq_le (by positivity)).trans_eq (by
      dsimp [D, D_coeff]; ring))
  have hlam_lt : lam < 1 / τ := (lt_div_iff₀' hτ).mpr hτlam
  have hlam_sq : lam ^ 2 ≤ (1 / τ) * lam := by
    rw [sq]; exact mul_le_mul_of_nonneg_right hlam_lt.le hlam.le
  have hmove_le (m : ℕ) : ‖θPi (m + 1) - θPi m‖ ≤ M_move * lam := by
    have hQ_eq (sa : S × A) :
        (policyQValueBB P c μ γ τ hγ₀ hγ₁ (piSeq (m + 1)) -
            policyQValueBB P c μ γ τ hγ₀ hγ₁ (piSeq m)) sa =
          linearQApprox φ (θPi (m + 1) - θPi m) sa := by
      rw [BoundedBorelMap.sub_apply, hθPi (m + 1) sa, hθPi m sa, linearQApprox_sub]
    have hθ_norm := norm_le_inv_lambdaBeta_mul_norm_of_linearQApprox hφ hβ
      (θPi (m + 1) - θPi m) _ hQ_eq
    have hQ_diff := hQ_lip piSeq hl_bnd' D hD_nn hD_kl m
    have hsqrt_D : Real.sqrt (D m) = Real.sqrt D_coeff * lam := by
      dsimp [D]; rw [Real.sqrt_mul hD_coeff_nn, Real.sqrt_sq hlam.le]
    rw [hsqrt_D] at hQ_diff
    have hQ_lin :
        ‖policyQValueBB P c μ γ τ hγ₀ hγ₁ (piSeq (m + 1)) -
            policyQValueBB P c μ γ τ hγ₀ hγ₁ (piSeq m)‖ ≤
          (α₁ * Real.sqrt D_coeff + α₂ * D_coeff * (1 / τ)) * lam := by
      calc ‖policyQValueBB P c μ γ τ hγ₀ hγ₁ (piSeq (m + 1)) -
              policyQValueBB P c μ γ τ hγ₀ hγ₁ (piSeq m)‖
          ≤ α₁ * (Real.sqrt D_coeff * lam) + α₂ * (D_coeff * lam ^ 2) := hQ_diff
        _ ≤ α₁ * (Real.sqrt D_coeff * lam) + α₂ * (D_coeff * ((1 / τ) * lam)) := by gcongr
        _ = (α₁ * Real.sqrt D_coeff + α₂ * D_coeff * (1 / τ)) * lam := by ring
    exact hθ_norm.trans ((mul_le_mul_of_nonneg_left hQ_lin (by positivity)).trans_eq (by
      dsimp [M_move]; ring))
  let e : ℕ → ℝ := fun k ↦ ‖θSeq (k + 1) - θPi k‖
  have hkl0 (s : S) : (klDiv ((piSeq 0).toKernel s) μ).toReal ≤ Rl :=
    ((piSeq 0).toReal_klDiv_toKernel_le_norm_normalizedLogDensityBB s).trans (hl_bnd' 0)
  have hθPi0 : ‖θPi 0‖ ≤ (1 / ((1 - γ) * lambdaBeta φ β)) * (‖c‖ + τ * γ * Rl) :=
    norm_thetaPi_le_of_kl_bound P c μ β hγ₀ hγ₁ hτ.le hRl_nn hφ hβ (piSeq 0) hkl0 (θPi 0)
      (hθPi 0)
  have he₀ : e 0 ≤ e₀_bnd := by
    calc e 0 = ‖θSeq 1 - θPi 0‖ := rfl
      _ ≤ ‖θSeq 1‖ + ‖θPi 0‖ := norm_sub_le _ _
      _ ≤ e₀_bnd := add_le_add (htheta_bnd' 1) hθPi0
  have he_rec (m : ℕ) :
      e (m + 1) ^ 2 ≤ (1 - h * Γ / 2) * e m ^ 2 + (2 / (h * Γ)) * (M_move * lam) ^ 2 := by
    have hrec := singleLoop_theta_error_recursion P c μ β hγ₀ hγ₁ hφ hβ hh₀ hh₁ θ₀ pi₀ θPi
      hθPi m
    have hmv : ‖θPi (m + 1) - θPi m‖ ^ 2 ≤ (M_move * lam) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hmove_le m) 2
    exact hrec.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hmv (by positivity)))
  have hmain := thm_main_up_to_errors P c μ hγ₀ hγ₁ hτ hlam hτlam.le hφ piSeq θSeq
    (fun k ↦ singleLoopPolicy_succ P c μ β γ τ h lam hφ θ₀ pi₀ k) θPi hθPi ρ hn
  let dStar := stateOccupancyMeasure P piStar.toKernel γ ρ
  have hdStar : IsProbabilityMeasure dStar :=
    isProbabilityMeasure_stateOccupancyMeasure P piStar.toKernel hγ₀ hγ₁ ρ
  have hkl_int :
      ∫ s : S, (klDiv (piStar.toKernel s) ((piSeq 0).toKernel s)).toReal ∂dStar ≤ C_kl :=
    (integral_mono (integrable_toReal_klDiv_admissiblePolicy piStar (piSeq 0) dStar)
      (integrable_const C_kl) fun s ↦ by
        simpa [piSeq, C_kl] using toReal_klDiv_admissible_le_two_norm piStar (piSeq 0) s).trans_eq
      (by simp)
  have hv_abs (pi : AdmissiblePolicy S A μ) :
      |∫ s : S, policyVValueBB P c μ γ τ hγ₀ hγ₁ pi s ∂dStar| ≤
        ‖policyVValueBB P c μ γ τ hγ₀ hγ₁ pi‖ :=
    abs_integral_le_integral_abs.trans
      ((integral_mono ((policyVValueBB P c μ γ τ hγ₀ hγ₁ pi).integrable dStar).abs
        (integrable_const _)
        (fun s ↦ (policyVValueBB P c μ γ τ hγ₀ hγ₁ pi).norm_coe_le_norm s)).trans_eq
        (by rw [integral_const, probReal_univ, smul_eq_mul, one_mul]))
  have hv_diff :
      ∫ s : S, policyVValueBB P c μ γ τ hγ₀ hγ₁ (piSeq 0) s ∂dStar -
        ∫ s : S, policyVValueBB P c μ γ τ hγ₀ hγ₁ piStar s ∂dStar ≤ C_v := by
    rw [show piSeq 0 = pi₀ from singleLoopPolicy_zero P c μ β γ τ h lam hφ θ₀ pi₀]
    linarith [(abs_le.mp (hv_abs pi₀)).2, (abs_le.mp (hv_abs piStar)).1]
  have havg := error_sum_avg_bound (e := e) (fun k ↦ norm_nonneg _) he₀_nn he₀ hM_move_nn hh₀
    hG_pos hhG_lt hlam.le he_rec hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h1_le_n : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hinv_n_le : 1 / (n : ℝ) ≤ 1 / Real.sqrt (n * h) := by
    refine div_le_div_of_nonneg_left zero_le_one (Real.sqrt_pos.mpr (mul_pos hn_pos hh₀)) ?_
    exact (Real.sqrt_le_sqrt (by nlinarith)).trans_eq (Real.sqrt_sq hn_pos.le)
  have hsplit_main :
      (1 / (lam * (1 - γ) * n)) *
          (∫ s : S, (klDiv (piStar.toKernel s) ((piSeq 0).toKernel s)).toReal ∂dStar +
            lam * (∫ s : S, policyVValueBB P c μ γ τ hγ₀ hγ₁ (piSeq 0) s ∂dStar -
              ∫ s : S, policyVValueBB P c μ γ τ hγ₀ hγ₁ piStar s ∂dStar) +
            lam * (2 + 2 / (1 - γ)) * ∑ k ∈ Finset.range n, e k) =
        ((∫ s : S, (klDiv (piStar.toKernel s) ((piSeq 0).toKernel s)).toReal ∂dStar) /
            (1 - γ)) / (lam * n) +
          ((∫ s : S, policyVValueBB P c μ γ τ hγ₀ hγ₁ (piSeq 0) s ∂dStar -
              ∫ s : S, policyVValueBB P c μ γ τ hγ₀ hγ₁ piStar s ∂dStar) / (1 - γ)) *
            (1 / (n : ℝ)) +
          ((2 + 2 / (1 - γ)) / (1 - γ)) * ((1 / (n : ℝ)) * ∑ k ∈ Finset.range n, e k) := by
    field_simp [hlam.ne', h1γ.ne', hn_pos.ne']
  have hterm1 :
      ((∫ s : S, (klDiv (piStar.toKernel s) ((piSeq 0).toKernel s)).toReal ∂dStar) / (1 - γ)) /
          (lam * n) ≤
        C₀ / (lam * n) :=
    div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hkl_int h1γ.le) (by positivity)
  have hterm2 :
      ((∫ s : S, policyVValueBB P c μ γ τ hγ₀ hγ₁ (piSeq 0) s ∂dStar -
          ∫ s : S, policyVValueBB P c μ γ τ hγ₀ hγ₁ piStar s ∂dStar) / (1 - γ)) *
          (1 / (n : ℝ)) ≤
        (C_v / (1 - γ)) / Real.sqrt (n * h) := by
    have h1 :
        ((∫ s : S, policyVValueBB P c μ γ τ hγ₀ hγ₁ (piSeq 0) s ∂dStar -
            ∫ s : S, policyVValueBB P c μ γ τ hγ₀ hγ₁ piStar s ∂dStar) / (1 - γ)) *
            (1 / (n : ℝ)) ≤
          (C_v / (1 - γ)) * (1 / (n : ℝ)) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hv_diff h1γ.le) (by positivity)
    have h2 : (C_v / (1 - γ)) * (1 / (n : ℝ)) ≤ (C_v / (1 - γ)) * (1 / Real.sqrt (n * h)) :=
      mul_le_mul_of_nonneg_left hinv_n_le (by positivity)
    exact (h1.trans h2).trans_eq (mul_one_div _ _)
  have hterm3 : ((2 + 2 / (1 - γ)) / (1 - γ)) * ((1 / (n : ℝ)) * ∑ k ∈ Finset.range n, e k) ≤
      ((2 + 2 / (1 - γ)) / (1 - γ)) * C_td1 / Real.sqrt (n * h) + C₂ * (lam / h) := by
    have hmul := mul_le_mul_of_nonneg_left havg (by positivity : 0 ≤ (2 + 2 / (1 - γ)) / (1 - γ))
    refine hmul.trans_eq ?_
    dsimp [C_td1, C_td2, C₂]; ring
  have hC₁_split : C₁ / Real.sqrt (n * h) =
      (C_v / (1 - γ)) / Real.sqrt (n * h) +
        ((2 + 2 / (1 - γ)) / (1 - γ)) * C_td1 / Real.sqrt (n * h) := by
    dsimp [C₁]; exact add_div _ _ _
  refine hmain.trans ?_
  rw [hsplit_main]
  linarith [hterm1, hterm2, hterm3, hC₁_split]

/-- Uniform-in-`(h, lam)` single-loop convergence rate in the small-discount regime
(`\label{thm:single_loop_conv}`, `L371-380`, `L998-1102`) in three-constant form, restoring
`IsQRealizable`, `0 < τ * lam < 1`, `0 < n`, and the `C₀ / (lam * n)` initial-KL term. -/
theorem thm_single_loop_conv_small_gamma_three_const (P : Kernel (S × A) S) [IsMarkovKernel P]
    (c : BoundedBorelMap (S × A) ℝ) (μ : Measure A) [IsProbabilityMeasure μ]
    (β : Measure (S × A)) [IsProbabilityMeasure β] {γ τ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hτ : 0 < τ)
    {φ : S × A → EuclideanSpace ℝ (Fin N)} (hφ : HasBoundedFeatures φ)
    (hβ : HasPositiveFeatureCov φ β) (hreal : IsQRealizable P c μ γ τ hγ₀ hγ₁ φ)
    (h_small_gamma : 32 * γ ^ 2 / (gammaConst γ φ β) ^ 2 < 1)
    (θ₀ : EuclideanSpace ℝ (Fin N)) (pi₀ : AdmissiblePolicy S A μ) :
    ∃ C₀ ≥ 0, ∃ C₁ ≥ 0, ∃ C₂ ≥ 0, ∀ {h lam : ℝ}, 0 < h →
      h ≤ (1 / 2) * min (gammaConst γ φ β / (3 * (1 + γ) ^ 2))
        (((gammaConst γ φ β) ^ 2 - 16 * γ ^ 2) /
          (gammaConst γ φ β * (24 * γ ^ 2 + 3 * (1 + γ) ^ 2))) →
      0 < lam → τ * lam < 1 →
      ∀ (ρ : Measure S) [IsProbabilityMeasure ρ] {n : ℕ} (hn : 0 < n),
        Finset.inf' (Finset.range n) (Finset.nonempty_range_iff.mpr hn.ne')
            (fun r ↦ ∫ s : S, policyVValueBB P c μ γ τ hγ₀ hγ₁
                (singleLoopPolicy P c μ β γ τ h lam hφ θ₀ pi₀ r) s ∂ρ -
              ∫ s : S, policyVValueBB P c μ γ τ hγ₀ hγ₁
                (optPolicy P c μ γ τ hγ₀ hγ₁ hτ) s ∂ρ) ≤
          C₀ / (lam * n) + C₁ / Real.sqrt (n * h) + C₂ * (lam / h) := by
  obtain ⟨Rl, hRl, Rtheta, hRtheta, hbounds⟩ :=
    singleLoop_small_gamma_log_theta_bounds P c μ β hγ₀ hγ₁ hτ hφ hβ h_small_gamma θ₀ pi₀
  let StepCond : ℝ → ℝ → Prop := fun h lam ↦
    0 < h ∧
    h ≤ (1 / 2) * min (gammaConst γ φ β / (3 * (1 + γ) ^ 2))
      (((gammaConst γ φ β) ^ 2 - 16 * γ ^ 2) /
        (gammaConst γ φ β * (24 * γ ^ 2 + 3 * (1 + γ) ^ 2))) ∧
    0 < lam ∧ τ * lam < 1
  have hStep_ok {h lam : ℝ} (hS : StepCond h lam) :
      0 < h ∧ h ≤ gammaConst γ φ β / (6 * (1 + γ) ^ 2) ∧ 0 < lam ∧ τ * lam < 1 := by
    refine ⟨hS.1, ?_, hS.2.2.1, hS.2.2.2⟩
    calc h ≤ (1 / 2) * min _ _ := hS.2.1
      _ ≤ (1 / 2) * (gammaConst γ φ β / (3 * (1 + γ) ^ 2)) :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)
      _ = gammaConst γ φ β / (6 * (1 + γ) ^ 2) := by
          have hne : (1 + γ) ^ 2 ≠ 0 := (by positivity : 0 < (1 + γ) ^ 2).ne'
          field_simp [hne]; ring
  obtain ⟨C₀, hC₀, C₁, hC₁, C₂, hC₂, hunif⟩ :=
    singleLoop_conv_of_uniform_bounds P c μ β hγ₀ hγ₁ hτ hφ hβ hreal θ₀ pi₀ hRl hRtheta
      StepCond hStep_ok (fun hS ↦ (hbounds hS.1 hS.2.1 hS.2.2.1 hS.2.2.2).1)
      (fun hS ↦ (hbounds hS.1 hS.2.1 hS.2.2.1 hS.2.2.2).2)
  exact ⟨C₀, hC₀, C₁, hC₁, C₂, hC₂, fun {h lam} hh₀ hh₁ hlam hτlam ↦
    hunif ⟨hh₀, hh₁, hlam, hτlam⟩⟩

/-- Uniform-in-`(h, lam)` single-loop convergence rate in the small-discount regime
(`\label{thm:single_loop_conv}`, `L371-380`, `L998-1102`), restoring `IsQRealizable`,
`0 < τ * lam < 1`, `0 < n`, and the `1 / (lam * n)` term. -/
theorem thm_single_loop_conv_small_gamma (P : Kernel (S × A) S) [IsMarkovKernel P]
    (c : BoundedBorelMap (S × A) ℝ) (μ : Measure A) [IsProbabilityMeasure μ]
    (β : Measure (S × A)) [IsProbabilityMeasure β] {γ τ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hτ : 0 < τ)
    {φ : S × A → EuclideanSpace ℝ (Fin N)} (hφ : HasBoundedFeatures φ)
    (hβ : HasPositiveFeatureCov φ β) (hreal : IsQRealizable P c μ γ τ hγ₀ hγ₁ φ)
    (h_small_gamma : 32 * γ ^ 2 / (gammaConst γ φ β) ^ 2 < 1)
    (θ₀ : EuclideanSpace ℝ (Fin N)) (pi₀ : AdmissiblePolicy S A μ) :
    ∃ C ≥ 0, ∀ {h lam : ℝ}, 0 < h →
      h ≤ (1 / 2) * min (gammaConst γ φ β / (3 * (1 + γ) ^ 2))
        (((gammaConst γ φ β) ^ 2 - 16 * γ ^ 2) /
          (gammaConst γ φ β * (24 * γ ^ 2 + 3 * (1 + γ) ^ 2))) →
      0 < lam → τ * lam < 1 →
      ∀ (ρ : Measure S) [IsProbabilityMeasure ρ] {n : ℕ} (hn : 0 < n),
        Finset.inf' (Finset.range n) (Finset.nonempty_range_iff.mpr hn.ne')
            (fun r ↦ ∫ s : S, policyVValueBB P c μ γ τ hγ₀ hγ₁
                (singleLoopPolicy P c μ β γ τ h lam hφ θ₀ pi₀ r) s ∂ρ -
              ∫ s : S, policyVValueBB P c μ γ τ hγ₀ hγ₁
                (optPolicy P c μ γ τ hγ₀ hγ₁ hτ) s ∂ρ) ≤
          C * (1 / (lam * n) + 1 / Real.sqrt (n * h) + lam / h) := by
  obtain ⟨C₀, hC₀, C₁, hC₁, C₂, hC₂, hbound⟩ :=
    thm_single_loop_conv_small_gamma_three_const P c μ β hγ₀ hγ₁ hτ hφ hβ hreal h_small_gamma
      θ₀ pi₀
  let C : ℝ := max C₀ (max C₁ C₂)
  refine ⟨C, le_trans hC₀ (le_max_left _ _), fun {h lam} hh₀ hh₁ hlam hτlam ρ _ {n} hn ↦ ?_⟩
  have h0 := hbound hh₀ hh₁ hlam hτlam ρ hn
  have h1 : C₀ / (lam * n) ≤ C / (lam * n) :=
    div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)
  have h2 : C₁ / Real.sqrt (n * h) ≤ C / Real.sqrt (n * h) :=
    div_le_div_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (by positivity)
  have h3 : C₂ * (lam / h) ≤ C * (lam / h) :=
    mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (by positivity)
  have halg : C * (1 / (lam * n) + 1 / Real.sqrt (n * h) + lam / h) =
      C / (lam * n) + C / Real.sqrt (n * h) + C * (lam / h) := by ring
  linarith

/-- Uniform-in-`(h, lam)` single-loop convergence rate in the finite action-space regime
(`\label{thm:single_loop_conv}`, `L371-380`, `L998-1102`) in three-constant form, restoring
`IsQRealizable`, `0 < τ * lam < 1`, `0 < n`, and the `C₀ / (lam * n)` initial-KL term. -/
theorem thm_single_loop_conv_finite_action_three_const [Finite A] [MeasurableSingletonClass A]
    (P : Kernel (S × A) S) [IsMarkovKernel P] (c : BoundedBorelMap (S × A) ℝ)
    (μ : Measure A) [IsProbabilityMeasure μ] (hμ_pos : ∀ a : A, 0 < μ.real {a})
    (β : Measure (S × A)) [IsProbabilityMeasure β] {γ τ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hτ : 0 < τ)
    {φ : S × A → EuclideanSpace ℝ (Fin N)} (hφ : HasBoundedFeatures φ)
    (hβ : HasPositiveFeatureCov φ β) (hreal : IsQRealizable P c μ γ τ hγ₀ hγ₁ φ)
    (θ₀ : EuclideanSpace ℝ (Fin N)) (pi₀ : AdmissiblePolicy S A μ) :
    ∃ C₀ ≥ 0, ∃ C₁ ≥ 0, ∃ C₂ ≥ 0, ∀ {h lam : ℝ}, 0 < h →
      h ≤ gammaConst γ φ β / (6 * (1 + γ) ^ 2) → 0 < lam → τ * lam < 1 →
      ∀ (ρ : Measure S) [IsProbabilityMeasure ρ] {n : ℕ} (hn : 0 < n),
        Finset.inf' (Finset.range n) (Finset.nonempty_range_iff.mpr hn.ne')
            (fun r ↦ ∫ s : S, policyVValueBB P c μ γ τ hγ₀ hγ₁
                (singleLoopPolicy P c μ β γ τ h lam hφ θ₀ pi₀ r) s ∂ρ -
              ∫ s : S, policyVValueBB P c μ γ τ hγ₀ hγ₁
                (optPolicy P c μ γ τ hγ₀ hγ₁ hτ) s ∂ρ) ≤
          C₀ / (lam * n) + C₁ / Real.sqrt (n * h) + C₂ * (lam / h) := by
  obtain ⟨R₁, hR₁, htheta_unif⟩ :=
    cor_finite_action_space_uniform P c μ hμ_pos β hγ₀ hγ₁ hτ.le hφ hβ θ₀ pi₀
  let Rl : ℝ := ‖pi₀.normalizedLogDensityBB‖ + 2 * R₁ / τ
  let StepCond : ℝ → ℝ → Prop := fun h lam ↦
    0 < h ∧ h ≤ gammaConst γ φ β / (6 * (1 + γ) ^ 2) ∧ 0 < lam ∧ τ * lam < 1
  have hl_bnd {h lam : ℝ} (hS : StepCond h lam) : ∀ n : ℕ,
      ‖(singleLoopPolicy P c μ β γ τ h lam hφ θ₀ pi₀ n).normalizedLogDensityBB‖ ≤ Rl := by
    let lNorm : ℕ → ℝ := fun n ↦
      ‖(singleLoopPolicy P c μ β γ τ h lam hφ θ₀ pi₀ n).normalizedLogDensityBB‖
    have hl_rec : ∀ n : ℕ, lNorm (n + 1) ≤ (1 - τ * lam) * prefixSup lNorm n + 2 * lam * R₁ := by
      intro n
      have hstep := singleLoop_log_recursion P c μ β γ τ h lam hφ (sub_nonneg.mpr hS.2.2.2.le)
        hS.2.2.1.le θ₀ pi₀ n
      have h1 : (1 - τ * lam) * lNorm n ≤ (1 - τ * lam) * prefixSup lNorm n :=
        mul_le_mul_of_nonneg_left (le_prefixSup le_rfl) (sub_nonneg.mpr hS.2.2.2.le)
      have h2 : 2 * lam * ‖singleLoopTheta P c μ β γ τ h lam hφ θ₀ pi₀ (n + 1)‖ ≤
          2 * lam * R₁ :=
        mul_le_mul_of_nonneg_left (htheta_unif hS.1 hS.2.1 (n + 1)) (by linarith [hS.2.2.1])
      exact hstep.trans (add_le_add h1 h2)
    have hl_bnd_raw : ∀ n : ℕ, lNorm n ≤ lNorm 0 + 2 * lam * R₁ / (1 - (1 - τ * lam)) :=
      seq_le_of_sup_sequence_bound (fun _ ↦ norm_nonneg _)
        (mul_nonneg (mul_nonneg zero_le_two hS.2.2.1.le) hR₁.le)
        (sub_nonneg.mpr hS.2.2.2.le) (by linarith [mul_pos hτ hS.2.2.1]) hl_rec
    intro n
    have h0 : lNorm 0 = ‖pi₀.normalizedLogDensityBB‖ := by simp [lNorm]
    have hfrac : 2 * lam * R₁ / (1 - (1 - τ * lam)) = 2 * R₁ / τ := by
      rw [show 1 - (1 - τ * lam) = τ * lam by ring]; field_simp [hτ.ne', hS.2.2.1.ne']
    linarith [hl_bnd_raw n, h0, hfrac]
  obtain ⟨C₀, hC₀, C₁, hC₁, C₂, hC₂, hunif⟩ :=
    singleLoop_conv_of_uniform_bounds P c μ β hγ₀ hγ₁ hτ hφ hβ hreal θ₀ pi₀ (by positivity)
      hR₁.le StepCond (fun hS ↦ hS) hl_bnd (fun hS n ↦ htheta_unif hS.1 hS.2.1 n)
  exact ⟨C₀, hC₀, C₁, hC₁, C₂, hC₂, fun {h lam} hh₀ hh₁ hlam hτlam ↦
    hunif ⟨hh₀, hh₁, hlam, hτlam⟩⟩

/-- Uniform-in-`(h, lam)` single-loop convergence rate in the finite action-space regime
(`\label{thm:single_loop_conv}`, `L371-380`, `L998-1102`), restoring `IsQRealizable`,
`0 < τ * lam < 1`, `0 < n`, and the `1 / (lam * n)` term. -/
theorem thm_single_loop_conv_finite_action [Finite A] [MeasurableSingletonClass A]
    (P : Kernel (S × A) S) [IsMarkovKernel P] (c : BoundedBorelMap (S × A) ℝ)
    (μ : Measure A) [IsProbabilityMeasure μ] (hμ_pos : ∀ a : A, 0 < μ.real {a})
    (β : Measure (S × A)) [IsProbabilityMeasure β] {γ τ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hτ : 0 < τ)
    {φ : S × A → EuclideanSpace ℝ (Fin N)} (hφ : HasBoundedFeatures φ)
    (hβ : HasPositiveFeatureCov φ β) (hreal : IsQRealizable P c μ γ τ hγ₀ hγ₁ φ)
    (θ₀ : EuclideanSpace ℝ (Fin N)) (pi₀ : AdmissiblePolicy S A μ) :
    ∃ C ≥ 0, ∀ {h lam : ℝ}, 0 < h → h ≤ gammaConst γ φ β / (6 * (1 + γ) ^ 2) →
      0 < lam → τ * lam < 1 →
      ∀ (ρ : Measure S) [IsProbabilityMeasure ρ] {n : ℕ} (hn : 0 < n),
        Finset.inf' (Finset.range n) (Finset.nonempty_range_iff.mpr hn.ne')
            (fun r ↦ ∫ s : S, policyVValueBB P c μ γ τ hγ₀ hγ₁
                (singleLoopPolicy P c μ β γ τ h lam hφ θ₀ pi₀ r) s ∂ρ -
              ∫ s : S, policyVValueBB P c μ γ τ hγ₀ hγ₁
                (optPolicy P c μ γ τ hγ₀ hγ₁ hτ) s ∂ρ) ≤
          C * (1 / (lam * n) + 1 / Real.sqrt (n * h) + lam / h) := by
  obtain ⟨C₀, hC₀, C₁, hC₁, C₂, hC₂, hbound⟩ :=
    thm_single_loop_conv_finite_action_three_const P c μ hμ_pos β hγ₀ hγ₁ hτ hφ hβ hreal θ₀ pi₀
  let C : ℝ := max C₀ (max C₁ C₂)
  refine ⟨C, le_trans hC₀ (le_max_left _ _), fun {h lam} hh₀ hh₁ hlam hτlam ρ _ {n} hn ↦ ?_⟩
  have h0 := hbound hh₀ hh₁ hlam hτlam ρ hn
  have h1 : C₀ / (lam * n) ≤ C / (lam * n) :=
    div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)
  have h2 : C₁ / Real.sqrt (n * h) ≤ C / Real.sqrt (n * h) :=
    div_le_div_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (by positivity)
  have h3 : C₂ * (lam / h) ≤ C * (lam / h) :=
    mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (by positivity)
  have halg : C * (1 / (lam * n) + 1 / Real.sqrt (n * h) + lam / h) =
      C / (lam * n) + C / Real.sqrt (n * h) + C * (lam / h) := by ring
  linarith

end LipschitzAndConvergence

end Papers.arxiv_2602_10838
