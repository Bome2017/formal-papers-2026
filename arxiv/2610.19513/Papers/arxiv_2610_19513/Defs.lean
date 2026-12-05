module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuheng Li, Qingyue Zhao, Quanquan Gu,
   "High-Probability Regret Bounds for Feel-Good Thompson Sampling", arXiv:2610.19513 (v1),
   https://arxiv.org/abs/2610.19513v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_19513.Auxiliary

/-!
# Core Definitions for Feel-Good Thompson Sampling

This module formalizes the contextual bandit model, conditional sub-Gaussian noise assumption,
regret, squared loss `ls`, feel-good exploration term `fg`, Type-A (cumulative) and Type-B
(current-step) feel-good Thompson sampling posteriors and normalizing constants, prior
neighborhood coverage, and decoupling coefficients from Sections 3–5 and Appendix A of
Li, Zhao, and Gu (2026).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2610_19513

section Model

/-- `h`-neighborhood `ℱ_h = {f ∈ ℱ : sup_{x, a} |f(x, a) - f_*(x, a)| ≤ h}` of `f_*`. -/
def priorBall {𝒳 𝒜 F : Type*} (eval : F → 𝒳 → 𝒜 → ℝ) (ℱ : Set F) (fStar : F)
    (h : ℝ) : Set F :=
  {f ∈ ℱ | ∀ x a, |eval f x a - eval fStar x a| ≤ h}

/-- A contextual bandit trajectory model over horizon `T ≥ 1` with context space `𝒳`,
action space `𝒜`, reward function class `ℱ ⊆ F`, and filtrations `ℱ_t`, `ℋ_t`, `𝒢_t`. -/
structure ContextualBandit (𝒳 : Type*) (𝒜 : Type*) [MeasurableSpace 𝒜]
    (F : Type*) [MeasurableSpace F] (Ω : Type*) [MeasurableSpace Ω] where
  /-- Time horizon `T ≥ 1`. -/
  T : ℕ
  /-- Positivity of the time horizon. -/
  hT : 1 ≤ T
  /-- Hypothesis class `ℱ ⊆ F`. -/
  ℱ : Set F
  /-- Measurability of the hypothesis class `ℱ`. -/
  hℱ_meas : MeasurableSet ℱ
  /-- Realizable ground-truth reward model `f_* ∈ ℱ`. -/
  fStar : F
  /-- Realizability `f_* ∈ ℱ`. -/
  hfStar : fStar ∈ ℱ
  /-- Evaluation map `(f, x, a) ↦ f(x, a)`. -/
  eval : F → 𝒳 → 𝒜 → ℝ
  /-- Boundedness of hypothesis predictions in `[-1, 1]`. -/
  hℱ_bdd : ∀ f ∈ ℱ, ∀ x a, eval f x a ∈ Set.Icc (-1 : ℝ) 1
  /-- Pointwise measurability of `f ↦ eval f x a`. -/
  heval_meas : ∀ x a, Measurable fun f : F ↦ eval f x a
  /-- Measurability of the `h`-neighborhood `ℱ_h` for `h > 0`. -/
  hpriorBall_meas : ∀ h : ℝ, 0 < h → MeasurableSet (priorBall eval ℱ fStar h)
  /-- Fixed prior distribution `p_0` over `F` supported on `ℱ`. -/
  p₀ : Measure F
  /-- `p_0` is a probability measure. -/
  hp₀_prob : IsProbabilityMeasure p₀
  /-- `p_0` is supported on `ℱ`. -/
  hp₀_supp : p₀ ℱᶜ = 0
  /-- Trajectory probability measure `ℙ` on `Ω`. -/
  ℙ : Measure Ω
  /-- `ℙ` is a probability measure. -/
  hℙ_prob : IsProbabilityMeasure ℙ
  /-- Observation filtration `ℱ_0 ⊆ ℱ_1 ⊆ ⋯ ⊆ ℱ_T`. -/
  ℱ_fil : ℕ → MeasurableSpace Ω
  /-- Monotonicity of `ℱ_fil`. -/
  hℱ_mono : ∀ i j, i ≤ j → ℱ_fil i ≤ ℱ_fil j
  /-- Every `ℱ_fil n` is a sub-σ-algebra of the ambient σ-algebra on `Ω`. -/
  hℱ_le_mΩ : ∀ n, ℱ_fil n ≤ ‹MeasurableSpace Ω›
  /-- Pre-sampling σ-algebra `ℋ_t = σ(ℱ_{t-1}, x_t, 𝒜_t)`. -/
  ℋ_fil : Fin T → MeasurableSpace Ω
  /-- `ℱ_{t-1} ≤ ℋ_t`. -/
  hℱ_le_ℋ : ∀ k : Fin T, ℱ_fil k.1 ≤ ℋ_fil k
  /-- Pre-reward σ-algebra `𝒢_t = σ(ℋ_t, f_t, a_t)`. -/
  𝒢_fil : Fin T → MeasurableSpace Ω
  /-- `ℋ_t ≤ 𝒢_t`. -/
  hℋ_le_𝒢 : ∀ k : Fin T, ℋ_fil k ≤ 𝒢_fil k
  /-- `𝒢_t ≤ ℱ_t`. -/
  h𝒢_le_ℱ : ∀ k : Fin T, 𝒢_fil k ≤ ℱ_fil (k.1 + 1)
  /-- Observed context `x_t` at round `t = k + 1`. -/
  x : Fin T → Ω → 𝒳
  /-- Feasible action set `𝒜_t ⊆ 𝒜` at round `t = k + 1`. -/
  actSet : Fin T → Ω → Set 𝒜
  /-- Sampled reward function `f_t ∈ ℱ` at round `t = k + 1`. -/
  fHat : Fin T → Ω → F
  /-- Every sampled `f_t` lies in `ℱ`. -/
  hfHat_mem : ∀ k ω, fHat k ω ∈ ℱ
  /-- `f_t` is `𝒢_t`-measurable. -/
  hfHat_meas : ∀ k, Measurable[𝒢_fil k] (fHat k)
  /-- Chosen action `a_t ∈ 𝒜_t` at round `t = k + 1`. -/
  a : Fin T → Ω → 𝒜
  /-- Every chosen action `a_t` lies in `𝒜_t`. -/
  ha_mem : ∀ k ω, a k ω ∈ actSet k ω
  /-- `a_t` is `𝒢_t`-measurable. -/
  ha_meas : ∀ k, Measurable[𝒢_fil k] (a k)
  /-- Optimal action `a_t^* ∈ argmax_{a ∈ 𝒜_t} f_*(x_t, a)`. -/
  aStar : Fin T → Ω → 𝒜
  /-- Every optimal action `a_t^*` lies in `𝒜_t`. -/
  haStar_mem : ∀ k ω, aStar k ω ∈ actSet k ω
  /-- Observed randomized reward `r_t` at round `t = k + 1`. -/
  r : Fin T → Ω → ℝ
  /-- `r_t` is `ℱ_t`-measurable. -/
  hr_meas : ∀ k, Measurable[ℱ_fil (k.1 + 1)] (r k)
  /-- Zero-mean reward noise `ε_t` at round `t = k + 1`. -/
  eps : Fin T → Ω → ℝ
  /-- `ε_t` is `ℱ_t`-measurable. -/
  heps_meas : ∀ k, Measurable[ℱ_fil (k.1 + 1)] (eps k)
  /-- Reward generation equation `r_t = f_*(x_t, a_t) + ε_t`. -/
  hr_eq : ∀ k ω, r k ω = eval fStar (x k ω) (a k ω) + eps k ω
  /-- Attained maximum predicted reward `max_{a' ∈ 𝒜_t} f(x_t, a')`. -/
  maxVal : Fin T → Ω → F → ℝ
  /-- Greedy action rule `max_{a' ∈ 𝒜_t} f_t(x_t, a') = f_t(x_t, a_t)`. -/
  hmaxVal_eq_a : ∀ k ω, maxVal k ω (fHat k ω) = eval (fHat k ω) (x k ω) (a k ω)
  /-- Optimal action rule `max_{a' ∈ 𝒜_t} f_*(x_t, a') = f_*(x_t, a_t^*)`. -/
  hmaxVal_eq_aStar : ∀ k ω, maxVal k ω fStar = eval fStar (x k ω) (aStar k ω)
  /-- `maxVal` upper-bounds `eval f (x_t, a')` for every feasible `a' ∈ 𝒜_t`. -/
  hmaxVal_ge : ∀ k ω f, ∀ a' ∈ actSet k ω, eval f (x k ω) a' ≤ maxVal k ω f
  /-- For `f ∈ ℱ`, `maxVal k ω f ∈ [-1, 1]`. -/
  hmaxVal_bdd : ∀ k ω, ∀ f ∈ ℱ, maxVal k ω f ∈ Set.Icc (-1 : ℝ) 1
  /-- `ω ↦ f_*(x_t, a_t^*)` is `ℋ_t`-measurable. -/
  heval_fStar_aStar_meas : ∀ k, Measurable[ℋ_fil k] (fun ω ↦ eval fStar (x k ω) (aStar k ω))
  /-- Joint measurability of `(ω, f) ↦ maxVal k ω f` under `ℋ_fil k × mF`. -/
  hmaxVal_meas : ∀ k,
    @Measurable (Ω × F) ℝ (@Prod.instMeasurableSpace Ω F (ℋ_fil k) _) _
      (fun p ↦ maxVal k p.1 p.2)
  /-- Joint measurability of `(ω, f) ↦ f(x_t, a_t)` under `𝒢_fil k × mF`. -/
  heval_a_meas : ∀ k,
    @Measurable (Ω × F) ℝ (@Prod.instMeasurableSpace Ω F (𝒢_fil k) _) _
      (fun p ↦ eval p.2 (x k p.1) (a k p.1))
  /-- `ω ↦ f_*(x_t, a_t)` is `𝒢_t`-measurable. -/
  heval_fStar_a_meas : ∀ k, Measurable[𝒢_fil k] (fun ω ↦ eval fStar (x k ω) (a k ω))

attribute [local instance] ContextualBandit.hp₀_prob ContextualBandit.hℙ_prob

namespace ContextualBandit

section BasicProperties

variable {𝒳 𝒜 F Ω : Type*} [MeasurableSpace 𝒜] [MeasurableSpace F] [MeasurableSpace Ω]
variable (cb : ContextualBandit 𝒳 𝒜 F Ω)

/-- Bundle `cb.ℱ_fil` as a Mathlib `Filtration ℕ ‹MeasurableSpace Ω›`. -/
def filtration : Filtration ℕ ‹MeasurableSpace Ω› where
  seq := cb.ℱ_fil
  mono' := cb.hℱ_mono
  le' := cb.hℱ_le_mΩ

/-- `ℋ_fil k` is a sub-σ-algebra of the ambient σ-algebra on `Ω`. -/
lemma hℋ_le_mΩ (k : Fin cb.T) : cb.ℋ_fil k ≤ ‹MeasurableSpace Ω› :=
  (cb.hℋ_le_𝒢 k).trans ((cb.h𝒢_le_ℱ k).trans (cb.hℱ_le_mΩ (k.1 + 1)))

/-- `𝒢_fil k` is a sub-σ-algebra of the ambient σ-algebra on `Ω`. -/
lemma h𝒢_le_mΩ (k : Fin cb.T) : cb.𝒢_fil k ≤ ‹MeasurableSpace Ω› :=
  (cb.h𝒢_le_ℱ k).trans (cb.hℱ_le_mΩ (k.1 + 1))

/-- For fixed `f`, `ω ↦ maxVal k ω f` is `ℋ_fil k`-measurable. -/
lemma measurable_maxVal_left (k : Fin cb.T) (f : F) :
    Measurable[cb.ℋ_fil k] (fun ω ↦ cb.maxVal k ω f) :=
  (cb.hmaxVal_meas k).comp (Measurable.prodMk (m := cb.ℋ_fil k)
    (@measurable_id Ω (cb.ℋ_fil k)) (@measurable_const F Ω _ (cb.ℋ_fil k) f))

/-- For fixed `ω`, `f ↦ maxVal k ω f` is measurable on `F`. -/
lemma measurable_maxVal_right (k : Fin cb.T) (ω : Ω) :
    Measurable (fun f ↦ cb.maxVal k ω f) :=
  (cb.hmaxVal_meas k).comp (Measurable.prodMk
    (@measurable_const Ω F (cb.ℋ_fil k) _ ω) measurable_id)

/-- For fixed `f`, `ω ↦ eval f (x k ω) (a k ω)` is `𝒢_fil k`-measurable. -/
lemma measurable_eval_a_left (k : Fin cb.T) (f : F) :
    Measurable[cb.𝒢_fil k] (fun ω ↦ cb.eval f (cb.x k ω) (cb.a k ω)) :=
  (cb.heval_a_meas k).comp (Measurable.prodMk (m := cb.𝒢_fil k)
    (@measurable_id Ω (cb.𝒢_fil k)) (@measurable_const F Ω _ (cb.𝒢_fil k) f))

/-- For `s < k`, `ω ↦ eval f (x s ω) (a s ω)` is `ℱ_fil k.1`-measurable. -/
lemma measurable_eval_a_of_lt {s k : Fin cb.T} (hsk : s.1 < k.1) (f : F) :
    Measurable[cb.ℱ_fil k.1] (fun ω ↦ cb.eval f (cb.x s ω) (cb.a s ω)) :=
  (cb.measurable_eval_a_left s f).mono
    ((cb.h𝒢_le_ℱ s).trans (cb.hℱ_mono (s.1 + 1) k.1 hsk)) le_rfl

/-- For `s < k`, `ω ↦ maxVal s ω f` is `ℱ_fil k.1`-measurable. -/
lemma measurable_maxVal_of_lt {s k : Fin cb.T} (hsk : s.1 < k.1) (f : F) :
    Measurable[cb.ℱ_fil k.1] (fun ω ↦ cb.maxVal s ω f) :=
  (cb.measurable_maxVal_left s f).mono
    ((cb.hℋ_le_𝒢 s).trans ((cb.h𝒢_le_ℱ s).trans (cb.hℱ_mono (s.1 + 1) k.1 hsk))) le_rfl

/-- For `s < k`, `eps s` is `ℱ_fil k.1`-measurable. -/
lemma measurable_eps_of_lt {s k : Fin cb.T} (hsk : s.1 < k.1) :
    Measurable[cb.ℱ_fil k.1] (cb.eps s) :=
  (cb.heps_meas s).mono (cb.hℱ_mono (s.1 + 1) k.1 hsk) le_rfl

/-- Conditional sub-Gaussian noise assumption (`Assumption 1` in the paper):
for each round `t` and every `λ ∈ ℝ`, `log 𝔼[exp (λ ε_t) | 𝒢_t] ≤ λ^2 / 8` almost surely,
expressed in exponential form `𝔼[exp (λ ε_t) | 𝒢_t] ≤ exp (λ^2 / 8)`. -/
def IsCondSubgaussianNoise : Prop :=
  ∀ k : Fin cb.T,
    (∀ t : ℝ, Integrable (fun ω ↦ Real.exp (t * cb.eps k ω)) cb.ℙ) ∧
      ∀ t : ℝ, cb.ℙ[fun ω ↦ Real.exp (t * cb.eps k ω) | cb.𝒢_fil k] ≤ᵐ[cb.ℙ]
        fun _ ↦ Real.exp (t ^ 2 / 8)

/-- Cumulative pseudo-regret over horizon `T`:
`Regret(T) = ∑_{t=1}^T (f_*(x_t, a_t^*) - f_*(x_t, a_t))`. -/
noncomputable def regret (ω : Ω) : ℝ :=
  ∑ k : Fin cb.T, (cb.eval cb.fStar (cb.x k ω) (cb.aStar k ω) -
    cb.eval cb.fStar (cb.x k ω) (cb.a k ω))

/-- Squared prediction error at round `t = k + 1`:
`LS_t(f) = (f(x_t, a_t) - f_*(x_t, a_t))^2`. -/
noncomputable def ls (k : Fin cb.T) (ω : Ω) (f : F) : ℝ :=
  (cb.eval f (cb.x k ω) (cb.a k ω) - cb.eval cb.fStar (cb.x k ω) (cb.a k ω)) ^ 2

/-- Definitional expansion of `ls`. -/
lemma ls_def (k : Fin cb.T) (ω : Ω) (f : F) :
    cb.ls k ω f =
      (cb.eval f (cb.x k ω) (cb.a k ω) - cb.eval cb.fStar (cb.x k ω) (cb.a k ω)) ^ 2 := rfl

/-- Feel-good exploration term at round `t = k + 1`:
`FG_t(f) = max_{a ∈ 𝒜_t} f(x_t, a) - f_*(x_t, a_t^*)`. -/
noncomputable def fg (k : Fin cb.T) (ω : Ω) (f : F) : ℝ :=
  cb.maxVal k ω f - cb.eval cb.fStar (cb.x k ω) (cb.aStar k ω)

/-- Greedy-action regret identity at round `t = k + 1`:
`f_*(x_t, a_t^*) - f_*(x_t, a_t) = f_t(x_t, a_t) - f_*(x_t, a_t) - FG_t(f_t)`. -/
lemma regret_round_eq (k : Fin cb.T) (ω : Ω) :
    cb.eval cb.fStar (cb.x k ω) (cb.aStar k ω) - cb.eval cb.fStar (cb.x k ω) (cb.a k ω) =
      cb.eval (cb.fHat k ω) (cb.x k ω) (cb.a k ω) - cb.eval cb.fStar (cb.x k ω) (cb.a k ω) -
        cb.fg k ω (cb.fHat k ω) := by
  simp only [fg, cb.hmaxVal_eq_a k ω]
  ring

/-- Total regret identity via greedy action selection:
`Regret(T) = ∑_{t=1}^T (f_t(x_t, a_t) - f_*(x_t, a_t) - FG_t(f_t))`. -/
lemma regret_eq_sum_sub_fg (ω : Ω) :
    cb.regret ω =
      ∑ k : Fin cb.T, (cb.eval (cb.fHat k ω) (cb.x k ω) (cb.a k ω) -
        cb.eval cb.fStar (cb.x k ω) (cb.a k ω) - cb.fg k ω (cb.fHat k ω)) := by
  simp only [regret, cb.regret_round_eq]

/-- Absolute difference bound `|f(x, a) - f_*(x, a)| ≤ 2` for `f ∈ ℱ`. -/
lemma abs_eval_sub_le_two {f : F} (hf : f ∈ cb.ℱ) (x : 𝒳) (a : 𝒜) :
    |cb.eval f x a - cb.eval cb.fStar x a| ≤ 2 := by
  have h1 := cb.hℱ_bdd f hf x a
  have h2 := cb.hℱ_bdd cb.fStar cb.hfStar x a
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- `0 ≤ LS_t(f)`. -/
lemma ls_nonneg (k : Fin cb.T) (ω : Ω) (f : F) : 0 ≤ cb.ls k ω f :=
  sq_nonneg _

/-- `LS_t(f) ≤ 4` for `f ∈ ℱ`. -/
lemma ls_le_four (k : Fin cb.T) (ω : Ω) {f : F} (hf : f ∈ cb.ℱ) :
    cb.ls k ω f ≤ 4 := by
  have h := cb.abs_eval_sub_le_two hf (cb.x k ω) (cb.a k ω)
  have hsq : |cb.eval f (cb.x k ω) (cb.a k ω) - cb.eval cb.fStar (cb.x k ω) (cb.a k ω)| ^ 2 ≤
      (2 : ℝ) ^ 2 := by
    gcongr
  rw [sq_abs] at hsq
  simpa [ls] using hsq.trans_eq (by norm_num)

/-- `FG_t(f) ∈ [-2, 2]` for `f ∈ ℱ`. -/
lemma fg_mem_Icc (k : Fin cb.T) (ω : Ω) {f : F} (hf : f ∈ cb.ℱ) :
    cb.fg k ω f ∈ Set.Icc (-2 : ℝ) 2 := by
  have h1 := cb.hmaxVal_bdd k ω f hf
  have h2 := cb.hℱ_bdd cb.fStar cb.hfStar (cb.x k ω) (cb.aStar k ω)
  simp only [fg, Set.mem_Icc]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- `Regret(T) ≤ 2 * T`. -/
lemma regret_le_two_mul_T (ω : Ω) : cb.regret ω ≤ 2 * (cb.T : ℝ) := by
  have hterm : ∀ k : Fin cb.T,
      cb.eval cb.fStar (cb.x k ω) (cb.aStar k ω) - cb.eval cb.fStar (cb.x k ω) (cb.a k ω) ≤ 2 := by
    intro k
    have h1 := cb.hℱ_bdd cb.fStar cb.hfStar (cb.x k ω) (cb.aStar k ω)
    have h2 := cb.hℱ_bdd cb.fStar cb.hfStar (cb.x k ω) (cb.a k ω)
    linarith [h1.1, h1.2, h2.1, h2.2]
  calc cb.regret ω ≤ ∑ _k : Fin cb.T, (2 : ℝ) := Finset.sum_le_sum fun k _ ↦ hterm k
    _ = 2 * (cb.T : ℝ) := by simp [mul_comm]

/-- `LS_t(f)` vanishes at `f_*`. -/
@[simp]
lemma ls_fStar (k : Fin cb.T) (ω : Ω) : cb.ls k ω cb.fStar = 0 := by
  simp [ls]

/-- `FG_t(f)` vanishes at `f_*`. -/
@[simp]
lemma fg_fStar (k : Fin cb.T) (ω : Ω) : cb.fg k ω cb.fStar = 0 := by
  simp [fg, cb.hmaxVal_eq_aStar k ω]

end BasicProperties

section Posteriors

variable {𝒳 𝒜 F Ω : Type*} [MeasurableSpace 𝒜] [MeasurableSpace F] [MeasurableSpace Ω]
variable (cb : ContextualBandit 𝒳 𝒜 F Ω)

/-- Algebraic centering identity for the squared-loss likelihood ratio:
`-η (r_s - f(x_s, a_s))^2 + η (r_s - f_*(x_s, a_s))^2 =
  2 η ε_s (f(x_s, a_s) - f_*(x_s, a_s)) - η LS_s(f)`. -/
lemma raw_sq_loss_diff_eq (η : ℝ) (s : Fin cb.T) (ω : Ω) (f : F) :
    -η * (cb.r s ω - cb.eval f (cb.x s ω) (cb.a s ω)) ^ 2 +
      η * (cb.r s ω - cb.eval cb.fStar (cb.x s ω) (cb.a s ω)) ^ 2 =
      2 * η * cb.eps s ω *
        (cb.eval f (cb.x s ω) (cb.a s ω) - cb.eval cb.fStar (cb.x s ω) (cb.a s ω)) -
        η * cb.ls s ω f := by
  rw [cb.hr_eq s ω]
  simp only [ls]
  ring

/-- Single-step centered Type-A log-weight increment at round `s`:
`2 η ε_s (f(x_s, a_s) - f_*(x_s, a_s)) - η LS_s(f) + λ FG_s(f)`. -/
noncomputable def roundExponentA (η lam : ℝ) (s : Fin cb.T) (ω : Ω) (f : F) : ℝ :=
  2 * η * cb.eps s ω *
    (cb.eval f (cb.x s ω) (cb.a s ω) - cb.eval cb.fStar (cb.x s ω) (cb.a s ω)) -
    η * cb.ls s ω f + lam * cb.fg s ω f

/-- Cumulative centered Type-A log-weight over rounds `s < n`. -/
noncomputable def logWeightA (η lam : ℝ) (n : ℕ) (ω : Ω) (f : F) : ℝ :=
  ∑ s ∈ Finset.univ.filter (fun s : Fin cb.T ↦ s.1 < n), cb.roundExponentA η lam s ω f

/-- Type-A normalizing integral `Z_{n+1}^A(ω)` over rounds `s < n`:
`Z_1^A = 1`, `Z_t^A = normConstA cb η lam k.1 ω`, and `Z_{T+1}^A = normConstA cb η lam T ω`. -/
noncomputable def normConstA (η lam : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∫ f, Real.exp (cb.logWeightA η lam n ω f) ∂cb.p₀

/-- Type-A posterior distribution `p_t^A(· | ω)` at round `t = k + 1` as an exponentially tilted
measure of `p_0`. -/
noncomputable def posteriorA (η lam : ℝ) (k : Fin cb.T) (ω : Ω) : Measure F :=
  cb.p₀.tilted (fun f ↦ cb.logWeightA η lam k.1 ω f)

/-- `Z_1^A = 1`. -/
@[simp]
lemma normConstA_zero (η lam : ℝ) (ω : Ω) : cb.normConstA η lam 0 ω = 1 := by
  simp [normConstA, logWeightA, probReal_univ]

/-- Measurability of `f ↦ roundExponentA cb η lam s ω f`. -/
lemma measurable_roundExponentA (η lam : ℝ) (s : Fin cb.T) (ω : Ω) :
    Measurable (fun f ↦ cb.roundExponentA η lam s ω f) := by
  have hev : Measurable (fun f ↦ cb.eval f (cb.x s ω) (cb.a s ω)) :=
    cb.heval_meas (cb.x s ω) (cb.a s ω)
  have hdiff : Measurable (fun f ↦
      cb.eval f (cb.x s ω) (cb.a s ω) - cb.eval cb.fStar (cb.x s ω) (cb.a s ω)) :=
    hev.sub measurable_const
  exact ((hdiff.const_mul (2 * η * cb.eps s ω)).sub
    ((hdiff.pow_const 2).const_mul η)).add
    (((cb.measurable_maxVal_right s ω).sub measurable_const).const_mul lam)

/-- Measurability of `f ↦ logWeightA cb η lam n ω f`. -/
lemma measurable_logWeightA (η lam : ℝ) (n : ℕ) (ω : Ω) :
    Measurable (fun f ↦ cb.logWeightA η lam n ω f) := by
  unfold logWeightA
  exact Finset.measurable_sum _ fun s _ ↦ cb.measurable_roundExponentA η lam s ω

/-- Integrability of `f ↦ exp (logWeightA cb η lam n ω f)` under `p_0`. -/
lemma integrable_exp_logWeightA (η lam : ℝ) (n : ℕ) (ω : Ω) :
    Integrable (fun f ↦ Real.exp (cb.logWeightA η lam n ω f)) cb.p₀ := by
  let B : ℝ := ∑ s ∈ Finset.univ.filter (fun s : Fin cb.T ↦ s.1 < n),
    (2 * |η| * |cb.eps s ω| * 2 + |η| * 4 + |lam| * 2)
  refine Integrable.of_bound (cb.measurable_logWeightA η lam n ω).exp.aestronglyMeasurable
    (Real.exp B) ?_
  have hae : ∀ᵐ f ∂cb.p₀, f ∈ cb.ℱ := by
    rw [ae_iff]
    exact cb.hp₀_supp
  filter_upwards [hae] with f hf
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  refine Real.exp_le_exp.mpr ?_
  calc cb.logWeightA η lam n ω f
      ≤ |cb.logWeightA η lam n ω f| := le_abs_self _
    _ ≤ ∑ s ∈ Finset.univ.filter (fun s : Fin cb.T ↦ s.1 < n),
          |cb.roundExponentA η lam s ω f| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ B := by
      refine Finset.sum_le_sum fun s _ ↦ ?_
      have hdiff := cb.abs_eval_sub_le_two hf (cb.x s ω) (cb.a s ω)
      have hls : |cb.ls s ω f| ≤ 4 := by
        rw [abs_of_nonneg (cb.ls_nonneg s ω f)]
        exact cb.ls_le_four s ω hf
      have hfg : |cb.fg s ω f| ≤ 2 := abs_le.mpr (cb.fg_mem_Icc s ω hf)
      calc |cb.roundExponentA η lam s ω f|
          ≤ |2 * η * cb.eps s ω *
              (cb.eval f (cb.x s ω) (cb.a s ω) - cb.eval cb.fStar (cb.x s ω) (cb.a s ω))| +
              |η * cb.ls s ω f| + |lam * cb.fg s ω f| := by
            unfold roundExponentA
            linarith [abs_add_le (2 * η * cb.eps s ω *
              (cb.eval f (cb.x s ω) (cb.a s ω) - cb.eval cb.fStar (cb.x s ω) (cb.a s ω)) -
              η * cb.ls s ω f) (lam * cb.fg s ω f),
              abs_sub (2 * η * cb.eps s ω *
              (cb.eval f (cb.x s ω) (cb.a s ω) - cb.eval cb.fStar (cb.x s ω) (cb.a s ω)))
              (η * cb.ls s ω f)]
        _ = 2 * |η| * |cb.eps s ω| *
              |cb.eval f (cb.x s ω) (cb.a s ω) - cb.eval cb.fStar (cb.x s ω) (cb.a s ω)| +
              |η| * |cb.ls s ω f| + |lam| * |cb.fg s ω f| := by
            simp only [abs_mul, Nat.abs_ofNat]
        _ ≤ 2 * |η| * |cb.eps s ω| * 2 + |η| * 4 + |lam| * 2 := by
            gcongr

/-- Strict positivity of `Z_{n+1}^A(ω)`. -/
lemma normConstA_pos (η lam : ℝ) (n : ℕ) (ω : Ω) : 0 < cb.normConstA η lam n ω :=
  integral_exp_pos (cb.integrable_exp_logWeightA η lam n ω)

/-- `posteriorA` is a probability measure on `F`. -/
lemma posteriorA_isProbabilityMeasure (η lam : ℝ) (k : Fin cb.T) (ω : Ω) :
    IsProbabilityMeasure (cb.posteriorA η lam k ω) :=
  isProbabilityMeasure_tilted (cb.integrable_exp_logWeightA η lam k.1 ω)

/-- `posteriorA` is supported on `ℱ`. -/
lemma posteriorA_supp (η lam : ℝ) (k : Fin cb.T) (ω : Ω) :
    cb.posteriorA η lam k ω cb.ℱᶜ = 0 := by
  rw [posteriorA, tilted_apply' _ _ cb.hℱ_meas.compl]
  exact setLIntegral_measure_zero _ _ cb.hp₀_supp

/-- One-step normalizer recurrence:
`Z_{t+1}^A = Z_t^A * 𝔼_{f ~ p_t^A}[exp (roundExponentA t f)]`. -/
lemma normConstA_succ_eq_mul_integral_exp (η lam : ℝ) (k : Fin cb.T) (ω : Ω) :
    cb.normConstA η lam (k.1 + 1) ω =
      cb.normConstA η lam k.1 ω *
        ∫ f, Real.exp (cb.roundExponentA η lam k ω f) ∂(cb.posteriorA η lam k ω) := by
  have hsplit : cb.logWeightA η lam (k.1 + 1) ω =
      cb.logWeightA η lam k.1 ω + cb.roundExponentA η lam k ω := by
    ext f
    simp only [Pi.add_apply, logWeightA]
    have hfilt : Finset.univ.filter (fun s : Fin cb.T ↦ s.1 < k.1 + 1) =
        insert k (Finset.univ.filter (fun s : Fin cb.T ↦ s.1 < k.1)) := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    rw [hfilt, Finset.sum_insert (by simp), add_comm]
  rw [posteriorA, integral_exp_tilted, ← hsplit]
  change cb.normConstA η lam (k.1 + 1) ω =
    cb.normConstA η lam k.1 ω * (cb.normConstA η lam (k.1 + 1) ω / cb.normConstA η lam k.1 ω)
  rw [mul_div_cancel₀ _ (cb.normConstA_pos η lam k.1 ω).ne']

/-- Centered Type-B log-weight at round `t = k + 1`:
`∑_{s < t} [2 η ε_s (f(x_s, a_s) - f_*(x_s, a_s)) - η LS_s(f)] + λ FG_t(f)`. -/
noncomputable def logWeightB (η lam : ℝ) (k : Fin cb.T) (ω : Ω) (f : F) : ℝ :=
  (∑ s ∈ Finset.univ.filter (fun s : Fin cb.T ↦ s.1 < k.1),
    (2 * η * cb.eps s ω *
      (cb.eval f (cb.x s ω) (cb.a s ω) - cb.eval cb.fStar (cb.x s ω) (cb.a s ω)) -
      η * cb.ls s ω f)) + lam * cb.fg k ω f

/-- Definitional expansion of `logWeightB`. -/
lemma logWeightB_def (η lam : ℝ) (k : Fin cb.T) (ω : Ω) (f : F) :
    cb.logWeightB η lam k ω f =
      (∑ s ∈ Finset.univ.filter (fun s : Fin cb.T ↦ s.1 < k.1),
        (2 * η * cb.eps s ω *
          (cb.eval f (cb.x s ω) (cb.a s ω) - cb.eval cb.fStar (cb.x s ω) (cb.a s ω)) -
          η * cb.ls s ω f)) + lam * cb.fg k ω f := rfl

/-- Type-B normalizing integral `Z_t^B(ω)` at round `t = k + 1`. -/
noncomputable def normConstB (η lam : ℝ) (k : Fin cb.T) (ω : Ω) : ℝ :=
  ∫ f, Real.exp (cb.logWeightB η lam k ω f) ∂cb.p₀

/-- Type-B posterior distribution `p_t^B(· | ω)` at round `t = k + 1`. -/
noncomputable def posteriorB (η lam : ℝ) (k : Fin cb.T) (ω : Ω) : Measure F :=
  cb.p₀.tilted (fun f ↦ cb.logWeightB η lam k ω f)

/-- Definitional expansion of `posteriorB`. -/
lemma posteriorB_def (η lam : ℝ) (k : Fin cb.T) (ω : Ω) :
    cb.posteriorB η lam k ω = cb.p₀.tilted (fun f ↦ cb.logWeightB η lam k ω f) := rfl

/-- Measurability of `f ↦ logWeightB cb η lam k ω f`. -/
lemma measurable_logWeightB (η lam : ℝ) (k : Fin cb.T) (ω : Ω) :
    Measurable (fun f ↦ cb.logWeightB η lam k ω f) := by
  refine (Finset.measurable_sum _ fun s _ ↦ ?_).add
    (((cb.measurable_maxVal_right k ω).sub measurable_const).const_mul lam)
  have hdiff : Measurable (fun f ↦
      cb.eval f (cb.x s ω) (cb.a s ω) - cb.eval cb.fStar (cb.x s ω) (cb.a s ω)) :=
    (cb.heval_meas (cb.x s ω) (cb.a s ω)).sub measurable_const
  exact (hdiff.const_mul (2 * η * cb.eps s ω)).sub ((hdiff.pow_const 2).const_mul η)

/-- Integrability of `f ↦ exp (logWeightB cb η lam k ω f)` under `p_0`. -/
lemma integrable_exp_logWeightB (η lam : ℝ) (k : Fin cb.T) (ω : Ω) :
    Integrable (fun f ↦ Real.exp (cb.logWeightB η lam k ω f)) cb.p₀ := by
  let B : ℝ := (∑ s ∈ Finset.univ.filter (fun s : Fin cb.T ↦ s.1 < k.1),
    (2 * |η| * |cb.eps s ω| * 2 + |η| * 4)) + |lam| * 2
  refine Integrable.of_bound (cb.measurable_logWeightB η lam k ω).exp.aestronglyMeasurable
    (Real.exp B) ?_
  have hae : ∀ᵐ f ∂cb.p₀, f ∈ cb.ℱ := by
    rw [ae_iff]
    exact cb.hp₀_supp
  filter_upwards [hae] with f hf
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  refine Real.exp_le_exp.mpr ?_
  have hdiff_k : |cb.fg k ω f| ≤ 2 := abs_le.mpr (cb.fg_mem_Icc k ω hf)
  calc cb.logWeightB η lam k ω f
      ≤ |cb.logWeightB η lam k ω f| := le_abs_self _
    _ ≤ (∑ s ∈ Finset.univ.filter (fun s : Fin cb.T ↦ s.1 < k.1),
          |2 * η * cb.eps s ω *
            (cb.eval f (cb.x s ω) (cb.a s ω) - cb.eval cb.fStar (cb.x s ω) (cb.a s ω)) -
            η * cb.ls s ω f|) + |lam * cb.fg k ω f| := by
        unfold logWeightB
        exact (abs_add_le _ _).trans (add_le_add_left (Finset.abs_sum_le_sum_abs _ _) _)
    _ ≤ B := by
        have hfg_term : |lam * cb.fg k ω f| ≤ |lam| * 2 := by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left hdiff_k (abs_nonneg _)
        refine add_le_add (Finset.sum_le_sum fun s _ ↦ ?_) hfg_term
        have hdiff := cb.abs_eval_sub_le_two hf (cb.x s ω) (cb.a s ω)
        have hls : |cb.ls s ω f| ≤ 4 := by
          rw [abs_of_nonneg (cb.ls_nonneg s ω f)]
          exact cb.ls_le_four s ω hf
        calc |2 * η * cb.eps s ω *
              (cb.eval f (cb.x s ω) (cb.a s ω) - cb.eval cb.fStar (cb.x s ω) (cb.a s ω)) -
              η * cb.ls s ω f|
            ≤ |2 * η * cb.eps s ω *
                (cb.eval f (cb.x s ω) (cb.a s ω) - cb.eval cb.fStar (cb.x s ω) (cb.a s ω))| +
                |η * cb.ls s ω f| := abs_sub _ _
          _ = 2 * |η| * |cb.eps s ω| *
                |cb.eval f (cb.x s ω) (cb.a s ω) - cb.eval cb.fStar (cb.x s ω) (cb.a s ω)| +
                |η| * |cb.ls s ω f| := by
              simp only [abs_mul, Nat.abs_ofNat]
          _ ≤ 2 * |η| * |cb.eps s ω| * 2 + |η| * 4 := by gcongr

/-- Strict positivity of `Z_t^B(ω)`. -/
lemma normConstB_pos (η lam : ℝ) (k : Fin cb.T) (ω : Ω) : 0 < cb.normConstB η lam k ω :=
  integral_exp_pos (cb.integrable_exp_logWeightB η lam k ω)

/-- `posteriorB` is a probability measure on `F`. -/
lemma posteriorB_isProbabilityMeasure (η lam : ℝ) (k : Fin cb.T) (ω : Ω) :
    IsProbabilityMeasure (cb.posteriorB η lam k ω) :=
  isProbabilityMeasure_tilted (cb.integrable_exp_logWeightB η lam k ω)

/-- `posteriorB` is supported on `ℱ`. -/
lemma posteriorB_supp (η lam : ℝ) (k : Fin cb.T) (ω : Ω) :
    cb.posteriorB η lam k ω cb.ℱᶜ = 0 := by
  rw [posteriorB, tilted_apply' _ _ cb.hℱ_meas.compl]
  exact setLIntegral_measure_zero _ _ cb.hp₀_supp

/-- Adding a constant `c` to the tilting exponent leaves `Measure.tilted` unchanged. -/
lemma tilted_const_add {α : Type*} [MeasurableSpace α] (μ : Measure α) (c : ℝ) (g : α → ℝ) :
    μ.tilted (fun x ↦ c + g x) = μ.tilted g := by
  rw [Measure.tilted, Measure.tilted]
  refine withDensity_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [Real.exp_add, integral_const_mul]
  congr 1
  exact mul_div_mul_left _ _ (Real.exp_pos c).ne'

/-- Equivalence between the centered Type-A posterior (`\eqref{eq:def_PtA}`) and the raw-reward
Type-A posterior formula. -/
lemma posteriorA_eq_tilted_raw (η lam : ℝ) (k : Fin cb.T) (ω : Ω) :
    cb.posteriorA η lam k ω =
      cb.p₀.tilted (fun f ↦ ∑ s ∈ Finset.univ.filter (fun s : Fin cb.T ↦ s.1 < k.1),
        (-η * (cb.r s ω - cb.eval f (cb.x s ω) (cb.a s ω)) ^ 2 + lam * cb.maxVal s ω f)) := by
  let c : ℝ := ∑ s ∈ Finset.univ.filter (fun s : Fin cb.T ↦ s.1 < k.1),
    (-η * (cb.r s ω - cb.eval cb.fStar (cb.x s ω) (cb.a s ω)) ^ 2 +
      lam * cb.eval cb.fStar (cb.x s ω) (cb.aStar s ω))
  have hfn : (fun f ↦ ∑ s ∈ Finset.univ.filter (fun s : Fin cb.T ↦ s.1 < k.1),
      (-η * (cb.r s ω - cb.eval f (cb.x s ω) (cb.a s ω)) ^ 2 + lam * cb.maxVal s ω f)) =
      fun f ↦ c + cb.logWeightA η lam k.1 ω f := by
    ext f
    dsimp only [c, logWeightA, roundExponentA, fg]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hsq := cb.raw_sq_loss_diff_eq η s ω f
    linarith
  rw [hfn, tilted_const_add, posteriorA]

/-- Equivalence between the centered Type-B posterior (`\eqref{eq:def_ptB}`) and the raw-reward
Type-B posterior formula. -/
lemma posteriorB_eq_tilted_raw (η lam : ℝ) (k : Fin cb.T) (ω : Ω) :
    cb.posteriorB η lam k ω =
      cb.p₀.tilted (fun f ↦ (∑ s ∈ Finset.univ.filter (fun s : Fin cb.T ↦ s.1 < k.1),
        (-η * (cb.r s ω - cb.eval f (cb.x s ω) (cb.a s ω)) ^ 2)) + lam * cb.maxVal k ω f) := by
  let c : ℝ := (∑ s ∈ Finset.univ.filter (fun s : Fin cb.T ↦ s.1 < k.1),
    (-η * (cb.r s ω - cb.eval cb.fStar (cb.x s ω) (cb.a s ω)) ^ 2)) +
    lam * cb.eval cb.fStar (cb.x k ω) (cb.aStar k ω)
  have hfn : (fun f ↦ (∑ s ∈ Finset.univ.filter (fun s : Fin cb.T ↦ s.1 < k.1),
      (-η * (cb.r s ω - cb.eval f (cb.x s ω) (cb.a s ω)) ^ 2)) + lam * cb.maxVal k ω f) =
      fun f ↦ c + cb.logWeightB η lam k ω f := by
    ext f
    dsimp only [c, logWeightB, fg]
    have hsum : ∑ s ∈ Finset.univ.filter (fun s : Fin cb.T ↦ s.1 < k.1),
        (-η * (cb.r s ω - cb.eval f (cb.x s ω) (cb.a s ω)) ^ 2) =
        (∑ s ∈ Finset.univ.filter (fun s : Fin cb.T ↦ s.1 < k.1),
          (-η * (cb.r s ω - cb.eval cb.fStar (cb.x s ω) (cb.a s ω)) ^ 2)) +
          ∑ s ∈ Finset.univ.filter (fun s : Fin cb.T ↦ s.1 < k.1),
            (2 * η * cb.eps s ω *
              (cb.eval f (cb.x s ω) (cb.a s ω) - cb.eval cb.fStar (cb.x s ω) (cb.a s ω)) -
              η * cb.ls s ω f) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hsq := cb.raw_sq_loss_diff_eq η s ω f
      linarith
    rw [hsum]
    ring
  rw [hfn, tilted_const_add, posteriorB]

/-- Conditional sampling specification for Type-A FGTS: given `ℋ_t = σ(ℱ_{t-1}, x_t, 𝒜_t)`,
`(f_t, a_t)` is distributed according to a joint probability law `jointLaw ω` on `F × 𝒜`
supported on `ℱ × 𝒜_t(ω)` whose `F`-marginal is `posteriorA cb η lam k ω`. -/
def IsTypeAPosterior (η lam : ℝ) : Prop :=
  ∀ k : Fin cb.T, ∃ jointLaw : Ω → Measure (F × 𝒜),
    (∀ ω, IsProbabilityMeasure (jointLaw ω)) ∧
    (∀ ω, (jointLaw ω).fst = cb.posteriorA η lam k ω) ∧
    (∀ ω, (jointLaw ω) (cb.ℱ ×ˢ cb.actSet k ω)ᶜ = 0) ∧
    ∀ (G : Ω → F → 𝒜 → ℝ) (C : ℝ),
      @Measurable ((Ω × F) × 𝒜) ℝ
        (@Prod.instMeasurableSpace (Ω × F) 𝒜 (@Prod.instMeasurableSpace Ω F (cb.ℋ_fil k) _) _) _
        (fun q ↦ G q.1.1 q.1.2 q.2) →
      (∀ ω, ∀ f ∈ cb.ℱ, ∀ a ∈ cb.actSet k ω, |G ω f a| ≤ C) →
      cb.ℙ[fun ω ↦ G ω (cb.fHat k ω) (cb.a k ω) | cb.ℋ_fil k] =ᵐ[cb.ℙ]
        fun ω ↦ ∫ p : F × 𝒜, G ω p.1 p.2 ∂(jointLaw ω)

/-- Conditional sampling specification for Type-B FGTS: given `ℋ_t = σ(ℱ_{t-1}, x_t, 𝒜_t)`,
`f_t` has conditional law `posteriorB cb η lam k ω`. -/
def IsTypeBPosterior (η lam : ℝ) : Prop :=
  ∀ k : Fin cb.T, ∀ (G : Ω → F → ℝ) (C : ℝ),
    @Measurable (Ω × F) ℝ (@Prod.instMeasurableSpace Ω F (cb.ℋ_fil k) _) _
      (fun p ↦ G p.1 p.2) →
    (∀ ω, ∀ f ∈ cb.ℱ, |G ω f| ≤ C) →
    cb.ℙ[fun ω ↦ G ω (cb.fHat k ω) | cb.ℋ_fil k] =ᵐ[cb.ℙ]
      fun ω ↦ ∫ f : F, G ω f ∂(cb.posteriorB η lam k ω)

end Posteriors

section PriorCoverage

variable {𝒳 𝒜 F Ω : Type*} [MeasurableSpace 𝒜] [MeasurableSpace F] [MeasurableSpace Ω]

/-- Prior probability mass `p_0(ℱ_h)` as a real number in `[0, 1]`. -/
noncomputable def priorBallMass (cb : ContextualBandit 𝒳 𝒜 F Ω) (h : ℝ) : ℝ :=
  (cb.p₀ (priorBall cb.eval cb.ℱ cb.fStar h)).toReal

/-- Definitional expansion of `priorBallMass`. -/
lemma priorBallMass_def (cb : ContextualBandit 𝒳 𝒜 F Ω) (h : ℝ) :
    cb.priorBallMass h = (cb.p₀ (priorBall cb.eval cb.ℱ cb.fStar h)).toReal := rfl

/-- Conditional prior `p_0^h = p_0[· | ℱ_h]` restricted and normalized to `ℱ_h`. -/
noncomputable def condPrior (cb : ContextualBandit 𝒳 𝒜 F Ω) (h : ℝ) : Measure F :=
  ProbabilityTheory.cond cb.p₀ (priorBall cb.eval cb.ℱ cb.fStar h)

/-- Conditional prior mean function `f̄_h(x, a) = 𝔼_{f ~ p_0^h}[f(x, a)]`. -/
noncomputable def priorBallMean (cb : ContextualBandit 𝒳 𝒜 F Ω) (h : ℝ) (x : 𝒳) (a : 𝒜) : ℝ :=
  ∫ f, cb.eval f x a ∂(cb.condPrior h)

/-- `0 ≤ p_0(ℱ_h)`. -/
lemma priorBallMass_nonneg (cb : ContextualBandit 𝒳 𝒜 F Ω) (h : ℝ) :
    0 ≤ cb.priorBallMass h :=
  ENNReal.toReal_nonneg

/-- `p_0(ℱ_h) ≤ 1`. -/
lemma priorBallMass_le_one (cb : ContextualBandit 𝒳 𝒜 F Ω) (h : ℝ) :
    cb.priorBallMass h ≤ 1 := by
  rw [priorBallMass, ← probReal_univ (μ := cb.p₀)]
  exact ENNReal.toReal_mono (measure_ne_top cb.p₀ _) (measure_mono (Set.subset_univ _))

/-- When `p_0(ℱ_h) > 0`, `p_0^h` is a probability measure. -/
lemma condPrior_isProbabilityMeasure (cb : ContextualBandit 𝒳 𝒜 F Ω) {h : ℝ}
    (hh : 0 < cb.priorBallMass h) : IsProbabilityMeasure (cb.condPrior h) := by
  have hne0 : cb.p₀ (priorBall cb.eval cb.ℱ cb.fStar h) ≠ 0 := by
    intro h0
    rw [priorBallMass, h0, ENNReal.toReal_zero] at hh
    exact lt_irrefl 0 hh
  exact ProbabilityTheory.cond_isProbabilityMeasure hne0

/-- `p_0^h` is supported on `ℱ_h`. -/
lemma condPrior_supp (cb : ContextualBandit 𝒳 𝒜 F Ω) {h : ℝ} (hh_pos : 0 < h) :
    ∀ᵐ f ∂(cb.condPrior h), f ∈ priorBall cb.eval cb.ℱ cb.fStar h := by
  rw [condPrior, ProbabilityTheory.cond]
  exact Measure.ae_smul_measure (ae_restrict_mem (cb.hpriorBall_meas h hh_pos)) _

/-- `|f̄_h(x, a) - f_*(x, a)| ≤ h` when `h > 0` and `p_0(ℱ_h) > 0`. -/
lemma abs_priorBallMean_sub_le (cb : ContextualBandit 𝒳 𝒜 F Ω) {h : ℝ}
    (hh_pos : 0 < h) (hh_mass : 0 < cb.priorBallMass h) (x : 𝒳) (a : 𝒜) :
    |cb.priorBallMean h x a - cb.eval cb.fStar x a| ≤ h := by
  have hprob := cb.condPrior_isProbabilityMeasure hh_mass
  have hint : Integrable (fun f ↦ cb.eval f x a) (cb.condPrior h) := by
    refine Integrable.of_bound (cb.heval_meas x a).aestronglyMeasurable 1 ?_
    filter_upwards [cb.condPrior_supp hh_pos] with f hf
    rw [Real.norm_eq_abs, abs_le]
    exact cb.hℱ_bdd f hf.1 x a
  have hsub : cb.priorBallMean h x a - cb.eval cb.fStar x a =
      ∫ f, (cb.eval f x a - cb.eval cb.fStar x a) ∂(cb.condPrior h) := by
    rw [priorBallMean, integral_sub hint (integrable_const _), integral_const, probReal_univ,
      smul_eq_mul, one_mul]
  rw [hsub]
  refine (norm_integral_le_integral_norm
    (fun f ↦ cb.eval f x a - cb.eval cb.fStar x a)).trans ?_
  calc ∫ f, ‖cb.eval f x a - cb.eval cb.fStar x a‖ ∂(cb.condPrior h)
      ≤ ∫ _f, h ∂(cb.condPrior h) := by
        refine integral_mono_ae (hint.sub (integrable_const _)).norm (integrable_const h) ?_
        filter_upwards [cb.condPrior_supp hh_pos] with f hf
        rw [Real.norm_eq_abs]
        exact hf.2 x a
    _ = h := by simp [probReal_univ]

/-- For `f ∈ ℱ_h`, `LS_t(f) ≤ h^2`. -/
lemma ls_le_sq_of_mem_priorBall (cb : ContextualBandit 𝒳 𝒜 F Ω) {h : ℝ}
    {f : F} (hf : f ∈ priorBall cb.eval cb.ℱ cb.fStar h) (k : Fin cb.T) (ω : Ω) :
    cb.ls k ω f ≤ h ^ 2 := by
  have h1 := hf.2 (cb.x k ω) (cb.a k ω)
  have hsq : |cb.eval f (cb.x k ω) (cb.a k ω) - cb.eval cb.fStar (cb.x k ω) (cb.a k ω)| ^ 2 ≤
      h ^ 2 := by
    gcongr
  rw [sq_abs] at hsq
  exact hsq

/-- For `f ∈ ℱ_h`, `-FG_t(f) ≤ h`. -/
lemma neg_fg_le_of_mem_priorBall (cb : ContextualBandit 𝒳 𝒜 F Ω) {h : ℝ}
    {f : F} (hf : f ∈ priorBall cb.eval cb.ℱ cb.fStar h) (k : Fin cb.T) (ω : Ω) :
    -cb.fg k ω f ≤ h := by
  have hge := cb.hmaxVal_ge k ω f (cb.aStar k ω) (cb.haStar_mem k ω)
  have habs := abs_le.mp (hf.2 (cb.x k ω) (cb.aStar k ω))
  simp only [fg]
  linarith [hge, habs.1]

end PriorCoverage

end ContextualBandit

section DecouplingCoeff

section TypeADecoupling

variable {𝒳 𝒜 F : Type*} [MeasurableSpace 𝒜] [MeasurableSpace F]

/-- Admissibility predicate for Type-A decoupling coefficient (`Definition 1` in the paper):
`0 ≤ dc` and for every `γ > 0`, context `x ∈ 𝒳`, and joint probability distribution `P` on `F × 𝒜`
supported on `ℱ × 𝒜`,
`𝔼_{(f, a) ~ P}[f(x, a) - f_*(x, a)] ≤
  dc / (4 γ) + γ * 𝔼_{a ~ P} 𝔼_{f ~ P}[(f(x, a) - f_*(x, a))^2]`. -/
def IsDecouplingCoeffA (eval : F → 𝒳 → 𝒜 → ℝ) (ℱ : Set F) (fStar : F) (dc : ℝ) : Prop :=
  0 ≤ dc ∧
    ∀ (γ : ℝ), 0 < γ → ∀ (x : 𝒳) (P : Measure (F × 𝒜)),
      IsProbabilityMeasure P → P (ℱ ×ˢ Set.univ)ᶜ = 0 →
      ∫ p : F × 𝒜, (eval p.1 x p.2 - eval fStar x p.2) ∂P ≤
        dc / (4 * γ) + γ * ∫ a : 𝒜, ∫ f : F, (eval f x a - eval fStar x a) ^ 2 ∂P.fst ∂P.snd

/-- Type-A decoupling coefficient `dc` (`Definition 1` in the paper): the infimum of all
nonnegative numbers `dc` satisfying the Type-A decoupling inequality. -/
noncomputable def decouplingCoeffA (eval : F → 𝒳 → 𝒜 → ℝ) (ℱ : Set F) (fStar : F) : ℝ :=
  sInf {dc : ℝ | IsDecouplingCoeffA eval ℱ fStar dc}

/-- `0 ≤ decouplingCoeffA`. -/
lemma decouplingCoeffA_nonneg (eval : F → 𝒳 → 𝒜 → ℝ) (ℱ : Set F) (fStar : F) :
    0 ≤ decouplingCoeffA eval ℱ fStar :=
  Real.sInf_nonneg fun _ hdc ↦ hdc.1

/-- Upper bound `decouplingCoeffA ≤ dc` from any admissible `dc`. -/
lemma decouplingCoeffA_le_of_isDecouplingCoeffA {eval : F → 𝒳 → 𝒜 → ℝ} {ℱ : Set F}
    {fStar : F} {dc : ℝ} (hdc : IsDecouplingCoeffA eval ℱ fStar dc) :
    decouplingCoeffA eval ℱ fStar ≤ dc :=
  csInf_le ⟨0, fun _ h ↦ h.1⟩ hdc

/-- Whenever the admissible set is nonempty, `decouplingCoeffA` itself satisfies
`IsDecouplingCoeffA`. -/
lemma isDecouplingCoeffA_self {eval : F → 𝒳 → 𝒜 → ℝ} {ℱ : Set F} {fStar : F}
    (hne : {dc : ℝ | IsDecouplingCoeffA eval ℱ fStar dc}.Nonempty) :
    IsDecouplingCoeffA eval ℱ fStar (decouplingCoeffA eval ℱ fStar) := by
  refine ⟨decouplingCoeffA_nonneg eval ℱ fStar, fun γ hγ x P hP hsupp ↦ ?_⟩
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  have hlt : decouplingCoeffA eval ℱ fStar <
      decouplingCoeffA eval ℱ fStar + 4 * γ * ε := by
    have : 0 < 4 * γ * ε := by positivity
    linarith
  obtain ⟨dc, hdc, hdc_lt⟩ := exists_lt_of_csInf_lt hne hlt
  have h1 := hdc.2 γ hγ x P hP hsupp
  have h2 : dc / (4 * γ) < decouplingCoeffA eval ℱ fStar / (4 * γ) + ε := by
    rw [div_lt_iff₀ (by positivity)]
    have h3 : (decouplingCoeffA eval ℱ fStar / (4 * γ) + ε) * (4 * γ) =
        decouplingCoeffA eval ℱ fStar + 4 * γ * ε := by
      field_simp [hγ.ne']
    linarith
  linarith

end TypeADecoupling

section TypeBDecoupling

variable {𝒳 𝒜 F : Type*}

/-- Sequence-level admissibility predicate for Type-B decoupling (`Definition 2` in the paper):
for a trajectory `Z = (z_1, ..., z_T)` with `z_t = (x_t, a_t)`, `0 ≤ dc` and for every
`0 < γ ≤ 1` and `f_1, ..., f_T ∈ ℱ`,
`∑_{t=1}^T (f_t(z_t) - f_*(z_t)) ≤
  γ ∑_{t=1}^T ∑_{s=1}^{t-1} (f_t(z_s) - f_*(z_s))^2 + dc / (4 γ)`. -/
def IsDecouplingCoeffBSeq (eval : F → 𝒳 → 𝒜 → ℝ) (ℱ : Set F) (fStar : F)
    (T : ℕ) (Z : Fin T → 𝒳 × 𝒜) (dc : ℝ) : Prop :=
  0 ≤ dc ∧
    ∀ (γ : ℝ), 0 < γ → γ ≤ 1 → ∀ (fSeq : Fin T → F), (∀ k, fSeq k ∈ ℱ) →
      ∑ k : Fin T, (eval (fSeq k) (Z k).1 (Z k).2 - eval fStar (Z k).1 (Z k).2) ≤
        γ * ∑ k : Fin T, ∑ s ∈ Finset.univ.filter (fun s : Fin T ↦ s.1 < k.1),
          (eval (fSeq k) (Z s).1 (Z s).2 - eval fStar (Z s).1 (Z s).2) ^ 2 +
          dc / (4 * γ)

/-- Uniform admissibility predicate for Type-B decoupling across all trajectories `Z`. -/
def IsDecouplingCoeffB (eval : F → 𝒳 → 𝒜 → ℝ) (ℱ : Set F) (fStar : F)
    (T : ℕ) (dc : ℝ) : Prop :=
  0 ≤ dc ∧ ∀ (Z : Fin T → 𝒳 × 𝒜), IsDecouplingCoeffBSeq eval ℱ fStar T Z dc

/-- Type-B decoupling coefficient `dc_T(ℱ)` (`Definition 2` in the paper). -/
noncomputable def decouplingCoeffB (eval : F → 𝒳 → 𝒜 → ℝ) (ℱ : Set F) (fStar : F)
    (T : ℕ) : ℝ :=
  sInf {dc : ℝ | IsDecouplingCoeffB eval ℱ fStar T dc}

/-- `0 ≤ decouplingCoeffB`. -/
lemma decouplingCoeffB_nonneg (eval : F → 𝒳 → 𝒜 → ℝ) (ℱ : Set F) (fStar : F) (T : ℕ) :
    0 ≤ decouplingCoeffB eval ℱ fStar T :=
  Real.sInf_nonneg fun _ hdc ↦ hdc.1

/-- Upper bound `decouplingCoeffB ≤ dc` from any uniform admissible `dc`. -/
lemma decouplingCoeffB_le_of_isDecouplingCoeffB {eval : F → 𝒳 → 𝒜 → ℝ} {ℱ : Set F}
    {fStar : F} {T : ℕ} {dc : ℝ} (hdc : IsDecouplingCoeffB eval ℱ fStar T dc) :
    decouplingCoeffB eval ℱ fStar T ≤ dc :=
  csInf_le ⟨0, fun _ h ↦ h.1⟩ hdc

/-- Uniform bound `IsDecouplingCoeffB eval ℱ fStar T (8 * T)` whenever `f_* ∈ ℱ` and
predictions lie in `[-1, 1]`. -/
lemma isDecouplingCoeffB_eight_mul_T {eval : F → 𝒳 → 𝒜 → ℝ} {ℱ : Set F} {fStar : F}
    (hfStar : fStar ∈ ℱ) (hbdd : ∀ f ∈ ℱ, ∀ x a, eval f x a ∈ Set.Icc (-1 : ℝ) 1) (T : ℕ) :
    IsDecouplingCoeffB eval ℱ fStar T (8 * (T : ℝ)) := by
  refine ⟨by positivity, fun Z ↦ ⟨by positivity, fun γ hγ hγ1 fSeq hfSeq ↦ ?_⟩⟩
  have hsum_le : ∑ k : Fin T, (eval (fSeq k) (Z k).1 (Z k).2 - eval fStar (Z k).1 (Z k).2) ≤
      2 * (T : ℝ) := by
    calc ∑ k : Fin T, (eval (fSeq k) (Z k).1 (Z k).2 - eval fStar (Z k).1 (Z k).2)
        ≤ ∑ _k : Fin T, (2 : ℝ) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          have h1 := hbdd (fSeq k) (hfSeq k) (Z k).1 (Z k).2
          have h2 := hbdd fStar hfStar (Z k).1 (Z k).2
          linarith [h1.1, h1.2, h2.1, h2.2]
      _ = 2 * (T : ℝ) := by simp [mul_comm]
  have hsq_nonneg : 0 ≤ γ * ∑ k : Fin T, ∑ s ∈ Finset.univ.filter (fun s : Fin T ↦ s.1 < k.1),
      (eval (fSeq k) (Z s).1 (Z s).2 - eval fStar (Z s).1 (Z s).2) ^ 2 := by
    refine mul_nonneg hγ.le (Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun s _ ↦ ?_)
    exact sq_nonneg _
  have hdiv : 2 * (T : ℝ) ≤ (8 * (T : ℝ)) / (4 * γ) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [show (0 : ℝ) ≤ (T : ℝ) from Nat.cast_nonneg T]
  linarith

/-- Whenever `f_* ∈ ℱ` and predictions lie in `[-1, 1]`, `dc_T(ℱ) ≤ 8 T`. -/
lemma decouplingCoeffB_le_eight_mul_T {eval : F → 𝒳 → 𝒜 → ℝ} {ℱ : Set F} {fStar : F}
    (hfStar : fStar ∈ ℱ) (hbdd : ∀ f ∈ ℱ, ∀ x a, eval f x a ∈ Set.Icc (-1 : ℝ) 1) (T : ℕ) :
    decouplingCoeffB eval ℱ fStar T ≤ 8 * (T : ℝ) :=
  decouplingCoeffB_le_of_isDecouplingCoeffB (isDecouplingCoeffB_eight_mul_T hfStar hbdd T)

/-- Whenever `f_* ∈ ℱ` and predictions lie in `[-1, 1]`, `decouplingCoeffB` itself satisfies
`IsDecouplingCoeffB`. -/
lemma isDecouplingCoeffB_self {eval : F → 𝒳 → 𝒜 → ℝ} {ℱ : Set F} {fStar : F}
    (hfStar : fStar ∈ ℱ) (hbdd : ∀ f ∈ ℱ, ∀ x a, eval f x a ∈ Set.Icc (-1 : ℝ) 1) (T : ℕ) :
    IsDecouplingCoeffB eval ℱ fStar T (decouplingCoeffB eval ℱ fStar T) := by
  have hne : {dc : ℝ | IsDecouplingCoeffB eval ℱ fStar T dc}.Nonempty :=
    ⟨8 * (T : ℝ), isDecouplingCoeffB_eight_mul_T hfStar hbdd T⟩
  refine ⟨decouplingCoeffB_nonneg eval ℱ fStar T, fun Z ↦
    ⟨decouplingCoeffB_nonneg eval ℱ fStar T, fun γ hγ hγ1 fSeq hfSeq ↦ ?_⟩⟩
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  have hlt : decouplingCoeffB eval ℱ fStar T <
      decouplingCoeffB eval ℱ fStar T + 4 * γ * ε := by
    have : 0 < 4 * γ * ε := by positivity
    linarith
  obtain ⟨dc, hdc, hdc_lt⟩ := exists_lt_of_csInf_lt hne hlt
  have h1 := (hdc.2 Z).2 γ hγ hγ1 fSeq hfSeq
  have h2 : dc / (4 * γ) < decouplingCoeffB eval ℱ fStar T / (4 * γ) + ε := by
    rw [div_lt_iff₀ (by positivity)]
    have h3 : (decouplingCoeffB eval ℱ fStar T / (4 * γ) + ε) * (4 * γ) =
        decouplingCoeffB eval ℱ fStar T + 4 * γ * ε := by
      field_simp [hγ.ne']
    linarith
  linarith

end TypeBDecoupling

end DecouplingCoeff

end Model

end Papers.arxiv_2610_19513
