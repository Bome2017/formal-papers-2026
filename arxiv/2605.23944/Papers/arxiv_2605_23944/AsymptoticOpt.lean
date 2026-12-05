module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jing Dong, Prakirt Raj Jhunjhunwala, Yash
   Kanoria, "Right-Sizing Communication and Recommendation Set Size in AI-Assisted Search",
   arXiv:2605.23944 (v1), https://arxiv.org/abs/2605.23944v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2605_23944.RateFunction
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.MonotoneConvergence
/-!
# Asymptotic Joint Optimization, Monotonicity, and Regime Phase Transitions

Deterministic high-dimensional optimization problem $\mathrm{OPT}_{\mathrm{Joint}}$, joint strict
concavity and strict submodularity under $\beta = -\frac{1}{2}\log(1 - \rho^2)$, unique optimal
policy $(\rho^*(c_s, c_c), \alpha^*(c_s, c_c))$, comparative statics, pure search and
communication benchmarks, and exact hybrid-to-search switching threshold $\bar c_c(c_s)$ from
Jing Dong, Prakirt Raj Jhunjhunwala, and Yash Kanoria, *Right-Sizing Communication and
Recommendation Set Size in AI-Assisted Search*, `arXiv:2605.23944v1`, proved under standard Lean
axioms.
-/
public section
noncomputable section
namespace Papers.arxiv_2605_23944
open Set Filter
open scoped Topology
/-! ### Information Reparametrization and Asymptotic Payoff -/
/-- Reparametrized communication rate $\beta(\rho) = -\frac{1}{2}\log(1 - \rho^2)$. -/
def betaOfRho (ρ : ℝ) : ℝ := -(1 / 2 : ℝ) * Real.log (1 - ρ ^ 2)
theorem betaOfRho_def : betaOfRho = fun ρ ↦ -(1 / 2 : ℝ) * Real.log (1 - ρ ^ 2) := by rfl
@[simp] theorem betaOfRho_apply (ρ : ℝ) :
    betaOfRho ρ = -(1 / 2 : ℝ) * Real.log (1 - ρ ^ 2) := by rfl
/-- Inverse precision reparametrization $\rho(\beta) = \sqrt{1 - e^{-2\beta}}$. -/
def rhoOfBeta (β : ℝ) : ℝ := Real.sqrt (1 - Real.exp (-2 * β))
theorem rhoOfBeta_def : rhoOfBeta = fun β ↦ Real.sqrt (1 - Real.exp (-2 * β)) := by rfl
@[simp] theorem rhoOfBeta_apply (β : ℝ) :
    rhoOfBeta β = Real.sqrt (1 - Real.exp (-2 * β)) := by rfl
/-- Asymptotic net payoff $f(\rho, \alpha) - c_s \alpha + \frac{1}{2} c_c \log(1 - \rho^2)$. -/
def asympPayoff (c_s c_c ρ α : ℝ) : ℝ :=
  asympUtility ρ α - c_s * α + (1 / 2 : ℝ) * c_c * Real.log (1 - ρ ^ 2)
theorem asympPayoff_def : asympPayoff = fun c_s c_c ρ α ↦
    asympUtility ρ α - c_s * α + (1 / 2 : ℝ) * c_c * Real.log (1 - ρ ^ 2) := by rfl
@[simp] theorem asympPayoff_apply (c_s c_c ρ α : ℝ) : asympPayoff c_s c_c ρ α =
    asympUtility ρ α - c_s * α + (1 / 2 : ℝ) * c_c * Real.log (1 - ρ ^ 2) := by rfl
/-- Optimal asymptotic joint payoff over $\rho \in [0, 1)$ and $\alpha \ge 0$. -/
def optJoint (c_s c_c : ℝ) : ℝ :=
  sSup {y : ℝ | ∃ ρ ∈ Ico 0 1, ∃ α : ℝ, 0 ≤ α ∧ asympPayoff c_s c_c ρ α = y}
theorem optJoint_def : optJoint = fun c_s c_c ↦
    sSup {y : ℝ | ∃ ρ ∈ Ico 0 1, ∃ α : ℝ, 0 ≤ α ∧ asympPayoff c_s c_c ρ α = y} := by rfl
private lemma betaOfRho_zero : betaOfRho 0 = 0 := by simp
private lemma rhoOfBeta_zero : rhoOfBeta 0 = 0 := by simp
/-- `betaOfRho ρ` is nonnegative for $\rho \in [0, 1)$. -/
theorem betaOfRho_nonneg {ρ : ℝ} (hρ : ρ ∈ Ico 0 1) : 0 ≤ betaOfRho ρ := by
  have hlog := Real.log_nonpos (show 0 ≤ 1 - ρ ^ 2 by nlinarith [hρ.1, hρ.2])
    (show 1 - ρ ^ 2 ≤ 1 by nlinarith [sq_nonneg ρ])
  simp only [betaOfRho_apply]; linarith
/-- Residual variance identity $1 - \rho(\beta)^2 = e^{-2\beta}$ for $\beta \ge 0$. -/
theorem one_sub_rhoOfBeta_sq {β : ℝ} (hβ : 0 ≤ β) :
    1 - rhoOfBeta β ^ 2 = Real.exp (-2 * β) := by
  have hexp : Real.exp (-2 * β) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  rw [rhoOfBeta_apply, Real.sq_sqrt (by linarith)]; ring
/-- For $\beta \ge 0$, `rhoOfBeta β` lies in $[0, 1)$. -/
theorem rhoOfBeta_mem_Ico {β : ℝ} (hβ : 0 ≤ β) : rhoOfBeta β ∈ Ico 0 1 := by
  have hexp_pos := Real.exp_pos (-2 * β)
  have hexp_le : Real.exp (-2 * β) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  rw [rhoOfBeta_apply]
  exact ⟨Real.sqrt_nonneg _, (Real.sqrt_lt_sqrt (by linarith) (by linarith)).trans_eq Real.sqrt_one⟩
/-- Left-inverse identity $\rho(\beta(\rho)) = \rho$ on $[0, 1)$. -/
theorem rhoOfBeta_betaOfRho {ρ : ℝ} (hρ : ρ ∈ Ico 0 1) : rhoOfBeta (betaOfRho ρ) = ρ := by
  have h1ρ : 0 < 1 - ρ ^ 2 := by nlinarith [hρ.1, hρ.2]
  rw [rhoOfBeta_apply, betaOfRho_apply, show -2 * (-(1 / 2 : ℝ) * Real.log (1 - ρ ^ 2)) =
    Real.log (1 - ρ ^ 2) by ring, Real.exp_log h1ρ, show 1 - (1 - ρ ^ 2) = ρ ^ 2 by ring,
    Real.sqrt_sq hρ.1]
/-- Right-inverse identity $\beta(\rho(\beta)) = \beta$ on $[0, \infty)$. -/
theorem betaOfRho_rhoOfBeta {β : ℝ} (hβ : 0 ≤ β) : betaOfRho (rhoOfBeta β) = β := by
  rw [betaOfRho_apply, one_sub_rhoOfBeta_sq hβ, Real.log_exp]; ring
/-- `betaOfRho` is strictly increasing on $[0, 1)$. -/
theorem strictMonoOn_betaOfRho : StrictMonoOn betaOfRho (Ico 0 1) := fun ρ₁ h₁ ρ₂ h₂ hlt ↦ by
  have hlog := Real.log_lt_log (show 0 < 1 - ρ₂ ^ 2 by nlinarith [h₂.1, h₂.2])
    (show 1 - ρ₂ ^ 2 < 1 - ρ₁ ^ 2 by nlinarith [h₁.1, hlt])
  simp only [betaOfRho_apply]; linarith
/-- `rhoOfBeta` is strictly increasing on $[0, \infty)$. -/
theorem strictMonoOn_rhoOfBeta : StrictMonoOn rhoOfBeta (Ici 0) := fun β₁ h₁ β₂ _ hlt ↦ by
  have hexp₁ : Real.exp (-2 * β₁) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [mem_Ici.mp h₁])
  have hexp : Real.exp (-2 * β₂) < Real.exp (-2 * β₁) := Real.exp_lt_exp.mpr (by linarith)
  simp only [rhoOfBeta_apply]; exact Real.sqrt_lt_sqrt (by linarith) (by linarith)
/-! ### Joint Strict Concavity and Strict Submodularity of `betaUtility` -/
/-- Reparametrized asymptotic utility $g(\beta, \alpha) = f(\sqrt{1 - e^{-2\beta}}, \alpha)$. -/
def betaUtility (β α : ℝ) : ℝ := asympUtility (rhoOfBeta β) α
theorem betaUtility_def : betaUtility = fun β α ↦ asympUtility (rhoOfBeta β) α := by rfl
@[simp] theorem betaUtility_apply (β α : ℝ) :
    betaUtility β α = asympUtility (rhoOfBeta β) α := by rfl
private lemma asympPayoff_rhoOfBeta (c_s c_c : ℝ) {β : ℝ} (hβ : 0 ≤ β) (α : ℝ) :
    asympPayoff c_s c_c (rhoOfBeta β) α = betaUtility β α - c_s * α - c_c * β := by
  rw [asympPayoff_apply, betaUtility_apply, one_sub_rhoOfBeta_sq hβ, Real.log_exp]; ring
private lemma asympPayoff_eq_betaUtility (c_s c_c : ℝ) {ρ : ℝ} (hρ : ρ ∈ Ico 0 1) (α : ℝ) :
    asympPayoff c_s c_c ρ α = betaUtility (betaOfRho ρ) α - c_s * α - c_c * betaOfRho ρ := by
  rw [← asympPayoff_rhoOfBeta c_s c_c (betaOfRho_nonneg hρ) α, rhoOfBeta_betaOfRho hρ]
private lemma betaUtility_zero_left {α : ℝ} (hα : 0 ≤ α) :
    betaUtility 0 α = Real.sqrt (1 - Real.exp (-2 * α)) := by
  rw [betaUtility_apply, rhoOfBeta_zero, asympUtility_zero_left hα]
private lemma betaUtility_zero_right {β : ℝ} (hβ : 0 ≤ β) :
    betaUtility β 0 = 1 - Real.exp (-2 * β) := by
  rw [betaUtility_apply, asympUtility_zero_right (rhoOfBeta_mem_Ico hβ)]
  linarith [one_sub_rhoOfBeta_sq hβ]
private lemma continuousOn_betaUtility_uncurry :
    ContinuousOn (fun p : ℝ × ℝ ↦ betaUtility p.1 p.2) (Ici 0 ×ˢ Ici 0) :=
  continuousOn_asympUtility_uncurry.comp (show ContinuousOn (fun p : ℝ × ℝ ↦ (rhoOfBeta p.1, p.2))
    (Ici 0 ×ˢ Ici 0) by rw [rhoOfBeta_def]; fun_prop) fun _ hp ↦ ⟨rhoOfBeta_mem_Ico hp.1, hp.2⟩
private lemma betaUtility_mem_Ioo {β α : ℝ} (hβ : 0 ≤ β) (hα : 0 < α) :
    betaUtility β α ∈ Ioo (1 - Real.exp (-2 * β)) 1 := by
  have hρ := rhoOfBeta_mem_Ico hβ
  have hlt := strictMonoOn_asympUtility hρ (le_refl 0) hα.le hα
  rw [asympUtility_zero_right hρ, show rhoOfBeta β ^ 2 = 1 - Real.exp (-2 * β) by
    linarith [one_sub_rhoOfBeta_sq hβ]] at hlt
  exact ⟨hlt, (asympUtility_mem_Ico hρ hα.le).2⟩
private def aBeta (β : ℝ) : ℝ := Real.sqrt (Real.exp (2 * β) - 1)
private def qBeta (β v : ℝ) : ℝ := qOpt (rhoOfBeta β) v
private def uBeta (β v : ℝ) : ℝ := 1 - v ^ 2 - qBeta β v ^ 2
private def jBeta (β v : ℝ) : ℝ := minRateExplicit (rhoOfBeta β) v
private def jFst (β v : ℝ) : ℝ := Real.exp (2 * β) * (2 * (1 - v) - uBeta β v) - 1
private def jSnd (β v : ℝ) : ℝ := -(Real.exp (2 * β) - 1) + v / uBeta β v
private def betaSlope (β v : ℝ) : ℝ :=
  uBeta β v + (uBeta β v ^ 2 + 2 * qBeta β v ^ 2) / (1 + v)
private lemma aBeta_sq {β : ℝ} (hβ : 0 < β) : aBeta β ^ 2 = Real.exp (2 * β) - 1 :=
  Real.sq_sqrt (sub_nonneg.mpr (Real.one_le_exp (by linarith)))
private lemma aBeta_pos {β : ℝ} (hβ : 0 < β) : 0 < aBeta β :=
  Real.sqrt_pos.mpr (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by linarith)))
private lemma rhoOfBeta_ratios {β : ℝ} (hβ : 0 < β) :
    rhoOfBeta β ^ 2 / (1 - rhoOfBeta β ^ 2) = Real.exp (2 * β) - 1 ∧
      rhoOfBeta β / Real.sqrt (1 - rhoOfBeta β ^ 2) = aBeta β := by
  have h1 := one_sub_rhoOfBeta_sq hβ.le; have hexp_pos := Real.exp_pos (-2 * β)
  have hmul : Real.exp (2 * β) * Real.exp (-2 * β) = 1 := by rw [← Real.exp_add]; simp
  have hrat : rhoOfBeta β ^ 2 / (1 - rhoOfBeta β ^ 2) = Real.exp (2 * β) - 1 := by
    rw [h1, show rhoOfBeta β ^ 2 = 1 - Real.exp (-2 * β) by linarith, div_eq_iff hexp_pos.ne']
    linear_combination -hmul
  have hpos := div_nonneg (rhoOfBeta_mem_Ico hβ.le).1 (Real.sqrt_nonneg (1 - rhoOfBeta β ^ 2))
  exact ⟨hrat, by rw [← Real.sqrt_sq hpos, div_pow, Real.sq_sqrt (by linarith), hrat]; rfl⟩
private lemma qBeta_eq_explicit {β : ℝ} (hβ : 0 < β) (v : ℝ) :
    qBeta β v = 2 * (1 - v ^ 2) * aBeta β /
      (Real.sqrt (1 + 4 * (Real.exp (2 * β) - 1) * (1 - v ^ 2)) + 1) := by
  obtain ⟨hr1, hr2⟩ := rhoOfBeta_ratios hβ; simp only [qBeta, qOpt_def, hr1, hr2]
private lemma qBeta_pos_and_foc {β v : ℝ} (hβ : 0 < β) (hv : v ∈ Ioo (-1) 1) :
    0 < qBeta β v ∧ 0 < uBeta β v ∧ aBeta β * uBeta β v = qBeta β v ∧
      Real.exp (2 * β) = (uBeta β v ^ 2 + qBeta β v ^ 2) / uBeta β v ^ 2 := by
  have hρ := rhoOfBeta_mem_Ico hβ.le; have ha := aBeta_pos hβ
  have h1v : 0 < 1 - v ^ 2 := by nlinarith [hv.1, hv.2]
  have hsub : 0 ≤ Real.exp (2 * β) - 1 := sub_nonneg.mpr (Real.one_le_exp (by linarith))
  have hq : 0 < qBeta β v := by rw [qBeta_eq_explicit hβ]; positivity
  have hu : 0 < uBeta β v := one_sub_sq_sub_qOpt_sq_pos hρ hv
  have hfoc : aBeta β * uBeta β v = qBeta β v := by
    simpa only [qBeta, uBeta, (rhoOfBeta_ratios hβ).2] using qOpt_foc hρ hv
  exact ⟨hq, hu, hfoc, by rw [← hfoc, mul_pow, aBeta_sq hβ]; field_simp [hu.ne']; ring⟩
private lemma jBeta_eq {β v : ℝ} (hβ : 0 < β) :
    jBeta β v = (Real.exp (2 * β) - 1) * (1 - v) - aBeta β * qBeta β v -
      (1 / 2 : ℝ) * Real.log (uBeta β v) - β := by
  obtain ⟨hr1, hr2⟩ := rhoOfBeta_ratios hβ; rw [jBeta, minRateExplicit_def]; dsimp only
  rw [hr1, hr2, one_sub_rhoOfBeta_sq hβ.le, Real.log_exp, ← qBeta, ← uBeta]; ring
private lemma hasDerivAt_jBeta_snd {β v : ℝ} (hβ : 0 < β) (hv : v ∈ Ioo (-1) 1) :
    HasDerivAt (jBeta β) (jSnd β v) v :=
  (hasDerivAt_minRateExplicit (rhoOfBeta_mem_Ico hβ.le) hv).congr_deriv <| by
    simp only [jSnd, uBeta, qBeta, (rhoOfBeta_ratios hβ).1, neg_div]
private lemma jSnd_pos_and_slack {β v : ℝ} (hβ : 0 < β)
    (hv : v ∈ Ioo (1 - Real.exp (-2 * β)) 1) :
    0 < jSnd β v ∧ 0 < v ∧ 0 < v * (1 - v) - qBeta β v ^ 2 := by
  have hexp_lt : Real.exp (-2 * β) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hv0 : 0 < v := by linarith [hv.1]
  have hρ_sq : rhoOfBeta β ^ 2 = 1 - Real.exp (-2 * β) := by linarith [one_sub_rhoOfBeta_sq hβ.le]
  have hj_pos : 0 < jSnd β v := by
    simpa only [jSnd, uBeta, qBeta, (rhoOfBeta_ratios hβ).1, neg_div] using
      deriv_minRateExplicit_pos (rhoOfBeta_mem_Ico hβ.le) ⟨hρ_sq ▸ hv.1, hv.2⟩
  obtain ⟨hq, hu, hfoc, -⟩ := qBeta_pos_and_foc hβ ⟨by linarith, hv.2⟩; have ha := aBeta_pos hβ
  have hvaq : 0 < v - aBeta β * qBeta β v := by
    have : jSnd β v = aBeta β * (v - aBeta β * qBeta β v) / qBeta β v := by
      simp only [jSnd, ← aBeta_sq hβ, ← hfoc]; field_simp [hu.ne', ha.ne']; ring
    exact (mul_pos_iff_of_pos_left ha).mp ((div_pos_iff_of_pos_right hq).mp (this ▸ hj_pos))
  have hslack : aBeta β * (1 + v) * (v * (1 - v) - qBeta β v ^ 2) =
      qBeta β v * (v - aBeta β * qBeta β v) := by
    simp only [uBeta] at hfoc; linear_combination v * hfoc
  exact ⟨hj_pos, hv0, (mul_pos_iff_of_pos_left (by positivity)).mp (hslack ▸ mul_pos hq hvaq)⟩
private lemma hasDerivAt_aBeta {β : ℝ} (hβ : 0 < β) :
    HasDerivAt aBeta (Real.exp (2 * β) / aBeta β) β := by
  have hsub : 0 < Real.exp (2 * β) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by linarith))
  exact (((((hasDerivAt_id' β).const_mul (2 : ℝ)).exp).sub_const 1).sqrt hsub.ne').congr_deriv
    (by rw [aBeta]; ring)
private lemma differentiableAt_qBeta_comp {f g : ℝ → ℝ} {x : ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (hf0 : 0 < f x) (hg0 : g x ∈ Ioo (-1) 1) :
    DifferentiableAt ℝ (fun t ↦ qBeta (f t) (g t)) x := by
  have h1v : 0 < 1 - g x ^ 2 := by nlinarith [hg0.1, hg0.2]
  have hsub : 0 < Real.exp (2 * f x) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by linarith))
  have hrad : 1 + 4 * (Real.exp (2 * f x) - 1) * (1 - g x ^ 2) ≠ 0 := by positivity
  have hden : Real.sqrt (1 + 4 * (Real.exp (2 * f x) - 1) * (1 - g x ^ 2)) + 1 ≠ 0 := by
    positivity
  have hev : (fun t ↦ qBeta (f t) (g t)) =ᶠ[𝓝 x] fun t ↦ 2 * (1 - g t ^ 2) * aBeta (f t) /
      (Real.sqrt (1 + 4 * (Real.exp (2 * f t) - 1) * (1 - g t ^ 2)) + 1) := by
    filter_upwards [hf.continuousAt.eventually (Ioi_mem_nhds hf0)] with t ht
    exact qBeta_eq_explicit ht (g t)
  have hda := ((hasDerivAt_aBeta hf0).comp x hf.hasDerivAt).differentiableAt
  exact (by fun_prop : DifferentiableAt ℝ _ x).congr_of_eventuallyEq hev
private lemma continuousOn_qBeta :
    ContinuousOn (fun p : ℝ × ℝ ↦ qBeta p.1 p.2) (Ici 0 ×ˢ Ioo (-1) 1) := by
  have hq : ContinuousOn (fun p : ℝ × ℝ ↦ qOpt p.1 p.2) (Ico 0 1 ×ˢ Ioo (-1) 1) := by
    refine continuousOn_of_forall_continuousAt fun p hp ↦ ?_
    have h1ρ : 0 < 1 - p.1 ^ 2 := by nlinarith [hp.1.1, hp.1.2]
    have h1ρ_ne : 1 - p.1 ^ 2 ≠ 0 := h1ρ.ne'
    have h1v : 0 < 1 - p.2 ^ 2 := by nlinarith [hp.2.1, hp.2.2]
    have hsρ : Real.sqrt (1 - p.1 ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1ρ).ne'
    have hden : Real.sqrt (1 + 4 * (p.1 ^ 2 / (1 - p.1 ^ 2)) * (1 - p.2 ^ 2)) + 1 ≠ 0 := by
      have := hp.1.1; positivity
    exact (by rw [qOpt_def]; dsimp only; fun_prop : ContinuousAt (fun q : ℝ × ℝ ↦ qOpt q.1 q.2) p)
  exact hq.comp (show ContinuousOn (fun p : ℝ × ℝ ↦ (rhoOfBeta p.1, p.2)) (Ici 0 ×ˢ Ioo (-1) 1)
    by rw [rhoOfBeta_def]; fun_prop) fun _ hp ↦ ⟨rhoOfBeta_mem_Ico hp.1, hp.2⟩
private lemma continuousOn_betaSlope :
    ContinuousOn (fun p : ℝ × ℝ ↦ betaSlope p.1 p.2) (Ici 0 ×ˢ Ioo (-1) 1) := by
  have hcu : ContinuousOn (fun p : ℝ × ℝ ↦ uBeta p.1 p.2) (Ici 0 ×ˢ Ioo (-1) 1) :=
    (continuousOn_const.sub (continuousOn_snd.pow 2)).sub (continuousOn_qBeta.pow 2)
  exact hcu.add (((hcu.pow 2).add ((continuousOn_qBeta.pow 2).const_mul 2)).div
    (continuousOn_const.add continuousOn_snd) fun _ hp ↦ by linarith [hp.2.1])
private lemma hasDerivAt_jBeta_fst {β v : ℝ} (hβ : 0 < β) (hv : v ∈ Ioo (-1) 1) :
    HasDerivAt (fun b ↦ jBeta b v) (jFst β v) β := by
  obtain ⟨-, hu, hfoc, -⟩ := qBeta_pos_and_foc hβ hv; have ha := aBeta_pos hβ
  have hdq := (differentiableAt_qBeta_comp (hasDerivAt_id' β).differentiableAt
    (differentiableAt_const v) hβ hv).hasDerivAt
  set q' := deriv (fun b ↦ qBeta b v) β
  have hdu : HasDerivAt (fun b ↦ uBeta b v) (-2 * qBeta β v * q') β :=
    ((hasDerivAt_const β (1 - v ^ 2)).fun_sub (hdq.fun_pow 2)).congr_deriv (by ring)
  have hd1 : HasDerivAt (fun b ↦ (Real.exp (2 * b) - 1) * (1 - v))
      (2 * Real.exp (2 * β) * (1 - v)) β :=
    (((((hasDerivAt_id' β).const_mul (2 : ℝ)).exp).sub_const 1).mul_const (1 - v)).congr_deriv
      (by ring)
  have htot := (((hd1.fun_sub ((hasDerivAt_aBeta hβ).fun_mul hdq)).fun_sub
    ((hdu.log hu.ne').const_mul (1 / 2 : ℝ))).fun_sub (hasDerivAt_id' β))
  have hev : (fun b ↦ jBeta b v) =ᶠ[𝓝 β] fun b ↦ (Real.exp (2 * b) - 1) * (1 - v) -
      aBeta b * qBeta b v - (1 / 2 : ℝ) * Real.log (uBeta b v) - b :=
    eventuallyEq_of_mem (Ioi_mem_nhds hβ) fun b hb ↦ jBeta_eq hb
  refine (htot.congr_of_eventuallyEq hev).congr_deriv ?_
  simp only [jFst]; rw [← hfoc]; field_simp [ha.ne', hu.ne']; ring
private lemma neg_jFst_div_jSnd {β v : ℝ} (hβ : 0 < β)
    (hv : v ∈ Ioo (1 - Real.exp (-2 * β)) 1) : -jFst β v / jSnd β v = betaSlope β v := by
  obtain ⟨hj_pos, hv0, -⟩ := jSnd_pos_and_slack hβ hv
  obtain ⟨-, hu, -, hexp⟩ := qBeta_pos_and_foc hβ ⟨by linarith, hv.2⟩
  have h1v : (0 : ℝ) < 1 + v := by linarith
  rw [div_eq_iff hj_pos.ne']; simp only [jFst, jSnd, betaSlope, hexp]
  field_simp [hu.ne', h1v.ne']; rw [show uBeta β v = 1 - v ^ 2 - qBeta β v ^ 2 from rfl]; ring
private lemma exists_deriv_eq_mul_sub {U : Set ℝ} (hU : OrdConnected U) {f f' : ℝ → ℝ}
    (hdf : ∀ z ∈ U, HasDerivAt f (f' z) z) {x y : ℝ} (hx : x ∈ U) (hy : y ∈ U) :
    ∃ ξ ∈ Icc (min x y) (max x y), f y - f x = f' ξ * (y - x) := by
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · have hsub : Icc x y ⊆ U := hU.out hx hy
    obtain ⟨ξ, hξ, hsl⟩ := exists_hasDerivAt_eq_slope f f' hlt
      (fun z hz ↦ (hdf z (hsub hz)).continuousAt.continuousWithinAt)
      (fun z hz ↦ hdf z (hsub (Ioo_subset_Icc_self hz)))
    exact ⟨ξ, ⟨(min_eq_left hlt.le).symm ▸ hξ.1.le, (max_eq_right hlt.le).symm ▸ hξ.2.le⟩,
      by rw [hsl, div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')]⟩
  · exact ⟨x, ⟨by simp, by simp⟩, by ring⟩
  · have hsub : Icc y x ⊆ U := hU.out hy hx
    obtain ⟨ξ, hξ, hsl⟩ := exists_hasDerivAt_eq_slope f f' hgt
      (fun z hz ↦ (hdf z (hsub hz)).continuousAt.continuousWithinAt)
      (fun z hz ↦ hdf z (hsub (Ioo_subset_Icc_self hz)))
    exact ⟨ξ, ⟨(min_eq_right hgt.le).symm ▸ hξ.1.le, (max_eq_left hgt.le).symm ▸ hξ.2.le⟩,
      by rw [hsl]; field_simp [sub_ne_zero.mpr hgt.ne']; ring⟩
private lemma tendsto_of_mem_Icc {F : Filter ℝ} {g ξ : ℝ → ℝ} {x₀ : ℝ}
    (hg : Tendsto g F (𝓝 x₀)) (hmem : ∀ᶠ θ in F, ξ θ ∈ Icc (min x₀ (g θ)) (max x₀ (g θ))) :
    Tendsto ξ F (𝓝 x₀) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa [min_self] using (tendsto_const_nhds (x := x₀)).min hg)
    (by simpa [max_self] using (tendsto_const_nhds (x := x₀)).max hg)
    (hmem.mono fun _ h ↦ h.1) (hmem.mono fun _ h ↦ h.2)
private lemma hasDerivAt_betaUtility_comp {β_c α_c : ℝ → ℝ} {dβ dα θ₀ : ℝ}
    (hdβ : HasDerivAt β_c dβ θ₀) (hdα : HasDerivAt α_c dα θ₀)
    (hβ₀ : 0 < β_c θ₀) (hα₀ : 0 < α_c θ₀) :
    HasDerivAt (fun θ ↦ betaUtility (β_c θ) (α_c θ))
      ((dα - jFst (β_c θ₀) (betaUtility (β_c θ₀) (α_c θ₀)) * dβ) /
        jSnd (β_c θ₀) (betaUtility (β_c θ₀) (α_c θ₀))) θ₀ := by
  set β₀ := β_c θ₀; set α₀ := α_c θ₀; set ψ := fun θ ↦ betaUtility (β_c θ) (α_c θ); set v₀ := ψ θ₀
  have hv₀_Ioo := betaUtility_mem_Ioo hβ₀.le hα₀
  have hv₀' : v₀ ∈ Ioo (-1 : ℝ) 1 :=
    ⟨by linarith [hv₀_Ioo.1, Real.exp_lt_one_iff.mpr (by linarith : -2 * β₀ < 0)], hv₀_Ioo.2⟩
  have hjv₀ : 0 < jSnd β₀ v₀ := (jSnd_pos_and_slack hβ₀ hv₀_Ioo).1
  have hcψ : ContinuousAt ψ θ₀ :=
    ContinuousAt.comp (f := fun θ ↦ (β_c θ, α_c θ)) (g := fun p : ℝ × ℝ ↦ betaUtility p.1 p.2)
      (continuousOn_betaUtility_uncurry.continuousAt
        (prod_mem_nhds (Ici_mem_nhds hβ₀) (Ici_mem_nhds hα₀)))
      (hdβ.continuousAt.prodMk hdα.continuousAt)
  have hpos_ev : ∀ᶠ θ in 𝓝 θ₀, 0 < β_c θ ∧ 0 < α_c θ ∧ ψ θ ∈ Ioo (-1 : ℝ) 1 ∧
      jBeta (β_c θ) (ψ θ) = α_c θ := by
    filter_upwards [hdβ.continuousAt.eventually (Ioi_mem_nhds hβ₀),
      hdα.continuousAt.eventually (Ioi_mem_nhds hα₀),
      hcψ.eventually (Ioo_mem_nhds hv₀'.1 hv₀'.2)] with θ hβθ hαθ hψθ
    have hρ := rhoOfBeta_mem_Ico hβθ.le; refine ⟨hβθ, hαθ, hψθ, ?_⟩
    change minRateExplicit (rhoOfBeta (β_c θ)) (asympUtility (rhoOfBeta (β_c θ)) (α_c θ)) = _
    rw [← minRate_eq_explicit hρ (asympUtility_mem_Ico hρ hαθ.le), minRate_asympUtility hρ hαθ.le]
  have hJ₀ : jBeta β₀ v₀ = α₀ := hpos_ev.self_of_nhds.2.2.2
  have hex_β : ∀ θ, ∃ ξ ∈ Icc (min β₀ (β_c θ)) (max β₀ (β_c θ)),
      (0 < β_c θ ∧ ψ θ ∈ Ioo (-1 : ℝ) 1 →
        jBeta (β_c θ) (ψ θ) - jBeta β₀ (ψ θ) = jFst ξ (ψ θ) * (β_c θ - β₀)) := fun θ ↦ by
    by_cases hc : 0 < β_c θ ∧ ψ θ ∈ Ioo (-1 : ℝ) 1
    · obtain ⟨ξ, h1, h2⟩ := exists_deriv_eq_mul_sub ordConnected_Ioi
        (fun b hb ↦ hasDerivAt_jBeta_fst hb hc.2) hβ₀ hc.1
      exact ⟨ξ, h1, fun _ ↦ h2⟩
    · exact ⟨min β₀ (β_c θ), ⟨le_rfl, min_le_max⟩, fun h ↦ (hc h).elim⟩
  have hex_v : ∀ θ, ∃ ξ ∈ Icc (min v₀ (ψ θ)) (max v₀ (ψ θ)),
      (ψ θ ∈ Ioo (-1 : ℝ) 1 → jBeta β₀ (ψ θ) - jBeta β₀ v₀ = jSnd β₀ ξ * (ψ θ - v₀)) := fun θ ↦ by
    by_cases hc : ψ θ ∈ Ioo (-1 : ℝ) 1
    · obtain ⟨ξ, h1, h2⟩ := exists_deriv_eq_mul_sub ordConnected_Ioo
        (fun v hv ↦ hasDerivAt_jBeta_snd hβ₀ hv) hv₀' hc
      exact ⟨ξ, h1, fun _ ↦ h2⟩
    · exact ⟨min v₀ (ψ θ), ⟨le_rfl, min_le_max⟩, fun h ↦ (hc h).elim⟩
  choose ξβ hξβ_mem hξβ_eq using hex_β; choose ξv hξv_mem hξv_eq using hex_v
  have hξβ_tend := tendsto_of_mem_Icc hdβ.continuousAt.tendsto (Eventually.of_forall hξβ_mem)
  have hξv_tend := tendsto_of_mem_Icc hcψ.tendsto (Eventually.of_forall hξv_mem)
  have hnhds_bv := prod_mem_nhds (Ici_mem_nhds hβ₀) (Ioo_mem_nhds hv₀'.1 hv₀'.2)
  have hcu : ContinuousAt (fun p : ℝ × ℝ ↦ uBeta p.1 p.2) (β₀, v₀) :=
    (continuousAt_const.sub (continuous_snd.continuousAt.pow 2)).sub
      ((continuousOn_qBeta.continuousAt hnhds_bv).pow 2)
  have hc_jFst : ContinuousAt (fun p : ℝ × ℝ ↦ jFst p.1 p.2) (β₀, v₀) := by
    dsimp [jFst]; fun_prop
  have hc_jSnd : ContinuousAt (jSnd β₀) v₀ := by
    have hu0 : uBeta β₀ v₀ ≠ 0 := (one_sub_sq_sub_qOpt_sq_pos (rhoOfBeta_mem_Ico hβ₀.le) hv₀').ne'
    have hu_v : ContinuousAt (uBeta β₀) v₀ :=
      ContinuousAt.comp (f := fun v ↦ (β₀, v)) (g := fun p : ℝ × ℝ ↦ uBeta p.1 p.2) hcu
        (continuousAt_const.prodMk continuousAt_id)
    exact continuousAt_const.add (continuousAt_id.div hu_v hu0)
  have hFst_tend : Tendsto (fun θ ↦ jFst (ξβ θ) (ψ θ)) (𝓝[≠] θ₀) (𝓝 (jFst β₀ v₀)) :=
    (hc_jFst.tendsto.comp (hξβ_tend.prodMk_nhds hcψ.tendsto)).mono_left nhdsWithin_le_nhds
  have hSnd_tend : Tendsto (fun θ ↦ jSnd β₀ (ξv θ)) (𝓝[≠] θ₀) (𝓝 (jSnd β₀ v₀)) :=
    (hc_jSnd.tendsto.comp hξv_tend).mono_left nhdsWithin_le_nhds
  rw [hasDerivAt_iff_tendsto_slope]
  refine ((hdα.tendsto_slope.sub (hFst_tend.mul hdβ.tendsto_slope)).div
    hSnd_tend hjv₀.ne').congr' ?_
  filter_upwards [nhdsWithin_le_nhds hpos_ev,
    hSnd_tend.eventually (Ioi_mem_nhds hjv₀), self_mem_nhdsWithin] with θ hθ hj_pos hne
  have hrel : jSnd β₀ (ξv θ) * (ψ θ - v₀) =
      (α_c θ - α₀) - jFst (ξβ θ) (ψ θ) * (β_c θ - β₀) := by
    linarith [hξβ_eq θ ⟨hθ.1, hθ.2.2.1⟩, hξv_eq θ hθ.2.2.1, hθ.2.2.2, hJ₀]
  have hθ_ne : θ - θ₀ ≠ 0 := sub_ne_zero.mpr hne
  change (slope α_c θ₀ θ - jFst (ξβ θ) (ψ θ) * slope β_c θ₀ θ) / jSnd β₀ (ξv θ) = slope ψ θ₀ θ
  simp only [slope_def_field]; rw [div_eq_iff hj_pos.ne',
    show ((α_c θ - α₀) / (θ - θ₀) - jFst (ξβ θ) (ψ θ) * ((β_c θ - β₀) / (θ - θ₀))) =
      ((α_c θ - α₀) - jFst (ξβ θ) (ψ θ) * (β_c θ - β₀)) / (θ - θ₀) by ring, ← hrel]
  change _ = (ψ θ - v₀) / (θ - θ₀) * jSnd β₀ (ξv θ); field_simp [hθ_ne]
private lemma hasDerivAt_betaUtility_fst {β α : ℝ} (hβ : 0 < β) (hα : 0 < α) :
    HasDerivAt (fun b ↦ betaUtility b α) (betaSlope β (betaUtility β α)) β :=
  (hasDerivAt_betaUtility_comp (hasDerivAt_id' β) (hasDerivAt_const β α) hβ hα).congr_deriv <| by
    rw [zero_sub, neg_mul_eq_neg_mul, mul_one,
      neg_jFst_div_jSnd hβ (betaUtility_mem_Ioo hβ.le hα)]
private lemma strictAntiOn_betaSlope {β : ℝ} (hβ : 0 < β) :
    StrictAntiOn (betaSlope β) (Ico (1 - Real.exp (-2 * β)) 1) := by
  intro v₁ hv₁ v₂ hv₂ hlt
  have hexp_lt : Real.exp (-2 * β) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hv₁_pos : 0 < v₁ := by linarith [hv₁.1]
  have hv₂_pos : 0 < v₂ := by linarith [hv₂.1]
  have hv₁' : v₁ ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith, hv₁.2⟩
  have hv₂' : v₂ ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith, hv₂.2⟩
  obtain ⟨hq₁, hu₁, hfoc₁, -⟩ := qBeta_pos_and_foc hβ hv₁'
  obtain ⟨hq₂, hu₂, hfoc₂, -⟩ := qBeta_pos_and_foc hβ hv₂'
  have ha := aBeta_pos hβ
  have hsub : 0 < Real.exp (2 * β) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by linarith))
  have hq_alt : ∀ v ∈ Ioo (-1 : ℝ) 1, qBeta β v =
      (Real.sqrt (1 + 4 * (Real.exp (2 * β) - 1) * (1 - v ^ 2)) - 1) / (2 * aBeta β) := by
    intro v hv; have h1v0 : 0 < 1 - v ^ 2 := by nlinarith [hv.1, hv.2]
    have hden : Real.sqrt (1 + 4 * (Real.exp (2 * β) - 1) * (1 - v ^ 2)) + 1 ≠ 0 := by positivity
    have hsq := Real.sq_sqrt (by positivity : 0 ≤ 1 + 4 * (Real.exp (2 * β) - 1) * (1 - v ^ 2))
    rw [qBeta_eq_explicit hβ, div_eq_div_iff hden (by positivity)]
    linear_combination 4 * (1 - v ^ 2) * aBeta_sq hβ - hsq
  have hq_lt : qBeta β v₂ < qBeta β v₁ := by
    rw [hq_alt v₂ hv₂', hq_alt v₁ hv₁']
    have hv_sq : v₁ ^ 2 < v₂ ^ 2 := by nlinarith
    have hrad2 : 0 ≤ 1 + 4 * (Real.exp (2 * β) - 1) * (1 - v₂ ^ 2) := by
      have : 0 < 1 - v₂ ^ 2 := by nlinarith [hv₂.2]
      positivity
    exact div_lt_div_of_pos_right
      (sub_lt_sub_right (Real.sqrt_lt_sqrt hrad2 (by nlinarith [hv_sq, hsub])) 1) (by positivity)
  have hu_lt : uBeta β v₂ < uBeta β v₁ :=
    lt_of_mul_lt_mul_left
      (show aBeta β * uBeta β v₂ < aBeta β * uBeta β v₁ by linarith [hfoc₁, hfoc₂]) ha.le
  have hdiv_lt : (uBeta β v₂ ^ 2 + 2 * qBeta β v₂ ^ 2) / (1 + v₂) <
      (uBeta β v₁ ^ 2 + 2 * qBeta β v₁ ^ 2) / (1 + v₁) :=
    (div_lt_div_of_pos_right (by nlinarith) (by linarith)).trans
      (div_lt_div_of_pos_left (by positivity) (by linarith) (by linarith))
  simp only [betaSlope]; linarith
private lemma betaSlope_at_base {β : ℝ} (hβ : 0 < β) :
    betaSlope β (1 - Real.exp (-2 * β)) = 2 * Real.exp (-2 * β) := by
  set e := Real.exp (-2 * β)
  have hexp_pos : 0 < e := Real.exp_pos (-2 * β)
  have hexp_lt : e < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have he_inv : Real.exp (2 * β) * e = 1 := by dsimp [e]; rw [← Real.exp_add]; simp
  obtain ⟨-, hu, -, hexp⟩ :=
    qBeta_pos_and_foc hβ (show 1 - e ∈ Ioo (-1 : ℝ) 1 from ⟨by linarith, by linarith⟩)
  have hq_sq_def : qBeta β (1 - e) ^ 2 = 1 - (1 - e) ^ 2 - uBeta β (1 - e) := by
    simp only [uBeta]; ring
  have hprod : (uBeta β (1 - e) ^ 2 + qBeta β (1 - e) ^ 2) * e = uBeta β (1 - e) ^ 2 := by
    rw [hexp] at he_inv; field_simp [hu.ne'] at he_inv; linarith
  have hu_eq : uBeta β (1 - e) = e := by
    rw [hq_sq_def] at hprod
    have hfac : (uBeta β (1 - e) - e) * ((1 - e) * uBeta β (1 - e) + e * (2 - e)) = 0 := by
      linear_combination -hprod
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right (by nlinarith))
  have hq_sq : qBeta β (1 - e) ^ 2 = e * (1 - e) := by rw [hq_sq_def, hu_eq]; ring
  simp only [betaSlope, hu_eq, hq_sq]; field_simp [(by linarith : 1 + (1 - e) ≠ 0)]; ring
/-- `betaUtility` is strictly submodular on $[0, \infty)^2$. -/
theorem betaUtility_strict_submodular {β₁ β₂ α₁ α₂ : ℝ} (hβ₁ : 0 ≤ β₁) (hβ : β₁ < β₂)
    (hα₁ : 0 ≤ α₁) (hα : α₁ < α₂) :
    betaUtility β₂ α₂ - betaUtility β₁ α₂ < betaUtility β₂ α₁ - betaUtility β₁ α₁ := by
  have hα₂ : 0 < α₂ := hα₁.trans_lt hα
  let d : ℝ → ℝ := fun b ↦ betaUtility b α₂ - betaUtility b α₁
  have hc : ContinuousOn d (Icc β₁ β₂) :=
    (continuousOn_betaUtility_uncurry.comp (s := Icc β₁ β₂)
      (continuousOn_id.prodMk continuousOn_const) fun _ hb ↦ ⟨hβ₁.trans hb.1, hα₂.le⟩).sub
    (continuousOn_betaUtility_uncurry.comp (s := Icc β₁ β₂)
      (continuousOn_id.prodMk continuousOn_const) fun _ hb ↦ ⟨hβ₁.trans hb.1, hα₁⟩)
  have hd_ex : ∀ b, ∃ c : ℝ, b ∈ Ioo β₁ β₂ → HasDerivAt d c b ∧ c < 0 := fun b ↦ by
    by_cases hb : b ∈ Ioo β₁ β₂
    · have hb_pos : 0 < b := hβ₁.trans_lt hb.1
      have hd₂ := hasDerivAt_betaUtility_fst hb_pos hα₂
      have hv₂ := betaUtility_mem_Ioo hb_pos.le hα₂
      rcases eq_or_lt_of_le hα₁ with rfl | hα₁_pos
      · have hd₀ : HasDerivAt (fun x ↦ 1 - Real.exp (-2 * x)) (2 * Real.exp (-2 * b)) b :=
          ((hasDerivAt_const b (1 : ℝ)).fun_sub
            (((hasDerivAt_id' b).const_mul (-2 : ℝ)).exp)).congr_deriv (by ring)
        have hev : (fun x ↦ betaUtility x 0) =ᶠ[𝓝 b] fun x ↦ 1 - Real.exp (-2 * x) :=
          eventuallyEq_of_mem (Ioi_mem_nhds hb_pos) fun x hx ↦ betaUtility_zero_right hx.le
        have hlt := strictAntiOn_betaSlope hb_pos
          ⟨le_rfl, by linarith [Real.exp_pos (-2 * b)]⟩ ⟨hv₂.1.le, hv₂.2⟩ hv₂.1
        rw [betaSlope_at_base hb_pos] at hlt
        exact ⟨_, fun _ ↦ ⟨hd₂.fun_sub (hd₀.congr_of_eventuallyEq hev), by linarith⟩⟩
      · have hd₁ := hasDerivAt_betaUtility_fst hb_pos hα₁_pos
        have hv₁ := betaUtility_mem_Ioo hb_pos.le hα₁_pos
        have hlt_v := strictMonoOn_asympUtility (rhoOfBeta_mem_Ico hb_pos.le) hα₁ hα₂.le hα
        have hlt := strictAntiOn_betaSlope hb_pos ⟨hv₁.1.le, hv₁.2⟩ ⟨hv₂.1.le, hv₂.2⟩ hlt_v
        exact ⟨_, fun _ ↦ ⟨hd₂.fun_sub hd₁, by linarith⟩⟩
    · exact ⟨0, fun h ↦ (hb h).elim⟩
  choose d' hd' using hd_ex
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope d d' hβ hc fun b hb ↦ (hd' b hb).1
  have hlt := (div_lt_iff₀ (sub_pos.mpr hβ)).mp (show (d β₂ - d β₁) / (β₂ - β₁) < 0 from
    hslope ▸ (hd' ξ hξ).2)
  dsimp [d] at hlt; linarith
private def jSndSnd (β v : ℝ) : ℝ :=
  (1 + v ^ 2 + qBeta β v ^ 2) / (uBeta β v * (uBeta β v + 2 * qBeta β v ^ 2))
private def jFstSnd (β v : ℝ) : ℝ :=
  -2 * (uBeta β v ^ 2 + qBeta β v ^ 2) * (uBeta β v * (1 - v) + 2 * qBeta β v ^ 2) /
    (uBeta β v ^ 2 * (uBeta β v + 2 * qBeta β v ^ 2))
private def jFstFst (β v : ℝ) : ℝ :=
  2 * (uBeta β v ^ 2 + qBeta β v ^ 2) * (2 * (1 - v) * (uBeta β v + 2 * qBeta β v ^ 2) +
    uBeta β v * (uBeta β v ^ 2 - uBeta β v - qBeta β v ^ 2)) /
      (uBeta β v ^ 2 * (uBeta β v + 2 * qBeta β v ^ 2))
private lemma hessian_det_pos {β v : ℝ} (hβ : 0 < β)
    (hv : v ∈ Ioo (1 - Real.exp (-2 * β)) 1) :
    0 < jSndSnd β v ∧ 0 < jFstFst β v * jSndSnd β v - jFstSnd β v ^ 2 := by
  obtain ⟨-, hv0, hw⟩ := jSnd_pos_and_slack hβ hv
  obtain ⟨hq, hu, -, -⟩ := qBeta_pos_and_foc hβ ⟨by linarith, hv.2⟩
  set s := qBeta β v ^ 2 with hs_def; have hs : 0 < s := sq_pos_of_pos hq
  let x := 1 - v; let w := v * (1 - v) - s; let u := 1 - v ^ 2 - s
  have hx : 0 < x := by dsimp [x]; linarith [hv.2]
  have hw_pos : 0 < w := hw; have hu_pos : 0 < u := hu; have hu_eq : uBeta β v = u := rfl
  refine ⟨by simp only [jSndSnd]; positivity, ?_⟩
  let P := u * (1 + v ^ 2 + s) * (2 * (1 - v) * (u + 2 * s) + u * (u ^ 2 - u - s)) -
    2 * (u ^ 2 + s) * (u * (1 - v) + 2 * s) ^ 2
  let B := 16 * v ^ 6 * s * w ^ 3 + 56 * v ^ 6 * s ^ 2 * w ^ 2 + 64 * v ^ 6 * s ^ 3 * w +
    24 * v ^ 6 * s ^ 4 + 40 * x * v ^ 5 * w ^ 4 + 200 * x * v ^ 5 * s * w ^ 3 +
    378 * x * v ^ 5 * s ^ 2 * w ^ 2 + 322 * x * v ^ 5 * s ^ 3 * w + 104 * x * v ^ 5 * s ^ 4 +
    128 * x ^ 2 * v ^ 4 * w ^ 4 + 536 * x ^ 2 * v ^ 4 * s * w ^ 3 +
    858 * x ^ 2 * v ^ 4 * s ^ 2 * w ^ 2 + 633 * x ^ 2 * v ^ 4 * s ^ 3 * w +
    182 * x ^ 2 * v ^ 4 * s ^ 4 + 150 * x ^ 3 * v ^ 3 * w ^ 4 +
    598 * x ^ 3 * v ^ 3 * s * w ^ 3 + 905 * x ^ 3 * v ^ 3 * s ^ 2 * w ^ 2 +
    621 * x ^ 3 * v ^ 3 * s ^ 3 * w + 164 * x ^ 3 * v ^ 3 * s ^ 4 +
    82 * x ^ 4 * v ^ 2 * w ^ 4 + 323 * x ^ 4 * v ^ 2 * s * w ^ 3 +
    480 * x ^ 4 * v ^ 2 * s ^ 2 * w ^ 2 + 319 * x ^ 4 * v ^ 2 * s ^ 3 * w +
    80 * x ^ 4 * v ^ 2 * s ^ 4 + 21 * x ^ 5 * v * w ^ 4 + 83 * x ^ 5 * v * s * w ^ 3 +
    123 * x ^ 5 * v * s ^ 2 * w ^ 2 + 81 * x ^ 5 * v * s ^ 3 * w + 20 * x ^ 5 * v * s ^ 4 +
    2 * x ^ 6 * w ^ 4 + 8 * x ^ 6 * s * w ^ 3 + 12 * x ^ 6 * s ^ 2 * w ^ 2 +
    8 * x ^ 6 * s ^ 3 * w + 2 * x ^ 6 * s ^ 4
  have hB : 0 < B := by dsimp [B]; positivity
  have hid : (x * v) ^ 4 * P = w * x ^ 2 * B := by dsimp [x, w, u, P, B]; ring
  have hP : 0 < P :=
    (mul_pos_iff_of_pos_left (by positivity)).mp (by rw [hid]; positivity : 0 < (x * v) ^ 4 * P)
  have hdet : jFstFst β v * jSndSnd β v - jFstSnd β v ^ 2 =
      2 * (u ^ 2 + s) * P / (u ^ 4 * (u + 2 * s) ^ 2) := by
    simp only [jFstFst, jSndSnd, jFstSnd, ← hs_def, hu_eq]
    field_simp [hu_pos.ne', (by positivity : u + 2 * s ≠ 0)]; dsimp [P]; ring
  rw [hdet]; positivity
private lemma hasDerivAt_affine (a b θ : ℝ) :
    HasDerivAt (fun t ↦ (1 - t) * a + t * b) (b - a) θ :=
  ((((hasDerivAt_const θ (1 : ℝ)).fun_sub (hasDerivAt_id' θ)).mul_const a).fun_add
    ((hasDerivAt_id' θ).mul_const b)).congr_deriv (by ring)
private lemma hasDerivAt_betaUtility_segment_deriv {p₁ p₂ : ℝ × ℝ} (hne : p₁ ≠ p₂)
    {θ₀ : ℝ} (hβ₀ : 0 < (1 - θ₀) * p₁.1 + θ₀ * p₂.1)
    (hα₀ : 0 < (1 - θ₀) * p₁.2 + θ₀ * p₂.2) :
    let β_c : ℝ → ℝ := fun θ ↦ (1 - θ) * p₁.1 + θ * p₂.1
    let α_c : ℝ → ℝ := fun θ ↦ (1 - θ) * p₁.2 + θ * p₂.2
    let dβ := p₂.1 - p₁.1; let dα := p₂.2 - p₁.2
    let ψ : ℝ → ℝ := fun θ ↦ betaUtility (β_c θ) (α_c θ)
    let ψ' : ℝ → ℝ := fun θ ↦ (dα - jFst (β_c θ) (ψ θ) * dβ) / jSnd (β_c θ) (ψ θ)
    ∃ c : ℝ, c < 0 ∧ HasDerivAt ψ' c θ₀ := by
  intro β_c α_c dβ dα ψ ψ'
  have hdβ₀ := hasDerivAt_affine p₁.1 p₂.1 θ₀; have hdα₀ := hasDerivAt_affine p₁.2 p₂.2 θ₀
  have hdψ : HasDerivAt ψ (ψ' θ₀) θ₀ := hasDerivAt_betaUtility_comp hdβ₀ hdα₀ hβ₀ hα₀
  set β₀ := β_c θ₀; set v₀ := ψ θ₀; set v' := ψ' θ₀
  have hβ₀' : 0 < β₀ := hβ₀
  have hv₀_Ioo : v₀ ∈ Ioo (1 - Real.exp (-2 * β₀)) 1 := betaUtility_mem_Ioo hβ₀'.le hα₀
  have hv₀' : v₀ ∈ Ioo (-1 : ℝ) 1 :=
    ⟨by linarith [hv₀_Ioo.1, Real.exp_lt_one_iff.mpr (by linarith : -2 * β₀ < 0)], hv₀_Ioo.2⟩
  obtain ⟨hj_pos, -, -⟩ := jSnd_pos_and_slack hβ₀' hv₀_Ioo
  obtain ⟨-, hu, hfoc, hexp⟩ := qBeta_pos_and_foc hβ₀' hv₀'; have ha := aBeta_pos hβ₀'
  let Q : ℝ → ℝ := fun θ ↦ qBeta (β_c θ) (ψ θ); let U : ℝ → ℝ := fun θ ↦ uBeta (β_c θ) (ψ θ)
  have hdQ := differentiableAt_qBeta_comp hdβ₀.differentiableAt hdψ.differentiableAt hβ₀ hv₀'
  set q' := deriv Q θ₀; set u' := -2 * v₀ * v' - 2 * qBeta β₀ v₀ * q'
  have hdU : HasDerivAt U u' θ₀ :=
    (((hasDerivAt_const θ₀ (1 : ℝ)).fun_sub (hdψ.fun_pow 2)).fun_sub
      (hdQ.hasDerivAt.fun_pow 2)).congr_deriv (by ring)
  have hfoc_ev : Q =ᶠ[𝓝 θ₀] fun θ ↦ aBeta (β_c θ) * U θ := by
    filter_upwards [hdβ₀.continuousAt.eventually (Ioi_mem_nhds hβ₀),
      hdψ.continuousAt.eventually (Ioo_mem_nhds hv₀'.1 hv₀'.2)] with θ hβθ hψθ
    exact (qBeta_pos_and_foc hβθ hψθ).2.2.1.symm
  have hq'_eq : q' = (Real.exp (2 * β₀) / aBeta β₀ * dβ) * uBeta β₀ v₀ + aBeta β₀ * u' :=
    hdQ.hasDerivAt.unique
      ((((hasDerivAt_aBeta hβ₀').comp θ₀ hdβ₀).fun_mul hdU).congr_of_eventuallyEq hfoc_ev)
  have hu'_eq : u' = (-2 * uBeta β₀ v₀ * (uBeta β₀ v₀ ^ 2 + qBeta β₀ v₀ ^ 2) * dβ -
      2 * uBeta β₀ v₀ * v₀ * v') / (uBeta β₀ v₀ + 2 * qBeta β₀ v₀ ^ 2) := by
    have hden_pos : 0 < uBeta β₀ v₀ + 2 * qBeta β₀ v₀ ^ 2 := by positivity
    have hqa : qBeta β₀ v₀ * q' = (uBeta β₀ v₀ ^ 2 + qBeta β₀ v₀ ^ 2) * dβ +
        qBeta β₀ v₀ ^ 2 / uBeta β₀ v₀ * u' := by
      rw [hq'_eq, hexp, ← hfoc]; field_simp [ha.ne', hu.ne']
    have h1 : u' = -2 * v₀ * v' - 2 * (qBeta β₀ v₀ * q') := by dsimp [u']; ring
    rw [hqa] at h1
    generalize u' = u1, v' = v1 at h1 ⊢
    rw [eq_div_iff hden_pos.ne']; field_simp [hu.ne'] at h1; linear_combination h1
  have hd_jFst : HasDerivAt (fun θ ↦ jFst (β_c θ) (ψ θ))
      (jFstFst β₀ v₀ * dβ + jFstSnd β₀ v₀ * v') θ₀ := by
    have hexp_d := ((hdβ₀.const_mul (2 : ℝ)).exp).congr_deriv (show _ = 2 * Real.exp (2 * β₀) * dβ
      by dsimp [β₀]; ring)
    have hlin_d := ((((hasDerivAt_const θ₀ (1 : ℝ)).fun_sub hdψ).const_mul (2 : ℝ)).fun_sub
      hdU).congr_deriv (show _ = -2 * v' - u' by ring)
    refine ((hexp_d.fun_mul hlin_d).sub_const 1).congr_deriv ?_
    have hden_ne : uBeta β₀ v₀ + 2 * qBeta β₀ v₀ ^ 2 ≠ 0 := by positivity
    change 2 * Real.exp (2 * β₀) * dβ * (2 * (1 - v₀) - uBeta β₀ v₀) +
      Real.exp (2 * β₀) * (-2 * v' - u') = _
    rw [hexp, hu'_eq]; simp only [jFstFst, jFstSnd]; field_simp [hu.ne', hden_ne]; ring
  have hd_jSnd : HasDerivAt (fun θ ↦ jSnd (β_c θ) (ψ θ))
      (jFstSnd β₀ v₀ * dβ + jSndSnd β₀ v₀ * v') θ₀ := by
    have hexp_d := ((((hdβ₀.const_mul (2 : ℝ)).exp).sub_const 1).neg).congr_deriv
      (show _ = -2 * Real.exp (2 * β₀) * dβ by dsimp [β₀]; ring)
    refine (hexp_d.fun_add (hdψ.fun_div hdU hu.ne')).congr_deriv ?_
    have hden_ne : uBeta β₀ v₀ + 2 * qBeta β₀ v₀ ^ 2 ≠ 0 := by positivity
    have h1vq : 1 + v₀ ^ 2 + qBeta β₀ v₀ ^ 2 =
        uBeta β₀ v₀ + 2 * v₀ ^ 2 + 2 * qBeta β₀ v₀ ^ 2 := by simp only [uBeta]; ring
    change -2 * Real.exp (2 * β₀) * dβ + (v' * uBeta β₀ v₀ - v₀ * u') / uBeta β₀ v₀ ^ 2 = _
    rw [hexp, hu'_eq]; simp only [jFstSnd, jSndSnd, h1vq]; field_simp [hu.ne', hden_ne]; ring
  refine ⟨-(jFstFst β₀ v₀ * dβ ^ 2 + 2 * jFstSnd β₀ v₀ * dβ * v' + jSndSnd β₀ v₀ * v' ^ 2) /
      jSnd β₀ v₀, ?_, ?_⟩
  · obtain ⟨hjvv, hdet⟩ := hessian_det_pos hβ₀' hv₀_Ioo
    have hcs : jSndSnd β₀ v₀ * (jFstFst β₀ v₀ * dβ ^ 2 + 2 * jFstSnd β₀ v₀ * dβ * v' +
        jSndSnd β₀ v₀ * v' ^ 2) = (jSndSnd β₀ v₀ * v' + jFstSnd β₀ v₀ * dβ) ^ 2 +
        (jFstFst β₀ v₀ * jSndSnd β₀ v₀ - jFstSnd β₀ v₀ ^ 2) * dβ ^ 2 := by ring
    have hrhs_pos : 0 < (jSndSnd β₀ v₀ * v' + jFstSnd β₀ v₀ * dβ) ^ 2 +
        (jFstFst β₀ v₀ * jSndSnd β₀ v₀ - jFstSnd β₀ v₀ ^ 2) * dβ ^ 2 := by
      by_cases hd0 : dβ = 0
      · have hdα_ne : dα ≠ 0 := fun h0 ↦ hne (Prod.ext (sub_eq_zero.mp hd0).symm
          (sub_eq_zero.mp h0).symm)
        have hv'_ne : v' ≠ 0 := by
          simp only [v', ψ', hd0, mul_zero, sub_zero]; exact div_ne_zero hdα_ne hj_pos.ne'
        have hpos_sq := sq_pos_of_ne_zero (mul_ne_zero hjvv.ne' hv'_ne)
        rw [hd0]; nlinarith
      · have := mul_pos hdet (sq_pos_of_ne_zero hd0)
        nlinarith [sq_nonneg (jSndSnd β₀ v₀ * v' + jFstSnd β₀ v₀ * dβ)]
    exact div_neg_of_neg_of_pos
      (neg_neg_of_pos ((mul_pos_iff_of_pos_left hjvv).mp (hcs ▸ hrhs_pos))) hj_pos
  · have hnum : HasDerivAt (fun θ ↦ dα - jFst (β_c θ) (ψ θ) * dβ)
        (-(jFstFst β₀ v₀ * dβ + jFstSnd β₀ v₀ * v') * dβ) θ₀ :=
      ((hasDerivAt_const θ₀ dα).fun_sub (hd_jFst.mul_const dβ)).congr_deriv (by ring)
    refine (hnum.fun_div hd_jSnd hj_pos.ne').congr_deriv ?_
    have hv'_id : dα - jFst β₀ v₀ * dβ = v' * jSnd β₀ v₀ := (div_eq_iff hj_pos.ne').mp rfl
    change (-(jFstFst β₀ v₀ * dβ + jFstSnd β₀ v₀ * v') * dβ * jSnd β₀ v₀ -
      (dα - jFst β₀ v₀ * dβ) * (jFstSnd β₀ v₀ * dβ + jSndSnd β₀ v₀ * v')) /
        jSnd β₀ v₀ ^ 2 = _
    rw [hv'_id]; field_simp [hj_pos.ne']; ring
private lemma strictConcaveOn_one_sub_exp :
    StrictConcaveOn ℝ (Ici 0) (fun x : ℝ ↦ 1 - Real.exp (-2 * x)) := by
  have hd : ∀ x : ℝ, HasDerivAt (fun y ↦ 1 - Real.exp (-2 * y)) (2 * Real.exp (-2 * x)) x :=
    fun x ↦ ((hasDerivAt_const x (1 : ℝ)).fun_sub
      (((hasDerivAt_id' x).const_mul (-2 : ℝ)).exp)).congr_deriv (by ring)
  have hanti : StrictAnti (deriv fun y : ℝ ↦ 1 - Real.exp (-2 * y)) := fun x₁ x₂ hlt ↦ by
    rw [(hd x₁).deriv, (hd x₂).deriv]
    linarith [Real.exp_lt_exp.mpr (show -2 * x₂ < -2 * x₁ by linarith)]
  exact (hanti.strictConcaveOn_univ_of_deriv (by fun_prop)).subset (subset_univ _) (convex_Ici 0)
private lemma strictConcaveOn_sqrt_one_sub_exp :
    StrictConcaveOn ℝ (Ici 0) (fun x : ℝ ↦ Real.sqrt (1 - Real.exp (-2 * x))) := by
  let f : ℝ → ℝ := fun x ↦ Real.sqrt (1 - Real.exp (-2 * x))
  have hd : ∀ x > (0 : ℝ), HasDerivAt f (Real.exp (-2 * x) / f x) x := fun x hx ↦ by
    have hsub : 0 < 1 - Real.exp (-2 * x) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
    have h1 : HasDerivAt (fun y ↦ 1 - Real.exp (-2 * y)) (2 * Real.exp (-2 * x)) x :=
      ((hasDerivAt_const x (1 : ℝ)).fun_sub
        (((hasDerivAt_id' x).const_mul (-2 : ℝ)).exp)).congr_deriv (by ring)
    exact (h1.sqrt hsub.ne').congr_deriv (by dsimp [f]; ring)
  refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Ici 0) (by fun_prop) ?_
  rw [interior_Ici]; intro x₁ hx₁ x₂ hx₂ hlt; rw [(hd x₁ hx₁).deriv, (hd x₂ hx₂).deriv]
  have hf₁ : 0 < f x₁ := Real.sqrt_pos.mpr
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith [mem_Ioi.mp hx₁])))
  have hf_lt : f x₁ < f x₂ := strictMonoOn_rhoOfBeta (mem_Ioi.mp hx₁).le (mem_Ioi.mp hx₂).le hlt
  exact (div_lt_div_of_pos_right (Real.exp_lt_exp.mpr (by linarith)) (hf₁.trans hf_lt)).trans
    (div_lt_div_of_pos_left (Real.exp_pos _) hf₁ hf_lt)
/-- Joint strict concavity of `betaUtility` on $[0, \infty)^2$. -/
theorem strictConcaveOn_betaUtility :
    StrictConcaveOn ℝ (Ici 0 ×ˢ Ici 0) (fun p ↦ betaUtility p.1 p.2) := by
  refine ⟨(convex_Ici 0).prod (convex_Ici 0), ?_⟩
  intro p₁ hp₁ p₂ hp₂ hne a b ha hb hab
  have hp11 : 0 ≤ p₁.1 := hp₁.1; have hp12 : 0 ≤ p₁.2 := hp₁.2
  have hp21 : 0 ≤ p₂.1 := hp₂.1; have hp22 : 0 ≤ p₂.2 := hp₂.2
  by_cases hb0 : p₁.1 = 0 ∧ p₂.1 = 0
  · have h := strictConcaveOn_sqrt_one_sub_exp.2 hp12 hp22
      (fun h2 ↦ hne (Prod.ext (hb0.1.trans hb0.2.symm) h2)) ha hb hab
    change a * betaUtility p₁.1 p₁.2 + b * betaUtility p₂.1 p₂.2 <
      betaUtility (a * p₁.1 + b * p₂.1) (a * p₁.2 + b * p₂.2)
    rw [hb0.1, hb0.2, mul_zero, mul_zero, add_zero, betaUtility_zero_left hp12,
      betaUtility_zero_left hp22, betaUtility_zero_left (by positivity)]
    simpa only [smul_eq_mul] using h
  · by_cases ha0 : p₁.2 = 0 ∧ p₂.2 = 0
    · have h := strictConcaveOn_one_sub_exp.2 hp11 hp21
        (fun h1 ↦ hne (Prod.ext h1 (ha0.1.trans ha0.2.symm))) ha hb hab
      change a * betaUtility p₁.1 p₁.2 + b * betaUtility p₂.1 p₂.2 <
        betaUtility (a * p₁.1 + b * p₂.1) (a * p₁.2 + b * p₂.2)
      rw [ha0.1, ha0.2, mul_zero, mul_zero, add_zero, betaUtility_zero_right hp11,
        betaUtility_zero_right hp21, betaUtility_zero_right (by positivity)]
      simpa only [smul_eq_mul] using h
    · let β_c : ℝ → ℝ := fun θ ↦ (1 - θ) * p₁.1 + θ * p₂.1
      let α_c : ℝ → ℝ := fun θ ↦ (1 - θ) * p₁.2 + θ * p₂.2
      let ψ : ℝ → ℝ := fun θ ↦ betaUtility (β_c θ) (α_c θ)
      have hseg : ∀ θ ∈ Ioo (0 : ℝ) 1, 0 < β_c θ ∧ 0 < α_c θ := fun θ ⟨hθ0, hθ1⟩ ↦
        ⟨by by_contra hle
            have h1 : (1 - θ) * p₁.1 = 0 := by dsimp [β_c] at hle; nlinarith
            have h2 : θ * p₂.1 = 0 := by dsimp [β_c] at hle; nlinarith
            exact hb0 ⟨(mul_eq_zero.mp h1).resolve_left (by linarith),
              (mul_eq_zero.mp h2).resolve_left hθ0.ne'⟩,
         by by_contra hle
            have h1 : (1 - θ) * p₁.2 = 0 := by dsimp [α_c] at hle; nlinarith
            have h2 : θ * p₂.2 = 0 := by dsimp [α_c] at hle; nlinarith
            exact ha0 ⟨(mul_eq_zero.mp h1).resolve_left (by linarith),
              (mul_eq_zero.mp h2).resolve_left hθ0.ne'⟩⟩
      have hcψ : ContinuousOn ψ (Icc 0 1) :=
        continuousOn_betaUtility_uncurry.comp
          (show ContinuousOn (fun θ : ℝ ↦ (β_c θ, α_c θ)) (Icc 0 1) by dsimp [β_c, α_c]; fun_prop)
          fun θ hθ ↦ ⟨mem_Ici.mpr (add_nonneg (mul_nonneg (sub_nonneg.mpr hθ.2) hp11)
              (mul_nonneg hθ.1 hp21)),
            mem_Ici.mpr (add_nonneg (mul_nonneg (sub_nonneg.mpr hθ.2) hp12)
              (mul_nonneg hθ.1 hp22))⟩
      let ψ' : ℝ → ℝ := fun θ ↦ ((p₂.2 - p₁.2) - jFst (β_c θ) (ψ θ) * (p₂.1 - p₁.1)) /
        jSnd (β_c θ) (ψ θ)
      have hdψ : ∀ θ ∈ Ioo (0 : ℝ) 1, deriv ψ θ = ψ' θ := fun θ hθ ↦
        (hasDerivAt_betaUtility_comp (hasDerivAt_affine p₁.1 p₂.1 θ)
          (hasDerivAt_affine p₁.2 p₂.2 θ) (hseg θ hθ).1 (hseg θ hθ).2).deriv
      have hanti : StrictAntiOn (deriv ψ) (interior (Icc 0 1)) := by
        rw [interior_Icc]; intro θ₁ hθ₁ θ₂ hθ₂ hlt; rw [hdψ θ₁ hθ₁, hdψ θ₂ hθ₂]
        have hd2_ex : ∀ θ, ∃ c : ℝ, θ ∈ Icc θ₁ θ₂ → c < 0 ∧ HasDerivAt ψ' c θ := fun θ ↦ by
          by_cases hm : θ ∈ Icc θ₁ θ₂
          · obtain ⟨c, hc1, hc2⟩ := hasDerivAt_betaUtility_segment_deriv hne
              (hseg θ ⟨hθ₁.1.trans_le hm.1, hm.2.trans_lt hθ₂.2⟩).1
              (hseg θ ⟨hθ₁.1.trans_le hm.1, hm.2.trans_lt hθ₂.2⟩).2
            exact ⟨c, fun _ ↦ ⟨hc1, hc2⟩⟩
          · exact ⟨0, fun h ↦ (hm h).elim⟩
        choose d2 hd2 using hd2_ex
        obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope ψ' d2 hlt
          (fun θ hθ ↦ (hd2 θ hθ).2.continuousAt.continuousWithinAt)
          (fun θ hθ ↦ (hd2 θ (Ioo_subset_Icc_self hθ)).2)
        have hneg : (ψ' θ₂ - ψ' θ₁) / (θ₂ - θ₁) < 0 :=
          hslope ▸ (hd2 ξ (Ioo_subset_Icc_self hξ)).1
        linarith [(div_lt_iff₀ (sub_pos.mpr hlt)).mp hneg]
      have h := (hanti.strictConcaveOn_of_deriv (convex_Icc 0 1) hcψ).2
        ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_ne_one ha hb hab
      change a * betaUtility p₁.1 p₁.2 + b * betaUtility p₂.1 p₂.2 <
        betaUtility (a * p₁.1 + b * p₂.1) (a * p₁.2 + b * p₂.2)
      simpa only [ψ, β_c, α_c, smul_eq_mul, mul_zero, zero_mul, mul_one, zero_add, sub_zero,
        one_mul, sub_self, add_zero, show 1 - b = a by linarith] using h
/-! ### Compact Box Confinement and Unique Global Maximizer -/
/-- Any nonnegative-payoff policy $(\rho, \alpha)$ lies in the compact box
$[0, \sqrt{1 - e^{-2/c_c}}] \times [0, 1/c_s]$. -/
theorem asympPayoff_nonneg_imp_mem_box {c_s c_c ρ α : ℝ} (hs : 0 < c_s) (hc : 0 < c_c)
    (hρ : ρ ∈ Ico 0 1) (hα : 0 ≤ α) (hpay : 0 ≤ asympPayoff c_s c_c ρ α) :
    ρ ≤ Real.sqrt (1 - Real.exp (-2 / c_c)) ∧ α ≤ 1 / c_s := by
  have hf_lt : asympUtility ρ α < 1 := (asympUtility_mem_Ico hρ hα).2
  have h1ρ : 0 < 1 - ρ ^ 2 := by nlinarith [hρ.1, hρ.2]
  have hcost_le : (1 / 2 : ℝ) * c_c * Real.log (1 - ρ ^ 2) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (Real.log_nonpos h1ρ.le (by nlinarith [sq_nonneg ρ]))
  simp only [asympPayoff_apply] at hpay
  have hexp_lt : Real.exp (-2 / c_c) < 1 - ρ ^ 2 := by
    have := Real.exp_lt_exp.mpr ((div_lt_iff₀ hc).mpr
      (show -2 < Real.log (1 - ρ ^ 2) * c_c by nlinarith))
    rwa [Real.exp_log h1ρ] at this
  exact ⟨Real.le_sqrt_of_sq_le (by linarith), (le_div_iff₀' hs).mpr (by linarith)⟩
private lemma exists_unique_beta_maximizer {c_s c_c : ℝ} (hs : 0 < c_s) (hc : 0 < c_c) :
    ∃ p : ℝ × ℝ, p ∈ Ici 0 ×ˢ Ici 0 ∧ ∀ q ∈ Ici 0 ×ˢ Ici 0, q ≠ p →
      betaUtility q.1 q.2 - c_s * q.2 - c_c * q.1 <
        betaUtility p.1 p.2 - c_s * p.2 - c_c * p.1 := by
  let Φ : ℝ × ℝ → ℝ := fun q ↦ betaUtility q.1 q.2 - c_s * q.2 - c_c * q.1
  let K : Set (ℝ × ℝ) := Icc 0 (1 / c_c) ×ˢ Icc 0 (1 / c_s)
  have h0K : ((0 : ℝ), (0 : ℝ)) ∈ K := ⟨⟨le_rfl, by positivity⟩, ⟨le_rfl, by positivity⟩⟩
  have hsub : K ⊆ Ici 0 ×ˢ Ici 0 := fun q hq ↦ ⟨hq.1.1, hq.2.1⟩
  obtain ⟨p, hpK, hp_max⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn ⟨(0, 0), h0K⟩
    (((continuousOn_betaUtility_uncurry.mono hsub).sub
      (continuousOn_const.mul continuousOn_snd)).sub (continuousOn_const.mul continuousOn_fst))
  have hp0 : 0 ≤ Φ p := (show Φ (0, 0) = 0 by dsimp [Φ]; rw [betaUtility_zero_right le_rfl]; simp)
    ▸ hp_max h0K
  have hp_glob : ∀ q ∈ Ici 0 ×ˢ Ici 0, Φ q ≤ Φ p := fun q hq ↦ by
    by_cases hq_nn : 0 ≤ Φ q
    · obtain ⟨hρ_le, hα_le⟩ := asympPayoff_nonneg_imp_mem_box hs hc (rhoOfBeta_mem_Ico hq.1) hq.2
        (by rwa [asympPayoff_rhoOfBeta c_s c_c hq.1 q.2])
      have hβ_le : q.1 ≤ 1 / c_c := by
        have h1 : rhoOfBeta q.1 ≤ rhoOfBeta (1 / c_c) := by
          simpa only [rhoOfBeta_apply, show -2 * (1 / c_c) = -2 / c_c by ring] using hρ_le
        by_contra! hgt; linarith [strictMonoOn_rhoOfBeta (mem_Ici.mpr (by positivity)) hq.1 hgt]
      exact hp_max ⟨⟨hq.1, hβ_le⟩, ⟨hq.2, hα_le⟩⟩
    · linarith
  refine ⟨p, hsub hpK, fun q hq hne ↦ ?_⟩
  have hm_mem : ((1 / 2 : ℝ) • q + (1 / 2 : ℝ) • p) ∈ Ici 0 ×ˢ Ici 0 :=
    ((convex_Ici 0).prod (convex_Ici 0)) hq (hsub hpK) (by positivity) (by positivity) (by norm_num)
  have hsc := strictConcaveOn_betaUtility.2 hq (hsub hpK) hne
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hle := hp_glob _ hm_mem; dsimp [Φ] at hle ⊢
  change (1 / 2 : ℝ) * betaUtility q.1 q.2 + (1 / 2 : ℝ) * betaUtility p.1 p.2 <
    betaUtility ((1 / 2 : ℝ) * q.1 + (1 / 2 : ℝ) * p.1)
      ((1 / 2 : ℝ) * q.2 + (1 / 2 : ℝ) * p.2) at hsc
  change betaUtility ((1 / 2 : ℝ) * q.1 + (1 / 2 : ℝ) * p.1)
      ((1 / 2 : ℝ) * q.2 + (1 / 2 : ℝ) * p.2) -
    c_s * ((1 / 2 : ℝ) * q.2 + (1 / 2 : ℝ) * p.2) -
    c_c * ((1 / 2 : ℝ) * q.1 + (1 / 2 : ℝ) * p.1) ≤ _ at hle
  linarith
private def optBetaPair (c_s c_c : ℝ) : ℝ × ℝ :=
  if h : 0 < c_s ∧ 0 < c_c then Classical.choose (exists_unique_beta_maximizer h.1 h.2) else (0, 0)
/-- Optimal asymptotic message precision $\rho^*(c_s, c_c) \in [0, 1)$. -/
def optRho (c_s c_c : ℝ) : ℝ := rhoOfBeta (optBetaPair c_s c_c).1
/-- Optimal asymptotic recommendation set size exponent $\alpha^*(c_s, c_c) \ge 0$. -/
def optAlpha (c_s c_c : ℝ) : ℝ := (optBetaPair c_s c_c).2
private lemma optBetaPair_spec {c_s c_c : ℝ} (hs : 0 < c_s) (hc : 0 < c_c) :
    optBetaPair c_s c_c ∈ Ici 0 ×ˢ Ici 0 ∧ ∀ q ∈ Ici 0 ×ˢ Ici 0, q ≠ optBetaPair c_s c_c →
      betaUtility q.1 q.2 - c_s * q.2 - c_c * q.1 <
        betaUtility (optBetaPair c_s c_c).1 (optBetaPair c_s c_c).2 -
          c_s * (optBetaPair c_s c_c).2 - c_c * (optBetaPair c_s c_c).1 := by
  have heq : optBetaPair c_s c_c = Classical.choose (exists_unique_beta_maximizer hs hc) := by
    simp [optBetaPair, hs, hc]
  simpa only [heq] using Classical.choose_spec (exists_unique_beta_maximizer hs hc)
/-- `optRho c_s c_c` lies in $[0, 1)$ for $c_s, c_c > 0$. -/
theorem optRho_mem_Ico {c_s c_c : ℝ} (hs : 0 < c_s) (hc : 0 < c_c) :
    optRho c_s c_c ∈ Ico 0 1 := rhoOfBeta_mem_Ico (optBetaPair_spec hs hc).1.1
/-- `optAlpha c_s c_c` is nonnegative. -/
theorem optAlpha_nonneg (c_s c_c : ℝ) : 0 ≤ optAlpha c_s c_c := by
  by_cases h : 0 < c_s ∧ 0 < c_c
  · exact (optBetaPair_spec h.1 h.2).1.2
  · simp [optAlpha, optBetaPair, h]
private lemma asympPayoff_lt_opt_of_ne {c_s c_c ρ α : ℝ} (hs : 0 < c_s) (hc : 0 < c_c)
    (hρ : ρ ∈ Ico 0 1) (hα : 0 ≤ α) (hne : (ρ, α) ≠ (optRho c_s c_c, optAlpha c_s c_c)) :
    asympPayoff c_s c_c ρ α < asympPayoff c_s c_c (optRho c_s c_c) (optAlpha c_s c_c) := by
  obtain ⟨hp_mem, hp_lt⟩ := optBetaPair_spec hs hc
  rw [asympPayoff_eq_betaUtility c_s c_c hρ α, optRho, optAlpha,
    asympPayoff_rhoOfBeta c_s c_c hp_mem.1]
  exact hp_lt (betaOfRho ρ, α) ⟨betaOfRho_nonneg hρ, hα⟩ fun heq ↦
    hne (by rw [optRho, optAlpha, ← heq, rhoOfBeta_betaOfRho hρ])
private lemma asympPayoff_le_opt {c_s c_c ρ α : ℝ} (hs : 0 < c_s) (hc : 0 < c_c)
    (hρ : ρ ∈ Ico 0 1) (hα : 0 ≤ α) :
    asympPayoff c_s c_c ρ α ≤ asympPayoff c_s c_c (optRho c_s c_c) (optAlpha c_s c_c) := by
  by_cases hne : (ρ, α) = (optRho c_s c_c, optAlpha c_s c_c)
  · rcases hne with ⟨rfl, rfl⟩; exact le_rfl
  · exact (asympPayoff_lt_opt_of_ne hs hc hρ hα hne).le
/-- `(optRho c_s c_c, optAlpha c_s c_c)` achieves the optimal joint payoff `optJoint c_s c_c`. -/
theorem asympPayoff_optRho_optAlpha {c_s c_c : ℝ} (hs : 0 < c_s) (hc : 0 < c_c) :
    asympPayoff c_s c_c (optRho c_s c_c) (optAlpha c_s c_c) = optJoint c_s c_c := by
  let S := {y : ℝ | ∃ ρ ∈ Ico 0 1, ∃ α : ℝ, 0 ≤ α ∧ asympPayoff c_s c_c ρ α = y}
  have hmem : asympPayoff c_s c_c (optRho c_s c_c) (optAlpha c_s c_c) ∈ S :=
    ⟨optRho c_s c_c, optRho_mem_Ico hs hc, optAlpha c_s c_c, optAlpha_nonneg c_s c_c, rfl⟩
  have hub : ∀ y ∈ S, y ≤ asympPayoff c_s c_c (optRho c_s c_c) (optAlpha c_s c_c) := by
    rintro _ ⟨ρ, hρ, α, hα, rfl⟩; exact asympPayoff_le_opt hs hc hρ hα
  rw [optJoint_def]; exact le_antisymm (le_csSup ⟨_, hub⟩ hmem) (csSup_le ⟨_, hmem⟩ hub)
/-- Strict uniqueness of `(optRho c_s c_c, optAlpha c_s c_c)` for `optJoint c_s c_c`. -/
theorem asympPayoff_lt_optJoint_of_ne {c_s c_c ρ α : ℝ} (hs : 0 < c_s) (hc : 0 < c_c)
    (hρ : ρ ∈ Ico 0 1) (hα : 0 ≤ α) (hne : (ρ, α) ≠ (optRho c_s c_c, optAlpha c_s c_c)) :
    asympPayoff c_s c_c ρ α < optJoint c_s c_c := by
  rw [← asympPayoff_optRho_optAlpha hs hc]; exact asympPayoff_lt_opt_of_ne hs hc hρ hα hne
private lemma exists_pos_alpha_strict_gain {c_s : ℝ} (hs : 0 < c_s) (c_c : ℝ)
    {ρ : ℝ} (hρ : ρ ∈ Ico 0 1) :
    ∃ α > 0, asympPayoff c_s c_c ρ 0 < asympPayoff c_s c_c ρ α := by
  have hρ2 : ρ ^ 2 ∈ Ioo (-1 : ℝ) 1 := ⟨by nlinarith [sq_nonneg ρ], by nlinarith [hρ.1, hρ.2]⟩
  have hd0 : HasDerivAt (minRateExplicit ρ) 0 (ρ ^ 2) := by
    simpa only [deriv_minRateExplicit_eq_zero_at_sq hρ] using hasDerivAt_minRateExplicit hρ hρ2
  have hJ0 : minRateExplicit ρ (ρ ^ 2) = 0 := by
    rw [← minRate_eq_explicit hρ ⟨le_rfl, hρ2.2⟩, minRate_eq_zero_of_le hρ le_rfl]
  obtain ⟨δ, hδ_slope, hδ_Ioo⟩ :=
    ((hd0.tendsto_slope_zero_right.eventually (Iio_mem_nhds (inv_pos.mpr hs))).and
      (Ioo_mem_nhdsGT (by linarith [hρ2.2] : (0 : ℝ) < 1 - ρ ^ 2))).exists
  let t := ρ ^ 2 + δ
  have ht : t ∈ Ioo (ρ ^ 2) 1 :=
    ⟨by dsimp [t]; linarith [hδ_Ioo.1], by dsimp [t]; linarith [hδ_Ioo.2]⟩
  let α := minRate ρ t
  have hα_pos : 0 < α := by
    rw [← minRate_eq_zero_of_le hρ le_rfl]
    exact strictMonoOn_minRate hρ ⟨le_rfl, hρ2.2⟩ ⟨ht.1.le, ht.2⟩ ht.1
  have hslope : α / δ < c_s⁻¹ := by
    simpa only [α, t, minRate_eq_explicit hρ ⟨ht.1.le, ht.2⟩, hJ0, sub_zero, smul_eq_mul,
      inv_mul_eq_div] using hδ_slope
  have hc_lt : c_s * α < δ := by
    have := mul_lt_mul_of_pos_left ((div_lt_iff₀ hδ_Ioo.1).mp hslope) hs
    rwa [← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul] at this
  refine ⟨α, hα_pos, ?_⟩
  rw [asympPayoff_apply, asympPayoff_apply, asympUtility_zero_right hρ,
    show asympUtility ρ α = t from asympUtility_minRate hρ ⟨ht.1.le, ht.2⟩]
  dsimp [t]; linarith
/-- Optimal search exponent is strictly positive for all $c_s, c_c > 0$, excluding any interior
communication-only regime in the high-dimensional limit. -/
theorem optAlpha_pos {c_s c_c : ℝ} (hs : 0 < c_s) (hc : 0 < c_c) : 0 < optAlpha c_s c_c := by
  refine lt_of_le_of_ne (optAlpha_nonneg c_s c_c) fun h0 ↦ ?_
  obtain ⟨α, hα, hlt⟩ := exists_pos_alpha_strict_gain hs c_c (optRho_mem_Ico hs hc)
  have hle := asympPayoff_le_opt hs hc (optRho_mem_Ico hs hc) hα.le; rw [← h0] at hle; linarith
/-- Optimal joint asymptotic payoff is strictly positive for all $c_s, c_c > 0$. -/
theorem optJoint_pos {c_s c_c : ℝ} (hs : 0 < c_s) (hc : 0 < c_c) : 0 < optJoint c_s c_c := by
  obtain ⟨α, hα, hlt⟩ := exists_pos_alpha_strict_gain hs c_c ⟨le_rfl, zero_lt_one⟩
  have h0 : asympPayoff c_s c_c 0 0 = 0 := by simp [asympPayoff_apply, asympUtility_zero_right]
  rw [← asympPayoff_optRho_optAlpha hs hc]
  exact (h0 ▸ hlt).trans_le (asympPayoff_le_opt hs hc ⟨le_rfl, zero_lt_one⟩ hα.le)
/-! ### Monotonicity and Comparative Statics of Optimal Policy -/
private lemma betaUtility_lattice_ge {β₁ β₂ α₁ α₂ : ℝ} (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂)
    (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) : betaUtility β₁ α₁ + betaUtility β₂ α₂ ≤
      betaUtility (min β₁ β₂) (max α₁ α₂) + betaUtility (max β₁ β₂) (min α₁ α₂) := by
  rcases lt_or_ge β₁ β₂ with hβ | hβ <;> rcases lt_or_ge α₁ α₂ with hα | hα
  · rw [min_eq_left hβ.le, max_eq_right hβ.le, min_eq_left hα.le, max_eq_right hα.le]
    linarith [betaUtility_strict_submodular hβ₁ hβ hα₁ hα]
  · rw [min_eq_left hβ.le, max_eq_right hβ.le, min_eq_right hα, max_eq_left hα]
  · rw [min_eq_right hβ, max_eq_left hβ, min_eq_left hα.le, max_eq_right hα.le]; linarith
  · rcases eq_or_lt_of_le hβ with rfl | hβ'
    · rw [min_self, max_self, min_eq_right hα, max_eq_left hα]
    · rcases eq_or_lt_of_le hα with rfl | hα'
      · rw [min_self, max_self, min_eq_right hβ, max_eq_left hβ]; linarith
      · rw [min_eq_right hβ, max_eq_left hβ, min_eq_right hα, max_eq_left hα]
        linarith [betaUtility_strict_submodular hβ₂ hβ' hα₂ hα']
private lemma optBeta_le_and_optAlpha_le {c_s1 c_s2 c_c1 c_c2 : ℝ}
    (hs2 : 0 < c_s2) (hs : c_s2 ≤ c_s1) (hc1 : 0 < c_c1) (hc : c_c1 ≤ c_c2) :
    (optBetaPair c_s2 c_c2).1 ≤ (optBetaPair c_s1 c_c1).1 ∧
      optAlpha c_s1 c_c1 ≤ optAlpha c_s2 c_c2 := by
  obtain ⟨hp₁, hlt₁⟩ := optBetaPair_spec (hs2.trans_le hs) hc1
  obtain ⟨hp₂, hlt₂⟩ := optBetaPair_spec hs2 (hc1.trans_le hc)
  set p₁ := optBetaPair c_s1 c_c1; set p₂ := optBetaPair c_s2 c_c2
  let q₁ : ℝ × ℝ := (max p₁.1 p₂.1, min p₁.2 p₂.2)
  let q₂ : ℝ × ℝ := (min p₁.1 p₂.1, max p₁.2 p₂.2)
  have hlat : betaUtility p₁.1 p₁.2 + betaUtility p₂.1 p₂.2 ≤
      betaUtility q₂.1 q₂.2 + betaUtility q₁.1 q₁.2 :=
    betaUtility_lattice_ge hp₁.1 hp₂.1 hp₁.2 hp₂.2
  have hs_diff : 0 ≤ (c_s1 - c_s2) * (p₁.2 - q₁.2) :=
    mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr (min_le_left p₁.2 p₂.2))
  have hc_diff : 0 ≤ (c_c2 - c_c1) * (p₂.1 - q₂.1) :=
    mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr (min_le_right p₁.1 p₂.1))
  have hlin_s : c_s1 * p₁.2 + c_s2 * p₂.2 - c_s1 * q₁.2 - c_s2 * q₂.2 =
      (c_s1 - c_s2) * (p₁.2 - q₁.2) := by
    dsimp [q₁, q₂]; linear_combination -c_s2 * min_add_max p₁.2 p₂.2
  have hlin_c : c_c1 * p₁.1 + c_c2 * p₂.1 - c_c1 * q₁.1 - c_c2 * q₂.1 =
      (c_c2 - c_c1) * (p₂.1 - q₂.1) := by
    dsimp [q₁, q₂]; linear_combination -c_c1 * min_add_max p₁.1 p₂.1
  have hle₂ : betaUtility q₂.1 q₂.2 - c_s2 * q₂.2 - c_c2 * q₂.1 ≤
      betaUtility p₂.1 p₂.2 - c_s2 * p₂.2 - c_c2 * p₂.1 := by
    by_cases h2 : q₂ = p₂
    · rw [h2]
    · exact (hlt₂ q₂ ⟨le_min hp₁.1 hp₂.1, le_max_of_le_left hp₁.2⟩ h2).le
  have hq₁_eq : q₁ = p₁ := by
    by_contra hne
    have hlt := hlt₁ q₁ ⟨le_max_of_le_left hp₁.1, le_min hp₁.2 hp₂.2⟩ hne
    linarith
  exact ⟨(le_max_right p₁.1 p₂.1).trans_eq (congrArg Prod.fst hq₁_eq),
    show p₁.2 ≤ p₂.2 from (congrArg Prod.snd hq₁_eq) ▸ min_le_right p₁.2 p₂.2⟩
/-- Optimal message precision is nonincreasing in the communication cost $c_c > 0$. -/
theorem antitoneOn_optRho_right {c_s : ℝ} (hs : 0 < c_s) : AntitoneOn (optRho c_s) (Ioi 0) :=
  fun _ hc1 _ _ hle ↦ strictMonoOn_rhoOfBeta.monotoneOn
    (optBetaPair_spec hs (hc1.trans_le hle)).1.1 (optBetaPair_spec hs hc1).1.1
    (optBeta_le_and_optAlpha_le hs le_rfl hc1 hle).1
/-- Optimal message precision is nondecreasing in the search cost $c_s > 0$. -/
theorem monotoneOn_optRho_left {c_c : ℝ} (hc : 0 < c_c) :
    MonotoneOn (fun c_s ↦ optRho c_s c_c) (Ioi 0) :=
  fun _ hs1 _ _ hle ↦ strictMonoOn_rhoOfBeta.monotoneOn
    (optBetaPair_spec hs1 hc).1.1 (optBetaPair_spec (hs1.trans_le hle) hc).1.1
    (optBeta_le_and_optAlpha_le hs1 hle hc le_rfl).1
/-- Optimal set-size exponent is nondecreasing in the communication cost $c_c > 0$. -/
theorem monotoneOn_optAlpha_right {c_s : ℝ} (hs : 0 < c_s) : MonotoneOn (optAlpha c_s) (Ioi 0) :=
  fun _ hc1 _ _ hle ↦ (optBeta_le_and_optAlpha_le hs le_rfl hc1 hle).2
/-- Optimal set-size exponent is nonincreasing in the search cost $c_s > 0$. -/
theorem antitoneOn_optAlpha_left {c_c : ℝ} (hc : 0 < c_c) :
    AntitoneOn (fun c_s ↦ optAlpha c_s c_c) (Ioi 0) :=
  fun _ hs1 _ _ hle ↦ (optBeta_le_and_optAlpha_le hs1 hle hc le_rfl).2
private lemma deriv_nonneg_of_monotoneOn {f : ℝ → ℝ} (hf : MonotoneOn f (Ioi 0))
    {x : ℝ} (hx : 0 < x) : 0 ≤ deriv f x := by
  by_cases hd : DifferentiableAt ℝ f x
  · exact ge_of_tendsto hd.hasDerivAt.tendsto_slope_zero_right <|
      eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦ smul_nonneg (inv_nonneg.mpr ht.le)
        (sub_nonneg.mpr (hf hx (show 0 < x + t by linarith) (by linarith)))
  · simp [deriv_zero_of_not_differentiableAt hd]
private lemma deriv_nonpos_of_antitoneOn {f : ℝ → ℝ} (hf : AntitoneOn f (Ioi 0))
    {x : ℝ} (hx : 0 < x) : deriv f x ≤ 0 := by
  have := deriv_nonneg_of_monotoneOn (f := -f) (fun _ h1 _ h2 hle ↦ neg_le_neg (hf h1 h2 hle)) hx
  rw [deriv.neg] at this; linarith
/-- Partial derivative $\partial \rho^*(c_s, c_c) / \partial c_c \le 0$ for $c_s, c_c > 0$. -/
theorem deriv_optRho_right_nonpos {c_s c_c : ℝ} (hs : 0 < c_s) (hc : 0 < c_c) :
    deriv (optRho c_s) c_c ≤ 0 := deriv_nonpos_of_antitoneOn (antitoneOn_optRho_right hs) hc
/-- Partial derivative $\partial \rho^*(c_s, c_c) / \partial c_s \ge 0$ for $c_s, c_c > 0$. -/
theorem deriv_optRho_left_nonneg {c_s c_c : ℝ} (hs : 0 < c_s) (hc : 0 < c_c) :
    0 ≤ deriv (fun s ↦ optRho s c_c) c_s :=
  deriv_nonneg_of_monotoneOn (monotoneOn_optRho_left hc) hs
/-- Partial derivative $\partial \alpha^*(c_s, c_c) / \partial c_c \ge 0$ for $c_s, c_c > 0$. -/
theorem deriv_optAlpha_right_nonneg {c_s c_c : ℝ} (hs : 0 < c_s) (hc : 0 < c_c) :
    0 ≤ deriv (optAlpha c_s) c_c := deriv_nonneg_of_monotoneOn (monotoneOn_optAlpha_right hs) hc
/-- Partial derivative $\partial \alpha^*(c_s, c_c) / \partial c_s \le 0$ for $c_s, c_c > 0$. -/
theorem deriv_optAlpha_left_nonpos {c_s c_c : ℝ} (hs : 0 < c_s) (hc : 0 < c_c) :
    deriv (fun s ↦ optAlpha s c_c) c_s ≤ 0 :=
  deriv_nonpos_of_antitoneOn (antitoneOn_optAlpha_left hc) hs
/-! ### Pure Policies and Exact Hybrid-to-Search Switching Threshold -/
/-- Optimal pure-search recommendation set exponent $\alpha^*(c_s)$. -/
def optSearchAlpha (c_s : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.log (1 / 2 + Real.sqrt (1 / 4 + 1 / c_s ^ 2))
theorem optSearchAlpha_def : optSearchAlpha = fun c_s ↦
    (1 / 2 : ℝ) * Real.log (1 / 2 + Real.sqrt (1 / 4 + 1 / c_s ^ 2)) := by rfl
/-- Optimal asymptotic payoff under pure brute-force search ($\rho = 0$). -/
def optSearch (c_s : ℝ) : ℝ :=
  Real.sqrt (1 - Real.exp (-2 * optSearchAlpha c_s)) - c_s * optSearchAlpha c_s
theorem optSearch_def : optSearch = fun c_s ↦
    Real.sqrt (1 - Real.exp (-2 * optSearchAlpha c_s)) - c_s * optSearchAlpha c_s := by rfl
/-- Exact communication-cost threshold $\bar c_c(c_s)$ separating hybrid and search-only regimes. -/
def commThreshold (c_s : ℝ) : ℝ :=
  let v := Real.sqrt (1 - Real.exp (-2 * optSearchAlpha c_s)); (1 - v ^ 2) * (2 - v)
theorem commThreshold_def : commThreshold = fun c_s ↦
    let v := Real.sqrt (1 - Real.exp (-2 * optSearchAlpha c_s)); (1 - v ^ 2) * (2 - v) := by rfl
/-- Optimal pure-communication message precision $\rho^*(c_c)$ at $\alpha = 0$. -/
def optCommRho (c_c : ℝ) : ℝ := if c_c < 2 then Real.sqrt (1 - c_c / 2) else 0
theorem optCommRho_def : optCommRho = fun c_c ↦
    if c_c < 2 then Real.sqrt (1 - c_c / 2) else 0 := by rfl
/-- Optimal asymptotic payoff under pure single-recommendation communication ($\alpha = 0$). -/
def optComm (c_c : ℝ) : ℝ :=
  if 0 < c_c ∧ c_c < 2 then 1 - (c_c / 2) * Real.log (2 * Real.exp 1 / c_c) else 0
theorem optComm_def : optComm = fun c_c ↦
    if 0 < c_c ∧ c_c < 2 then 1 - (c_c / 2) * Real.log (2 * Real.exp 1 / c_c) else 0 := by rfl
/-- For $c_s > 0$, the optimal pure-search exponent `optSearchAlpha c_s` is strictly positive. -/
theorem optSearchAlpha_pos {c_s : ℝ} (hs : 0 < c_s) : 0 < optSearchAlpha c_s := by
  have hgt := Real.lt_sqrt_of_sq_lt (show (1 / 2 : ℝ) ^ 2 < 1 / 4 + 1 / c_s ^ 2 by
    linarith [show 0 < 1 / c_s ^ 2 by positivity])
  rw [optSearchAlpha_def]; dsimp only; exact mul_pos (by norm_num) (Real.log_pos (by linarith))
private lemma optSearch_foc {c_s : ℝ} (hs : 0 < c_s) :
    let v₀ := Real.sqrt (1 - Real.exp (-2 * optSearchAlpha c_s))
    v₀ ∈ Ioo 0 1 ∧ 1 - v₀ ^ 2 = c_s * v₀ := by
  intro v₀; have hα := optSearchAlpha_pos hs; let R := 1 / 2 + Real.sqrt (1 / 4 + 1 / c_s ^ 2)
  have hR1 : 1 < R := by
    have := Real.lt_sqrt_of_sq_lt (show (1 / 2 : ℝ) ^ 2 < 1 / 4 + 1 / c_s ^ 2 by
      linarith [show 0 < 1 / c_s ^ 2 by positivity])
    dsimp [R]; linarith
  have hR_pos : 0 < R := by linarith
  have hR_sq : R * (R - 1) = 1 / c_s ^ 2 := by
    have hsq := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 / 4 + 1 / c_s ^ 2)
    dsimp [R]; linear_combination hsq
  have hexp : Real.exp (-2 * optSearchAlpha c_s) = 1 / R := by
    rw [optSearchAlpha_def]; dsimp only
    rw [show -2 * ((1 / 2 : ℝ) * Real.log R) = -Real.log R by ring, Real.exp_neg,
      Real.exp_log hR_pos, one_div]
  have hv₀_mem : v₀ ∈ Ioo 0 1 := by
    simpa only [betaUtility_zero_left hα.le, mul_zero, Real.exp_zero, sub_self] using
      betaUtility_mem_Ioo le_rfl hα
  have h1v : 1 - v₀ ^ 2 = 1 / R := by
    dsimp [v₀]; rw [Real.sq_sqrt (by rw [hexp]; exact sub_nonneg.mpr ((div_le_one hR_pos).mpr
      hR1.le)), hexp]; ring
  have hv_sq : v₀ ^ 2 = (R - 1) / R := by
    linarith [h1v, show 1 - 1 / R = (R - 1) / R by field_simp [hR_pos.ne']]
  have hsq_eq : (1 - v₀ ^ 2) ^ 2 = (c_s * v₀) ^ 2 := by
    rw [h1v, mul_pow, hv_sq]; field_simp [hR_pos.ne', hs.ne'] at hR_sq ⊢
    linear_combination -hR_sq
  exact ⟨hv₀_mem, by nlinarith [sq_nonneg ((1 - v₀ ^ 2) - c_s * v₀),
    show 0 ≤ 1 - v₀ ^ 2 by rw [h1v]; positivity,
    show 0 ≤ c_s * v₀ by have := hv₀_mem.1; positivity]⟩
/-- At $\rho = 0$ and $\alpha = \alpha^*(c_s)$, `asympPayoff` equals `optSearch c_s`. -/
theorem asympPayoff_zero_optSearchAlpha {c_s : ℝ} (hs : 0 < c_s) (c_c : ℝ) :
    asympPayoff c_s c_c 0 (optSearchAlpha c_s) = optSearch c_s := by
  simp [asympPayoff_apply, optSearch_def, asympUtility_zero_left (optSearchAlpha_pos hs).le]
/-- `optSearchAlpha c_s` uniquely maximizes pure-search payoff over $\alpha \ge 0$. -/
theorem isMaxOn_optSearchAlpha {c_s : ℝ} (hs : 0 < c_s) (c_c : ℝ) {α : ℝ} (hα : 0 ≤ α) :
    asympPayoff c_s c_c 0 α ≤ optSearch c_s ∧
      (asympPayoff c_s c_c 0 α = optSearch c_s ↔ α = optSearchAlpha c_s) := by
  obtain ⟨hv₀, hfoc⟩ := optSearch_foc hs
  set α₀ := optSearchAlpha c_s; set v₀ := Real.sqrt (1 - Real.exp (-2 * α₀))
  let v := Real.sqrt (1 - Real.exp (-2 * α))
  have hexp_le : Real.exp (-2 * α) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hexp₀_le : Real.exp (-2 * α₀) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith [optSearchAlpha_pos hs])
  have h1v : 1 - v ^ 2 = Real.exp (-2 * α) := by dsimp [v]; rw [Real.sq_sqrt (by linarith)]; ring
  have h1v₀ : 1 - v₀ ^ 2 = Real.exp (-2 * α₀) := by
    dsimp [v₀]; rw [Real.sq_sqrt (by linarith)]; ring
  have h1v_pos : 0 < 1 - v ^ 2 := h1v ▸ Real.exp_pos _
  have h1v₀_pos : 0 < 1 - v₀ ^ 2 := h1v₀ ▸ Real.exp_pos _
  have hlog_ub := Real.log_le_sub_one_of_pos (div_pos h1v_pos h1v₀_pos)
  have hdiff : asympPayoff c_s c_c 0 α - optSearch c_s =
      (v - v₀) + (c_s / 2) * Real.log ((1 - v ^ 2) / (1 - v₀ ^ 2)) := by
    rw [asympPayoff_apply, asympUtility_zero_left hα, optSearch_def]; dsimp only
    rw [zero_pow two_ne_zero, sub_zero, Real.log_one, mul_zero, add_zero, h1v, h1v₀,
      ← Real.exp_sub, Real.log_exp]
    change (v - c_s * α) - (v₀ - c_s * α₀) = _; ring
  have hquad : (v - v₀) + (c_s / 2) * ((1 - v ^ 2) / (1 - v₀ ^ 2) - 1) =
      -((v - v₀) ^ 2 / (2 * v₀)) := by
    rw [hfoc]; field_simp [hs.ne', hv₀.1.ne']; linear_combination hfoc
  have hub : asympPayoff c_s c_c 0 α - optSearch c_s ≤ -((v - v₀) ^ 2 / (2 * v₀)) := by
    rw [hdiff, ← hquad]; linarith [mul_le_mul_of_nonneg_left hlog_ub (by positivity : 0 ≤ c_s / 2)]
  have hnn : 0 ≤ (v - v₀) ^ 2 / (2 * v₀) := by have := hv₀.1; positivity
  refine ⟨by linarith, ⟨fun heq ↦ ?_, fun h ↦ h ▸ asympPayoff_zero_optSearchAlpha hs c_c⟩⟩
  have hv_eq : v = v₀ := by
    by_contra hne
    have hpos := div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
      (by linarith [hv₀.1] : 0 < 2 * v₀)
    linarith
  linarith [Real.exp_injective (show Real.exp (-2 * α) = Real.exp (-2 * α₀) by
    linarith [h1v, h1v₀, congrArg (· ^ 2) hv_eq])]
/-- The switching threshold `commThreshold c_s` is strictly positive for $c_s > 0$. -/
theorem commThreshold_pos {c_s : ℝ} (hs : 0 < c_s) : 0 < commThreshold c_s := by
  obtain ⟨⟨hv0, hv1⟩, -⟩ := optSearch_foc hs; rw [commThreshold_def]; dsimp only
  exact mul_pos (by nlinarith) (by linarith)
/-- Under posterior sampling, $\bar c_c(c_s) < c_s$ for all $c_s > 0$. -/
theorem commThreshold_lt_self {c_s : ℝ} (hs : 0 < c_s) : commThreshold c_s < c_s := by
  obtain ⟨⟨hv0, hv1⟩, hfoc⟩ := optSearch_foc hs; rw [commThreshold_def]; dsimp only; rw [hfoc]
  nlinarith [sq_pos_of_pos (sub_pos.mpr hv1)]
private lemma Ici_zero_diff : Ici (0 : ℝ) \ {0} = Ioi 0 := by
  ext x; simp [lt_iff_le_and_ne, eq_comm]
/-- Right-derivative of $\beta \mapsto g(\beta, \alpha)$ at $\beta = 0$ equals
$(1 - v_0^2)(2 - v_0)$. -/
theorem hasDerivWithinAt_betaUtility_zero {α : ℝ} (hα : 0 < α) :
    let v₀ := Real.sqrt (1 - Real.exp (-2 * α))
    HasDerivWithinAt (fun β ↦ betaUtility β α) ((1 - v₀ ^ 2) * (2 - v₀)) (Ici 0) 0 := by
  intro v₀; rw [hasDerivWithinAt_iff_tendsto_slope, Ici_zero_diff]
  have hv₀_eq : betaUtility 0 α = v₀ := betaUtility_zero_left hα.le
  have hv₀_Ioo : v₀ ∈ Ioo (-1 : ℝ) 1 := by
    have h := betaUtility_mem_Ioo le_rfl hα; rw [hv₀_eq] at h
    exact ⟨by linarith [h.1, show Real.exp (-2 * (0 : ℝ)) = 1 by simp], h.2⟩
  have hex : ∀ b, ∃ ξ ∈ Icc (min 0 b) (max 0 b),
      0 < b → betaSlope ξ (betaUtility ξ α) = slope (fun β ↦ betaUtility β α) 0 b := fun b ↦ by
    by_cases hb : 0 < b
    · have hc : ContinuousOn (fun x ↦ betaUtility x α) (Icc 0 b) :=
        continuousOn_betaUtility_uncurry.comp (s := Icc 0 b)
          (continuousOn_id.prodMk continuousOn_const) fun _ hx ↦ ⟨hx.1, hα.le⟩
      obtain ⟨ξ, hξ, hsl⟩ := exists_hasDerivAt_eq_slope (fun x ↦ betaUtility x α)
        (fun x ↦ betaSlope x (betaUtility x α)) hb hc fun x hx ↦ hasDerivAt_betaUtility_fst hx.1 hα
      exact ⟨ξ, ⟨(min_eq_left hb.le).symm ▸ hξ.1.le, (max_eq_right hb.le).symm ▸ hξ.2.le⟩,
        fun _ ↦ by simpa only [slope_def_field] using hsl⟩
    · exact ⟨0, ⟨by simp, by simp⟩, fun h ↦ (hb h).elim⟩
  choose ξ hξ_mem hξ_eq using hex
  have hξ_tend : Tendsto ξ (𝓝[>] 0) (𝓝 0) :=
    tendsto_of_mem_Icc ((tendsto_id (x := 𝓝 (0 : ℝ))).mono_left nhdsWithin_le_nhds)
      (Eventually.of_forall hξ_mem)
  have hξ_nn : ∀ᶠ b in 𝓝[>] (0 : ℝ), 0 ≤ ξ b := by
    filter_upwards [self_mem_nhdsWithin] with b (hb : 0 < b)
    exact (min_eq_left hb.le) ▸ (hξ_mem b).1
  have hv_tend : Tendsto (fun b ↦ betaUtility (ξ b) α) (𝓝[>] 0) (𝓝 v₀) :=
    hv₀_eq ▸ (continuousOn_betaUtility_uncurry (0, α) ⟨le_rfl, hα.le⟩).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hξ_tend.prodMk_nhds tendsto_const_nhds,
        hξ_nn.mono fun _ hb ↦ ⟨hb, hα.le⟩⟩)
  have hsl0 : betaSlope 0 v₀ = (1 - v₀ ^ 2) * (2 - v₀) := by
    have hq0 : qBeta 0 v₀ = 0 := by simp [qBeta, qOpt_def]
    simp only [betaSlope, uBeta, hq0]; field_simp [(by linarith [hv₀_Ioo.1] : 1 + v₀ ≠ 0)]; ring
  refine (hsl0 ▸ (continuousOn_betaSlope (0, v₀) ⟨le_rfl, hv₀_Ioo⟩).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hξ_tend.prodMk_nhds hv_tend,
      hξ_nn.and (hv_tend.eventually (Ioo_mem_nhds hv₀_Ioo.1 hv₀_Ioo.2))⟩)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with b (hb : 0 < b); exact hξ_eq b hb
private lemma concaveOn_sub_le {h : ℝ → ℝ} {L b : ℝ} (hc : ConcaveOn ℝ (Ici 0) h)
    (hd : HasDerivWithinAt h L (Ici 0) 0) (hb : 0 < b) : h b - h 0 ≤ L * b := by
  rw [hasDerivWithinAt_iff_tendsto_slope, Ici_zero_diff] at hd
  refine (div_le_iff₀ hb).mp (ge_of_tendsto hd (Eventually.mono (Ioo_mem_nhdsGT hb) fun u hu ↦ ?_))
  have hconc := hc.2 (le_refl (0 : ℝ)) hb.le
    (sub_nonneg.mpr (div_le_one_of_le₀ hu.2.le hb.le)) (div_nonneg hu.1.le hb.le)
    (sub_add_cancel 1 (u / b))
  simp only [smul_eq_mul, mul_zero, zero_add, div_mul_cancel₀ u hb.ne'] at hconc
  have hmul : (b - u) * h 0 + u * h b ≤ b * h u := by
    have := mul_le_mul_of_nonneg_left hconc hb.le
    rwa [mul_add, ← mul_assoc, ← mul_assoc, mul_sub, mul_one, mul_div_cancel₀ _ hb.ne'] at this
  rw [slope_def_field, sub_zero, div_le_div_iff₀ hb hu.1]
  have hid : (h u - h 0) * b - (h b - h 0) * u = b * h u - ((b - u) * h 0 + u * h b) := by ring
  linarith
private lemma search_only_global_max {c_s c_c : ℝ} (hs : 0 < c_s)
    (hc : commThreshold c_s ≤ c_c) {β α : ℝ} (hβ : 0 ≤ β) (hα : 0 ≤ α) :
    betaUtility β α - c_s * α - c_c * β ≤ optSearch c_s := by
  set α₀ := optSearchAlpha c_s; have hα₀ := optSearchAlpha_pos hs
  rcases eq_or_lt_of_le hβ with rfl | hβ_pos
  · rw [← asympPayoff_rhoOfBeta c_s c_c le_rfl α, rhoOfBeta_zero]
    exact (isMaxOn_optSearchAlpha hs c_c hα).1
  · let Φ : ℝ × ℝ → ℝ := fun p ↦ betaUtility p.1 p.2 - c_s * p.2 - c_c * p.1
    have hΦ₀ : Φ (0, α₀) = optSearch c_s := by
      dsimp [Φ]; rw [← asympPayoff_rhoOfBeta c_s c_c le_rfl α₀, rhoOfBeta_zero,
        asympPayoff_zero_optSearchAlpha hs c_c]
    let g : ℝ → ℝ := fun t ↦
      let v := Real.sqrt (1 - Real.exp (-2 * ((1 - t) * α₀ + t * α)))
      ((1 - v ^ 2) * (2 - v) - c_c) * β
    have hg_cont : Continuous g := by dsimp [g]; fun_prop
    have hg0 : g 0 = (commThreshold c_s - c_c) * β := by dsimp [g, α₀]; rw [commThreshold_def]; simp
    have hle_t : ∀ t ∈ Ioo (0 : ℝ) 1, Φ (β, α) - Φ (0, α₀) ≤ g t := fun t ht ↦ by
      set α_t := (1 - t) * α₀ + t * α
      have hα_t : 0 < α_t := by dsimp [α_t]; nlinarith [ht.1, ht.2]
      have hc2 := strictConcaveOn_betaUtility.concaveOn.2
        (show (0, α₀) ∈ Ici (0 : ℝ) ×ˢ Ici (0 : ℝ) from ⟨mem_Ici.mpr le_rfl, mem_Ici.mpr hα₀.le⟩)
        (show (β, α) ∈ Ici (0 : ℝ) ×ˢ Ici (0 : ℝ) from ⟨mem_Ici.mpr hβ, mem_Ici.mpr hα⟩)
        (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
      change (1 - t) * betaUtility 0 α₀ + t * betaUtility β α ≤
        betaUtility ((1 - t) * 0 + t * β) α_t at hc2
      rw [mul_zero, zero_add] at hc2
      have hΦ_conc : t * (Φ (β, α) - Φ (0, α₀)) ≤ Φ (t * β, α_t) - Φ (0, α₀) := by
        have hlin : (1 - t) * Φ (0, α₀) + t * Φ (β, α) - Φ (t * β, α_t) =
            (1 - t) * betaUtility 0 α₀ + t * betaUtility β α - betaUtility (t * β) α_t := by
          dsimp [Φ, α_t]; ring
        have hsub : (1 - t) * Φ (0, α₀) + t * Φ (β, α) - Φ (0, α₀) =
            t * (Φ (β, α) - Φ (0, α₀)) := by ring
        linarith
      have h0_le : Φ (0, α_t) ≤ Φ (0, α₀) := by
        rw [hΦ₀]; dsimp [Φ]; rw [← asympPayoff_rhoOfBeta c_s c_c le_rfl α_t, rhoOfBeta_zero]
        exact (isMaxOn_optSearchAlpha hs c_c hα_t.le).1
      have hc_b : ConcaveOn ℝ (Ici 0) (fun b ↦ betaUtility b α_t) :=
        ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ by
          have h := strictConcaveOn_betaUtility.concaveOn.2
            (show (x, α_t) ∈ Ici (0 : ℝ) ×ˢ Ici (0 : ℝ) from ⟨hx, mem_Ici.mpr hα_t.le⟩)
            (show (y, α_t) ∈ Ici (0 : ℝ) ×ˢ Ici (0 : ℝ) from ⟨hy, mem_Ici.mpr hα_t.le⟩) ha hb hab
          change a * betaUtility x α_t + b * betaUtility y α_t ≤
            betaUtility (a * x + b * y) (a * α_t + b * α_t) at h
          rwa [← add_mul, hab, one_mul] at h⟩
      have hb_le := concaveOn_sub_le hc_b (hasDerivWithinAt_betaUtility_zero hα_t)
        (mul_pos ht.1 hβ_pos)
      have hgt_mul : Φ (t * β, α_t) - Φ (0, α_t) ≤ t * g t := by
        dsimp [Φ, g]
        have : t * (((1 - Real.sqrt (1 - Real.exp (-2 * α_t)) ^ 2) *
            (2 - Real.sqrt (1 - Real.exp (-2 * α_t))) - c_c) * β) =
            (1 - Real.sqrt (1 - Real.exp (-2 * α_t)) ^ 2) *
            (2 - Real.sqrt (1 - Real.exp (-2 * α_t))) * (t * β) - c_c * (t * β) := by ring
        linarith
      exact le_of_mul_le_mul_left (by linarith : t * (Φ (β, α) - Φ (0, α₀)) ≤ t * g t) ht.1
    have hlim : Φ (β, α) - Φ (0, α₀) ≤ g 0 :=
      ge_of_tendsto (hg_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (Eventually.mono (Ioo_mem_nhdsGT zero_lt_one) hle_t)
    rw [hΦ₀, hg0] at hlim; dsimp [Φ] at hlim; nlinarith
/-- Exact characterization of the search-only regime: $\rho^*(c_s, c_c) = 0$ iff
$\bar c_c(c_s) \le c_c$. -/
theorem optRho_eq_zero_iff {c_s c_c : ℝ} (hs : 0 < c_s) (hc : 0 < c_c) :
    optRho c_s c_c = 0 ↔ commThreshold c_s ≤ c_c := by
  refine ⟨fun hρ0 ↦ ?_, fun hle ↦ ?_⟩
  · by_contra! hlt; set α₀ := optSearchAlpha c_s; have hα₀ := optSearchAlpha_pos hs
    have hd := (hasDerivWithinAt_betaUtility_zero hα₀).sub
      ((hasDerivAt_id' (0 : ℝ)).const_mul c_c |>.hasDerivWithinAt)
    rw [hasDerivWithinAt_iff_tendsto_slope, Ici_zero_diff] at hd
    have hpos : 0 < (1 - Real.sqrt (1 - Real.exp (-2 * α₀)) ^ 2) *
        (2 - Real.sqrt (1 - Real.exp (-2 * α₀))) - c_c * 1 := by
      rw [commThreshold_def] at hlt; dsimp only at hlt; linarith
    obtain ⟨b, hb_Ioo, hb_sl⟩ :=
      (Eventually.and (Ioo_mem_nhdsGT zero_lt_one) (hd.eventually (Ioi_mem_nhds hpos))).exists
    have hb_pos : 0 < b := hb_Ioo.1
    have hb_gt : 0 < (betaUtility b α₀ - c_c * b - (betaUtility 0 α₀ - c_c * 0)) / (b - 0) := by
      simpa only [slope_def_field, Pi.sub_apply] using mem_Ioi.mp hb_sl
    have hgain : optSearch c_s < asympPayoff c_s c_c (rhoOfBeta b) α₀ := by
      rw [← asympPayoff_zero_optSearchAlpha hs c_c, ← rhoOfBeta_zero,
        asympPayoff_rhoOfBeta c_s c_c le_rfl, asympPayoff_rhoOfBeta c_s c_c hb_pos.le]
      linarith [((div_pos_iff_of_pos_right (sub_pos.mpr hb_pos)).mp hb_gt)]
    have hopt_le : asympPayoff c_s c_c (optRho c_s c_c) (optAlpha c_s c_c) ≤ optSearch c_s := by
      rw [hρ0]; exact (isMaxOn_optSearchAlpha hs c_c (optAlpha_nonneg c_s c_c)).1
    linarith [asympPayoff_le_opt hs hc (rhoOfBeta_mem_Ico hb_pos.le) hα₀.le]
  · obtain ⟨hp_mem, hp_lt⟩ := optBetaPair_spec hs hc
    have h0_eq : betaUtility 0 (optSearchAlpha c_s) - c_s * optSearchAlpha c_s - c_c * 0 =
        optSearch c_s := by
      rw [← asympPayoff_rhoOfBeta c_s c_c le_rfl, rhoOfBeta_zero,
        asympPayoff_zero_optSearchAlpha hs c_c]
    have hp_eq : optBetaPair c_s c_c = (0, optSearchAlpha c_s) := by
      by_contra hne
      linarith [hp_lt (0, optSearchAlpha c_s) ⟨le_rfl, (optSearchAlpha_pos hs).le⟩ (Ne.symm hne),
        search_only_global_max hs hle hp_mem.1 hp_mem.2]
    simp [optRho, hp_eq]
/-- In the search-only regime $\bar c_c(c_s) \le c_c$, the optimal policy and payoff coincide
with pure brute-force search. -/
theorem optAlpha_eq_optSearchAlpha_of_le {c_s c_c : ℝ} (hs : 0 < c_s)
    (hle : commThreshold c_s ≤ c_c) :
    optAlpha c_s c_c = optSearchAlpha c_s ∧ optJoint c_s c_c = optSearch c_s := by
  have hc : 0 < c_c := (commThreshold_pos hs).trans_le hle
  have hρ0 := (optRho_eq_zero_iff hs hc).mpr hle
  have hjoint : optJoint c_s c_c = optSearch c_s := le_antisymm
    (by rw [← asympPayoff_optRho_optAlpha hs hc, hρ0]
        exact (isMaxOn_optSearchAlpha hs c_c (optAlpha_nonneg c_s c_c)).1)
    (by rw [← asympPayoff_optRho_optAlpha hs hc, ← asympPayoff_zero_optSearchAlpha hs c_c]
        exact asympPayoff_le_opt hs hc ⟨le_rfl, zero_lt_one⟩ (optSearchAlpha_pos hs).le)
  exact ⟨((isMaxOn_optSearchAlpha hs c_c (optAlpha_nonneg c_s c_c)).2).mp
    (by rw [← hρ0, asympPayoff_optRho_optAlpha hs hc, hjoint]), hjoint⟩
/-- For $c_c > 0$, `optCommRho c_c` lies in $[0, 1)$. -/
theorem optCommRho_mem_Ico {c_c : ℝ} (hc : 0 < c_c) : optCommRho c_c ∈ Ico 0 1 := by
  rw [optCommRho_def]; dsimp only; split_ifs with hlt
  · exact ⟨Real.sqrt_nonneg _,
      (Real.sqrt_lt_sqrt (by linarith) (by linarith)).trans_eq Real.sqrt_one⟩
  · exact ⟨le_rfl, zero_lt_one⟩
/-- At $\rho = \rho^*(c_c)$ and $\alpha = 0$, `asympPayoff` equals `optComm c_c`. -/
theorem asympPayoff_optCommRho_zero (c_s : ℝ) {c_c : ℝ} (hc : 0 < c_c) :
    asympPayoff c_s c_c (optCommRho c_c) 0 = optComm c_c := by
  rw [asympPayoff_apply, asympUtility_zero_right (optCommRho_mem_Ico hc), mul_zero, sub_zero,
    optCommRho_def, optComm_def]; dsimp only
  by_cases hlt : c_c < 2
  · have hcc : 0 < c_c ∧ c_c < 2 := ⟨hc, hlt⟩
    simp only [hlt, hcc, and_self, ↓reduceIte]
    rw [Real.sq_sqrt (by linarith), show 1 - (1 - c_c / 2) = c_c / 2 by ring,
      show 2 * Real.exp 1 / c_c = Real.exp 1 / (c_c / 2) by field_simp,
      Real.log_div (Real.exp_pos 1).ne' (by positivity), Real.log_exp]; ring
  · simp [hc, hlt]
/-- `optCommRho c_c` uniquely maximizes pure-communication payoff over $\rho \in [0, 1)$. -/
theorem isMaxOn_optCommRho (c_s : ℝ) {c_c : ℝ} (hc : 0 < c_c) {ρ : ℝ} (hρ : ρ ∈ Ico 0 1) :
    asympPayoff c_s c_c ρ 0 ≤ optComm c_c ∧
      (asympPayoff c_s c_c ρ 0 = optComm c_c ↔ ρ = optCommRho c_c) := by
  let u := 1 - ρ ^ 2; have hu : 0 < u := by dsimp [u]; nlinarith [hρ.1, hρ.2]
  have hpay : asympPayoff c_s c_c ρ 0 = 1 - u + (c_c / 2) * Real.log u := by
    rw [asympPayoff_apply, asympUtility_zero_right hρ]; dsimp [u]; ring
  by_cases hlt : c_c < 2
  · let u₀ := c_c / 2; have hu₀ : 0 < u₀ := by dsimp [u₀]; positivity
    have hopt : optComm c_c = 1 - u₀ + u₀ * Real.log u₀ := by
      rw [← asympPayoff_optCommRho_zero c_s hc, asympPayoff_apply,
        asympUtility_zero_right (optCommRho_mem_Ico hc), optCommRho_def]; dsimp only
      simp only [hlt, ↓reduceIte]; rw [Real.sq_sqrt (by linarith)]; dsimp [u₀]; ring
    have hdiff : asympPayoff c_s c_c ρ 0 - optComm c_c =
        -(u - u₀) + u₀ * Real.log (u / u₀) := by rw [hpay, hopt, Real.log_div hu.ne' hu₀.ne']; ring
    have hub := Real.log_le_sub_one_of_pos (div_pos hu hu₀)
    have hlin : -(u - u₀) + u₀ * (u / u₀ - 1) = 0 := by field_simp [hu₀.ne']; ring
    refine ⟨by linarith [mul_le_mul_of_nonneg_left hub hu₀.le],
      ⟨fun heq ↦ ?_, fun h ↦ h ▸ asympPayoff_optCommRho_zero c_s hc⟩⟩
    have hu_eq : u = u₀ := by
      by_contra hne
      have hlog_ne : Real.log (u / u₀) ≠ 0 := fun h0 ↦ hne <| by
        have := congrArg Real.exp h0
        rwa [Real.exp_log (div_pos hu hu₀), Real.exp_zero, div_eq_one_iff_eq hu₀.ne'] at this
      have hstrict := Real.add_one_lt_exp hlog_ne
      rw [Real.exp_log (div_pos hu hu₀)] at hstrict
      linarith [mul_lt_mul_of_pos_left (show Real.log (u / u₀) < u / u₀ - 1 by linarith) hu₀]
    rw [optCommRho_def]; dsimp only; simp only [hlt, ↓reduceIte]
    rw [← show ρ ^ 2 = 1 - c_c / 2 by dsimp [u, u₀] at hu_eq; linarith, Real.sqrt_sq hρ.1]
  · have hopt0 : optComm c_c = 0 := by rw [optComm_def]; simp [hlt]
    have hrho0 : optCommRho c_c = 0 := by rw [optCommRho_def]; simp [hlt]
    rw [hopt0, hrho0, hpay]
    refine ⟨?_, ⟨fun heq ↦ ?_, fun h ↦ by simp [u, h]⟩⟩
    · have hlog_np := Real.log_nonpos hu.le (by dsimp [u]; nlinarith [sq_nonneg ρ])
      have hcc_log : (c_c / 2) * Real.log u ≤ Real.log u := by nlinarith
      linarith [Real.log_le_sub_one_of_pos hu]
    · by_contra hne
      have hlog_neg := Real.log_neg hu (show u < 1 by dsimp [u]; nlinarith [sq_pos_of_ne_zero hne])
      have hstrict := Real.add_one_lt_exp hlog_neg.ne; rw [Real.exp_log hu] at hstrict
      linarith [show (c_c / 2) * Real.log u ≤ Real.log u by nlinarith]
/-- In the hybrid regime $0 < c_c < \bar c_c(c_s)$, both optimal controls are strictly positive
and joint optimization strictly outperforms both pure policies. -/
theorem hybrid_regime_strict {c_s c_c : ℝ} (hs : 0 < c_s) (hc : 0 < c_c)
    (hlt : c_c < commThreshold c_s) :
    0 < optRho c_s c_c ∧ 0 < optAlpha c_s c_c ∧
      max (optSearch c_s) (optComm c_c) < optJoint c_s c_c := by
  have hρ_ne : optRho c_s c_c ≠ 0 := fun h0 ↦ hlt.not_ge ((optRho_eq_zero_iff hs hc).mp h0)
  have hα_pos := optAlpha_pos hs hc
  refine ⟨lt_of_le_of_ne (optRho_mem_Ico hs hc).1 hρ_ne.symm, hα_pos, max_lt ?_ ?_⟩
  · rw [← asympPayoff_zero_optSearchAlpha hs c_c]
    exact asympPayoff_lt_optJoint_of_ne hs hc ⟨le_rfl, zero_lt_one⟩ (optSearchAlpha_pos hs).le
      fun h ↦ hρ_ne (congrArg Prod.fst h).symm
  · rw [← asympPayoff_optCommRho_zero c_s hc]
    exact asympPayoff_lt_optJoint_of_ne hs hc (optCommRho_mem_Ico hc) le_rfl
      fun h ↦ hα_pos.ne' (congrArg Prod.snd h).symm
/-- Joint message precision never exceeds pure-communication precision:
$\rho^*(c_s, c_c) \le \rho^*(c_c)$ for all $c_s, c_c > 0$. -/
theorem optRho_le_optCommRho {c_s c_c : ℝ} (hs : 0 < c_s) (hc : 0 < c_c) :
    optRho c_s c_c ≤ optCommRho c_c := by
  by_contra! hgt; have hα_pos := optAlpha_pos hs hc
  have hsub := betaUtility_strict_submodular (betaOfRho_nonneg (optCommRho_mem_Ico hc))
    (strictMonoOn_betaOfRho (optCommRho_mem_Ico hc) (optRho_mem_Ico hs hc) hgt) le_rfl hα_pos
  have h1 := asympPayoff_le_opt hs hc (optCommRho_mem_Ico hc) hα_pos.le
  rw [asympPayoff_eq_betaUtility c_s c_c (optCommRho_mem_Ico hc),
    asympPayoff_eq_betaUtility c_s c_c (optRho_mem_Ico hs hc)] at h1
  have h2 := (isMaxOn_optCommRho c_s hc (optRho_mem_Ico hs hc)).1
  rw [← asympPayoff_optCommRho_zero c_s hc,
    asympPayoff_eq_betaUtility c_s c_c (optRho_mem_Ico hs hc),
    asympPayoff_eq_betaUtility c_s c_c (optCommRho_mem_Ico hc)] at h2
  linarith
/-- As search cost $c_s \to \infty$, `optRho c_s c_c` converges to `optCommRho c_c`. -/
theorem tendsto_optRho_optCommRho {c_c : ℝ} (hc : 0 < c_c) :
    Tendsto (fun c_s ↦ optRho c_s c_c) atTop (𝓝 (optCommRho c_c)) := by
  let r : ℝ → ℝ := fun s ↦ optRho (max s 1) c_c
  have hs_pos : ∀ s : ℝ, 0 < max s 1 := fun s ↦ lt_of_lt_of_le zero_lt_one (le_max_right s 1)
  have hr_mono : Monotone r := fun s₁ s₂ hle ↦
    monotoneOn_optRho_left hc (hs_pos s₁) (hs_pos s₂) (max_le_max_right 1 hle)
  have hr_ub : ∀ s, r s ≤ optCommRho c_c := fun s ↦ optRho_le_optCommRho (hs_pos s) hc
  have hbdd : BddAbove (range r) := ⟨optCommRho c_c, by rintro _ ⟨s, rfl⟩; exact hr_ub s⟩
  set L := ⨆ s, r s
  have hL_tend : Tendsto r atTop (𝓝 L) := tendsto_atTop_ciSup hr_mono hbdd
  have hL_mem : L ∈ Ico 0 1 := ⟨(optRho_mem_Ico (hs_pos 1) hc).1.trans (le_ciSup hbdd 1),
    (ciSup_le hr_ub).trans_lt (optCommRho_mem_Ico hc).2⟩
  have h1L : 0 < 1 - L ^ 2 := by nlinarith [hL_mem.1, hL_mem.2]
  have hlim_rhs : Tendsto (fun s : ℝ ↦ r s ^ 2 + (1 / 2 : ℝ) * c_c * Real.log (1 - r s ^ 2) +
      Real.sqrt (2 / max s 1)) atTop (𝓝 (asympPayoff 1 c_c L 0)) := by
    have hlog := (Real.continuousAt_log h1L.ne').tendsto.comp
      (tendsto_const_nhds.sub (hL_tend.pow 2))
    have hsqrt0 : Tendsto (fun s : ℝ ↦ Real.sqrt (2 / max s 1)) atTop (𝓝 0) := by
      rw [← Real.sqrt_zero]; exact Real.continuous_sqrt.continuousAt.tendsto.comp
        (tendsto_const_nhds.div_atTop (tendsto_atTop_mono (fun s ↦ le_max_left s 1) tendsto_id))
    simpa only [asympPayoff_apply, asympUtility_zero_right hL_mem, mul_zero, sub_zero,
      add_zero, Function.comp_apply] using
      ((hL_tend.pow 2).add (hlog.const_mul ((1 / 2 : ℝ) * c_c))).add hsqrt0
  have hge : optComm c_c ≤ asympPayoff 1 c_c L 0 := by
    refine ge_of_tendsto hlim_rhs (Eventually.of_forall fun s ↦ ?_)
    set s' := max s 1; have hs' := hs_pos s
    have h0 : 0 ≤ asympPayoff s' c_c (r s) (optAlpha s' c_c) := by
      rw [asympPayoff_optRho_optAlpha hs' hc]; exact (optJoint_pos hs' hc).le
    have hα_ub := (asympPayoff_nonneg_imp_mem_box hs' hc (optRho_mem_Ico hs' hc)
      (optAlpha_nonneg s' c_c) h0).2
    have hhold := (asympUtility_holder (optRho_mem_Ico hs' hc) le_rfl (optAlpha_nonneg s' c_c)).2
    rw [asympUtility_zero_right (optRho_mem_Ico hs' hc), sub_zero] at hhold
    have hsqrt_le : Real.sqrt (2 * optAlpha s' c_c) ≤ Real.sqrt (2 / s') :=
      Real.sqrt_le_sqrt (by dsimp [s'] at hα_ub ⊢; rw [div_eq_mul_inv] at hα_ub ⊢; linarith)
    have hopt_ge : optComm c_c ≤ asympPayoff s' c_c (r s) (optAlpha s' c_c) := by
      rw [← asympPayoff_optCommRho_zero s' hc]
      exact asympPayoff_le_opt hs' hc (optCommRho_mem_Ico hc) le_rfl
    have hcs_nn := mul_nonneg hs'.le (optAlpha_nonneg s' c_c)
    rw [asympPayoff_apply] at hopt_ge; linarith
  have hL_eq := ((isMaxOn_optCommRho 1 hc hL_mem).2).mp
    (le_antisymm (isMaxOn_optCommRho 1 hc hL_mem).1 hge)
  rw [← hL_eq]; refine hL_tend.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs; simp [r, max_eq_left hs]
end Papers.arxiv_2605_23944
end
end
