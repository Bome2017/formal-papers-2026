module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yao Lu, Dengdong Fan, Shixun Zhang,
   Yonghong Tian, "PowerStep: Memory-Efficient Adaptive Optimization via $\ell_p$-Norm Steepest
   Descent", arXiv:2605.10335 (v2), https://arxiv.org/abs/2605.10335v2. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.FirstOrder.HolderSmoothness
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Notation
public import Papers.arxiv_2605_10335.SignedPower
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Regularity Assumptions, Dual-Norm Conversions, and Stochastic PowerStep Process

Formalizes Algorithm 1's weight decay equivalence, Assumptions 1–2
(`theory_main.tex`), Euclidean conversions, and the unregularized PowerStep process ($\lambda =
0$, `proofs.tex`) for `arXiv:2605.10335v2`.

## Formalization Notes
None.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators InnerProductSpace ENNReal

namespace Papers.arxiv_2605_10335

/-! ### Section 1: Algorithm 1 Equivalence -/

/-- Algorithm 1 (`main.tex`): decoupled weight decay scales $\bm{\theta}_{t-1}$
by $(1 - \eta \lambda)$ before subtracting the scaled signed-power update. -/
theorem powerStepStep_fst_eq_decoupled_wd {d : ℕ} (γ β lam η : ℝ)
    (state : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    (grad : EuclideanSpace ℝ (Fin d)) : (powerStepStep γ β lam η state grad).1 =
      (1 - η * lam) • state.1 - η • signedPower β (γ • state.2 + grad) := by
  ext i; simp [powerStepStep_fst]; ring

/-! ### Section 2: Objective Regularity Assumptions -/

/-- Euclidean $L$-smoothness: $f$ has $L$-Lipschitz Euclidean gradient `gradF` ($L > 0$). -/
def IsLSmooth {d : ℕ} (L : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  0 < L ∧ TauCeti.HasLipschitzGrad L f gradF
theorem isLSmooth_def {d : ℕ} (L : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    IsLSmooth L f gradF = (0 < L ∧ TauCeti.HasLipschitzGrad L f gradF) := by rfl
@[simp, grind =] theorem isLSmooth_iff {d : ℕ} {L : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} :
    IsLSmooth L f gradF ↔ 0 < L ∧ TauCeti.HasLipschitzGrad L f gradF := by rfl
namespace IsLSmooth
variable {d : ℕ} {L : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
  {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
theorem pos (h : IsLSmooth L f gradF) : 0 < L := h.1
theorem hasLipschitzGrad (h : IsLSmooth L f gradF) : TauCeti.HasLipschitzGrad L f gradF := h.2
theorem hasFDerivAt (h : IsLSmooth L f gradF) (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt f (innerSL ℝ (gradF x)) x := h.2.hasFDerivAt x
theorem lipschitz (h : IsLSmooth L f gradF) (x y : EuclideanSpace ℝ (Fin d)) :
    ‖gradF x - gradF y‖ ≤ L * ‖x - y‖ := h.2.lipschitz x y
theorem continuous (h : IsLSmooth L f gradF) : Continuous f := h.2.continuous
theorem continuous_grad (h : IsLSmooth L f gradF) : Continuous gradF := h.2.continuous_grad
theorem descent_bound (h : IsLSmooth L f gradF) (x y : EuclideanSpace ℝ (Fin d)) :
    f y ≤ f x + ⟪gradF x, y - x⟫_ℝ + L / 2 * ‖y - x‖ ^ 2 :=
  h.2.apply_le_add_inner_add_div_norm_sq x y
end IsLSmooth
/-- Assumption 1 (Bounded Below): $f^* \le f(\boldsymbol{\theta})$ everywhere. -/
def IsBoundedBelow {d : ℕ} (fStar : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ θ : EuclideanSpace ℝ (Fin d), fStar ≤ f θ
theorem isBoundedBelow_def {d : ℕ} (fStar : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsBoundedBelow fStar f = (∀ θ : EuclideanSpace ℝ (Fin d), fStar ≤ f θ) := by rfl
@[simp, grind =] theorem isBoundedBelow_iff {d : ℕ} {fStar : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsBoundedBelow fStar f ↔ ∀ θ : EuclideanSpace ℝ (Fin d), fStar ≤ f θ := by rfl
theorem IsBoundedBelow.le {d : ℕ} {fStar : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (h : IsBoundedBelow fStar f) (θ : EuclideanSpace ℝ (Fin d)) : fStar ≤ f θ := h θ
/-- Euclidean bounded gradient: $\|\nabla f(\boldsymbol{\theta})\|_2 \le G$ ($G > 0$). -/
def HasBoundedGradient {d : ℕ} (G : ℝ)
    (gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  0 < G ∧ ∀ θ : EuclideanSpace ℝ (Fin d), ‖gradF θ‖ ≤ G
theorem hasBoundedGradient_def {d : ℕ} (G : ℝ)
    (gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    HasBoundedGradient G gradF = (0 < G ∧ ∀ θ, ‖gradF θ‖ ≤ G) := by rfl
@[simp, grind =] theorem hasBoundedGradient_iff {d : ℕ} {G : ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} :
    HasBoundedGradient G gradF ↔ 0 < G ∧ ∀ θ, ‖gradF θ‖ ≤ G := by rfl
namespace HasBoundedGradient
variable {d : ℕ} {G β : ℝ} {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
theorem pos (h : HasBoundedGradient G gradF) : 0 < G := h.1
theorem norm_le (h : HasBoundedGradient G gradF) (θ : EuclideanSpace ℝ (Fin d)) :
    ‖gradF θ‖ ≤ G := h.2 θ
theorem lpNorm_one_add_beta_le (h : HasBoundedGradient G gradF) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (θ : EuclideanSpace ℝ (Fin d)) : Convex.lpNorm (ENNReal.ofReal (1 + β)) (gradF θ) ≤
      (d : ℝ) ^ ((1 - β) / (2 * (1 + β))) * G :=
  (lpNorm_one_add_beta_le_dim_rpow_mul_norm hβ0 hβ1 (gradF θ)).trans
    (mul_le_mul_of_nonneg_left (h.norm_le θ) (Real.rpow_nonneg (Nat.cast_nonneg d) _))
end HasBoundedGradient
/-- Assumption 1 (Dual-Pair Smoothness, `theory_main.tex`). -/
def IsDualSmooth {d : ℕ} (β L_p : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  0 < L_p ∧ (∀ x, HasFDerivAt f (innerSL ℝ (gradF x)) x) ∧ ∀ x y,
    Convex.lpNorm (ENNReal.ofReal (1 + β)) (gradF x - gradF y) ≤
      L_p * Convex.lpNorm (ENNReal.ofReal (dualExp β)) (x - y)
theorem isDualSmooth_def {d : ℕ} (β L_p : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    IsDualSmooth β L_p f gradF = (0 < L_p ∧ (∀ x, HasFDerivAt f (innerSL ℝ (gradF x)) x) ∧
      ∀ x y, Convex.lpNorm (ENNReal.ofReal (1 + β)) (gradF x - gradF y) ≤
        L_p * Convex.lpNorm (ENNReal.ofReal (dualExp β)) (x - y)) := by rfl
@[simp, grind =] theorem isDualSmooth_iff {d : ℕ} {β L_p : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} :
    IsDualSmooth β L_p f gradF ↔ 0 < L_p ∧ (∀ x, HasFDerivAt f (innerSL ℝ (gradF x)) x) ∧
      ∀ x y, Convex.lpNorm (ENNReal.ofReal (1 + β)) (gradF x - gradF y) ≤
        L_p * Convex.lpNorm (ENNReal.ofReal (dualExp β)) (x - y) := by rfl
namespace IsDualSmooth
variable {d : ℕ} {β L_p : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
  {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
theorem pos (h : IsDualSmooth β L_p f gradF) : 0 < L_p := h.1
theorem hasFDerivAt (h : IsDualSmooth β L_p f gradF) (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt f (innerSL ℝ (gradF x)) x := h.2.1 x
theorem dual_lipschitz (h : IsDualSmooth β L_p f gradF) (x y : EuclideanSpace ℝ (Fin d)) :
    Convex.lpNorm (ENNReal.ofReal (1 + β)) (gradF x - gradF y) ≤
      L_p * Convex.lpNorm (ENNReal.ofReal (dualExp β)) (x - y) := h.2.2 x y
theorem isLSmooth (h : IsDualSmooth β L_p f gradF) (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    IsLSmooth L_p f gradF :=
  ⟨h.pos, h.pos.le, h.hasFDerivAt, fun x y ↦ (norm_le_lpNorm_one_add_beta hβ0 hβ1 _).trans
    ((h.dual_lipschitz x y).trans (mul_le_mul_of_nonneg_left
      (by rw [dualExp_def]; exact lpNorm_dual_le_norm hβ0 hβ1 _) h.pos.le))⟩
theorem continuous (h : IsDualSmooth β L_p f gradF) (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    Continuous f := (h.isLSmooth hβ0 hβ1).continuous
theorem continuous_grad (h : IsDualSmooth β L_p f gradF) (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    Continuous gradF := (h.isLSmooth hβ0 hβ1).continuous_grad
/-- Dual-norm quadratic descent lemma (`proofs.tex` line 138). -/
theorem descent_bound (h : IsDualSmooth β L_p f gradF) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (x y : EuclideanSpace ℝ (Fin d)) : f y ≤ f x + ⟪gradF x, y - x⟫_ℝ +
      L_p / 2 * Convex.lpNorm (ENNReal.ofReal (dualExp β)) (y - x) ^ 2 := by
  have hg := Optimization.HasHolderGradOn.of_hasLipschitzGrad (X := Set.univ)
    (h.isLSmooth hβ0 hβ1).hasLipschitzGrad
  have hmono : (∫ t in (0 : ℝ)..1, ⟪gradF (x + t • (y - x)) - gradF x, y - x⟫_ℝ) ≤ ∫ t in
      (0 : ℝ)..1, t * (L_p * Convex.lpNorm (ENNReal.ofReal (dualExp β)) (y - x) ^ 2) := by
    refine intervalIntegral.integral_mono_on zero_le_one (hg.intervalIntegrable_inner_grad_sub
      convex_univ (Set.mem_univ x) (Set.mem_univ y)) ((continuous_id.mul
        continuous_const).intervalIntegrable 0 1) fun t ht ↦ ?_
    have hdl := h.dual_lipschitz (x + t • (y - x)) x
    rw [add_sub_cancel_left, Convex.lpNorm_smul (ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal
      (by linarith [two_le_dualExp hβ0 hβ1])), abs_of_nonneg ht.1] at hdl
    exact (le_abs_self _).trans ((Convex.abs_inner_le_lpNorm_mul (hpq :=
      ennreal_holderConjugate_one_add_dualExp hβ0) _ _).trans ((mul_le_mul_of_nonneg_right hdl
        (Convex.lpNorm_nonneg _ _)).trans_eq (by ring)))
  have hid1 := (intervalIntegral.integral_add (μ := volume) (f := fun t : ℝ ↦ t)
    (g := fun t : ℝ ↦ 1 - t) (continuous_id.intervalIntegrable 0 1)
    ((continuous_const.sub continuous_id).intervalIntegrable 0 1)).symm
  have hid2 := intervalIntegral.integral_comp_sub_left (f := id) (a := (0 : ℝ)) (b := 1) 1
  simp only [add_sub_cancel, intervalIntegral.integral_const, sub_zero, sub_self, smul_eq_mul,
    mul_one, id_eq] at hid1 hid2
  rw [hg.integral_inner_grad_sub convex_univ (Set.mem_univ x) (Set.mem_univ y),
    intervalIntegral.integral_mul_const, show (∫ t in (0 : ℝ)..1, t) = 1 / 2 by linarith] at hmono
  linarith
end IsDualSmooth
/-- Assumption 1 (Native Bounded Gradient, `theory_main.tex`). -/
def HasBoundedDualGrad {d : ℕ} (β G : ℝ)
    (gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  0 < G ∧ ∀ θ : EuclideanSpace ℝ (Fin d), Convex.lpNorm (ENNReal.ofReal (1 + β)) (gradF θ) ≤ G
theorem hasBoundedDualGrad_def {d : ℕ} (β G : ℝ)
    (gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : HasBoundedDualGrad β G gradF =
      (0 < G ∧ ∀ θ, Convex.lpNorm (ENNReal.ofReal (1 + β)) (gradF θ) ≤ G) := by rfl
@[simp, grind =] theorem hasBoundedDualGrad_iff {d : ℕ} {β G : ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} : HasBoundedDualGrad β G gradF ↔
      0 < G ∧ ∀ θ, Convex.lpNorm (ENNReal.ofReal (1 + β)) (gradF θ) ≤ G := by rfl
namespace HasBoundedDualGrad
variable {d : ℕ} {β G : ℝ} {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
theorem pos (h : HasBoundedDualGrad β G gradF) : 0 < G := h.1
theorem lpNorm_le (h : HasBoundedDualGrad β G gradF) (θ : EuclideanSpace ℝ (Fin d)) :
    Convex.lpNorm (ENNReal.ofReal (1 + β)) (gradF θ) ≤ G := h.2 θ
theorem norm_le (h : HasBoundedDualGrad β G gradF) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (θ : EuclideanSpace ℝ (Fin d)) : ‖gradF θ‖ ≤ G :=
  (norm_le_lpNorm_one_add_beta hβ0 hβ1 (gradF θ)).trans (h.lpNorm_le θ)
end HasBoundedDualGrad
/-- Euclidean-to-native smoothness conversion. -/
theorem isDualSmooth_of_isLSmooth {d : ℕ} (hd : 1 ≤ d) {β L₂ : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (h : IsLSmooth L₂ f gradF) : IsDualSmooth β ((d : ℝ) ^ ((1 - β) / (1 + β)) * L₂) f gradF := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  refine ⟨mul_pos (Real.rpow_pos_of_pos hd_pos _) h.pos, h.hasFDerivAt, fun x y ↦ ((
    lpNorm_one_add_beta_le_dim_rpow_mul_norm hβ0 hβ1 _).trans (mul_le_mul_of_nonneg_left
      ((h.lipschitz x y).trans (mul_le_mul_of_nonneg_left (norm_le_dim_rpow_mul_lpNorm_dual hβ0 hβ1
        (x - y)) h.pos.le)) (Real.rpow_nonneg hd_pos.le _))).trans_eq ?_⟩
  rw [← mul_assoc _ L₂, ← mul_assoc _ ((d : ℝ) ^ _), mul_right_comm _ L₂, ← Real.rpow_add hd_pos,
    show (1 - β) / (2 * (1 + β)) + (1 / 2 - 1 / dualExp β) = (1 - β) / (1 + β) by
      rw [dualExp_def]; field_simp [hβ0.ne', (by linarith : (0 : ℝ) < 1 + β).ne']; ring]
/-- Euclidean-to-native bounded gradient conversion. -/
theorem hasBoundedDualGrad_of_hasBoundedGradient {d : ℕ} (hd : 1 ≤ d) {β G₂ : ℝ} (hβ0 : 0 < β)
    (hβ1 : β ≤ 1) {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (h : HasBoundedGradient G₂ gradF) :
    HasBoundedDualGrad β ((d : ℝ) ^ (1 / (1 + β) - 1 / 2) * G₂) gradF :=
  ⟨mul_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _) h.pos, fun θ ↦ by
    rw [show 1 / (1 + β) - 1 / 2 = (1 - β) / (2 * (1 + β)) by
      field_simp [(by linarith : (0 : ℝ) < 1 + β).ne']; ring]
    exact h.lpNorm_one_add_beta_le hβ0 hβ1 θ⟩

/-! ### Section 3: Stochastic PowerStep Process, Buffer Decomposition, and Assumption 2 -/

section Process
variable {Ω : Type*} {d : ℕ} (γ β : ℝ) (eta : ℕ → ℝ)
  (gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
  (grad : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (theta0 : EuclideanSpace ℝ (Fin d))
/-- Stochastic parameter iterate $\theta_t$ of PowerStep. -/
noncomputable def stochTheta (t : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  (powerStepRollout γ β 0 eta (fun s ↦ grad s ω) theta0 t).1
theorem stochTheta_def (t : ℕ) (ω : Ω) : stochTheta γ β eta grad theta0 t ω =
    (powerStepRollout γ β 0 eta (fun s ↦ grad s ω) theta0 t).1 := by rfl
@[simp, grind =] theorem stochTheta_zero (ω : Ω) :
    stochTheta γ β eta grad theta0 0 ω = theta0 := by simp [stochTheta]
/-- Stochastic momentum buffer $m_t$ of PowerStep. -/
noncomputable def stochMomentum (t : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  (powerStepRollout γ β 0 eta (fun s ↦ grad s ω) theta0 t).2
theorem stochMomentum_def (t : ℕ) (ω : Ω) : stochMomentum γ β eta grad theta0 t ω =
    (powerStepRollout γ β 0 eta (fun s ↦ grad s ω) theta0 t).2 := by rfl
@[simp, grind =] theorem stochMomentum_zero (ω : Ω) :
    stochMomentum γ β eta grad theta0 0 ω = 0 := by simp [stochMomentum]
@[simp, grind =] theorem stochMomentum_succ (t : ℕ) (ω : Ω) :
    stochMomentum γ β eta grad theta0 (t + 1) ω =
      γ • stochMomentum γ β eta grad theta0 t ω + grad (t + 1) ω := by simp [stochMomentum]
theorem stochTheta_succ (t : ℕ) (ω : Ω) : stochTheta γ β eta grad theta0 (t + 1) ω =
    stochTheta γ β eta grad theta0 t ω -
      eta (t + 1) • signedPower β (stochMomentum γ β eta grad theta0 (t + 1) ω) := by
  simp [stochTheta, stochMomentum]
theorem stochMomentum_unroll (t : ℕ) (ω : Ω) : stochMomentum γ β eta grad theta0 t ω =
    ∑ k ∈ Finset.range t, (γ ^ k) • grad (t - k) ω :=
  powerStepRollout_momentum_unroll γ β 0 eta (fun s ↦ grad s ω) theta0 t
/-- Stochastic gradient noise $\xi_t = \tilde{g}_t - \nabla f(\theta_{t-1})$. -/
noncomputable def gradNoise (t : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  grad t ω - gradF (stochTheta γ β eta grad theta0 (t - 1) ω)
theorem gradNoise_def (t : ℕ) (ω : Ω) : gradNoise γ β eta gradF grad theta0 t ω =
    grad t ω - gradF (stochTheta γ β eta grad theta0 (t - 1) ω) := by rfl
theorem grad_eq_gradF_add_gradNoise (t : ℕ) (ω : Ω) : grad t ω =
    gradF (stochTheta γ β eta grad theta0 (t - 1) ω) +
      gradNoise γ β eta gradF grad theta0 t ω := by rw [gradNoise, add_sub_cancel]
/-- Accumulated deterministic gradient signal $\bar{\mathbf{G}}_t$ in the momentum buffer. -/
noncomputable def signalTerm (t : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  ∑ k ∈ Finset.range t, (γ ^ k) • gradF (stochTheta γ β eta grad theta0 (t - k - 1) ω)
theorem signalTerm_def (t : ℕ) (ω : Ω) : signalTerm γ β eta gradF grad theta0 t ω =
    ∑ k ∈ Finset.range t, (γ ^ k) • gradF (stochTheta γ β eta grad theta0 (t - k - 1) ω) := by rfl
/-- Accumulated stochastic gradient noise $\bar{\boldsymbol{\xi}}_t$ in the momentum buffer. -/
noncomputable def noiseTerm (t : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  ∑ k ∈ Finset.range t, (γ ^ k) • gradNoise γ β eta gradF grad theta0 (t - k) ω
theorem noiseTerm_def (t : ℕ) (ω : Ω) : noiseTerm γ β eta gradF grad theta0 t ω =
    ∑ k ∈ Finset.range t, (γ ^ k) • gradNoise γ β eta gradF grad theta0 (t - k) ω := by rfl
/-- Buffer decomposition. -/
theorem stochMomentum_eq_signal_add_noise (t : ℕ) (ω : Ω) :
    stochMomentum γ β eta grad theta0 t ω =
      signalTerm γ β eta gradF grad theta0 t ω + noiseTerm γ β eta gradF grad theta0 t ω := by
  rw [stochMomentum_unroll, signalTerm, noiseTerm, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [← smul_add, ← grad_eq_gradF_add_gradNoise]
/-- Alignment drift residual $\mathbf{r}_t = \bar{\mathbf{g}}_t - (1 - \gamma)
\bar{\mathbf{G}}_t$. -/
noncomputable def driftTerm (t : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  gradF (stochTheta γ β eta grad theta0 (t - 1) ω) -
    (1 - γ) • signalTerm γ β eta gradF grad theta0 t ω
theorem driftTerm_def (t : ℕ) (ω : Ω) : driftTerm γ β eta gradF grad theta0 t ω =
    gradF (stochTheta γ β eta grad theta0 (t - 1) ω) -
      (1 - γ) • signalTerm γ β eta gradF grad theta0 t ω := by rfl
/-- Drift expansion for $t \ge 1$. -/
theorem driftTerm_eq_pow_add_sum {t : ℕ} (ht : 1 ≤ t) (ω : Ω) :
    driftTerm γ β eta gradF grad theta0 t ω =
      (γ ^ t) • gradF (stochTheta γ β eta grad theta0 (t - 1) ω) +
        (1 - γ) • ∑ k ∈ Finset.Ico 1 t, (γ ^ k) •
          (gradF (stochTheta γ β eta grad theta0 (t - 1) ω) -
            gradF (stochTheta γ β eta grad theta0 (t - k - 1) ω)) := by
  let gbar := fun s ↦ gradF (stochTheta γ β eta grad theta0 (s - 1) ω)
  have hsum : (1 - γ) * (1 + ∑ k ∈ Finset.Ico 1 t, γ ^ k) = 1 - γ ^ t := by
    rw [← pow_zero γ, ← Finset.sum_eq_sum_Ico_succ_bot ht, Nat.Ico_zero_eq_range, mul_comm]
    exact geom_sum_mul_neg γ t
  have hsplit : signalTerm γ β eta gradF grad theta0 t ω =
      gbar t + ∑ k ∈ Finset.Ico 1 t, (γ ^ k) • gbar (t - k) := by
    rw [signalTerm, ← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot ht]; simp [gbar]
  rw [driftTerm, hsplit]; simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, smul_add]
  change gbar t - ((1 - γ) • gbar t +
    (1 - γ) • ∑ k ∈ Finset.Ico 1 t, γ ^ k • gbar (t - k)) = _
  rw [show (1 - γ) • ((∑ k ∈ Finset.Ico 1 t, γ ^ k) • gbar t) = (γ - γ ^ t) • gbar t by
    rw [smul_smul]; congr 1; linarith]
  ext i; simp [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply]; ring
end Process
private theorem driftTerm_lpNorm_le_const {Ω : Type*} {d : ℕ} {γ β G : ℝ} {eta : ℕ → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {grad : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {theta0 : EuclideanSpace ℝ (Fin d)}
    (hβ0 : 0 < β) (hG : HasBoundedDualGrad β G gradF) (t : ℕ) (ω : Ω) :
    Convex.lpNorm (ENNReal.ofReal (1 + β)) (driftTerm γ β eta gradF grad theta0 t ω) ≤
      (1 + |1 - γ| * ∑ k ∈ Finset.range t, |γ| ^ k) * G := by
  have hq1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (1 + β) :=
    ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal (by linarith)
  have hsum : ∀ n, Convex.lpNorm (ENNReal.ofReal (1 + β))
      (∑ k ∈ Finset.range n, (γ ^ k) • gradF (stochTheta γ β eta grad theta0 (t - k - 1) ω)) ≤
      (∑ k ∈ Finset.range n, |γ| ^ k) * G := fun n ↦ by
    induction n with
    | zero => simp [Convex.lpNorm_zero]
    | succ n ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, add_mul]
      exact (Convex.lpNorm_add_le hq1 _ _).trans (add_le_add ih (by
        rw [Convex.lpNorm_smul hq1, abs_pow]
        exact mul_le_mul_of_nonneg_left (hG.lpNorm_le _) (pow_nonneg (abs_nonneg γ) n)))
  rw [driftTerm, sub_eq_add_neg]; refine (Convex.lpNorm_add_le hq1 _ _).trans ?_
  rw [Convex.lpNorm_neg, Convex.lpNorm_smul hq1]
  exact (add_le_add (hG.lpNorm_le _) (mul_le_mul_of_nonneg_left (hsum t) (abs_nonneg _))).trans_eq
    (by ring)
/-- Pointwise bound $\|\mathbf{r}_t\|_q \le 2G$ under `HasBoundedDualGrad`. -/
theorem driftTerm_lpNorm_le {Ω : Type*} {d : ℕ} {γ β G : ℝ} {eta : ℕ → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {grad : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {theta0 : EuclideanSpace ℝ (Fin d)}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hβ0 : 0 < β) (hG : HasBoundedDualGrad β G gradF)
    (t : ℕ) (ω : Ω) :
    Convex.lpNorm (ENNReal.ofReal (1 + β)) (driftTerm γ β eta gradF grad theta0 t ω) ≤ 2 * G := by
  have hgeom : |1 - γ| * ∑ k ∈ Finset.range t, |γ| ^ k ≤ 1 := by
    simp_rw [abs_of_nonneg (sub_pos.mpr hγ1).le, abs_of_nonneg hγ0, mul_comm (1 - γ),
      geom_sum_mul_neg γ t]
    linarith [pow_nonneg hγ0 t]
  exact (driftTerm_lpNorm_le_const hβ0 hG t ω).trans
    ((mul_le_mul_of_nonneg_right (add_le_add le_rfl hgeom) hG.pos.le).trans_eq (by ring))
section StochasticAssumptions
variable {Ω : Type*} [m0 : MeasurableSpace Ω] {d : ℕ} (μ : Measure Ω)
  (mF : ℕ → MeasurableSpace Ω) (σ γ β : ℝ) (eta : ℕ → ℝ)
  (gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
  (grad : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (theta0 : EuclideanSpace ℝ (Fin d))
/-- Assumption 2 (Conditional $\ell_q^q$ Noise Bound, `theory_main.tex`). -/
def HasCondLpNoiseBound : Prop :=
  0 ≤ σ ∧ (∀ s : ℕ, mF s ≤ m0) ∧ ∀ t : ℕ, 1 ≤ t → AEStronglyMeasurable (grad t) μ ∧
    Integrable (fun ω ↦ Convex.lpNorm (ENNReal.ofReal (1 + β))
      (gradNoise γ β eta gradF grad theta0 t ω) ^ (1 + β)) μ ∧
    (μ[fun ω ↦ Convex.lpNorm (ENNReal.ofReal (1 + β))
        (gradNoise γ β eta gradF grad theta0 t ω) ^ (1 + β) | mF (t - 1)] ≤ᵐ[μ]
      fun _ ↦ σ ^ (1 + β))
theorem hasCondLpNoiseBound_def : HasCondLpNoiseBound μ mF σ γ β eta gradF grad theta0 =
    (0 ≤ σ ∧ (∀ s : ℕ, mF s ≤ m0) ∧ ∀ t : ℕ, 1 ≤ t → AEStronglyMeasurable (grad t) μ ∧
      Integrable (fun ω ↦ Convex.lpNorm (ENNReal.ofReal (1 + β))
        (gradNoise γ β eta gradF grad theta0 t ω) ^ (1 + β)) μ ∧
      (μ[fun ω ↦ Convex.lpNorm (ENNReal.ofReal (1 + β))
          (gradNoise γ β eta gradF grad theta0 t ω) ^ (1 + β) | mF (t - 1)] ≤ᵐ[μ]
        fun _ ↦ σ ^ (1 + β))) := by rfl
end StochasticAssumptions
section StochasticAssumptionLemmas
variable {Ω : Type*} [m0 : MeasurableSpace Ω] {d : ℕ} {μ : Measure Ω}
  {mF : ℕ → MeasurableSpace Ω} {σ γ β : ℝ} {eta : ℕ → ℝ}
  {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {grad : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {theta0 : EuclideanSpace ℝ (Fin d)}
@[simp, grind =] theorem hasCondLpNoiseBound_iff :
    HasCondLpNoiseBound μ mF σ γ β eta gradF grad theta0 ↔
      0 ≤ σ ∧ (∀ s : ℕ, mF s ≤ m0) ∧ ∀ t : ℕ, 1 ≤ t → AEStronglyMeasurable (grad t) μ ∧
        Integrable (fun ω ↦ Convex.lpNorm (ENNReal.ofReal (1 + β))
          (gradNoise γ β eta gradF grad theta0 t ω) ^ (1 + β)) μ ∧
        (μ[fun ω ↦ Convex.lpNorm (ENNReal.ofReal (1 + β))
            (gradNoise γ β eta gradF grad theta0 t ω) ^ (1 + β) | mF (t - 1)] ≤ᵐ[μ]
          fun _ ↦ σ ^ (1 + β)) := by rfl
theorem HasCondLpNoiseBound.nonneg
    (h : HasCondLpNoiseBound μ mF σ γ β eta gradF grad theta0) : 0 ≤ σ := h.1
theorem HasCondLpNoiseBound.aestronglyMeasurable_grad
    (h : HasCondLpNoiseBound μ mF σ γ β eta gradF grad theta0) {t : ℕ} (ht : 1 ≤ t) :
    AEStronglyMeasurable (grad t) μ := (h.2.2 t ht).1
theorem HasCondLpNoiseBound.integrable_gradNoise_lpNorm_rpow
    (h : HasCondLpNoiseBound μ mF σ γ β eta gradF grad theta0) {t : ℕ} (ht : 1 ≤ t) :
    Integrable (fun ω ↦ Convex.lpNorm (ENNReal.ofReal (1 + β))
      (gradNoise γ β eta gradF grad theta0 t ω) ^ (1 + β)) μ := (h.2.2 t ht).2.1
theorem HasCondLpNoiseBound.condExp_le
    (h : HasCondLpNoiseBound μ mF σ γ β eta gradF grad theta0) {t : ℕ} (ht : 1 ≤ t) :
    μ[fun ω ↦ Convex.lpNorm (ENNReal.ofReal (1 + β))
        (gradNoise γ β eta gradF grad theta0 t ω) ^ (1 + β) | mF (t - 1)] ≤ᵐ[μ]
      fun _ ↦ σ ^ (1 + β) := (h.2.2 t ht).2.2
theorem HasCondLpNoiseBound.integral_gradNoise_lpNorm_rpow_le [IsProbabilityMeasure μ]
    (h : HasCondLpNoiseBound μ mF σ γ β eta gradF grad theta0) {t : ℕ} (ht : 1 ≤ t) :
    ∫ ω, Convex.lpNorm (ENNReal.ofReal (1 + β))
      (gradNoise γ β eta gradF grad theta0 t ω) ^ (1 + β) ∂μ ≤ σ ^ (1 + β) := by
  rw [← integral_condExp (h.2.1 (t - 1))]
  simpa using integral_mono_ae integrable_condExp (integrable_const (σ ^ (1 + β))) (h.condExp_le ht)
end StochasticAssumptionLemmas

/-! ### Section 4: Measurability and Integrability -/

section Measurability
variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {μ : Measure Ω} {γ β : ℝ} {eta : ℕ → ℝ}
  {grad : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {theta0 : EuclideanSpace ℝ (Fin d)}
private theorem aestronglyMeasurable_process_pair (hβ0 : 0 < β)
    (hmeas : ∀ t : ℕ, 1 ≤ t → AEStronglyMeasurable (grad t) μ) (t : ℕ) :
    AEStronglyMeasurable (stochMomentum γ β eta grad theta0 t) μ ∧
      AEStronglyMeasurable (stochTheta γ β eta grad theta0 t) μ := by
  induction t with
  | zero => exact ⟨aestronglyMeasurable_const.congr (Eventually.of_forall fun ω ↦
      (stochMomentum_zero γ β eta grad theta0 ω).symm), aestronglyMeasurable_const.congr
      (Eventually.of_forall fun ω ↦ (stochTheta_zero γ β eta grad theta0 ω).symm)⟩
  | succ t ih =>
    have hm : AEStronglyMeasurable (stochMomentum γ β eta grad theta0 (t + 1)) μ :=
      ((ih.1.const_smul γ).add (hmeas (t + 1) (Nat.succ_pos t))).congr
        (Eventually.of_forall fun ω ↦ (stochMomentum_succ γ β eta grad theta0 t ω).symm)
    exact ⟨hm, (ih.2.sub (((continuous_signedPower hβ0).comp_aestronglyMeasurable hm).const_smul
        (eta (t + 1)))).congr
      (Eventually.of_forall fun ω ↦ (stochTheta_succ γ β eta grad theta0 t ω).symm)⟩
theorem aestronglyMeasurable_stochMomentum (hβ0 : 0 < β)
    (hmeas : ∀ t : ℕ, 1 ≤ t → AEStronglyMeasurable (grad t) μ) (t : ℕ) :
    AEStronglyMeasurable (stochMomentum γ β eta grad theta0 t) μ :=
  (aestronglyMeasurable_process_pair hβ0 hmeas t).1
theorem aestronglyMeasurable_stochTheta (hβ0 : 0 < β)
    (hmeas : ∀ t : ℕ, 1 ≤ t → AEStronglyMeasurable (grad t) μ) (t : ℕ) :
    AEStronglyMeasurable (stochTheta γ β eta grad theta0 t) μ :=
  (aestronglyMeasurable_process_pair hβ0 hmeas t).2
end Measurability
private theorem continuous_lpNorm_one_add_beta {d : ℕ} {β : ℝ} (hβ0 : 0 < β) :
    Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ Convex.lpNorm (ENNReal.ofReal (1 + β)) x) := by
  have h1β : 0 < 1 + β := by linarith
  have hsum : ∀ s : Finset (Fin d),
      Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ ∑ i ∈ s, |x i| ^ (1 + β)) := fun s ↦ by
    classical
    induction s using Finset.induction with
    | empty => simpa using continuous_const
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (((EuclideanSpace.proj a).continuous.abs).rpow_const
        (fun _ ↦ Or.inr h1β.le)).add ih
  exact ((hsum Finset.univ).rpow_const (fun _ ↦ Or.inr (div_pos one_pos h1β).le)).congr
    fun x ↦ (Convex.lpNorm_ofReal_eq_sum h1β x).symm
private theorem asm_lpNorm_rpow {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {μ : Measure Ω} {β : ℝ}
    {g : Ω → EuclideanSpace ℝ (Fin d)} (hg : AEStronglyMeasurable g μ) (hβ0 : 0 < β) {r : ℝ}
    (hr : 0 ≤ r) :
    AEStronglyMeasurable (fun ω ↦ Convex.lpNorm (ENNReal.ofReal (1 + β)) (g ω) ^ r) μ :=
  ((continuous_lpNorm_one_add_beta hβ0).rpow_const (fun _ ↦ Or.inr hr)).comp_aestronglyMeasurable hg
private theorem integrable_of_nonneg_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (hg : Integrable g μ) (hf : AEStronglyMeasurable f μ) (h0 : ∀ ω, 0 ≤ f ω)
    (hle : ∀ ω, f ω ≤ g ω) : Integrable f μ :=
  hg.mono' hf (Eventually.of_forall fun ω ↦ (Real.norm_of_nonneg (h0 ω)).symm ▸ hle ω)
private theorem integrable_rpow_le_const_add {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {X Y : Ω → ℝ} (hX0 : ∀ ω, 0 ≤ X ω) (hY : Integrable Y μ)
    (hXm : AEStronglyMeasurable X μ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hbound : ∀ ω, X ω ^ b ≤ Y ω) : Integrable (fun ω ↦ X ω ^ a) μ :=
  integrable_of_nonneg_le ((integrable_const (1 : ℝ)).add hY)
    ((continuous_id.rpow_const (fun _ ↦ Or.inr ha)).comp_aestronglyMeasurable hXm)
    (fun ω ↦ Real.rpow_nonneg (hX0 ω) a) fun ω ↦ by
      dsimp only [Pi.add_apply]; rcases le_or_gt (X ω) 1 with h1 | h1
      · linarith [Real.rpow_le_one (hX0 ω) h1 ha, hbound ω, Real.rpow_nonneg (hX0 ω) b]
      · linarith [Real.rpow_le_rpow_of_exponent_le h1.le hab, hbound ω]
private theorem condExp_rpow_le {Ω : Type*} [m0 : MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] (hm : {m : MeasurableSpace Ω // m ≤ m0}) {X : Ω → ℝ}
    (hX0 : ∀ ω, 0 ≤ X ω) (hXi : Integrable X μ) {r c : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hc0 : 0 ≤ c) (hcond : μ[X | hm.1] ≤ᵐ[μ] fun _ ↦ c) :
    Integrable (fun ω ↦ X ω ^ r) μ ∧ μ[fun ω ↦ X ω ^ r | hm.1] ≤ᵐ[μ] fun _ ↦ c ^ r := by
  have hXr_int : Integrable (fun ω ↦ X ω ^ r) μ := integrable_rpow_le_const_add hX0 hXi
    hXi.aestronglyMeasurable hr0.le hr1 fun _ ↦ by rw [Real.rpow_one]
  refine ⟨hXr_int, ?_⟩
  rcases eq_or_lt_of_le hr1 with rfl | hr_lt; · simpa [Real.rpow_one] using hcond
  rcases eq_or_lt_of_le hc0 with rfl | hc_pos
  · have hX0' := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hX0) hXi).mp
      (by rw [← integral_condExp hm.2, integral_congr_ae (EventuallyLE.antisymm hcond
        (condExp_nonneg (Eventually.of_forall hX0)))]; simp)
    filter_upwards [condExp_congr_ae (hX0'.mono fun ω (hω : X ω = 0) ↦
      show X ω ^ r = 0 by simp [hω, Real.zero_rpow hr0.ne'])] with ω hω
    exact (Real.zero_rpow hr0.ne').symm ▸
      hω.le.trans_eq (congrFun (condExp_const (μ := μ) hm.2 (0 : ℝ)) ω)
  · have hcr : 0 < c ^ (1 - r) := Real.rpow_pos_of_pos hc_pos _
    have hc_eq : c / c ^ (1 - r) = c ^ r := by
      rw [show c / c ^ (1 - r) = c ^ (1 : ℝ) / c ^ (1 - r) by rw [Real.rpow_one],
        ← Real.rpow_sub hc_pos]; ring_nf
    let a : ℝ := r / c ^ (1 - r); let b : ℝ := (1 - r) * c ^ r
    have htan : ∀ x : ℝ, 0 ≤ x → x ^ r ≤ a * x + b := fun x hx ↦ by
      have hpq : (1 / r).HolderConjugate (1 / (1 - r)) :=
        Real.holderConjugate_iff.mpr ⟨one_lt_one_div hr0 hr_lt, by simp⟩
      have hy := Real.young_inequality (x ^ r) (c ^ (1 - r)) hpq
      rw [abs_of_nonneg (Real.rpow_nonneg hx _), ← Real.rpow_mul hx, mul_one_div_cancel hr0.ne',
        Real.rpow_one, abs_of_nonneg hcr.le, ← Real.rpow_mul hc_pos.le,
        mul_one_div_cancel (sub_ne_zero.mpr hr_lt.ne'), Real.rpow_one, div_div_eq_mul_div,
        div_one, div_div_eq_mul_div, div_one, ← le_div_iff₀ hcr] at hy
      exact hy.trans_eq (by dsimp only [a, b]; rw [add_div, mul_div_assoc, mul_comm c (1 - r),
        mul_div_assoc, hc_eq]; ring)
    filter_upwards [condExp_mono (m := hm.1) hXr_int ((hXi.const_mul a).add (integrable_const b))
      (Eventually.of_forall fun ω ↦ htan (X ω) (hX0 ω)), condExp_add (hXi.const_mul a)
      (integrable_const b) hm.1, condExp_smul (μ := μ) a X hm.1, hcond] with ω h1 h2 h3 h4
    rw [h2, Pi.add_apply, show (μ[fun ω' ↦ a * X ω' | hm.1]) ω = a * (μ[X | hm.1]) ω from h3,
      condExp_const (μ := μ) hm.2 b] at h1
    exact h1.trans ((add_le_add (mul_le_mul_of_nonneg_left h4 (div_nonneg hr0.le hcr.le))
      le_rfl).trans_eq (by dsimp only [a, b]; rw [mul_comm_div, hc_eq]; ring))
/-- Euclidean-to-native stochastic oracle conversion. -/
theorem hasCondLpNoiseBound_of_condEuclideanVariance {Ω : Type*} [m0 : MeasurableSpace Ω]
    {d : ℕ} {μ : Measure Ω} [IsFiniteMeasure μ] {mF : ℕ → MeasurableSpace Ω}
    {σ₂ γ β : ℝ} {eta : ℕ → ℝ} {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {grad : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {theta0 : EuclideanSpace ℝ (Fin d)}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hgradF : Continuous gradF) (hσ₂ : 0 ≤ σ₂)
    (hm : ∀ s : ℕ, mF s ≤ m0) (hvar : ∀ t : ℕ, 1 ≤ t → AEStronglyMeasurable (grad t) μ ∧
      Integrable (fun ω ↦ ‖gradNoise γ β eta gradF grad theta0 t ω‖ ^ 2) μ ∧
      (μ[fun ω ↦ ‖gradNoise γ β eta gradF grad theta0 t ω‖ ^ 2 | mF (t - 1)] ≤ᵐ[μ]
        fun _ ↦ σ₂ ^ 2)) :
    HasCondLpNoiseBound μ mF ((d : ℝ) ^ (1 / (1 + β) - 1 / 2) * σ₂) γ β eta
      gradF grad theta0 := by
  have h1β : 0 < 1 + β := by linarith
  refine ⟨mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg d) _) hσ₂, hm,
    fun t ht ↦ ⟨(hvar t ht).1, ?_⟩⟩
  let X : Ω → ℝ := fun ω ↦ ‖gradNoise γ β eta gradF grad theta0 t ω‖ ^ 2
  let Y : Ω → ℝ := fun ω ↦
    Convex.lpNorm (ENNReal.ofReal (1 + β)) (gradNoise γ β eta gradF grad theta0 t ω) ^ (1 + β)
  let r : ℝ := (1 + β) / 2; let c_d : ℝ := (d : ℝ) ^ (1 - (1 + β) / 2)
  have hpw : ∀ ω, Y ω ≤ c_d * X ω ^ r := fun ω ↦
    (show X ω ^ r = ‖gradNoise γ β eta gradF grad theta0 t ω‖ ^ (1 + β) by
      dsimp only [X, r]; rw [← Real.rpow_natCast ‖_‖ 2, ← Real.rpow_mul (norm_nonneg _)]
      congr 1; ring) ▸ lpNorm_one_add_beta_rpow_le_dim_rpow_mul_norm_rpow hβ0 hβ1 _
  obtain ⟨hXr_int, hcond_Xr⟩ := condExp_rpow_le ⟨mF (t - 1), hm (t - 1)⟩ (fun _ ↦ sq_nonneg _)
    (hvar t ht).2.1 (r := r) (c := σ₂ ^ 2) (by dsimp only [r]; positivity)
    (by dsimp only [r]; linarith) (sq_nonneg σ₂) (hvar t ht).2.2
  have hY_int : Integrable Y μ := integrable_of_nonneg_le (hXr_int.const_mul c_d)
    (asm_lpNorm_rpow ((hvar t ht).1.sub (hgradF.comp_aestronglyMeasurable
      (aestronglyMeasurable_stochTheta hβ0 (fun s hs ↦ (hvar s hs).1) (t - 1)))) hβ0 h1β.le)
    (fun _ ↦ Real.rpow_nonneg (Convex.lpNorm_nonneg _ _) _) hpw
  refine ⟨hY_int, ?_⟩
  filter_upwards [condExp_mono (m := mF (t - 1)) hY_int (hXr_int.const_mul c_d)
    (Eventually.of_forall hpw), condExp_smul (μ := μ) c_d (fun ω ↦ X ω ^ r) (mF (t - 1)),
    hcond_Xr] with ω h1 h2 h3
  have hcd : ((d : ℝ) ^ (1 / (1 + β) - 1 / 2) * σ₂) ^ (1 + β) = c_d * (σ₂ ^ 2) ^ r := by
    rw [Real.mul_rpow (Real.rpow_nonneg (Nat.cast_nonneg d) _) hσ₂, ← Real.rpow_mul
      (Nat.cast_nonneg d), show (1 / (1 + β) - 1 / 2) * (1 + β) = 1 - (1 + β) / 2 by
        field_simp [h1β.ne'], ← Real.rpow_natCast σ₂ 2, ← Real.rpow_mul hσ₂]
    dsimp only [c_d, r]; congr 1; congr 1; norm_num; ring
  exact hcd.symm ▸ h1.trans ((show (μ[(fun ω' ↦ c_d * X ω' ^ r) | mF (t - 1)]) ω =
    c_d * (μ[fun ω' ↦ X ω' ^ r | mF (t - 1)]) ω from h2).le.trans
    (mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg (Nat.cast_nonneg d) _)))

section Integrability
variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {μ : Measure Ω} {γ β L_p fStar G : ℝ}
  {eta : ℕ → ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
  {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {grad : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {theta0 : EuclideanSpace ℝ (Fin d)}
private theorem integrable_lpNorm_smul_add_rpow {g₁ g₂ : Ω → EuclideanSpace ℝ (Fin d)}
    (hβ0 : 0 < β) (c : ℝ) (hm : AEStronglyMeasurable (fun ω ↦ c • g₁ ω + g₂ ω) μ)
    (h1 : Integrable (fun ω ↦ Convex.lpNorm (ENNReal.ofReal (1 + β)) (g₁ ω) ^ (1 + β)) μ)
    (h2 : Integrable (fun ω ↦ Convex.lpNorm (ENNReal.ofReal (1 + β)) (g₂ ω) ^ (1 + β)) μ) :
    Integrable (fun ω ↦ Convex.lpNorm (ENNReal.ofReal (1 + β)) (c • g₁ ω + g₂ ω) ^ (1 + β)) μ :=
  integrable_of_nonneg_le (((h1.const_mul (|c| ^ (1 + β))).add h2).const_mul ((2 : ℝ) ^ β))
    (asm_lpNorm_rpow hm hβ0 (by linarith)) (fun _ ↦ Real.rpow_nonneg (Convex.lpNorm_nonneg _ _) _)
    fun ω ↦ (lpNorm_add_rpow_le hβ0 _ _).trans_eq (by rw [Convex.lpNorm_smul
      (ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal (by linarith)),
      Real.mul_rpow (abs_nonneg c) (Convex.lpNorm_nonneg _ _)]; rfl)
theorem integrable_gradF_stochTheta_lpNorm_rpow [IsFiniteMeasure μ] (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hsm : IsDualSmooth β L_p f gradF) (hG : HasBoundedDualGrad β G gradF)
    (hmeas : ∀ t : ℕ, 1 ≤ t → AEStronglyMeasurable (grad t) μ) (t : ℕ) :
    Integrable (fun ω ↦ Convex.lpNorm (ENNReal.ofReal (1 + β))
      (gradF (stochTheta γ β eta grad theta0 t ω)) ^ (1 + β)) μ :=
  integrable_of_nonneg_le (integrable_const (G ^ (1 + β))) (asm_lpNorm_rpow ((hsm.continuous_grad
      hβ0 hβ1).comp_aestronglyMeasurable (aestronglyMeasurable_stochTheta hβ0 hmeas t)) hβ0
      (by linarith)) (fun _ ↦ Real.rpow_nonneg (Convex.lpNorm_nonneg _ _) _)
    fun ω ↦ Real.rpow_le_rpow (Convex.lpNorm_nonneg _ _) (hG.lpNorm_le _) (by linarith)
theorem integrable_grad_lpNorm_rpow [IsFiniteMeasure μ] (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hsm : IsDualSmooth β L_p f gradF) (hG : HasBoundedDualGrad β G gradF)
    (hmeas : ∀ t : ℕ, 1 ≤ t → AEStronglyMeasurable (grad t) μ)
    (hnoise : ∀ t : ℕ, 1 ≤ t → Integrable (fun ω ↦ Convex.lpNorm (ENNReal.ofReal (1 + β))
      (gradNoise γ β eta gradF grad theta0 t ω) ^ (1 + β)) μ) {t : ℕ} (ht : 1 ≤ t) :
    Integrable (fun ω ↦ Convex.lpNorm (ENNReal.ofReal (1 + β)) (grad t ω) ^ (1 + β)) μ :=
  have heq : grad t = fun ω ↦ (1 : ℝ) • gradF (stochTheta γ β eta grad theta0 (t - 1) ω) +
      gradNoise γ β eta gradF grad theta0 t ω := funext fun ω ↦ by
    rw [one_smul]; exact grad_eq_gradF_add_gradNoise γ β eta gradF grad theta0 t ω
  heq ▸ integrable_lpNorm_smul_add_rpow hβ0 1 (heq ▸ hmeas t ht)
    (integrable_gradF_stochTheta_lpNorm_rpow hβ0 hβ1 hsm hG hmeas (t - 1)) (hnoise t ht)
theorem integrable_stochMomentum_lpNorm_rpow [IsFiniteMeasure μ] (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hsm : IsDualSmooth β L_p f gradF) (hG : HasBoundedDualGrad β G gradF)
    (hmeas : ∀ t : ℕ, 1 ≤ t → AEStronglyMeasurable (grad t) μ)
    (hnoise : ∀ t : ℕ, 1 ≤ t → Integrable (fun ω ↦ Convex.lpNorm (ENNReal.ofReal (1 + β))
      (gradNoise γ β eta gradF grad theta0 t ω) ^ (1 + β)) μ) (t : ℕ) :
    Integrable (fun ω ↦ Convex.lpNorm (ENNReal.ofReal (1 + β))
      (stochMomentum γ β eta grad theta0 t ω) ^ (1 + β)) μ := by
  induction t with
  | zero => simp [Convex.lpNorm_zero, Real.zero_rpow (by linarith : (1 + β) ≠ 0)]
  | succ t ih =>
    have heq := funext (stochMomentum_succ γ β eta grad theta0 t)
    exact heq ▸ integrable_lpNorm_smul_add_rpow hβ0 γ (heq ▸ aestronglyMeasurable_stochMomentum hβ0
      hmeas (t + 1)) ih (integrable_grad_lpNorm_rpow hβ0 hβ1 hsm hG hmeas hnoise (Nat.succ_pos t))
theorem integrable_update_dual_lpNorm_sq [IsFiniteMeasure μ] (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hsm : IsDualSmooth β L_p f gradF) (hG : HasBoundedDualGrad β G gradF)
    (hmeas : ∀ t : ℕ, 1 ≤ t → AEStronglyMeasurable (grad t) μ)
    (hnoise : ∀ t : ℕ, 1 ≤ t → Integrable (fun ω ↦ Convex.lpNorm (ENNReal.ofReal (1 + β))
      (gradNoise γ β eta gradF grad theta0 t ω) ^ (1 + β)) μ) (t : ℕ) :
    Integrable (fun ω ↦ Convex.lpNorm (ENNReal.ofReal (dualExp β))
      (signedPower β (stochMomentum γ β eta grad theta0 t ω)) ^ 2) μ :=
  (integrable_rpow_le_const_add (fun _ ↦ Convex.lpNorm_nonneg _ _)
      (integrable_stochMomentum_lpNorm_rpow hβ0 hβ1 hsm hG hmeas hnoise t)
      ((continuous_lpNorm_one_add_beta hβ0).comp_aestronglyMeasurable
        (aestronglyMeasurable_stochMomentum hβ0 hmeas t)) (a := 2 * β) (b := 1 + β)
      (by linarith) (by linarith) fun _ ↦ le_rfl).congr (Eventually.of_forall fun ω ↦ by
    dsimp only
    rw [lpNorm_dual_signedPower hβ0, ← Real.rpow_natCast _ 2,
      ← Real.rpow_mul (Convex.lpNorm_nonneg _ _)]; ring)
theorem integrable_update_dual_lpNorm [IsFiniteMeasure μ] (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hsm : IsDualSmooth β L_p f gradF) (hG : HasBoundedDualGrad β G gradF)
    (hmeas : ∀ t : ℕ, 1 ≤ t → AEStronglyMeasurable (grad t) μ)
    (hnoise : ∀ t : ℕ, 1 ≤ t → Integrable (fun ω ↦ Convex.lpNorm (ENNReal.ofReal (1 + β))
      (gradNoise γ β eta gradF grad theta0 t ω) ^ (1 + β)) μ) (t : ℕ) :
    Integrable (fun ω ↦ Convex.lpNorm (ENNReal.ofReal (dualExp β))
      (signedPower β (stochMomentum γ β eta grad theta0 t ω))) μ :=
  integrable_of_nonneg_le ((integrable_const (1 : ℝ)).add (integrable_update_dual_lpNorm_sq hβ0 hβ1
      hsm hG hmeas hnoise t)) ((asm_lpNorm_rpow (aestronglyMeasurable_stochMomentum hβ0 hmeas t)
      hβ0 hβ0.le).congr (Eventually.of_forall fun _ ↦ (lpNorm_dual_signedPower hβ0 _).symm))
    (fun _ ↦ Convex.lpNorm_nonneg _ _) fun ω ↦ by
      have hsq := sq_nonneg (Convex.lpNorm (ENNReal.ofReal (dualExp β))
        (signedPower β (stochMomentum γ β eta grad theta0 t ω)) - 1)
      dsimp only [Pi.add_apply]; nlinarith
theorem integrable_noiseTerm_lpNorm_rpow (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hsm : IsDualSmooth β L_p f gradF) (hmeas : ∀ t : ℕ, 1 ≤ t → AEStronglyMeasurable (grad t) μ)
    (hnoise : ∀ t : ℕ, 1 ≤ t → Integrable (fun ω ↦ Convex.lpNorm (ENNReal.ofReal (1 + β))
      (gradNoise γ β eta gradF grad theta0 t ω) ^ (1 + β)) μ) (t : ℕ) :
    Integrable (fun ω ↦ Convex.lpNorm (ENNReal.ofReal (1 + β))
      (noiseTerm γ β eta gradF grad theta0 t ω) ^ (1 + β)) μ := by
  induction t with
  | zero => simp [noiseTerm, Convex.lpNorm_zero, Real.zero_rpow (by linarith : (1 + β) ≠ 0)]
  | succ t ih =>
    have heq : noiseTerm γ β eta gradF grad theta0 (t + 1) = fun ω ↦ γ • noiseTerm γ β eta gradF
        grad theta0 t ω + gradNoise γ β eta gradF grad theta0 (t + 1) ω := funext fun ω ↦ by
      rw [noiseTerm, Finset.sum_range_succ', pow_zero, one_smul, Nat.sub_zero, noiseTerm,
        Finset.smul_sum]; congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [smul_smul, ← pow_succ', Nat.succ_sub_succ]
    exact heq ▸ integrable_lpNorm_smul_add_rpow hβ0 γ (heq ▸ Finset.aestronglyMeasurable_fun_sum
      _ fun k hk ↦ ((hmeas (t + 1 - k) (by have := Finset.mem_range.mp hk; omega)).sub
        ((hsm.continuous_grad hβ0 hβ1).comp_aestronglyMeasurable (aestronglyMeasurable_stochTheta
          hβ0 hmeas (t + 1 - k - 1)))).const_smul (γ ^ k)) ih (hnoise (t + 1) (Nat.succ_pos t))
private theorem aestronglyMeasurable_driftTerm (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hsm : IsDualSmooth β L_p f gradF)
    (hmeas : ∀ t : ℕ, 1 ≤ t → AEStronglyMeasurable (grad t) μ) (t : ℕ) :
    AEStronglyMeasurable (driftTerm γ β eta gradF grad theta0 t) μ :=
  let hg s := (hsm.continuous_grad hβ0 hβ1).comp_aestronglyMeasurable
    (aestronglyMeasurable_stochTheta (γ := γ) (eta := eta) (theta0 := theta0) hβ0 hmeas s)
  (hg (t - 1)).sub ((Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦
    (hg (t - k - 1)).const_smul (γ ^ k)).const_smul (1 - γ))
theorem integrable_driftTerm_lpNorm_sq [IsFiniteMeasure μ] (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hsm : IsDualSmooth β L_p f gradF) (hG : HasBoundedDualGrad β G gradF)
    (hmeas : ∀ t : ℕ, 1 ≤ t → AEStronglyMeasurable (grad t) μ) (t : ℕ) :
    Integrable (fun ω ↦ Convex.lpNorm (ENNReal.ofReal (1 + β))
      (driftTerm γ β eta gradF grad theta0 t ω) ^ 2) μ :=
  integrable_of_nonneg_le (integrable_const
      (((1 + |1 - γ| * ∑ k ∈ Finset.range t, |γ| ^ k) * G) ^ 2))
    (((continuous_lpNorm_one_add_beta hβ0).pow 2).comp_aestronglyMeasurable
      (aestronglyMeasurable_driftTerm (γ := γ) (eta := eta) (theta0 := theta0) hβ0 hβ1 hsm hmeas
        t)) (fun _ ↦ sq_nonneg _) fun ω ↦
      pow_le_pow_left₀ (Convex.lpNorm_nonneg _ _) (driftTerm_lpNorm_le_const hβ0 hG t ω) 2
theorem integrable_driftTerm_lpNorm_rpow [IsFiniteMeasure μ] (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hsm : IsDualSmooth β L_p f gradF) (hG : HasBoundedDualGrad β G gradF)
    (hmeas : ∀ t : ℕ, 1 ≤ t → AEStronglyMeasurable (grad t) μ) (t : ℕ) :
    Integrable (fun ω ↦ Convex.lpNorm (ENNReal.ofReal (1 + β))
      (driftTerm γ β eta gradF grad theta0 t ω) ^ (1 + β)) μ :=
  integrable_rpow_le_const_add (fun _ ↦ Convex.lpNorm_nonneg _ _)
    (integrable_driftTerm_lpNorm_sq hβ0 hβ1 hsm hG hmeas t)
    ((continuous_lpNorm_one_add_beta hβ0).comp_aestronglyMeasurable
      (aestronglyMeasurable_driftTerm hβ0 hβ1 hsm hmeas t))
    (a := 1 + β) (b := 2) (by linarith) (by linarith) fun _ ↦ by rw [Real.rpow_two]
theorem integrable_driftTerm_mul_update [IsFiniteMeasure μ] (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hsm : IsDualSmooth β L_p f gradF) (hG : HasBoundedDualGrad β G gradF)
    (hmeas : ∀ t : ℕ, 1 ≤ t → AEStronglyMeasurable (grad t) μ)
    (hnoise : ∀ t : ℕ, 1 ≤ t → Integrable (fun ω ↦ Convex.lpNorm (ENNReal.ofReal (1 + β))
      (gradNoise γ β eta gradF grad theta0 t ω) ^ (1 + β)) μ) (t : ℕ) :
    Integrable (fun ω ↦ Convex.lpNorm (ENNReal.ofReal (1 + β))
        (driftTerm γ β eta gradF grad theta0 t ω) *
      Convex.lpNorm (ENNReal.ofReal (dualExp β))
        (signedPower β (stochMomentum γ β eta grad theta0 t ω))) μ :=
  integrable_of_nonneg_le ((integrable_update_dual_lpNorm hβ0 hβ1 hsm hG hmeas hnoise t).const_mul
      ((1 + |1 - γ| * ∑ k ∈ Finset.range t, |γ| ^ k) * G))
    (((continuous_lpNorm_one_add_beta hβ0).comp_aestronglyMeasurable
      (aestronglyMeasurable_driftTerm hβ0 hβ1 hsm hmeas t)).mul ((asm_lpNorm_rpow
        (aestronglyMeasurable_stochMomentum hβ0 hmeas t) hβ0 hβ0.le).congr
          (Eventually.of_forall fun _ ↦ (lpNorm_dual_signedPower hβ0 _).symm)))
    (fun _ ↦ mul_nonneg (Convex.lpNorm_nonneg _ _) (Convex.lpNorm_nonneg _ _)) fun ω ↦
      mul_le_mul_of_nonneg_right (driftTerm_lpNorm_le_const hβ0 hG t ω) (Convex.lpNorm_nonneg _ _)
theorem integrable_gradF_inner_update [IsFiniteMeasure μ] (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hsm : IsDualSmooth β L_p f gradF) (hG : HasBoundedDualGrad β G gradF)
    (hmeas : ∀ t : ℕ, 1 ≤ t → AEStronglyMeasurable (grad t) μ)
    (hnoise : ∀ t : ℕ, 1 ≤ t → Integrable (fun ω ↦ Convex.lpNorm (ENNReal.ofReal (1 + β))
      (gradNoise γ β eta gradF grad theta0 t ω) ^ (1 + β)) μ) (t : ℕ) :
    Integrable (fun ω ↦ ⟪gradF (stochTheta γ β eta grad theta0 (t - 1) ω),
      signedPower β (stochMomentum γ β eta grad theta0 t ω)⟫_ℝ) μ :=
  Integrable.mono' ((integrable_update_dual_lpNorm hβ0 hβ1 hsm hG hmeas hnoise t).const_mul G)
    (((hsm.continuous_grad hβ0 hβ1).comp_aestronglyMeasurable (aestronglyMeasurable_stochTheta hβ0
      hmeas (t - 1))).inner ((continuous_signedPower hβ0).comp_aestronglyMeasurable
      (aestronglyMeasurable_stochMomentum hβ0 hmeas t))) (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs]; exact (Convex.abs_inner_le_lpNorm_mul (hpq :=
        ennreal_holderConjugate_one_add_dualExp hβ0) _ _).trans
        (mul_le_mul_of_nonneg_right (hG.lpNorm_le _) (Convex.lpNorm_nonneg _ _)))
/-- Automatic integrability of objective values along the finite-horizon trajectory
(`proofs.tex` line 144). -/
theorem integrable_obj_stochTheta [IsFiniteMeasure μ] (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hsm : IsDualSmooth β L_p f gradF) (hfb : IsBoundedBelow fStar f)
    (hG : HasBoundedDualGrad β G gradF) (hmeas : ∀ t : ℕ, 1 ≤ t → AEStronglyMeasurable (grad t) μ)
    (hnoise : ∀ t : ℕ, 1 ≤ t → Integrable (fun ω ↦ Convex.lpNorm (ENNReal.ofReal (1 + β))
      (gradNoise γ β eta gradF grad theta0 t ω) ^ (1 + β)) μ) (t : ℕ) :
    Integrable (fun ω ↦ f (stochTheta γ β eta grad theta0 t ω)) μ := by
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (dualExp β) :=
    ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal (by linarith [two_le_dualExp hβ0 hβ1])
  induction t with
  | zero => simp [stochTheta_zero]
  | succ t ih =>
    let u : Ω → ℝ := fun ω ↦ f (stochTheta γ β eta grad theta0 t ω) - eta (t + 1) *
      ⟪gradF (stochTheta γ β eta grad theta0 t ω), signedPower β (stochMomentum γ β eta grad theta0
        (t + 1) ω)⟫_ℝ + (L_p / 2 * eta (t + 1) ^ 2) * Convex.lpNorm (ENNReal.ofReal (dualExp β))
        (signedPower β (stochMomentum γ β eta grad theta0 (t + 1) ω)) ^ 2
    have h1 : Integrable (fun ω ↦ ⟪gradF (stochTheta γ β eta grad theta0 t ω),
        signedPower β (stochMomentum γ β eta grad theta0 (t + 1) ω)⟫_ℝ) μ := by
      simpa only [Nat.add_sub_cancel] using integrable_gradF_inner_update (γ := γ) (eta := eta)
        (grad := grad) (theta0 := theta0) hβ0 hβ1 hsm hG hmeas hnoise (t + 1)
    have hu : Integrable u μ := (ih.sub (h1.const_mul (eta (t + 1)))).add
      ((integrable_update_dual_lpNorm_sq (γ := γ) (eta := eta) (grad := grad) (theta0 := theta0)
        hβ0 hβ1 hsm hG hmeas hnoise (t + 1)).const_mul (L_p / 2 * eta (t + 1) ^ 2))
    refine Integrable.mono' ((integrable_const |fStar|).add hu.norm) ((hsm.continuous hβ0
        hβ1).comp_aestronglyMeasurable (aestronglyMeasurable_stochTheta hβ0 hmeas (t + 1)))
      (Eventually.of_forall fun ω ↦ ?_)
    have hdesc := hsm.descent_bound hβ0 hβ1 (stochTheta γ β eta grad theta0 t ω)
      (stochTheta γ β eta grad theta0 (t + 1) ω)
    rw [show stochTheta γ β eta grad theta0 (t + 1) ω - stochTheta γ β eta grad theta0 t ω =
      -(eta (t + 1) • signedPower β (stochMomentum γ β eta grad theta0 (t + 1) ω)) from by
        rw [stochTheta_succ]; abel, inner_neg_right, real_inner_smul_right, Convex.lpNorm_neg,
      Convex.lpNorm_smul hp1, mul_pow, sq_abs] at hdesc
    have hu_ge : f (stochTheta γ β eta grad theta0 (t + 1) ω) ≤ u ω :=
      hdesc.trans_eq (by dsimp only [u]; ring)
    have hlo := hfb.le (stochTheta γ β eta grad theta0 (t + 1) ω)
    rw [Real.norm_eq_abs, abs_le]; dsimp only [Pi.add_apply, Real.norm_eq_abs]
    exact ⟨by linarith [hlo, neg_abs_le fStar, abs_nonneg (u ω)],
      by linarith [hu_ge, le_abs_self (u ω), abs_nonneg fStar]⟩
end Integrability

end Papers.arxiv_2605_10335
