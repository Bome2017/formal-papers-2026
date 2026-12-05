module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi-Ping Tang, Guan-Ju Peng, "Characterizing
   Client-Independent Stationary Bias for SCAFFOLD and FedAvg in Federated Learning",
   arXiv:2608.26765 (v1), https://arxiv.org/abs/2608.26765v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Coupling.WassersteinContraction
public import Papers.arxiv_2608_26765.Recursions

import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Kernel.Composition.Power

/-!
# Wasserstein Stationarity, Compact Localization, and Stationary Expectations for SCAFFOLD

This module formalizes the stationary anchor interface (`\label{prop:anchor-inputs}`, stationarity
and geometric $W_2$ convergence) and stationary expectation notation
of `arXiv:2608.26765v1` unconditionally under standard Lean axioms. Using linear scaling of the
zero-sum control coordinate and synchronous noise coupling, we prove pointwise deterministic
contraction of the rescaled one-round map, deduce Banach fixed-point existence, uniqueness, and
geometric $W_2$ convergence on `ZeroSumState N`, establish Foster--Lyapunov compact localization
of every invariant probability measure, and derive Fubini, stationarity, and mean-balance
identities for `stationaryLaw` and `stationaryRoundLaw`.

## Main declarations

* `gammaStationary`, `gammaStationary_pos`, `gamma_mul_H_L_le_quarter`, `gamma_mul_L_le_one`,
  `a_mul_gamma_le_quarter`: step-size threshold for synchronous $W_2$ contraction.
* `scaleZeroSumState`, `stateScaleFactor`, `conjNextState`, `dist_conjNextState_le`: linear
  control-coordinate scaling and pointwise deterministic synchronous contraction.
* `stationaryLaw`, `stationaryRoundLaw`, `stationaryLaw_invariant`,
  `hasFiniteMoment_two_stationaryLaw`, `stationaryLaw_unique`,
  `wassersteinEDist_pow_scaffoldKernel_le`: canonical stationary distribution on `ZeroSumState N`,
  uniqueness among all invariant probability measures, and geometric $W_2$ convergence.
* `ae_compact_stationaryLaw`, `integrable_stationaryLaw_of_continuous`,
  `integrable_stationaryRoundLaw_of_continuous`, `integral_stationaryRoundLaw_fubini`,
  `integral_stationaryRoundLaw_fst`, `integral_stationaryRoundLaw_snd`,
  `integral_nextState_stationaryRoundLaw`: almost-sure compact localization, automatic
  integrability of continuous observables, Fubini identities, and one-round expectation invariance.
* `stationaryBias`, `stationaryMoment`, `stationaryControlMoment2`, `localSecondMomentDiff`,
  `stationary_mean_balance_stationaryLaw`: core stationary expectations and specialization of
  exact stationary mean balance.

## Source correspondence

* `appendix/A_scope_and_inputs.tex`: Core stationary notation `\label{tab:core-notation}`,
  imported-result interface `\label{tab:imported-interface}`, and stationarity / geometric $W_2$
  convergence in `\label{prop:anchor-inputs}`.
* `appendix/B_exact_recursions.tex`: Stationary mean balance `\label{cor:stationary-mean-balance}`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2608_26765

attribute [local instance] BoundedNoiseLaw.isProb
section StepSizeThreshold

/-- Step-size threshold
$\gamma_{\mathrm{stat}}(H) := \min\!\left(\frac{1}{4 H L},\, \frac{\mu}{2 H L (9 L + 8)}\right)$
ensuring synchronous $W_2$ contraction of homogeneous fixed-$H$ SCAFFOLD on `ZeroSumState N`. -/
def gammaStationary (obj : SmoothObjective) (H : ℕ) : ℝ :=
  min (1 / (4 * (H : ℝ) * obj.L))
    (obj.μ / (2 * (H : ℝ) * obj.L * (9 * obj.L + 8)))

/-- Unfolding equation for `gammaStationary`. -/
theorem gammaStationary_def (obj : SmoothObjective) (H : ℕ) :
    gammaStationary obj H =
      min (1 / (4 * (H : ℝ) * obj.L))
        (obj.μ / (2 * (H : ℝ) * obj.L * (9 * obj.L + 8))) := by
  rfl

/-- Strict positivity of `gammaStationary obj H` for $H > 0$. -/
theorem gammaStationary_pos (obj : SmoothObjective) {H : ℕ} (hH : 0 < H) :
    0 < gammaStationary obj H := by
  have hH0 : (0 : ℝ) < H := Nat.cast_pos.mpr hH
  have hL : 0 < obj.L := obj.L_pos
  have hμ : 0 < obj.μ := obj.μ_pos
  exact lt_min (by positivity) (by positivity)

/-- Bound $\gamma H L \le \frac{1}{4}$ when $\gamma \le \gamma_{\mathrm{stat}}(H)$ and $H > 0$. -/
theorem gamma_mul_H_L_le_quarter (obj : SmoothObjective) {H : ℕ} (hH : 0 < H)
    {γ : ℝ} (hγ : γ ≤ gammaStationary obj H) :
    γ * (H : ℝ) * obj.L ≤ 1 / 4 := by
  have hH0 : (0 : ℝ) < H := Nat.cast_pos.mpr hH
  have hL : 0 < obj.L := obj.L_pos
  have hmul := mul_le_mul_of_nonneg_right (hγ.trans (min_le_left _ _)) (mul_nonneg hH0.le hL.le)
  have hrhs : 1 / (4 * (H : ℝ) * obj.L) * ((H : ℝ) * obj.L) = 1 / 4 := by
    field_simp [hH0.ne', hL.ne']
  linarith

/-- Bound $\gamma L \le 1$ when $1 \le H$ and $0 \le \gamma \le \gamma_{\mathrm{stat}}(H)$. -/
theorem gamma_mul_L_le_one (obj : SmoothObjective) {H : ℕ} (hH : 1 ≤ H)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ : γ ≤ gammaStationary obj H) :
    γ * obj.L ≤ 1 := by
  have hH1 : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hq := gamma_mul_H_L_le_quarter obj (by omega) hγ
  have hle : γ * 1 * obj.L ≤ γ * (H : ℝ) * obj.L :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hH1 hγ0) obj.L_pos.le
  linarith

/-- Bound $a \gamma \le \frac{1}{4}$ when $1 \le H$ and $\gamma \le \gamma_{\mathrm{stat}}(H)$. -/
theorem a_mul_gamma_le_quarter (obj : SmoothObjective) {H : ℕ} (hH : 1 ≤ H)
    {γ : ℝ} (hγ : γ ≤ gammaStationary obj H) :
    obj.a * γ ≤ 1 / 4 := by
  rcases le_or_gt 0 γ with hγ0 | hγneg
  · have hH1 : (1 : ℝ) ≤ H := by exact_mod_cast hH
    have hq := gamma_mul_H_L_le_quarter obj (by omega) hγ
    have haL : obj.a * γ ≤ obj.L * γ := mul_le_mul_of_nonneg_right obj.a_le_L hγ0
    have hHL : γ * 1 * obj.L ≤ γ * (H : ℝ) * obj.L :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hH1 hγ0) obj.L_pos.le
    linarith
  · linarith [mul_neg_of_pos_of_neg obj.a_pos hγneg]

private lemma gamma_sq_H_sq_L_le_half_mu (obj : SmoothObjective) {H : ℕ} (hH : 0 < H)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ : γ ≤ gammaStationary obj H) :
    γ ^ 2 * (H : ℝ) ^ 2 * obj.L * (9 * obj.L + 8) ≤ (1 / 2 : ℝ) * obj.μ * (H : ℝ) * γ := by
  have hH0 : (0 : ℝ) < H := Nat.cast_pos.mpr hH
  have hL : 0 < obj.L := obj.L_pos
  have hden : 0 < 2 * (H : ℝ) * obj.L * (9 * obj.L + 8) := by positivity
  have hm := mul_le_mul_of_nonneg_right (hγ.trans (min_le_right _ _)) hden.le
  rw [div_mul_cancel₀ _ hden.ne'] at hm
  have hm2 := mul_le_mul_of_nonneg_left hm (show 0 ≤ (1 / 2 : ℝ) * (H : ℝ) * γ by positivity)
  linarith

private lemma mu_mul_H_gamma_le_quarter (obj : SmoothObjective) {H : ℕ} (hH : 0 < H)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ : γ ≤ gammaStationary obj H) :
    obj.μ * (H : ℝ) * γ ≤ 1 / 4 := by
  have hle : γ * (H : ℝ) * obj.μ ≤ γ * (H : ℝ) * obj.L :=
    mul_le_mul_of_nonneg_left obj.μ_le_L (mul_nonneg hγ0 (Nat.cast_nonneg H))
  linarith [gamma_mul_H_L_le_quarter obj hH hγ]

end StepSizeThreshold

section ScalingAndContraction

/-- Linear scaling $(x, \xi) \mapsto (x, s \xi)$ on `ZeroSumState N`. -/
def scaleZeroSumState {N : ℕ} (s : ℝ) (z : ZeroSumState N) : ZeroSumState N :=
  (z.1, s • z.2)

/-- Unfolding equation for `scaleZeroSumState`. -/
theorem scaleZeroSumState_def {N : ℕ} (s : ℝ) (z : ZeroSumState N) :
    scaleZeroSumState s z = (z.1, s • z.2) := by rfl

/-- First-coordinate projection of `scaleZeroSumState`. -/
@[simp]
theorem scaleZeroSumState_fst {N : ℕ} (s : ℝ) (z : ZeroSumState N) :
    (scaleZeroSumState s z).1 = z.1 := by rfl

/-- Second-coordinate projection of `scaleZeroSumState`. -/
@[simp]
theorem scaleZeroSumState_snd {N : ℕ} (s : ℝ) (z : ZeroSumState N) :
    (scaleZeroSumState s z).2 = s • z.2 := by rfl

private lemma scaleZeroSumState_zero_right {N : ℕ} (s : ℝ) :
    scaleZeroSumState (N := N) s 0 = 0 := by
  ext1
  · rfl
  · exact smul_zero s

/-- Continuity of `scaleZeroSumState s`. -/
theorem continuous_scaleZeroSumState {N : ℕ} (s : ℝ) :
    Continuous (scaleZeroSumState (N := N) s) :=
  continuous_fst.prodMk ((continuous_const (y := s)).smul continuous_snd)

/-- Measurability of `scaleZeroSumState s`. -/
theorem measurable_scaleZeroSumState {N : ℕ} (s : ℝ) :
    Measurable (scaleZeroSumState (N := N) s) :=
  (continuous_scaleZeroSumState s).measurable

/-- `scaleZeroSumState s` is Lipschitz with constant $\max(1, \|s\|)$. -/
theorem lipschitzWith_scaleZeroSumState {N : ℕ} (s : ℝ) :
    LipschitzWith (max 1 ‖s‖₊) (scaleZeroSumState (N := N) s) := by
  refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
  rw [Prod.dist_eq, scaleZeroSumState_fst, scaleZeroSumState_fst,
    scaleZeroSumState_snd, scaleZeroSumState_snd, NNReal.coe_max, NNReal.coe_one, coe_nnNorm]
  refine max_le ?_ ?_
  · calc dist z₁.1 z₂.1
        = 1 * dist z₁.1 z₂.1 := (one_mul _).symm
      _ ≤ max 1 ‖s‖ * dist z₁ z₂ :=
          mul_le_mul (le_max_left 1 ‖s‖) (le_max_left _ _) dist_nonneg (by positivity)
  · rw [dist_eq_norm, ← smul_sub, norm_smul, ← dist_eq_norm]
    exact mul_le_mul (le_max_right 1 ‖s‖) (le_max_right _ _) dist_nonneg (by positivity)

/-- Left inverse identity `scaleZeroSumState s⁻¹ (scaleZeroSumState s z) = z` for $s \ne 0$. -/
theorem scaleZeroSumState_inv_left {N : ℕ} {s : ℝ} (hs : s ≠ 0) (z : ZeroSumState N) :
    scaleZeroSumState s⁻¹ (scaleZeroSumState s z) = z := by
  ext1
  · rfl
  · exact inv_smul_smul₀ hs z.2

/-- Right inverse identity `scaleZeroSumState s (scaleZeroSumState s⁻¹ z) = z` for $s \ne 0$. -/
theorem scaleZeroSumState_inv_right {N : ℕ} {s : ℝ} (hs : s ≠ 0) (z : ZeroSumState N) :
    scaleZeroSumState s (scaleZeroSumState s⁻¹ z) = z := by
  ext1
  · rfl
  · exact smul_inv_smul₀ hs z.2

/-- Control-coordinate scaling factor $s := \frac{1}{4 (L + 1) \sqrt{N}}$ used for synchronous
contraction. -/
def stateScaleFactor (obj : SmoothObjective) (N : ℕ) : ℝ :=
  1 / (4 * (obj.L + 1) * Real.sqrt N)

/-- Unfolding equation for `stateScaleFactor`. -/
theorem stateScaleFactor_def (obj : SmoothObjective) (N : ℕ) :
    stateScaleFactor obj N = 1 / (4 * (obj.L + 1) * Real.sqrt N) := by rfl

private lemma stateScaleFactor_pos (obj : SmoothObjective) {N : ℕ} (hN : 0 < N) :
    0 < stateScaleFactor obj N := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hL : 0 < obj.L := obj.L_pos
  dsimp only [stateScaleFactor]; positivity

private lemma stateScaleFactor_inv (obj : SmoothObjective) (N : ℕ) :
    (stateScaleFactor obj N)⁻¹ = 4 * (obj.L + 1) * Real.sqrt N := by
  dsimp only [stateScaleFactor]; rw [one_div, inv_inv]

/-- Conjugated one-round deterministic transition map
$z \mapsto S_s(\mathrm{nextState}(S_{s^{-1}}(z), \omega))$ with $s = \mathrm{stateScaleFactor}$. -/
def conjNextState (obj : SmoothObjective) {N H : ℕ} (γ : ℝ)
    (z : ZeroSumState N) (ω : NoiseArray N H) : ZeroSumState N :=
  scaleZeroSumState (stateScaleFactor obj N)
    (nextState obj (H := H) γ (scaleZeroSumState (stateScaleFactor obj N)⁻¹ z) ω)

/-- Unfolding equation for `conjNextState`. -/
theorem conjNextState_def (obj : SmoothObjective) {N H : ℕ} (γ : ℝ)
    (z : ZeroSumState N) (ω : NoiseArray N H) :
    conjNextState obj (H := H) γ z ω =
      scaleZeroSumState (stateScaleFactor obj N)
        (nextState obj (H := H) γ (scaleZeroSumState (stateScaleFactor obj N)⁻¹ z) ω) := by rfl

private lemma continuous_conjNextState (obj : SmoothObjective) {N H : ℕ} (γ : ℝ) :
    Continuous (fun p : ZeroSumState N × NoiseArray N H ↦ conjNextState obj γ p.1 p.2) :=
  (continuous_scaleZeroSumState _).comp
    ((continuous_nextState obj (H := H) γ).comp
      (((continuous_scaleZeroSumState _).comp continuous_fst).prodMk continuous_snd))

private lemma continuous_conjNextState_right (obj : SmoothObjective) {N H : ℕ} (γ : ℝ)
    (z : ZeroSumState N) :
    Continuous (conjNextState obj (H := H) γ z) :=
  (continuous_conjNextState obj (H := H) γ).comp (continuous_const.prodMk continuous_id)

private lemma zeroSumSubspace_sum_sub_sq {N : ℕ} (ξ₁ ξ₂ : zeroSumSubspace N) :
    ∑ c : Fin N, (ξ₁.1 c - ξ₂.1 c) ^ 2 = ‖ξ₁ - ξ₂‖ ^ 2 := by
  change _ = ‖(ξ₁ - ξ₂).1‖ ^ 2
  rw [Submodule.coe_sub, EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun c _ ↦ by simp [Real.norm_eq_abs, sq_abs]

private lemma sq_sum_le_card_mul_sum_sq {ι : Type*} (s : Finset ι) (a : ι → ℝ) :
    (∑ i ∈ s, a i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (a i) ^ 2 := by
  have hnonneg : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (a i - a j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hinner : ∀ i : ι, (∑ j ∈ s, (a i - a j) ^ 2) =
      (s.card : ℝ) * (a i) ^ 2 - 2 * a i * (∑ j ∈ s, a j) + ∑ j ∈ s, (a j) ^ 2 := fun i ↦ by
    simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      nsmul_eq_mul, mul_assoc, ← Finset.mul_sum]
  simp_rw [hinner] at hnonneg
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    nsmul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum, mul_assoc, ← sq] at hnonneg
  linarith

private lemma sum_centered_sq_le {N : ℕ} (hN : 0 < N) (w : Fin N → ℝ) :
    (∑ c : Fin N, (w c - (N : ℝ)⁻¹ * ∑ c' : Fin N, w c') ^ 2) ≤ ∑ c : Fin N, (w c) ^ 2 := by
  set avg := (N : ℝ)⁻¹ * ∑ c : Fin N, w c
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hsum_w : ∑ c : Fin N, w c = (N : ℝ) * avg := by
    dsimp only [avg]; rw [mul_inv_cancel_left₀ hN0]
  have hexp : (∑ c : Fin N, (w c - avg) ^ 2) = (∑ c : Fin N, (w c) ^ 2) - (N : ℝ) * avg ^ 2 := by
    have h1 : ∀ c : Fin N, (w c - avg) ^ 2 = (w c) ^ 2 - 2 * avg * w c + avg ^ 2 :=
      fun _ ↦ by ring
    simp_rw [h1]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_fin, nsmul_eq_mul, hsum_w]
    ring
  linarith [show 0 ≤ (N : ℝ) * avg ^ 2 by positivity]

private lemma hasDerivAt_sum_finset {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {f' : ι → ℝ}
    {t : ℝ} (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i) t) :
    HasDerivAt (fun x ↦ ∑ i ∈ s, f i x) (∑ i ∈ s, f' i) t := by
  classical
  induction s using Finset.induction with
  | empty => simpa using hasDerivAt_const t (0 : ℝ)
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma abs_shifted_server_map_le (obj : SmoothObjective) {N H : ℕ}
    (hN : 0 < N) (hH : 0 < H) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ : γ ≤ gammaStationary obj H)
    (θ : Fin N → Fin H → ℝ) (δx : ℝ) :
    |δx - γ * ∑ h : Fin H, (N : ℝ)⁻¹ *
        ∑ c : Fin N, (deriv obj.f (θ c h + δx) - deriv obj.f (θ c h))| ≤
      (1 - obj.μ * (H : ℝ) * γ) * |δx| := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let ψ : ℝ → ℝ := fun t ↦
    t - γ * ∑ h : Fin H, (N : ℝ)⁻¹ * ∑ c : Fin N, deriv obj.f (θ c h + t)
  have hψ_deriv : ∀ t : ℝ, HasDerivAt ψ
      (1 - γ * ∑ h : Fin H, (N : ℝ)⁻¹ * ∑ c : Fin N, iteratedDeriv 2 obj.f (θ c h + t)) t := by
    intro t
    refine (hasDerivAt_id t).sub (HasDerivAt.const_mul γ ?_)
    refine hasDerivAt_sum_finset Finset.univ fun h _ ↦ HasDerivAt.const_mul (N : ℝ)⁻¹ ?_
    exact hasDerivAt_sum_finset Finset.univ fun c _ ↦
      (obj.hasDerivAt_deriv (θ c h + t)).comp_const_add (θ c h) t
  have hψ_bound : ∀ t : ℝ, ‖deriv ψ t‖ ≤ 1 - obj.μ * (H : ℝ) * γ := by
    intro t
    rw [(hψ_deriv t).deriv, Real.norm_eq_abs]
    set S := ∑ h : Fin H, (N : ℝ)⁻¹ * ∑ c : Fin N, iteratedDeriv 2 obj.f (θ c h + t)
    have hS_ge : (H : ℝ) * obj.μ ≤ S := by
      calc (H : ℝ) * obj.μ
          = ∑ _h : Fin H, (N : ℝ)⁻¹ * ∑ _c : Fin N, obj.μ := by
            simp [Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hN0.ne']
        _ ≤ S := Finset.sum_le_sum fun h _ ↦ mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun c _ ↦ obj.second_deriv_ge _) (inv_nonneg.mpr hN0.le)
    have hS_le : S ≤ (H : ℝ) * obj.L := by
      calc S ≤ ∑ _h : Fin H, (N : ℝ)⁻¹ * ∑ _c : Fin N, obj.L :=
            Finset.sum_le_sum fun h _ ↦ mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun c _ ↦ obj.second_deriv_le _) (inv_nonneg.mpr hN0.le)
        _ = (H : ℝ) * obj.L := by
            simp [Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hN0.ne']
    have hq := gamma_mul_H_L_le_quarter obj hH hγ
    have hμq := mu_mul_H_gamma_le_quarter obj hH hγ0 hγ
    exact abs_le.mpr ⟨by linarith [mul_le_mul_of_nonneg_left hS_le hγ0],
      by linarith [mul_le_mul_of_nonneg_left hS_ge hγ0]⟩
  have hmv := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun x _ ↦ (hψ_deriv x).differentiableAt) (fun t _ ↦ hψ_bound t)
    convex_univ (mem_univ 0) (mem_univ δx)
  have heq : ψ δx - ψ 0 =
      δx - γ * ∑ h : Fin H, (N : ℝ)⁻¹ *
        ∑ c : Fin N, (deriv obj.f (θ c h + δx) - deriv obj.f (θ c h)) := by
    dsimp only [ψ]
    simp_rw [add_zero, Finset.sum_sub_distrib, mul_sub, Finset.sum_sub_distrib]
    ring
  simpa only [Real.norm_eq_abs, sub_zero, heq] using hmv

private lemma abs_localIter_diff_sub_fst_le (obj : SmoothObjective) {N H : ℕ} (hH : 1 ≤ H)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ : γ ≤ gammaStationary obj H)
    (u₁ u₂ : ZeroSumState N) (ω : NoiseArray N H) (c : Fin N) {h : ℕ} (hh : h ≤ H) :
    |(localIter obj γ u₁ ω c h - localIter obj γ u₂ ω c h) - (u₁.1 - u₂.1)| ≤
      γ * (H : ℝ) * obj.L * |u₁.1 - u₂.1| + 2 * γ * (H : ℝ) * |u₁.2.1 c - u₂.2.1 c| := by
  have hγL : γ * obj.L ≤ 1 := gamma_mul_L_le_one obj hH hγ0 hγ
  have hq : γ * (H : ℝ) * obj.L ≤ 1 / 4 := gamma_mul_H_L_le_quarter obj (by omega) hγ
  have hhH : (h : ℝ) ≤ H := Nat.cast_le.mpr hh
  have hdiff : (localIter obj γ u₁ ω c h - localIter obj γ u₂ ω c h) - (u₁.1 - u₂.1) =
      (localIter obj γ u₁ ω c h - u₁.1) - (localIter obj γ u₂ ω c h - u₂.1) := by ring
  rw [hdiff, localIter_sub_fst_of_le obj γ u₁ ω c hh, localIter_sub_fst_of_le obj γ u₂ ω c hh]
  have hcancel :
      (-γ * (∑ j : Fin h, deriv obj.f (localIter obj γ u₁ ω c j.1)) -
          γ * (h : ℝ) * u₁.2.1 c - γ * ∑ j : Fin h, ω (c, ⟨j.1, j.2.trans_le hh⟩)) -
        (-γ * (∑ j : Fin h, deriv obj.f (localIter obj γ u₂ ω c j.1)) -
          γ * (h : ℝ) * u₂.2.1 c - γ * ∑ j : Fin h, ω (c, ⟨j.1, j.2.trans_le hh⟩)) =
        -(γ * ∑ j : Fin h, (deriv obj.f (localIter obj γ u₁ ω c j.1) -
              deriv obj.f (localIter obj γ u₂ ω c j.1)) +
          γ * (h : ℝ) * (u₁.2.1 c - u₂.2.1 c)) := by
    rw [Finset.sum_sub_distrib]; ring
  rw [hcancel, abs_neg]
  have hsum_le : |∑ j : Fin h, (deriv obj.f (localIter obj γ u₁ ω c j.1) -
        deriv obj.f (localIter obj γ u₂ ω c j.1))| ≤
      (H : ℝ) * obj.L * (|u₁.1 - u₂.1| + γ * (H : ℝ) * |u₁.2.1 c - u₂.2.1 c|) := by
    calc |∑ j : Fin h, (deriv obj.f (localIter obj γ u₁ ω c j.1) -
            deriv obj.f (localIter obj γ u₂ ω c j.1))|
        ≤ ∑ j : Fin h, |deriv obj.f (localIter obj γ u₁ ω c j.1) -
            deriv obj.f (localIter obj γ u₂ ω c j.1)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin h, obj.L * (|u₁.1 - u₂.1| + γ * (H : ℝ) * |u₁.2.1 c - u₂.2.1 c|) := by
          refine Finset.sum_le_sum fun j _ ↦ (obj.abs_deriv_sub_le _ _).trans
            (mul_le_mul_of_nonneg_left ?_ obj.L_pos.le)
          have hjH : j.1 ≤ H := j.2.le.trans hh
          refine (abs_localIter_sub_localIter_le obj hγ0 hγL u₁ u₂ ω c hjH).trans ?_
          linarith [mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hjH) hγ0)
            (abs_nonneg (u₁.2.1 c - u₂.2.1 c))]
      _ = (h : ℝ) * (obj.L * (|u₁.1 - u₂.1| + γ * (H : ℝ) * |u₁.2.1 c - u₂.2.1 c|)) := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      _ ≤ (H : ℝ) * (obj.L * (|u₁.1 - u₂.1| + γ * (H : ℝ) * |u₁.2.1 c - u₂.2.1 c|)) :=
          mul_le_mul_of_nonneg_right hhH (by have := obj.L_pos; positivity)
      _ = (H : ℝ) * obj.L * (|u₁.1 - u₂.1| + γ * (H : ℝ) * |u₁.2.1 c - u₂.2.1 c|) := by ring
  have h1 : |γ * ∑ j : Fin h, (deriv obj.f (localIter obj γ u₁ ω c j.1) -
          deriv obj.f (localIter obj γ u₂ ω c j.1)) + γ * (h : ℝ) * (u₁.2.1 c - u₂.2.1 c)| ≤
      γ * ((H : ℝ) * obj.L * (|u₁.1 - u₂.1| + γ * (H : ℝ) * |u₁.2.1 c - u₂.2.1 c|)) +
        γ * (H : ℝ) * |u₁.2.1 c - u₂.2.1 c| := by
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg hγ0]; exact mul_le_mul_of_nonneg_left hsum_le hγ0
    · rw [abs_mul, abs_mul, abs_of_nonneg hγ0, abs_of_nonneg (Nat.cast_nonneg h)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hhH hγ0) (abs_nonneg _)
  have h2 : (γ * (H : ℝ) * obj.L) * (γ * (H : ℝ) * |u₁.2.1 c - u₂.2.1 c|) ≤
      γ * (H : ℝ) * |u₁.2.1 c - u₂.2.1 c| :=
    mul_le_of_le_one_left (by positivity) (by linarith)
  linarith

private lemma avg_abs_rescaled_control_le (obj : SmoothObjective) {N : ℕ} (hN : 0 < N)
    (z₁ z₂ : ZeroSumState N) :
    let u₁ := scaleZeroSumState (stateScaleFactor obj N)⁻¹ z₁
    let u₂ := scaleZeroSumState (stateScaleFactor obj N)⁻¹ z₂
    (N : ℝ)⁻¹ * ∑ c : Fin N, |u₁.2.1 c - u₂.2.1 c| ≤ 4 * (obj.L + 1) * dist z₁ z₂ := by
  intro u₁ u₂
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  set M := dist z₁ z₂
  have hM0 : 0 ≤ M := dist_nonneg
  have hd2 : ‖z₁.2 - z₂.2‖ ≤ M := by
    dsimp only [M]; rw [← dist_eq_norm, Prod.dist_eq]; exact le_max_right _ _
  have hs_inv_pos : 0 < (stateScaleFactor obj N)⁻¹ := by
    rw [stateScaleFactor_inv]; have := obj.L_pos; positivity
  have hξ_norm : ‖u₁.2 - u₂.2‖ ≤ 4 * (obj.L + 1) * Real.sqrt N * M := by
    have hsub : u₁.2 - u₂.2 = (stateScaleFactor obj N)⁻¹ • (z₁.2 - z₂.2) := by
      dsimp only [u₁, u₂]; rw [scaleZeroSumState_snd, scaleZeroSumState_snd, ← smul_sub]
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hs_inv_pos, stateScaleFactor_inv]
    exact mul_le_mul_of_nonneg_left hd2 (by have := obj.L_pos; positivity)
  have hcs := sq_sum_le_card_mul_sum_sq Finset.univ (fun c : Fin N ↦ |u₁.2.1 c - u₂.2.1 c|)
  simp only [Finset.card_fin, sq_abs] at hcs
  rw [zeroSumSubspace_sum_sub_sq] at hcs
  have hsq : (∑ c : Fin N, |u₁.2.1 c - u₂.2.1 c|) ^ 2 ≤ (4 * (obj.L + 1) * (N : ℝ) * M) ^ 2 := by
    calc (∑ c : Fin N, |u₁.2.1 c - u₂.2.1 c|) ^ 2
        ≤ (N : ℝ) * ‖u₁.2 - u₂.2‖ ^ 2 := hcs
      _ ≤ (N : ℝ) * (4 * (obj.L + 1) * Real.sqrt N * M) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hξ_norm 2) hN0.le
      _ = (4 * (obj.L + 1) * (N : ℝ) * M) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt hN0.le]; ring
  have hsum_le : ∑ c : Fin N, |u₁.2.1 c - u₂.2.1 c| ≤ 4 * (obj.L + 1) * (N : ℝ) * M := by
    have hrhs : 0 ≤ 4 * (obj.L + 1) * (N : ℝ) * M := by have := obj.L_pos; positivity
    nlinarith [Finset.sum_nonneg fun c (_ : c ∈ Finset.univ) ↦ abs_nonneg (u₁.2.1 c - u₂.2.1 c)]
  refine (mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hN0.le)).trans_eq ?_
  field_simp [hN0.ne']

private lemma abs_conjNextState_fst_sub_le (obj : SmoothObjective) {N H : ℕ}
    (hN : 2 ≤ N) (hH : 2 ≤ H) {γ : ℝ} (hγ0 : 0 < γ) (hγ : γ ≤ gammaStationary obj H)
    (z₁ z₂ : ZeroSumState N) (ω : NoiseArray N H) :
    |(conjNextState obj (H := H) γ z₁ ω).1 - (conjNextState obj (H := H) γ z₂ ω).1| ≤
      (1 - (1 / 2 : ℝ) * obj.μ * (H : ℝ) * γ) * dist z₁ z₂ := by
  have hN_pos : 0 < N := by omega
  have hH_pos : 0 < H := by omega
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  set u₁ := scaleZeroSumState (stateScaleFactor obj N)⁻¹ z₁
  set u₂ := scaleZeroSumState (stateScaleFactor obj N)⁻¹ z₂
  set M := dist z₁ z₂
  set δx := u₁.1 - u₂.1
  have hδx_le : |δx| ≤ M := by
    dsimp only [δx, u₁, u₂, M]
    rw [scaleZeroSumState_fst, scaleZeroSumState_fst, ← Real.dist_eq, Prod.dist_eq]
    exact le_max_left _ _
  have havg_ξ : (N : ℝ)⁻¹ * ∑ c : Fin N, |u₁.2.1 c - u₂.2.1 c| ≤ 4 * (obj.L + 1) * M :=
    avg_abs_rescaled_control_le obj hN_pos z₁ z₂
  have hmain :
      |δx - γ * ∑ h : Fin H, (N : ℝ)⁻¹ *
          ∑ c : Fin N, (deriv obj.f (localIter obj γ u₂ ω c h.1 + δx) -
            deriv obj.f (localIter obj γ u₂ ω c h.1))| ≤
        (1 - obj.μ * (H : ℝ) * γ) * M := by
    refine (abs_shifted_server_map_le obj hN_pos hH_pos hγ0.le hγ
      (fun c h ↦ localIter obj γ u₂ ω c h.1) δx).trans ?_
    exact mul_le_mul_of_nonneg_left hδx_le
      (by linarith [mu_mul_H_gamma_le_quarter obj hH_pos hγ0.le hγ])
  have hrem :
      |γ * ∑ h : Fin H, (N : ℝ)⁻¹ * ∑ c : Fin N,
          (deriv obj.f (localIter obj γ u₁ ω c h.1) -
            deriv obj.f (localIter obj γ u₂ ω c h.1 + δx))| ≤
        (1 / 2 : ℝ) * obj.μ * (H : ℝ) * γ * M := by
    have hstep_h : ∀ h : Fin H,
        |(N : ℝ)⁻¹ * ∑ c : Fin N, (deriv obj.f (localIter obj γ u₁ ω c h.1) -
            deriv obj.f (localIter obj γ u₂ ω c h.1 + δx))| ≤
          γ * (H : ℝ) * obj.L * (9 * obj.L + 8) * M := by
      intro h
      rw [abs_mul, abs_of_pos (inv_pos.mpr hN0)]
      have hc_le : ∑ c : Fin N, |deriv obj.f (localIter obj γ u₁ ω c h.1) -
            deriv obj.f (localIter obj γ u₂ ω c h.1 + δx)| ≤
          ∑ c : Fin N, obj.L *
            (γ * (H : ℝ) * obj.L * M + 2 * γ * (H : ℝ) * |u₁.2.1 c - u₂.2.1 c|) := by
        refine Finset.sum_le_sum fun c _ ↦ (obj.abs_deriv_sub_le _ _).trans
          (mul_le_mul_of_nonneg_left ?_ obj.L_pos.le)
        rw [show localIter obj γ u₁ ω c h.1 - (localIter obj γ u₂ ω c h.1 + δx) =
          (localIter obj γ u₁ ω c h.1 - localIter obj γ u₂ ω c h.1) - (u₁.1 - u₂.1) by
          dsimp only [δx]; ring]
        refine (abs_localIter_diff_sub_fst_le obj (by omega) hγ0.le hγ u₁ u₂ ω c h.2.le).trans ?_
        linarith [mul_le_mul_of_nonneg_left hδx_le
          (show 0 ≤ γ * (H : ℝ) * obj.L by have := obj.L_pos; positivity)]
      calc (N : ℝ)⁻¹ * |∑ c : Fin N, (deriv obj.f (localIter obj γ u₁ ω c h.1) -
              deriv obj.f (localIter obj γ u₂ ω c h.1 + δx))|
          ≤ (N : ℝ)⁻¹ * ∑ c : Fin N, obj.L *
              (γ * (H : ℝ) * obj.L * M + 2 * γ * (H : ℝ) * |u₁.2.1 c - u₂.2.1 c|) :=
            mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans hc_le)
              (inv_nonneg.mpr hN0.le)
        _ = obj.L * (γ * (H : ℝ) * obj.L * M +
              2 * γ * (H : ℝ) * ((N : ℝ)⁻¹ * ∑ c : Fin N, |u₁.2.1 c - u₂.2.1 c|)) := by
            rw [← Finset.mul_sum]
            simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
              ← Finset.mul_sum]
            field_simp [hN0.ne']
        _ ≤ obj.L * (γ * (H : ℝ) * obj.L * M + 2 * γ * (H : ℝ) * (4 * (obj.L + 1) * M)) := by
            refine mul_le_mul_of_nonneg_left ?_ obj.L_pos.le
            linarith [mul_le_mul_of_nonneg_left havg_ξ (show 0 ≤ 2 * γ * (H : ℝ) by positivity)]
        _ = γ * (H : ℝ) * obj.L * (9 * obj.L + 8) * M := by ring
    calc |γ * ∑ h : Fin H, (N : ℝ)⁻¹ * ∑ c : Fin N,
            (deriv obj.f (localIter obj γ u₁ ω c h.1) -
              deriv obj.f (localIter obj γ u₂ ω c h.1 + δx))|
        ≤ γ * ∑ _h : Fin H, (γ * (H : ℝ) * obj.L * (9 * obj.L + 8) * M) := by
          rw [abs_mul, abs_of_pos hγ0]
          exact mul_le_mul_of_nonneg_left
            ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun h _ ↦ hstep_h h)) hγ0.le
      _ = (γ ^ 2 * (H : ℝ) ^ 2 * obj.L * (9 * obj.L + 8)) * M := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
      _ ≤ ((1 / 2 : ℝ) * obj.μ * (H : ℝ) * γ) * M :=
          mul_le_mul_of_nonneg_right (gamma_sq_H_sq_L_le_half_mu obj hH_pos hγ0.le hγ) dist_nonneg
  have hsplit :
      (conjNextState obj (H := H) γ z₁ ω).1 - (conjNextState obj (H := H) γ z₂ ω).1 =
        (δx - γ * ∑ h : Fin H, (N : ℝ)⁻¹ *
            ∑ c : Fin N, (deriv obj.f (localIter obj γ u₂ ω c h.1 + δx) -
              deriv obj.f (localIter obj γ u₂ ω c h.1))) -
          γ * ∑ h : Fin H, (N : ℝ)⁻¹ * ∑ c : Fin N,
            (deriv obj.f (localIter obj γ u₁ ω c h.1) -
              deriv obj.f (localIter obj γ u₂ ω c h.1 + δx)) := by
    rw [conjNextState_def, conjNextState_def, scaleZeroSumState_fst, scaleZeroSumState_fst,
      nextState_fst, nextState_fst]
    have hdiff : nextGlobal obj γ u₁ ω - nextGlobal obj γ u₂ ω =
        δx + ((nextGlobal obj γ u₁ ω - u₁.1) - (nextGlobal obj γ u₂ ω - u₂.1)) := by
      dsimp only [δx]; ring
    rw [hdiff, nextGlobal_sub_fst obj hN_pos γ u₁ ω, nextGlobal_sub_fst obj hN_pos γ u₂ ω]
    have hsum_eq :
        (∑ h : Fin H, avgGrad obj γ u₁ ω h.1) - (∑ h : Fin H, avgGrad obj γ u₂ ω h.1) =
          (∑ h : Fin H, (N : ℝ)⁻¹ * ∑ c : Fin N,
              (deriv obj.f (localIter obj γ u₂ ω c h.1 + δx) -
                deriv obj.f (localIter obj γ u₂ ω c h.1))) +
            ∑ h : Fin H, (N : ℝ)⁻¹ * ∑ c : Fin N,
              (deriv obj.f (localIter obj γ u₁ ω c h.1) -
                deriv obj.f (localIter obj γ u₂ ω c h.1 + δx)) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      rw [avgGrad_def, avgGrad_def, ← mul_add, ← mul_sub, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib]
      congr 1
      exact Finset.sum_congr rfl fun c _ ↦ by ring
    have hlin :
        δx + (-γ * ∑ h : Fin H, avgGrad obj γ u₁ ω h.1 - γ * ∑ h : Fin H, avgNoise ω h -
          (-γ * ∑ h : Fin H, avgGrad obj γ u₂ ω h.1 - γ * ∑ h : Fin H, avgNoise ω h)) =
          δx - γ * ((∑ h : Fin H, avgGrad obj γ u₁ ω h.1) -
            ∑ h : Fin H, avgGrad obj γ u₂ ω h.1) := by ring
    rw [hlin, hsum_eq]
    ring
  rw [hsplit]
  exact (abs_sub _ _).trans ((add_le_add hmain hrem).trans_eq (by ring))

private lemma dist_conjNextState_snd_le (obj : SmoothObjective) {N H : ℕ}
    (hN : 2 ≤ N) (hH : 2 ≤ H) {γ : ℝ} (hγ0 : 0 < γ) (hγ : γ ≤ gammaStationary obj H)
    (z₁ z₂ : ZeroSumState N) (ω : NoiseArray N H) :
    dist (conjNextState obj (H := H) γ z₁ ω).2 (conjNextState obj (H := H) γ z₂ ω).2 ≤
      (1 - (1 / 2 : ℝ) * obj.μ * (H : ℝ) * γ) * dist z₁ z₂ := by
  have hN_pos : 0 < N := by omega
  have hH_pos : 0 < H := by omega
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  have hH0 : (0 : ℝ) < H := Nat.cast_pos.mpr hH_pos
  have hγL : γ * obj.L ≤ 1 := gamma_mul_L_le_one obj (by omega) hγ0.le hγ
  have hq : γ * (H : ℝ) * obj.L ≤ 1 / 4 := gamma_mul_H_L_le_quarter obj hH_pos hγ
  set s := stateScaleFactor obj N
  have hs_pos : 0 < s := stateScaleFactor_pos obj hN_pos
  set u₁ := scaleZeroSumState s⁻¹ z₁
  set u₂ := scaleZeroSumState s⁻¹ z₂
  set M := dist z₁ z₂
  have hδx_le : |u₁.1 - u₂.1| ≤ M := by
    dsimp only [u₁, u₂, M]
    rw [scaleZeroSumState_fst, scaleZeroSumState_fst, ← Real.dist_eq, Prod.dist_eq]
    exact le_max_left _ _
  have hd2_le : ‖z₁.2 - z₂.2‖ ≤ M := by
    dsimp only [M]; rw [← dist_eq_norm, Prod.dist_eq]; exact le_max_right _ _
  let w : Fin H → Fin N → ℝ := fun h c ↦
    deriv obj.f (localIter obj γ u₁ ω c h.1) - deriv obj.f (localIter obj γ u₂ ω c h.1)
  have hw_sq : ∀ h : Fin H, ∑ c : Fin N, (w h c) ^ 2 ≤
      2 * (N : ℝ) * obj.L ^ 2 * M ^ 2 + (1 / 8 : ℝ) * ∑ c : Fin N, (u₁.2.1 c - u₂.2.1 c) ^ 2 := by
    intro h
    have hc_le : ∀ c : Fin N,
        (w h c) ^ 2 ≤ 2 * obj.L ^ 2 * M ^ 2 + (1 / 8 : ℝ) * (u₁.2.1 c - u₂.2.1 c) ^ 2 := by
      intro c
      have hw_abs : |w h c| ≤ obj.L * M + (1 / 4 : ℝ) * |u₁.2.1 c - u₂.2.1 c| := by
        have h1 := (obj.abs_deriv_sub_le _ _).trans (mul_le_mul_of_nonneg_left
          (abs_localIter_sub_localIter_le obj hγ0.le hγL u₁ u₂ ω c h.2.le) obj.L_pos.le)
        have h2 : γ * (h.1 : ℝ) * |u₁.2.1 c - u₂.2.1 c| ≤ γ * (H : ℝ) * |u₁.2.1 c - u₂.2.1 c| :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h.2.le) hγ0.le) (abs_nonneg _)
        have h3 := mul_le_mul_of_nonneg_left (add_le_add hδx_le h2) obj.L_pos.le
        have h4 := mul_le_mul_of_nonneg_right hq (abs_nonneg (u₁.2.1 c - u₂.2.1 c))
        dsimp only [w]; linarith
      calc (w h c) ^ 2
          = |w h c| ^ 2 := (sq_abs _).symm
        _ ≤ (obj.L * M + (1 / 4 : ℝ) * |u₁.2.1 c - u₂.2.1 c|) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) hw_abs 2
        _ ≤ 2 * (obj.L * M) ^ 2 + 2 * ((1 / 4 : ℝ) * |u₁.2.1 c - u₂.2.1 c|) ^ 2 := by
            nlinarith [sq_nonneg (obj.L * M - (1 / 4 : ℝ) * |u₁.2.1 c - u₂.2.1 c|)]
        _ = 2 * obj.L ^ 2 * M ^ 2 + (1 / 8 : ℝ) * (u₁.2.1 c - u₂.2.1 c) ^ 2 := by
            rw [mul_pow, mul_pow, sq_abs]; ring
    refine (Finset.sum_le_sum fun c _ ↦ hc_le c).trans_eq ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    ring
  have hsum_δξ :
      ∑ c : Fin N, (nextControlVec obj γ u₁ ω c - nextControlVec obj γ u₂ ω c) ^ 2 ≤
        2 * (N : ℝ) * obj.L ^ 2 * M ^ 2 +
          (1 / 8 : ℝ) * ∑ c : Fin N, (u₁.2.1 c - u₂.2.1 c) ^ 2 := by
    have hc_cs : ∀ c : Fin N,
        (nextControlVec obj γ u₁ ω c - nextControlVec obj γ u₂ ω c) ^ 2 ≤
          (H : ℝ)⁻¹ * ∑ h : Fin H, (w h c - (N : ℝ)⁻¹ * ∑ c' : Fin N, w h c') ^ 2 := by
      intro c
      have hdis : nextControlVec obj γ u₁ ω c - nextControlVec obj γ u₂ ω c =
          -(H : ℝ)⁻¹ * ∑ h : Fin H, (w h c - (N : ℝ)⁻¹ * ∑ c' : Fin N, w h c') := by
        rw [nextControlVec_eq_disagreement obj hN_pos hH_pos hγ0.ne' u₁ ω c,
          nextControlVec_eq_disagreement obj hN_pos hH_pos hγ0.ne' u₂ ω c]
        have hsub_eq :
            (-(H : ℝ)⁻¹ * (∑ h : Fin H,
                (deriv obj.f (localIter obj γ u₁ ω c h.1) - avgGrad obj γ u₁ ω h.1)) -
              (H : ℝ)⁻¹ * ∑ h : Fin H, (ω (c, h) - avgNoise ω h)) -
            (-(H : ℝ)⁻¹ * (∑ h : Fin H,
                (deriv obj.f (localIter obj γ u₂ ω c h.1) - avgGrad obj γ u₂ ω h.1)) -
              (H : ℝ)⁻¹ * ∑ h : Fin H, (ω (c, h) - avgNoise ω h)) =
            -(H : ℝ)⁻¹ * (∑ h : Fin H,
                (deriv obj.f (localIter obj γ u₁ ω c h.1) - avgGrad obj γ u₁ ω h.1) -
              ∑ h : Fin H,
                (deriv obj.f (localIter obj γ u₂ ω c h.1) - avgGrad obj γ u₂ ω h.1)) := by ring
        rw [hsub_eq, ← Finset.sum_sub_distrib]
        congr 1
        refine Finset.sum_congr rfl fun h _ ↦ ?_
        rw [avgGrad_def, avgGrad_def]
        dsimp only [w]
        rw [Finset.sum_sub_distrib]
        ring
      rw [hdis, mul_pow, neg_sq]
      have hcs := sq_sum_le_card_mul_sum_sq Finset.univ
        (fun h : Fin H ↦ w h c - (N : ℝ)⁻¹ * ∑ c' : Fin N, w h c')
      simp only [Finset.card_fin] at hcs
      exact (mul_le_mul_of_nonneg_left hcs (by positivity)).trans_eq
        (by rw [sq, mul_assoc, inv_mul_cancel_left₀ hH0.ne'])
    calc ∑ c : Fin N, (nextControlVec obj γ u₁ ω c - nextControlVec obj γ u₂ ω c) ^ 2
        ≤ (H : ℝ)⁻¹ * ∑ h : Fin H,
            ∑ c : Fin N, (w h c - (N : ℝ)⁻¹ * ∑ c' : Fin N, w h c') ^ 2 := by
          refine (Finset.sum_le_sum fun c _ ↦ hc_cs c).trans_eq ?_
          rw [← Finset.mul_sum, Finset.sum_comm]
      _ ≤ (H : ℝ)⁻¹ * ∑ _h : Fin H, (2 * (N : ℝ) * obj.L ^ 2 * M ^ 2 +
            (1 / 8 : ℝ) * ∑ c : Fin N, (u₁.2.1 c - u₂.2.1 c) ^ 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun h _ ↦
            (sum_centered_sq_le hN_pos (w h)).trans (hw_sq h)) (inv_nonneg.mpr hH0.le)
      _ = 2 * (N : ℝ) * obj.L ^ 2 * M ^ 2 +
            (1 / 8 : ℝ) * ∑ c : Fin N, (u₁.2.1 c - u₂.2.1 c) ^ 2 := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, inv_mul_cancel_left₀ hH0.ne']
  have hnorm_sq :
      dist (conjNextState obj (H := H) γ z₁ ω).2 (conjNextState obj (H := H) γ z₂ ω).2 ^ 2 ≤
        ((1 / 2 : ℝ) * M) ^ 2 := by
    have hd_eq :
        dist (conjNextState obj (H := H) γ z₁ ω).2 (conjNextState obj (H := H) γ z₂ ω).2 ^ 2 =
          s ^ 2 * ∑ c : Fin N, (nextControlVec obj γ u₁ ω c - nextControlVec obj γ u₂ ω c) ^ 2 := by
      rw [conjNextState_def, conjNextState_def, scaleZeroSumState_snd, scaleZeroSumState_snd,
        nextState_snd, nextState_snd, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs,
        abs_of_pos hs_pos, mul_pow, ← zeroSumSubspace_sum_sub_sq]
      simp only [u₁, u₂, s, nextControlSubspace_coe_apply]
    have hs_u : s ^ 2 * ∑ c : Fin N, (u₁.2.1 c - u₂.2.1 c) ^ 2 = ‖z₁.2 - z₂.2‖ ^ 2 := by
      have h2 : u₁.2 - u₂.2 = s⁻¹ • (z₁.2 - z₂.2) := by
        dsimp only [u₁, u₂]; rw [scaleZeroSumState_snd, scaleZeroSumState_snd, ← smul_sub]
      rw [zeroSumSubspace_sum_sub_sq, h2, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hs_pos), mul_pow, ← mul_assoc, ← mul_pow,
        mul_inv_cancel₀ hs_pos.ne', one_pow, one_mul]
    have hs_L : s ^ 2 * (2 * (N : ℝ) * obj.L ^ 2) ≤ 1 / 8 := by
      have hs_sq : s ^ 2 = 1 / (16 * (obj.L + 1) ^ 2 * (N : ℝ)) := by
        dsimp only [s, stateScaleFactor]
        rw [div_pow, one_pow, mul_pow, mul_pow, Real.sq_sqrt hN0.le]; ring
      have hden : 0 < 16 * (obj.L + 1) ^ 2 * (N : ℝ) := by have := obj.L_pos; positivity
      rw [hs_sq, one_div_mul_eq_div, div_le_iff₀ hden]
      have : obj.L ^ 2 ≤ (obj.L + 1) ^ 2 := by have := obj.L_pos; nlinarith
      nlinarith
    rw [hd_eq]
    calc s ^ 2 * ∑ c : Fin N, (nextControlVec obj γ u₁ ω c - nextControlVec obj γ u₂ ω c) ^ 2
        ≤ (s ^ 2 * (2 * (N : ℝ) * obj.L ^ 2)) * M ^ 2 +
            (1 / 8 : ℝ) * (s ^ 2 * ∑ c : Fin N, (u₁.2.1 c - u₂.2.1 c) ^ 2) := by
          linarith [mul_le_mul_of_nonneg_left hsum_δξ (sq_nonneg s)]
      _ ≤ (1 / 8 : ℝ) * M ^ 2 + (1 / 8 : ℝ) * M ^ 2 := by
          rw [hs_u]
          exact add_le_add (mul_le_mul_of_nonneg_right hs_L (sq_nonneg M))
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hd2_le 2) (by norm_num))
      _ = ((1 / 2 : ℝ) * M) ^ 2 := by ring
  have hd_half :
      dist (conjNextState obj (H := H) γ z₁ ω).2 (conjNextState obj (H := H) γ z₂ ω).2 ≤
        (1 / 2 : ℝ) * M := by
    nlinarith [dist_nonneg (x := (conjNextState obj (H := H) γ z₁ ω).2)
      (y := (conjNextState obj (H := H) γ z₂ ω).2), dist_nonneg (x := z₁) (y := z₂)]
  exact hd_half.trans (mul_le_mul_of_nonneg_right
    (by linarith [mu_mul_H_gamma_le_quarter obj hH_pos hγ0.le hγ]) dist_nonneg)

/-- Pointwise deterministic synchronous contraction of `conjNextState`: for every noise realization
$\omega$ and pair of rescaled states $z_1, z_2 \in \mathcal{X}_0$,
$\mathrm{dist}(F(z_1, \omega), F(z_2, \omega)) \le (1 - \frac{1}{2}\mu H \gamma)\,
\mathrm{dist}(z_1, z_2)$ when $2 \le N$, $2 \le H$, and $0 < \gamma \le \gamma_{\mathrm{stat}}(H)$.
-/
theorem dist_conjNextState_le (obj : SmoothObjective) {N H : ℕ}
    (hN : 2 ≤ N) (hH : 2 ≤ H) {γ : ℝ} (hγ0 : 0 < γ) (hγ : γ ≤ gammaStationary obj H)
    (z₁ z₂ : ZeroSumState N) (ω : NoiseArray N H) :
    dist (conjNextState obj (H := H) γ z₁ ω) (conjNextState obj (H := H) γ z₂ ω) ≤
      (1 - (1 / 2 : ℝ) * obj.μ * (H : ℝ) * γ) * dist z₁ z₂ := by
  rw [Prod.dist_eq, Real.dist_eq]
  exact max_le (abs_conjNextState_fst_sub_le obj hN hH hγ0 hγ z₁ z₂ ω)
    (dist_conjNextState_snd_le obj hN hH hγ0 hγ z₁ z₂ ω)

end ScalingAndContraction

section ConjugatedKernelAndLocalization

private def conjKernel (obj : SmoothObjective) (noise : BoundedNoiseLaw) (N H : ℕ) (γ : ℝ) :
    Kernel (ZeroSumState N) (ZeroSumState N) :=
  Kernel.mk (fun z ↦ (noiseProductLaw N H noise).map (conjNextState obj (H := H) γ z)) <| by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    have hmeas_z : ∀ z : ZeroSumState N, Measurable (conjNextState obj (H := H) γ z) := fun z ↦
      (continuous_conjNextState_right obj (H := H) γ z).measurable
    have heq : (fun z : ZeroSumState N ↦
          ((noiseProductLaw N H noise).map (conjNextState obj (H := H) γ z)) s) =
        fun z : ZeroSumState N ↦
          ∫⁻ ω, s.indicator 1 (conjNextState obj (H := H) γ z ω) ∂(noiseProductLaw N H noise) := by
      ext z
      rw [Measure.map_apply (hmeas_z z) hs, ← lintegral_indicator_one (hs.preimage (hmeas_z z))]
      rfl
    rw [heq]
    exact ((measurable_const.indicator hs).comp
      (continuous_conjNextState obj (H := H) γ).measurable).lintegral_prod_right'

private lemma conjKernel_apply (obj : SmoothObjective) (noise : BoundedNoiseLaw)
    (N H : ℕ) (γ : ℝ) (z : ZeroSumState N) :
    conjKernel obj noise N H γ z =
      (noiseProductLaw N H noise).map (conjNextState obj (H := H) γ z) := by
  rw [conjKernel]; rfl

private instance instIsMarkovKernelConjKernel (obj : SmoothObjective) (noise : BoundedNoiseLaw)
    (N H : ℕ) (γ : ℝ) : IsMarkovKernel (conjKernel obj noise N H γ) :=
  ⟨fun z ↦ by
    rw [conjKernel_apply]
    exact (Measure.isProbabilityMeasure_map_iff
      (continuous_conjNextState_right obj (H := H) γ z).measurable.aemeasurable).2 inferInstance⟩

private def conjContractionRate (obj : SmoothObjective) {H : ℕ} (hH : 2 ≤ H)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ : γ ≤ gammaStationary obj H) : ℝ≥0 :=
  ⟨1 - (1 / 2 : ℝ) * obj.μ * (H : ℝ) * γ,
    by linarith [mu_mul_H_gamma_le_quarter obj (by omega) hγ0.le hγ]⟩

private lemma conjContractionRate_lt_one (obj : SmoothObjective) {H : ℕ} (hH : 2 ≤ H)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ : γ ≤ gammaStationary obj H) :
    conjContractionRate obj hH hγ0 hγ < 1 := by
  rw [← NNReal.coe_lt_coe, NNReal.coe_one]
  change 1 - (1 / 2 : ℝ) * obj.μ * (H : ℝ) * γ < 1
  have hH0 : (0 : ℝ) < H := Nat.cast_pos.mpr (by omega)
  have hμ : 0 < obj.μ := obj.μ_pos
  linarith [show 0 < (1 / 2 : ℝ) * obj.μ * (H : ℝ) * γ by positivity]

private lemma wassersteinEDist_conjKernel_le (obj : SmoothObjective) (noise : BoundedNoiseLaw)
    {N H : ℕ} (hN : 2 ≤ N) (hH : 2 ≤ H) {γ : ℝ} (hγ0 : 0 < γ) (hγ : γ ≤ gammaStationary obj H)
    (z₁ z₂ : ZeroSumState N) :
    TauCeti.wassersteinEDist 2 (conjKernel obj noise N H γ z₁) (conjKernel obj noise N H γ z₂) ≤
      (conjContractionRate obj hH hγ0 hγ : ℝ≥0∞) * edist z₁ z₂ := by
  rw [conjKernel_apply, conjKernel_apply]
  refine ProbabilityTheory.wassersteinEDist_map_le_of_ae_edist_le measurable_edist 2
    (continuous_conjNextState_right obj γ z₁).measurable
    (continuous_conjNextState_right obj γ z₂).measurable (.of_forall fun ω ↦ ?_)
  set c := conjContractionRate obj hH hγ0 hγ
  rw [edist_dist, edist_dist, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul c.coe_nonneg]
  exact ENNReal.ofReal_le_ofReal (dist_conjNextState_le obj hN hH hγ0 hγ z₁ z₂ ω)

private lemma ae_dist_conjNextState_zero_le (obj : SmoothObjective) (noise : BoundedNoiseLaw)
    (N H : ℕ) (γ : ℝ) :
    ∃ C₀ ≥ 0, ∀ᵐ ω ∂(noiseProductLaw N H noise),
      dist (conjNextState obj (H := H) γ 0 ω) 0 ≤ C₀ := by
  have hcomp : IsCompact (Metric.closedBall (0 : NoiseArray N H) noise.Bε) :=
    isCompact_closedBall 0 noise.Bε
  have hcont : Continuous (fun ω : NoiseArray N H ↦ dist (conjNextState obj (H := H) γ 0 ω) 0) :=
    (continuous_conjNextState_right obj (H := H) γ 0).dist continuous_const
  obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max C 0, le_max_right C 0, ?_⟩
  filter_upwards [ae_bounded_noiseProductLaw N H noise] with ω hω
  have hmem : ω ∈ Metric.closedBall (0 : NoiseArray N H) noise.Bε := by
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg noise.Bε_nonneg]
    exact fun i ↦ by simpa only [Real.norm_eq_abs] using hω i
  have h1 := hC ω hmem
  rw [Real.norm_eq_abs, abs_of_nonneg dist_nonneg] at h1
  exact h1.trans (le_max_left C 0)

private lemma exists_hasFiniteMoment_conjKernel (obj : SmoothObjective) (noise : BoundedNoiseLaw)
    (N H : ℕ) (γ : ℝ) :
    ∃ z₀ : ZeroSumState N, TauCeti.HasFiniteMoment 2 (conjKernel obj noise N H γ z₀) := by
  obtain ⟨C₀, _, hae⟩ := ae_dist_conjNextState_zero_le obj noise N H γ
  refine ⟨0, TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded
    (s := Metric.closedBall (0 : ZeroSumState N) C₀) (0 : ZeroSumState N)
    Metric.isBounded_closedBall ?_⟩
  rw [conjKernel_apply]
  exact (ae_map_iff (continuous_conjNextState_right obj γ 0).measurable.aemeasurable
    Metric.isClosed_closedBall.measurableSet).mpr (hae.mono fun _ hω ↦ Metric.mem_closedBall.mpr hω)

private def πConj (obj : SmoothObjective) (noise : BoundedNoiseLaw) {N H : ℕ}
    (hN : 2 ≤ N) (hH : 2 ≤ H) {γ : ℝ} (hγ0 : 0 < γ) (hγ : γ ≤ gammaStationary obj H) :
    TauCeti.WassersteinSpace 2 (ZeroSumState N) :=
  ProbabilityTheory.invariantWassersteinMeasure (p := 2) (by simp)
    (conjContractionRate_lt_one obj hH hγ0 hγ)
    (conjKernel obj noise N H γ)
    (wassersteinEDist_conjKernel_le obj noise hN hH hγ0 hγ)
    (exists_hasFiniteMoment_conjKernel obj noise N H γ)

private lemma map_scale_inv_scale {N : ℕ} {s : ℝ} (hs : s ≠ 0) (μ : Measure (ZeroSumState N)) :
    (μ.map (scaleZeroSumState s)).map (scaleZeroSumState s⁻¹) = μ := by
  rw [Measure.map_map (measurable_scaleZeroSumState s⁻¹) (measurable_scaleZeroSumState s)]
  exact (Measure.map_congr (.of_forall (scaleZeroSumState_inv_left hs))).trans Measure.map_id

private lemma map_scale_scale_inv {N : ℕ} {s : ℝ} (hs : s ≠ 0) (μ : Measure (ZeroSumState N)) :
    (μ.map (scaleZeroSumState s⁻¹)).map (scaleZeroSumState s) = μ := by
  rw [Measure.map_map (measurable_scaleZeroSumState s) (measurable_scaleZeroSumState s⁻¹)]
  exact (Measure.map_congr (.of_forall (scaleZeroSumState_inv_right hs))).trans Measure.map_id

private lemma comp_scaffoldKernel_map_scale (obj : SmoothObjective) (noise : BoundedNoiseLaw)
    {N : ℕ} (hN : 0 < N) (H : ℕ) (γ : ℝ) (μ : Measure (ZeroSumState N)) :
    ((scaffoldKernel obj noise N H γ) ∘ₘ μ).map (scaleZeroSumState (stateScaleFactor obj N)) =
      (conjKernel obj noise N H γ) ∘ₘ (μ.map (scaleZeroSumState (stateScaleFactor obj N))) := by
  have hs : stateScaleFactor obj N ≠ 0 := (stateScaleFactor_pos obj hN).ne'
  rw [Measure.map_bind (scaffoldKernel obj noise N H γ).aemeasurable
      (measurable_scaleZeroSumState (stateScaleFactor obj N)).aemeasurable,
    Measure.bind_map (measurable_scaleZeroSumState (stateScaleFactor obj N)).aemeasurable
      (conjKernel obj noise N H γ).aemeasurable]
  refine Measure.bind_congr_right (.of_forall fun z ↦ ?_)
  dsimp only
  rw [scaffoldKernel_apply, conjKernel_apply,
    Measure.map_map (measurable_scaleZeroSumState (stateScaleFactor obj N))
      (continuous_nextState_right obj (H := H) γ z).measurable]
  refine Measure.map_congr (.of_forall fun ω ↦ ?_)
  simp only [Function.comp_apply, conjNextState_def]
  rw [scaleZeroSumState_inv_left hs z]

private lemma pow_scaffoldKernel_map_scale (obj : SmoothObjective) (noise : BoundedNoiseLaw)
    {N : ℕ} (hN : 0 < N) (H : ℕ) (γ : ℝ) (μ : Measure (ZeroSumState N)) :
    ∀ n : ℕ,
      (((scaffoldKernel obj noise N H γ ^ n : Kernel _ _) ∘ₘ μ).map
          (scaleZeroSumState (stateScaleFactor obj N))) =
        ((conjKernel obj noise N H γ ^ n : Kernel _ _) ∘ₘ
          (μ.map (scaleZeroSumState (stateScaleFactor obj N))))
  | 0 => by simp only [pow_zero, Kernel.one_def, Measure.id_comp]
  | n + 1 => by
    have hpow_step : ∀ (κ : Kernel (ZeroSumState N) (ZeroSumState N)) [IsMarkovKernel κ]
        (ν : Measure (ZeroSumState N)),
        ((κ ^ (n + 1) : Kernel _ _) ∘ₘ ν) = κ ∘ₘ ((κ ^ n : Kernel _ _) ∘ₘ ν) := fun κ _ ν ↦ by
      rw [pow_succ']
      change ((κ ∘ₖ (κ ^ n)) ∘ₘ ν) = _
      rw [Measure.bind_bind (κ ^ n).aemeasurable κ.aemeasurable]; congr 1
    rw [hpow_step (scaffoldKernel obj noise N H γ), comp_scaffoldKernel_map_scale obj noise hN H γ,
      pow_scaffoldKernel_map_scale obj noise hN H γ μ n, hpow_step (conjKernel obj noise N H γ)]

private lemma pow_scaffoldKernel_eq_map_inv (obj : SmoothObjective) (noise : BoundedNoiseLaw)
    {N : ℕ} (hN : 0 < N) (H : ℕ) (γ : ℝ) (μ : Measure (ZeroSumState N)) (n : ℕ) :
    ((scaffoldKernel obj noise N H γ ^ n : Kernel _ _) ∘ₘ μ) =
      (((conjKernel obj noise N H γ ^ n : Kernel _ _) ∘ₘ
          (μ.map (scaleZeroSumState (stateScaleFactor obj N)))).map
        (scaleZeroSumState (stateScaleFactor obj N)⁻¹)) := by
  rw [← pow_scaffoldKernel_map_scale obj noise hN H γ μ n,
    map_scale_inv_scale (stateScaleFactor_pos obj hN).ne']

private lemma ae_compact_of_invariant_scaffoldKernel (obj : SmoothObjective)
    (noise : BoundedNoiseLaw) {N H : ℕ} (hN : 2 ≤ N) (hH : 2 ≤ H)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ : γ ≤ gammaStationary obj H)
    {ν : Measure (ZeroSumState N)} [IsProbabilityMeasure ν]
    (hν : (scaffoldKernel obj noise N H γ).Invariant ν) :
    ∃ R ≥ 0, ∀ᵐ z ∂ν, dist z 0 ≤ R := by
  have hN_pos : 0 < N := by omega
  have hH_pos : 0 < H := by omega
  have hs : stateScaleFactor obj N ≠ 0 := (stateScaleFactor_pos obj hN_pos).ne'
  set ρ : ℝ := 1 - (1 / 2 : ℝ) * obj.μ * (H : ℝ) * γ
  have hρ0 : 0 ≤ ρ := by
    dsimp only [ρ]
    linarith [mu_mul_H_gamma_le_quarter obj hH_pos hγ0.le hγ]
  have hρ1 : ρ < 1 := by
    dsimp only [ρ]
    have hH0 : (0 : ℝ) < H := Nat.cast_pos.mpr hH_pos
    have hμ : 0 < obj.μ := obj.μ_pos
    linarith [show 0 < (1 / 2 : ℝ) * obj.μ * (H : ℝ) * γ by positivity]
  have h1mρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  obtain ⟨C₀, hC₀, hae₀⟩ := ae_dist_conjNextState_zero_le obj noise N H γ
  set R_lyap : ℝ := C₀ / (1 - ρ)
  let V : ZeroSumState N → ℝ := fun z ↦ dist (scaleZeroSumState (stateScaleFactor obj N) z) 0
  have hV_meas : Measurable V :=
    ((continuous_scaleZeroSumState _).dist continuous_const).measurable
  have hdrift : ∀ z : ZeroSumState N,
      ∀ᵐ y ∂((scaffoldKernel obj noise N H γ ^ 1 : Kernel _ _) z),
        V y ≤ ρ * V z + (1 - ρ) * R_lyap := by
    intro z
    rw [pow_one, scaffoldKernel_apply]
    refine (ae_map_iff (continuous_nextState_right obj γ z).measurable.aemeasurable
      (hV_meas measurableSet_Iic)).mpr ?_
    filter_upwards [hae₀] with ω hω
    change dist (scaleZeroSumState (stateScaleFactor obj N) (nextState obj γ z ω)) 0 ≤
      ρ * V z + (1 - ρ) * R_lyap
    have hconj_eq : scaleZeroSumState (stateScaleFactor obj N) (nextState obj γ z ω) =
        conjNextState obj γ (scaleZeroSumState (stateScaleFactor obj N) z) ω := by
      rw [conjNextState_def, scaleZeroSumState_inv_left hs z]
    rw [hconj_eq]
    calc dist (conjNextState obj γ (scaleZeroSumState (stateScaleFactor obj N) z) ω) 0
        ≤ dist (conjNextState obj γ (scaleZeroSumState (stateScaleFactor obj N) z) ω)
            (conjNextState obj γ 0 ω) + dist (conjNextState obj γ 0 ω) 0 := dist_triangle _ _ _
      _ ≤ ρ * dist (scaleZeroSumState (stateScaleFactor obj N) z) 0 + C₀ :=
          add_le_add (dist_conjNextState_le obj hN hH hγ0 hγ _ 0 ω) hω
      _ = ρ * V z + (1 - ρ) * R_lyap := by
          dsimp only [V, R_lyap]; rw [mul_div_cancel₀ _ h1mρ.ne']
  have hae_V : ∀ᵐ z ∂ν, V z ≤ R_lyap :=
    ProbabilityTheory.ae_mem_of_invariant_of_lyapunov hV_meas hρ0 hρ1 1 hdrift hν
  let K_inv : ℝ≥0 := max 1 ‖(stateScaleFactor obj N)⁻¹‖₊
  refine ⟨(K_inv : ℝ) * R_lyap, mul_nonneg K_inv.coe_nonneg (div_nonneg hC₀ h1mρ.le), ?_⟩
  filter_upwards [hae_V] with z hz
  have hlip := (lipschitzWith_scaleZeroSumState (N := N) (stateScaleFactor obj N)⁻¹).dist_le_mul
    (scaleZeroSumState (stateScaleFactor obj N) z) 0
  rw [scaleZeroSumState_inv_left hs z, scaleZeroSumState_zero_right] at hlip
  exact hlip.trans (mul_le_mul_of_nonneg_left hz K_inv.coe_nonneg)

end ConjugatedKernelAndLocalization

section StationaryLawAndConvergence

/-- Canonical stationary distribution $\pi_{\gamma, N, H}$ of homogeneous full-participation
SCAFFOLD on `ZeroSumState N`. Outside
the contraction regime $2 \le N \land 2 \le H \land 0 < \gamma \le \gamma_{\mathrm{stat}}(H)$,
this defaults to `Measure.dirac 0`. -/
def stationaryLaw (obj : SmoothObjective) (noise : BoundedNoiseLaw) (N H : ℕ) (γ : ℝ) :
    Measure (ZeroSumState N) :=
  if h : 2 ≤ N ∧ 2 ≤ H ∧ 0 < γ ∧ γ ≤ gammaStationary obj H then
    (((πConj obj noise h.1 h.2.1 h.2.2.1 h.2.2.2) :
        ProbabilityMeasure (ZeroSumState N)) : Measure (ZeroSumState N)).map
      (scaleZeroSumState (stateScaleFactor obj N)⁻¹)
  else
    Measure.dirac 0

/-- `stationaryLaw obj noise N H γ` is unconditionally a probability measure for all
`N, H, γ`. -/
instance instIsProbabilityMeasureStationaryLaw (obj : SmoothObjective) (noise : BoundedNoiseLaw)
    (N H : ℕ) (γ : ℝ) : IsProbabilityMeasure (stationaryLaw obj noise N H γ) := by
  dsimp only [stationaryLaw]
  split_ifs with h
  · exact (Measure.isProbabilityMeasure_map_iff
      (measurable_scaleZeroSumState _).aemeasurable).2 inferInstance
  · infer_instance

/-- Joint stationary communication-round law $\pi_{\gamma, N, H} \otimes \mathbb{P}_\varepsilon$
combining the stationary round-start state with independent fresh round noises
(`appendix/A_scope_and_inputs.tex`, Stationary convention). -/
def stationaryRoundLaw (obj : SmoothObjective) (noise : BoundedNoiseLaw) (N H : ℕ) (γ : ℝ) :
    Measure (ZeroSumState N × NoiseArray N H) :=
  (stationaryLaw obj noise N H γ).prod (noiseProductLaw N H noise)

/-- Unfolding equation for `stationaryRoundLaw`. -/
theorem stationaryRoundLaw_def (obj : SmoothObjective) (noise : BoundedNoiseLaw)
    (N H : ℕ) (γ : ℝ) :
    stationaryRoundLaw obj noise N H γ =
      (stationaryLaw obj noise N H γ).prod (noiseProductLaw N H noise) := by rfl

/-- `stationaryRoundLaw obj noise N H γ` is unconditionally a probability measure. -/
instance instIsProbabilityMeasureStationaryRoundLaw (obj : SmoothObjective)
    (noise : BoundedNoiseLaw) (N H : ℕ) (γ : ℝ) :
    IsProbabilityMeasure (stationaryRoundLaw obj noise N H γ) := by
  dsimp only [stationaryRoundLaw]; infer_instance

private lemma stationaryLaw_eq_of_cond (obj : SmoothObjective) (noise : BoundedNoiseLaw)
    {N H : ℕ} (hN : 2 ≤ N) (hH : 2 ≤ H) {γ : ℝ} (hγ0 : 0 < γ) (hγ : γ ≤ gammaStationary obj H) :
    stationaryLaw obj noise N H γ =
      (((πConj obj noise hN hH hγ0 hγ) :
          ProbabilityMeasure (ZeroSumState N)) : Measure (ZeroSumState N)).map
        (scaleZeroSumState (stateScaleFactor obj N)⁻¹) := by
  dsimp only [stationaryLaw]
  split_ifs with h
  · rfl
  · exact absurd ⟨hN, hH, hγ0, hγ⟩ h

/-- Stationarity of `stationaryLaw` under `scaffoldKernel` in the step-size contraction regime
(`Proposition prop:anchor-inputs`). -/
theorem stationaryLaw_invariant (obj : SmoothObjective) (noise : BoundedNoiseLaw)
    {N H : ℕ} (hN : 2 ≤ N) (hH : 2 ≤ H) {γ : ℝ} (hγ0 : 0 < γ) (hγ : γ ≤ gammaStationary obj H) :
    (scaffoldKernel obj noise N H γ).Invariant (stationaryLaw obj noise N H γ) := by
  have hN_pos : 0 < N := by omega
  have hs : stateScaleFactor obj N ≠ 0 := (stateScaleFactor_pos obj hN_pos).ne'
  rw [Kernel.Invariant]
  have hpow := pow_scaffoldKernel_eq_map_inv obj noise hN_pos H γ
    (stationaryLaw obj noise N H γ) 1
  simp only [pow_one] at hpow
  rw [hpow, stationaryLaw_eq_of_cond obj noise hN hH hγ0 hγ, map_scale_scale_inv hs]
  congr 1
  exact (ProbabilityTheory.invariantWassersteinMeasure_invariant (p := 2) (by simp)
    (conjContractionRate_lt_one obj hH hγ0 hγ)
    (conjKernel obj noise N H γ)
    (wassersteinEDist_conjKernel_le obj noise hN hH hγ0 hγ)
    (exists_hasFiniteMoment_conjKernel obj noise N H γ)).def

/-- Finite second moment of `stationaryLaw` in the step-size contraction regime. -/
theorem hasFiniteMoment_two_stationaryLaw (obj : SmoothObjective) (noise : BoundedNoiseLaw)
    {N H : ℕ} (hN : 2 ≤ N) (hH : 2 ≤ H) {γ : ℝ} (hγ0 : 0 < γ) (hγ : γ ≤ gammaStationary obj H) :
    TauCeti.HasFiniteMoment 2 (stationaryLaw obj noise N H γ) := by
  rw [stationaryLaw_eq_of_cond obj noise hN hH hγ0 hγ]
  exact (TauCeti.WassersteinSpace.hasFiniteMoment _).map (fun _ ↦ measurable_edist_right)
    (measurable_scaleZeroSumState _) (lipschitzWith_scaleZeroSumState _)

/-- Uniqueness of `stationaryLaw` among **all** `scaffoldKernel`-invariant probability measures
on `ZeroSumState N`, without assuming finite moments a priori
(`Proposition prop:anchor-inputs`). -/
theorem stationaryLaw_unique (obj : SmoothObjective) (noise : BoundedNoiseLaw)
    {N H : ℕ} (hN : 2 ≤ N) (hH : 2 ≤ H) {γ : ℝ} (hγ0 : 0 < γ) (hγ : γ ≤ gammaStationary obj H)
    (ν : Measure (ZeroSumState N)) [IsProbabilityMeasure ν]
    (hν : (scaffoldKernel obj noise N H γ).Invariant ν) :
    ν = stationaryLaw obj noise N H γ := by
  have hN_pos : 0 < N := by omega
  set s := stateScaleFactor obj N
  have hs : s ≠ 0 := (stateScaleFactor_pos obj hN_pos).ne'
  obtain ⟨R, _, hae_ν⟩ := ae_compact_of_invariant_scaffoldKernel obj noise hN hH hγ0 hγ hν
  let νProb : ProbabilityMeasure (ZeroSumState N) := ⟨ν, inferInstance⟩
  have hmom_ν : TauCeti.HasFiniteMoment 2 (νProb : Measure (ZeroSumState N)) :=
    TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded
      (s := Metric.closedBall (0 : ZeroSumState N) R) (0 : ZeroSumState N)
      Metric.isBounded_closedBall (hae_ν.mono fun _ hz ↦ Metric.mem_closedBall.mpr hz)
  let νW : TauCeti.WassersteinSpace 2 (ZeroSumState N) :=
    TauCeti.WassersteinSpace.mk νProb hmom_ν
  let νW_conj : TauCeti.WassersteinSpace 2 (ZeroSumState N) :=
    TauCeti.WassersteinSpace.map (scaleZeroSumState s) (fun _ ↦ measurable_edist_right)
      (measurable_scaleZeroSumState s) (lipschitzWith_scaleZeroSumState s) νW
  have hνW_coe : (νW : ProbabilityMeasure (ZeroSumState N)) = νProb :=
    TauCeti.WassersteinSpace.coe_mk νProb hmom_ν
  have hνW_conj_coe :
      ((νW_conj : ProbabilityMeasure (ZeroSumState N)) : Measure (ZeroSumState N)) =
        ν.map (scaleZeroSumState s) := by
    have hmap : (νW_conj : ProbabilityMeasure (ZeroSumState N)) =
        (νW : ProbabilityMeasure (ZeroSumState N)).map (scaleZeroSumState s) :=
      TauCeti.WassersteinSpace.coe_map _ _ _ _ νW
    rw [hmap, hνW_coe, ProbabilityMeasure.toMeasure_map]
    rfl
  have hinv_conj : (conjKernel obj noise N H γ).Invariant
      ((νW_conj : ProbabilityMeasure (ZeroSumState N)) : Measure (ZeroSumState N)) := by
    rw [Kernel.Invariant, hνW_conj_coe, ← comp_scaffoldKernel_map_scale obj noise hN_pos H γ ν,
      hν.def]
  have heq_W : νW_conj = πConj obj noise hN hH hγ0 hγ :=
    ProbabilityTheory.eq_invariantWassersteinMeasure_of_invariant (p := 2) (by simp)
      (conjContractionRate_lt_one obj hH hγ0 hγ)
      (conjKernel obj noise N H γ)
      (wassersteinEDist_conjKernel_le obj noise hN hH hγ0 hγ)
      (exists_hasFiniteMoment_conjKernel obj noise N H γ) νW_conj hinv_conj
  calc ν
      = (ν.map (scaleZeroSumState s)).map (scaleZeroSumState s⁻¹) :=
          (map_scale_inv_scale hs ν).symm
    _ = stationaryLaw obj noise N H γ := by
          rw [← hνW_conj_coe, heq_W, stationaryLaw_eq_of_cond obj noise hN hH hγ0 hγ]

/-- Geometric $W_2$ convergence of $n$-round `scaffoldKernel` iterates to `stationaryLaw`
(`Proposition prop:anchor-inputs`). -/
theorem wassersteinEDist_pow_scaffoldKernel_le (obj : SmoothObjective) (noise : BoundedNoiseLaw)
    {N H : ℕ} (hN : 2 ≤ N) (hH : 2 ≤ H) {γ : ℝ} (hγ0 : 0 < γ) (hγ : γ ≤ gammaStationary obj H) :
    ∃ M : ℝ≥0, ∃ c : ℝ≥0, c < 1 ∧
      ∀ μ : TauCeti.WassersteinSpace 2 (ZeroSumState N), ∀ n : ℕ,
        TauCeti.wassersteinEDist 2
            (((scaffoldKernel obj noise N H γ ^ n : Kernel (ZeroSumState N) (ZeroSumState N)) ∘ₘ
              ((μ : ProbabilityMeasure (ZeroSumState N)) : Measure (ZeroSumState N))))
            (stationaryLaw obj noise N H γ) ≤
          (M : ℝ≥0∞) * (c : ℝ≥0∞) ^ n *
            TauCeti.wassersteinEDist 2
              ((μ : ProbabilityMeasure (ZeroSumState N)) : Measure (ZeroSumState N))
              (stationaryLaw obj noise N H γ) := by
  have hN_pos : 0 < N := by omega
  set s := stateScaleFactor obj N
  have hs : s ≠ 0 := (stateScaleFactor_pos obj hN_pos).ne'
  set K₁ : ℝ≥0 := max 1 ‖s⁻¹‖₊
  set K₂ : ℝ≥0 := max 1 ‖s‖₊
  set c : ℝ≥0 := conjContractionRate obj hH hγ0 hγ
  refine ⟨K₁ * K₂, c, conjContractionRate_lt_one obj hH hγ0 hγ, fun μ n ↦ ?_⟩
  let π_conj := πConj obj noise hN hH hγ0 hγ
  let μ_conj : TauCeti.WassersteinSpace 2 (ZeroSumState N) :=
    TauCeti.WassersteinSpace.map (scaleZeroSumState s) (fun _ ↦ measurable_edist_right)
      (measurable_scaleZeroSumState s) (lipschitzWith_scaleZeroSumState s) μ
  have hμ_conj_coe :
      ((μ_conj : ProbabilityMeasure (ZeroSumState N)) : Measure (ZeroSumState N)) =
        ((μ : ProbabilityMeasure (ZeroSumState N)) : Measure (ZeroSumState N)).map
          (scaleZeroSumState s) := by
    simp [μ_conj, TauCeti.WassersteinSpace.coe_map, ProbabilityMeasure.toMeasure_map]
  have hstat_eq : stationaryLaw obj noise N H γ =
      ((π_conj : ProbabilityMeasure (ZeroSumState N)) : Measure (ZeroSumState N)).map
        (scaleZeroSumState s⁻¹) :=
    stationaryLaw_eq_of_cond obj noise hN hH hγ0 hγ
  have hstep1 :
      TauCeti.wassersteinEDist 2
          (((scaffoldKernel obj noise N H γ ^ n : Kernel (ZeroSumState N) (ZeroSumState N)) ∘ₘ
            ((μ : ProbabilityMeasure (ZeroSumState N)) : Measure (ZeroSumState N))))
          (stationaryLaw obj noise N H γ) ≤
        (K₁ : ℝ≥0∞) * TauCeti.wassersteinEDist 2
          (((conjKernel obj noise N H γ ^ n : Kernel (ZeroSumState N) (ZeroSumState N)) ∘ₘ
            ((μ_conj : ProbabilityMeasure (ZeroSumState N)) : Measure (ZeroSumState N))))
          ((π_conj : ProbabilityMeasure (ZeroSumState N)) : Measure (ZeroSumState N)) := by
    rw [pow_scaffoldKernel_eq_map_inv obj noise hN_pos H γ, ← hμ_conj_coe, hstat_eq]
    have : IsProbabilityMeasure
        ((conjKernel obj noise N H γ ^ n : Kernel (ZeroSumState N) (ZeroSumState N)) ∘ₘ
          ((μ_conj : ProbabilityMeasure (ZeroSumState N)) : Measure (ZeroSumState N))) :=
      inferInstance
    exact TauCeti.wassersteinEDist_map_le_mul measurable_edist
      (measurable_scaleZeroSumState s⁻¹) (lipschitzWith_scaleZeroSumState s⁻¹) _ _
  have hstep2 :=
    ProbabilityTheory.wassersteinEDist_pow_comp_invariantWassersteinMeasure_le (p := 2) (by simp)
      (conjContractionRate_lt_one obj hH hγ0 hγ) (conjKernel obj noise N H γ)
      (wassersteinEDist_conjKernel_le obj noise hN hH hγ0 hγ)
      (exists_hasFiniteMoment_conjKernel obj noise N H γ) μ_conj n
  have hstep3 :
      TauCeti.wassersteinEDist 2
          ((μ_conj : ProbabilityMeasure (ZeroSumState N)) : Measure (ZeroSumState N))
          ((π_conj : ProbabilityMeasure (ZeroSumState N)) : Measure (ZeroSumState N)) ≤
        (K₂ : ℝ≥0∞) * TauCeti.wassersteinEDist 2
          ((μ : ProbabilityMeasure (ZeroSumState N)) : Measure (ZeroSumState N))
          (stationaryLaw obj noise N H γ) := by
    have hπ_eq : ((π_conj : ProbabilityMeasure (ZeroSumState N)) : Measure (ZeroSumState N)) =
        (stationaryLaw obj noise N H γ).map (scaleZeroSumState s) := by
      rw [hstat_eq, map_scale_scale_inv hs]
    rw [hμ_conj_coe, hπ_eq]
    exact TauCeti.wassersteinEDist_map_le_mul measurable_edist
      (measurable_scaleZeroSumState s) (lipschitzWith_scaleZeroSumState s) _ _
  refine hstep1.trans ((mul_le_mul_of_nonneg_left hstep2 bot_le).trans ?_)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hstep3 bot_le) bot_le).trans_eq ?_
  rw [ENNReal.coe_mul]; ring

end StationaryLawAndConvergence

section CompactSupportAndExpectations

/-- Unconditional almost-sure compact localization of `stationaryLaw` for all `N, H, γ`. -/
theorem ae_compact_stationaryLaw (obj : SmoothObjective) (noise : BoundedNoiseLaw)
    (N H : ℕ) (γ : ℝ) :
    ∃ R ≥ 0, ∀ᵐ z ∂(stationaryLaw obj noise N H γ), dist z 0 ≤ R := by
  by_cases h : 2 ≤ N ∧ 2 ≤ H ∧ 0 < γ ∧ γ ≤ gammaStationary obj H
  · exact ae_compact_of_invariant_scaffoldKernel obj noise h.1 h.2.1 h.2.2.1 h.2.2.2
      (stationaryLaw_invariant obj noise h.1 h.2.1 h.2.2.1 h.2.2.2)
  · refine ⟨0, le_rfl, ?_⟩
    dsimp only [stationaryLaw]
    split_ifs
    exact (ae_dirac_iff ((continuous_id.dist continuous_const).measurable measurableSet_Iic)).mpr
      (by simp)

/-- Every continuous observable on `ZeroSumState N` is integrable under `stationaryLaw`. -/
theorem integrable_stationaryLaw_of_continuous (obj : SmoothObjective) (noise : BoundedNoiseLaw)
    {N H : ℕ} {γ : ℝ} {g : ZeroSumState N → ℝ} (hg : Continuous g) :
    Integrable g (stationaryLaw obj noise N H γ) := by
  obtain ⟨R, _, hae⟩ := ae_compact_stationaryLaw obj noise N H γ
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ZeroSumState N) R).exists_bound_of_continuousOn
    hg.continuousOn
  refine Integrable.of_bound hg.aestronglyMeasurable C ?_
  filter_upwards [hae] with z hz
  exact hC z (Metric.mem_closedBall.mpr hz)

/-- Every continuous joint observable on `ZeroSumState N × NoiseArray N H` is integrable under
`stationaryRoundLaw`. -/
theorem integrable_stationaryRoundLaw_of_continuous (obj : SmoothObjective)
    (noise : BoundedNoiseLaw) {N H : ℕ} {γ : ℝ}
    {G : ZeroSumState N × NoiseArray N H → ℝ} (hG : Continuous G) :
    Integrable G (stationaryRoundLaw obj noise N H γ) := by
  obtain ⟨R, _, hae_z⟩ := ae_compact_stationaryLaw obj noise N H γ
  let K₁ : Set (ZeroSumState N) := Metric.closedBall 0 R
  let K₂ : Set (NoiseArray N H) := Metric.closedBall 0 noise.Bε
  obtain ⟨C, hC⟩ := ((isCompact_closedBall 0 R).prod
    (isCompact_closedBall 0 noise.Bε)).exists_bound_of_continuousOn hG.continuousOn
  have hK₁_zero : (stationaryLaw obj noise N H γ) K₁ᶜ = 0 :=
    ae_iff.mp (hae_z.mono fun _ hz ↦ Metric.mem_closedBall.mpr hz)
  have hK₂_zero : (noiseProductLaw N H noise) K₂ᶜ = 0 := by
    refine ae_iff.mp ?_
    filter_upwards [ae_bounded_noiseProductLaw N H noise] with ω hω
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg noise.Bε_nonneg]
    exact fun i ↦ by simpa only [Real.norm_eq_abs] using hω i
  have hae_prod : ∀ᵐ p ∂(stationaryRoundLaw obj noise N H γ), p ∈ K₁ ×ˢ K₂ := by
    rw [ae_iff, stationaryRoundLaw_def]
    have hsub : {p : ZeroSumState N × NoiseArray N H | p ∉ K₁ ×ˢ K₂} ⊆
        (K₁ᶜ ×ˢ Set.univ) ∪ (Set.univ ×ˢ K₂ᶜ) := by
      rintro ⟨z, ω⟩ hp
      simp only [Set.mem_ofPred_eq, mem_prod, not_and_or] at hp
      exact hp.elim (fun hz ↦ Or.inl ⟨hz, trivial⟩) (fun hω ↦ Or.inr ⟨trivial, hω⟩)
    refine measure_mono_null hsub (measure_union_null ?_ ?_)
    · rw [Measure.prod_prod, hK₁_zero, zero_mul]
    · rw [Measure.prod_prod, hK₂_zero, mul_zero]
  refine Integrable.of_bound hG.aestronglyMeasurable C ?_
  filter_upwards [hae_prod] with p hp
  exact hC p hp

/-- Fubini disintegration of `stationaryRoundLaw` for continuous joint observables. -/
theorem integral_stationaryRoundLaw_fubini (obj : SmoothObjective) (noise : BoundedNoiseLaw)
    {N H : ℕ} {γ : ℝ} {G : ZeroSumState N × NoiseArray N H → ℝ} (hG : Continuous G) :
    ∫ p, G p ∂(stationaryRoundLaw obj noise N H γ) =
      ∫ z, (∫ ω, G (z, ω) ∂(noiseProductLaw N H noise)) ∂(stationaryLaw obj noise N H γ) :=
  integral_prod G (integrable_stationaryRoundLaw_of_continuous obj noise hG)

/-- Expectation of a continuous round-start observable under `stationaryRoundLaw` equals its
expectation under `stationaryLaw`. -/
theorem integral_stationaryRoundLaw_fst (obj : SmoothObjective) (noise : BoundedNoiseLaw)
    {N H : ℕ} {γ : ℝ} {g : ZeroSumState N → ℝ} (hg : Continuous g) :
    ∫ p, g p.1 ∂(stationaryRoundLaw obj noise N H γ) =
      ∫ z, g z ∂(stationaryLaw obj noise N H γ) := by
  rw [integral_stationaryRoundLaw_fubini obj noise (G := fun p ↦ g p.1) (hg.comp continuous_fst)]
  simp

/-- Expectation of a continuous fresh-noise observable under `stationaryRoundLaw` equals its
expectation under `noiseProductLaw`. -/
theorem integral_stationaryRoundLaw_snd (obj : SmoothObjective) (noise : BoundedNoiseLaw)
    {N H : ℕ} {γ : ℝ} {g : NoiseArray N H → ℝ} (hg : Continuous g) :
    ∫ p, g p.2 ∂(stationaryRoundLaw obj noise N H γ) =
      ∫ ω, g ω ∂(noiseProductLaw N H noise) := by
  rw [integral_stationaryRoundLaw_fubini obj noise (G := fun p ↦ g p.2) (hg.comp continuous_snd)]
  simp

/-- One-round stationary expectation invariance for continuous observables on `ZeroSumState N`
when $2 \le N$, $2 \le H$, and $0 < \gamma \le \gamma_{\mathrm{stat}}(H)$. -/
theorem integral_nextState_stationaryRoundLaw (obj : SmoothObjective) (noise : BoundedNoiseLaw)
    {N H : ℕ} (hN : 2 ≤ N) (hH : 2 ≤ H) {γ : ℝ} (hγ0 : 0 < γ) (hγ : γ ≤ gammaStationary obj H)
    {φ : ZeroSumState N → ℝ} (hφ : Continuous φ) :
    ∫ p, φ (nextState obj γ p.1 p.2) ∂(stationaryRoundLaw obj noise N H γ) =
      ∫ z, φ z ∂(stationaryLaw obj noise N H γ) :=
  integral_nextState_of_invariant obj noise γ
    (stationaryLaw_invariant obj noise hN hH hγ0 hγ)
    (integrable_stationaryLaw_of_continuous obj noise hφ)

/-- Stationary global mean bias $\mathbb{E}[x] = \int z_1\,d\pi_{\gamma, N, H}(z)$. -/
def stationaryBias (obj : SmoothObjective) (noise : BoundedNoiseLaw) (N H : ℕ) (γ : ℝ) : ℝ :=
  ∫ z, z.1 ∂(stationaryLaw obj noise N H γ)

/-- Unfolding equation for `stationaryBias`. -/
theorem stationaryBias_def (obj : SmoothObjective) (noise : BoundedNoiseLaw)
    (N H : ℕ) (γ : ℝ) :
    stationaryBias obj noise N H γ = ∫ z, z.1 ∂(stationaryLaw obj noise N H γ) := by rfl

/-- Stationary $k$-th global moment $\mathbb{E}[x^k] = \int z_1^k\,d\pi_{\gamma, N, H}(z)$. -/
def stationaryMoment (obj : SmoothObjective) (noise : BoundedNoiseLaw)
    (N H : ℕ) (γ : ℝ) (k : ℕ) : ℝ :=
  ∫ z, z.1 ^ k ∂(stationaryLaw obj noise N H γ)

/-- Unfolding equation for `stationaryMoment`. -/
theorem stationaryMoment_def (obj : SmoothObjective) (noise : BoundedNoiseLaw)
    (N H : ℕ) (γ : ℝ) (k : ℕ) :
    stationaryMoment obj noise N H γ k = ∫ z, z.1 ^ k ∂(stationaryLaw obj noise N H γ) := by rfl

/-- Zeroth stationary moment $\mathbb{E}[x^0] = 1$. -/
@[simp]
theorem stationaryMoment_zero (obj : SmoothObjective) (noise : BoundedNoiseLaw)
    (N H : ℕ) (γ : ℝ) :
    stationaryMoment obj noise N H γ 0 = 1 := by simp [stationaryMoment]

/-- First stationary moment equals `stationaryBias`. -/
@[simp]
theorem stationaryMoment_one (obj : SmoothObjective) (noise : BoundedNoiseLaw)
    (N H : ℕ) (γ : ℝ) :
    stationaryMoment obj noise N H γ 1 = stationaryBias obj noise N H γ := by
  simp [stationaryMoment, stationaryBias]

/-- Stationary average control second moment
$Q_{\gamma, N, H} := \frac{1}{N}\sum_{c=1}^N \mathbb{E}[\xi_c^2]$. -/
def stationaryControlMoment2 (obj : SmoothObjective) (noise : BoundedNoiseLaw)
    (N H : ℕ) (γ : ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ c : Fin N, ∫ z, (z.2.1 c) ^ 2 ∂(stationaryLaw obj noise N H γ)

/-- Unfolding equation for `stationaryControlMoment2`. -/
theorem stationaryControlMoment2_def (obj : SmoothObjective) (noise : BoundedNoiseLaw)
    (N H : ℕ) (γ : ℝ) :
    stationaryControlMoment2 obj noise N H γ =
      (N : ℝ)⁻¹ * ∑ c : Fin N, ∫ z, (z.2.1 c) ^ 2 ∂(stationaryLaw obj noise N H γ) := by rfl

/-- Local second-moment correction
$\bar U_h := \frac{1}{N}\sum_{c=1}^N \{\mathbb{E}[\theta_{c,h}^2] - \mathbb{E}[x^2]\}$. -/
def localSecondMomentDiff (obj : SmoothObjective) (noise : BoundedNoiseLaw)
    (N H : ℕ) (γ : ℝ) (h : ℕ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ c : Fin N,
    (∫ p, (localIter obj γ p.1 p.2 c h) ^ 2 ∂(stationaryRoundLaw obj noise N H γ) -
      stationaryMoment obj noise N H γ 2)

/-- Unfolding equation for `localSecondMomentDiff`. -/
theorem localSecondMomentDiff_def (obj : SmoothObjective) (noise : BoundedNoiseLaw)
    (N H : ℕ) (γ : ℝ) (h : ℕ) :
    localSecondMomentDiff obj noise N H γ h =
      (N : ℝ)⁻¹ * ∑ c : Fin N,
        (∫ p, (localIter obj γ p.1 p.2 c h) ^ 2 ∂(stationaryRoundLaw obj noise N H γ) -
          stationaryMoment obj noise N H γ 2) := by rfl

/-- At round start ($h = 0$), $\bar U_0 = 0$ since $\theta_{c, 0} = x$. -/
@[simp]
theorem localSecondMomentDiff_zero (obj : SmoothObjective) (noise : BoundedNoiseLaw)
    (N H : ℕ) (γ : ℝ) :
    localSecondMomentDiff obj noise N H γ 0 = 0 := by
  dsimp only [localSecondMomentDiff]
  simp_rw [localIter_zero,
    integral_stationaryRoundLaw_fst obj noise (H := H) (γ := γ) (g := fun z ↦ z.1 ^ 2)
      ((continuous_pow 2).comp continuous_fst),
    stationaryMoment_def, sub_self, Finset.sum_const_zero, mul_zero]

/-- Exact stationary mean balance for `stationaryRoundLaw` in the step-size contraction regime
(`Corollary cor:stationary-mean-balance`):
$\sum_{h=0}^{H-1} \frac{1}{N}\sum_{c=1}^N \mathbb{E}[f'(\theta_{c,h})] = 0$. -/
theorem stationary_mean_balance_stationaryLaw (obj : SmoothObjective) (noise : BoundedNoiseLaw)
    {N H : ℕ} (hN : 2 ≤ N) (hH : 2 ≤ H) {γ : ℝ} (hγ0 : 0 < γ) (hγ : γ ≤ gammaStationary obj H) :
    (∑ h : Fin H, (N : ℝ)⁻¹ * ∑ c : Fin N,
        ∫ p, deriv obj.f (localIter obj γ p.1 p.2 c h.1)
          ∂(stationaryRoundLaw obj noise N H γ)) = 0 :=
  stationary_mean_balance obj noise (by omega) hγ0.ne'
    (stationaryLaw_invariant obj noise hN hH hγ0 hγ)
    (integrable_stationaryLaw_of_continuous obj noise continuous_fst)
    (fun c h ↦ integrable_stationaryRoundLaw_of_continuous obj noise
      (obj.continuous_deriv.comp (continuous_localIter obj γ c h.1)))

end CompactSupportAndExpectations

end Papers.arxiv_2608_26765
