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

public import Papers.arxiv_2608_26765.Stationarity

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Coarse Step-Size Threshold, Control Moments, and Global Round Decomposition

This module defines the uniform step-size threshold `gammaCoarse` (Appendix C scale
parameter), client-averaged stationary control moments `stationaryControlMoment`, and the exact
global round-end decomposition $x^+ = \Phi_\gamma(x) + \zeta + \mathcal{T}$ from Appendix C of
`arXiv:2608.26765v1`, together with the fresh-noise
variance/orthogonality identities and continuity/comparison utilities for
`stationaryRoundLaw`.

## Main declarations

* `coarseCtrlCoeff`, `coarseTrajCoeff`, `gammaCoarse`, `gammaCoarse_def`, `gammaCoarse_pos`,
  `gammaCoarse_le_gammaStationary`, `gammaCoarse_le_one`, `gamma_mul_H_L_le_twelfth`: uniform
  step-size threshold depending only on `(obj, H)` for all coarse and stationary moment bounds.
* `stationaryControlMoment`, `stationaryControlMoment_def`, `stationaryControlMoment_nonneg`,
  `stationaryControlMoment_two_eq`: client-averaged stationary $k$-th absolute control moment
  $\frac{1}{N}\sum_{c=1}^N \mathbb{E}|\xi_c|^k$.
* `phiMap`, `zetaNoise`, `trajDev`, `nextGlobal_eq_phi_add_zeta_add_trajDev`,
  `integral_sq_zetaNoise_stationaryRoundLaw`, `integral_phiMap_mul_zetaNoise_stationaryRoundLaw`:
  exact round-end decomposition $x^+ = \Phi_\gamma(x) + \zeta + \mathcal{T}$ and fresh-noise
  covariance identities.

## Source correspondence

* `appendix/C_control_and_coarse_moments.tex`: Global round decomposition `\label{eq:G5a-decomp}`
  and fresh-noise variance/orthogonality `\label{eq:zeta-var}` in Lemma `\label{lem:G5a}`, and
  finite-step pathwise displacement bounds in Lemma `\label{lem:displacement2}`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2608_26765

attribute [local instance] BoundedNoiseLaw.isProb
section StepSizeAndControlMoments

/-- Homogeneous control-to-global coupling coefficient
$4 \cdot 12^{p-1} H^p L^{2p}$ entering the $p$-th control moment bound. -/
def coarseCtrlCoeff (obj : SmoothObjective) (H p : ℕ) : ℝ :=
  4 * (12 : ℝ) ^ (p - 1) * (H : ℝ) ^ p * obj.L ^ (2 * p)

/-- Unfolding equation for `coarseCtrlCoeff`. -/
theorem coarseCtrlCoeff_def (obj : SmoothObjective) (H p : ℕ) :
    coarseCtrlCoeff obj H p = 4 * (12 : ℝ) ^ (p - 1) * (H : ℝ) ^ p * obj.L ^ (2 * p) := by
  rfl

/-- Homogeneous trajectory-deviation coefficient
$3^{p-1} (H^2 L)^p (L^p + C_{Q,p})$ entering the $p$-th global moment absorption step. -/
def coarseTrajCoeff (obj : SmoothObjective) (H p : ℕ) : ℝ :=
  3 ^ (p - 1) * ((H : ℝ) ^ 2 * obj.L) ^ p * (obj.L ^ p + coarseCtrlCoeff obj H p)

/-- Unfolding equation for `coarseTrajCoeff`. -/
theorem coarseTrajCoeff_def (obj : SmoothObjective) (H p : ℕ) :
    coarseTrajCoeff obj H p =
      3 ^ (p - 1) * ((H : ℝ) ^ 2 * obj.L) ^ p * (obj.L ^ p + coarseCtrlCoeff obj H p) := by
  rfl

/-- Positivity of `coarseCtrlCoeff` for $0 < H$. -/
theorem coarseCtrlCoeff_pos (obj : SmoothObjective) {H : ℕ} (hH : 0 < H) (p : ℕ) :
    0 < coarseCtrlCoeff obj H p := by
  have hH0 : (0 : ℝ) < H := Nat.cast_pos.mpr hH
  have hL : 0 < obj.L := obj.L_pos
  dsimp only [coarseCtrlCoeff]
  positivity

/-- Positivity of `coarseTrajCoeff` for $0 < H$. -/
theorem coarseTrajCoeff_pos (obj : SmoothObjective) {H : ℕ} (hH : 0 < H) (p : ℕ) :
    0 < coarseTrajCoeff obj H p := by
  have hH0 : (0 : ℝ) < H := Nat.cast_pos.mpr hH
  have hL : 0 < obj.L := obj.L_pos
  have hc : 0 < coarseCtrlCoeff obj H p := coarseCtrlCoeff_pos obj hH p
  dsimp only [coarseTrajCoeff]
  positivity

/-- Uniform step-size threshold $\gamma_{\mathrm{coarse}}(H) > 0$, depending only on `(obj, H)` and
independent of $N$, under which synchronous stationarity, the coupled 2nd/4th/6th moment bootstrap,
and all Appendix C expansions hold simultaneously. -/
def gammaCoarse (obj : SmoothObjective) (H : ℕ) : ℝ :=
  min (gammaStationary obj H)
    (min (min 1 (1 / (12 * (H : ℝ) * obj.L)))
      (min ((obj.μ * (H : ℝ) / 2) ^ 2 / coarseTrajCoeff obj H 2)
        (min ((obj.μ * (H : ℝ) / 2) ^ 4 / coarseTrajCoeff obj H 4)
          ((obj.μ * (H : ℝ) / 2) ^ 6 / coarseTrajCoeff obj H 6))))

/-- Unfolding equation for `gammaCoarse`. -/
theorem gammaCoarse_def (obj : SmoothObjective) (H : ℕ) :
    gammaCoarse obj H =
      min (gammaStationary obj H)
        (min (min 1 (1 / (12 * (H : ℝ) * obj.L)))
          (min ((obj.μ * (H : ℝ) / 2) ^ 2 / coarseTrajCoeff obj H 2)
            (min ((obj.μ * (H : ℝ) / 2) ^ 4 / coarseTrajCoeff obj H 4)
              ((obj.μ * (H : ℝ) / 2) ^ 6 / coarseTrajCoeff obj H 6)))) := by
  rfl

/-- Strict positivity of `gammaCoarse obj H` for $H > 0$. -/
theorem gammaCoarse_pos (obj : SmoothObjective) {H : ℕ} (hH : 0 < H) :
    0 < gammaCoarse obj H := by
  have hH0 : (0 : ℝ) < H := Nat.cast_pos.mpr hH
  have hL : 0 < obj.L := obj.L_pos
  have hμ : 0 < obj.μ := obj.μ_pos
  have h1 := gammaStationary_pos obj hH
  have ht2 := coarseTrajCoeff_pos obj hH 2
  have ht4 := coarseTrajCoeff_pos obj hH 4
  have ht6 := coarseTrajCoeff_pos obj hH 6
  dsimp only [gammaCoarse]
  exact lt_min h1 (lt_min (lt_min zero_lt_one (by positivity))
    (lt_min (by positivity) (lt_min (by positivity) (by positivity))))

/-- `gammaCoarse` is bounded above by the stationarity threshold `gammaStationary`. -/
theorem gammaCoarse_le_gammaStationary (obj : SmoothObjective) (H : ℕ) :
    gammaCoarse obj H ≤ gammaStationary obj H :=
  min_le_left _ _

/-- `gammaCoarse` is bounded above by $1$. -/
theorem gammaCoarse_le_one (obj : SmoothObjective) (H : ℕ) :
    gammaCoarse obj H ≤ 1 :=
  (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))

/-- Bound $\gamma H L \le \frac{1}{12}$ when $0 < H$ and $\gamma \le \gamma_{\mathrm{coarse}}(H)$.
-/
theorem gamma_mul_H_L_le_twelfth (obj : SmoothObjective) {H : ℕ} (hH : 0 < H)
    {γ : ℝ} (hγ : γ ≤ gammaCoarse obj H) :
    γ * (H : ℝ) * obj.L ≤ 1 / 12 := by
  have hH0 : (0 : ℝ) < H := Nat.cast_pos.mpr hH
  have hL : 0 < obj.L := obj.L_pos
  have hle : γ ≤ 1 / (12 * (H : ℝ) * obj.L) :=
    hγ.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hmul := mul_le_mul_of_nonneg_right hle (mul_nonneg hH0.le hL.le)
  have hrhs : 1 / (12 * (H : ℝ) * obj.L) * ((H : ℝ) * obj.L) = 1 / 12 := by
    field_simp [hH0.ne', hL.ne']
  linarith

/-- Absorption threshold ratio bound for $p \in \{2, 4, 6\}$ when
$\gamma \le \gamma_{\mathrm{coarse}}(H)$. -/
theorem gamma_le_absorption_ratio (obj : SmoothObjective) (H : ℕ) {p : ℕ}
    (hp : p = 2 ∨ p = 4 ∨ p = 6) {γ : ℝ} (hγ : γ ≤ gammaCoarse obj H) :
    γ ≤ (obj.μ * (H : ℝ) / 2) ^ p / coarseTrajCoeff obj H p := by
  have hbase : γ ≤ min ((obj.μ * (H : ℝ) / 2) ^ 2 / coarseTrajCoeff obj H 2)
      (min ((obj.μ * (H : ℝ) / 2) ^ 4 / coarseTrajCoeff obj H 4)
        ((obj.μ * (H : ℝ) / 2) ^ 6 / coarseTrajCoeff obj H 6)) :=
    hγ.trans ((min_le_right _ _).trans (min_le_right _ _))
  rcases hp with rfl | rfl | rfl
  · exact hbase.trans (min_le_left _ _)
  · exact hbase.trans ((min_le_right _ _).trans (min_le_left _ _))
  · exact hbase.trans ((min_le_right _ _).trans (min_le_right _ _))

/-- Stationary client-averaged $k$-th absolute control moment
$\frac{1}{N}\sum_{c=1}^N \mathbb{E}|\xi_c|^k$ under `stationaryLaw`. -/
def stationaryControlMoment (obj : SmoothObjective) (noise : BoundedNoiseLaw)
    (N H : ℕ) (γ : ℝ) (k : ℕ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ c : Fin N, ∫ z, |z.2.1 c| ^ k ∂(stationaryLaw obj noise N H γ)

/-- Unfolding equation for `stationaryControlMoment`. -/
theorem stationaryControlMoment_def (obj : SmoothObjective) (noise : BoundedNoiseLaw)
    (N H : ℕ) (γ : ℝ) (k : ℕ) :
    stationaryControlMoment obj noise N H γ k =
      (N : ℝ)⁻¹ * ∑ c : Fin N, ∫ z, |z.2.1 c| ^ k ∂(stationaryLaw obj noise N H γ) := by
  rfl

/-- Nonnegativity of `stationaryControlMoment`. -/
theorem stationaryControlMoment_nonneg (obj : SmoothObjective) (noise : BoundedNoiseLaw)
    (N H : ℕ) (γ : ℝ) (k : ℕ) :
    0 ≤ stationaryControlMoment obj noise N H γ k := by
  rw [stationaryControlMoment_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
    (Finset.sum_nonneg fun c _ ↦ integral_nonneg fun z ↦ pow_nonneg (abs_nonneg _) k)

/-- For $k = 2$, `stationaryControlMoment` coincides with `stationaryControlMoment2`. -/
theorem stationaryControlMoment_two_eq (obj : SmoothObjective) (noise : BoundedNoiseLaw)
    (N H : ℕ) (γ : ℝ) :
    stationaryControlMoment obj noise N H γ 2 = stationaryControlMoment2 obj noise N H γ := by
  rw [stationaryControlMoment_def, stationaryControlMoment2_def]
  simp_rw [sq_abs]

end StepSizeAndControlMoments

section AlgebraicAndMeasureHelpers

private lemma continuous_sum_finset {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x : X ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma even_of_mem_246 {p : ℕ} (hp : p = 2 ∨ p = 4 ∨ p = 6) : Even p := by
  rcases hp with rfl | rfl | rfl <;> decide

private lemma add3_pow_le_three_pow {p : ℕ} (hp : p = 2 ∨ p = 4 ∨ p = 6) (a b d : ℝ) :
    (a + b + d) ^ p ≤ 3 ^ (p - 1) * (a ^ p + b ^ p + d ^ p) := by
  have h := Real.pow_arith_mean_le_arith_mean_pow_of_even
    (s := (Finset.univ : Finset (Fin 3))) (fun _ ↦ (1 / 3 : ℝ)) ![a, b, d]
    (fun _ _ ↦ by norm_num) (by norm_num) (even_of_mem_246 hp)
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h
  rw [show (1 / 3 : ℝ) * a + 1 / 3 * b + 1 / 3 * d = (a + b + d) / 3 by ring,
    show (1 / 3 : ℝ) * a ^ p + 1 / 3 * b ^ p + 1 / 3 * d ^ p = (a ^ p + b ^ p + d ^ p) / 3 by ring,
    div_pow] at h
  rcases hp with rfl | rfl | rfl <;> norm_num at h ⊢ <;> linarith

/-- Continuity of the $c$-th control coordinate map $z \mapsto \xi_c$ on `ZeroSumState N`. -/
theorem continuous_controlCoord {N : ℕ} (c : Fin N) :
    Continuous (fun z : ZeroSumState N ↦ z.2.1 c) :=
  (PiLp.continuous_apply 2 (fun _ : Fin N ↦ ℝ) c).comp
    (continuous_subtype_val.comp continuous_snd)

/-- Nonnegativity of even stationary global moments `stationaryMoment obj noise N H γ p` for
$p \in \{2, 4, 6\}$. -/
theorem stationaryMoment_even_nonneg (obj : SmoothObjective) (noise : BoundedNoiseLaw)
    (N H : ℕ) (γ : ℝ) {p : ℕ} (hp : p = 2 ∨ p = 4 ∨ p = 6) :
    0 ≤ stationaryMoment obj noise N H γ p :=
  (stationaryMoment_def _ _ _ _ _ _).symm ▸
    integral_nonneg fun z ↦ (even_of_mem_246 hp).pow_nonneg z.1

/-- Pathwise bound on client-averaged fresh noise $|\bar\varepsilon_h| \le B_\varepsilon$. -/
theorem avgNoise_abs_le (noise : BoundedNoiseLaw) {N H : ℕ} (hN : 0 < N)
    {ω : NoiseArray N H} (hω : ∀ i : Fin N × Fin H, |ω i| ≤ noise.Bε) (h : Fin H) :
    |avgNoise ω h| ≤ noise.Bε := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [avgNoise_def, abs_mul, abs_of_pos (inv_pos.mpr hN0)]
  calc (N : ℝ)⁻¹ * |∑ c : Fin N, ω (c, h)|
      ≤ (N : ℝ)⁻¹ * ∑ c : Fin N, |ω (c, h)| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hN0.le)
    _ ≤ (N : ℝ)⁻¹ * ∑ _ : Fin N, noise.Bε :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ ↦ hω (c, h)) (inv_nonneg.mpr hN0.le)
    _ = noise.Bε := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, inv_mul_cancel_left₀ hN0.ne']

/-- Finite-step pathwise local displacement bound under $B_\varepsilon$-bounded noise:
$|\theta_{c,h} - x| \le \gamma H (L |x| + |\xi_c| + B_\varepsilon)$ for $h \le H$. -/
theorem abs_localIter_sub_fst_le_of_bounded (obj : SmoothObjective)
    (noise : BoundedNoiseLaw) {N H : ℕ} {γ : ℝ} (hγ0 : 0 ≤ γ) (hγL : γ * obj.L ≤ 1)
    (z : ZeroSumState N) {ω : NoiseArray N H} (hω : ∀ i : Fin N × Fin H, |ω i| ≤ noise.Bε)
    (c : Fin N) {h : ℕ} (hh : h ≤ H) :
    |localIter obj γ z ω c h - z.1| ≤
      γ * (H : ℝ) * (obj.L * |z.1| + |z.2.1 c| + noise.Bε) := by
  have hhH : (h : ℝ) ≤ H := Nat.cast_le.mpr hh
  have hsum : ∑ j : Fin h, |ω (c, ⟨j.1, j.2.trans_le hh⟩)| ≤ (H : ℝ) * noise.Bε := by
    calc ∑ j : Fin h, |ω (c, ⟨j.1, j.2.trans_le hh⟩)|
        ≤ ∑ _ : Fin h, noise.Bε := Finset.sum_le_sum fun j _ ↦ hω _
      _ = (h : ℝ) * noise.Bε := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      _ ≤ (H : ℝ) * noise.Bε := mul_le_mul_of_nonneg_right hhH noise.Bε_nonneg
  have h1 := abs_localIter_sub_fst_le obj hγ0 hγL z ω c hh
  have hx : (h : ℝ) * obj.L * |z.1| ≤ (H : ℝ) * obj.L * |z.1| :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hhH obj.L_pos.le) (abs_nonneg _)
  have hξ : (h : ℝ) * |z.2.1 c| ≤ (H : ℝ) * |z.2.1 c| :=
    mul_le_mul_of_nonneg_right hhH (abs_nonneg _)
  have hinner : (h : ℝ) * obj.L * |z.1| + (h : ℝ) * |z.2.1 c| +
      ∑ j : Fin h, |ω (c, ⟨j.1, j.2.trans_le hh⟩)| ≤
      (H : ℝ) * obj.L * |z.1| + (H : ℝ) * |z.2.1 c| + (H : ℝ) * noise.Bε := by
    linarith
  exact h1.trans ((mul_le_mul_of_nonneg_left hinner hγ0).trans_eq (by ring))

/-- Pathwise $p$-th power bound on local gradient increments
$(f'(\theta_{c,h}) - f'(x))^p$ for $p \in \{2, 4, 6\}$ under $B_\varepsilon$-bounded noise. -/
theorem abs_deriv_localIter_sub_le (obj : SmoothObjective) (noise : BoundedNoiseLaw)
    {N H : ℕ} {γ : ℝ} (hγ0 : 0 ≤ γ) (hγL : γ * obj.L ≤ 1)
    (z : ZeroSumState N) {ω : NoiseArray N H} (hω : ∀ i : Fin N × Fin H, |ω i| ≤ noise.Bε)
    (c : Fin N) (h : Fin H) {p : ℕ} (hp : p = 2 ∨ p = 4 ∨ p = 6) :
    (deriv obj.f (localIter obj γ z ω c h.1) - deriv obj.f z.1) ^ p ≤
      3 ^ (p - 1) * (γ * (H : ℝ) * obj.L) ^ p *
        (obj.L ^ p * z.1 ^ p + |z.2.1 c| ^ p + noise.Bε ^ p) := by
  have hev : Even p := even_of_mem_246 hp
  have habs : |deriv obj.f (localIter obj γ z ω c h.1) - deriv obj.f z.1| ≤
      γ * (H : ℝ) * obj.L * (obj.L * |z.1| + |z.2.1 c| + noise.Bε) :=
    (obj.abs_deriv_sub_le _ _).trans ((mul_le_mul_of_nonneg_left
      (abs_localIter_sub_fst_le_of_bounded obj noise hγ0 hγL z hω c h.2.le)
      obj.L_pos.le).trans_eq (by ring))
  calc (deriv obj.f (localIter obj γ z ω c h.1) - deriv obj.f z.1) ^ p
      = |deriv obj.f (localIter obj γ z ω c h.1) - deriv obj.f z.1| ^ p := (hev.pow_abs _).symm
    _ ≤ (γ * (H : ℝ) * obj.L * (obj.L * |z.1| + |z.2.1 c| + noise.Bε)) ^ p :=
        pow_le_pow_left₀ (abs_nonneg _) habs p
    _ = (γ * (H : ℝ) * obj.L) ^ p * (obj.L * |z.1| + |z.2.1 c| + noise.Bε) ^ p := mul_pow _ _ p
    _ ≤ (γ * (H : ℝ) * obj.L) ^ p *
          (3 ^ (p - 1) * ((obj.L * |z.1|) ^ p + |z.2.1 c| ^ p + noise.Bε ^ p)) :=
        mul_le_mul_of_nonneg_left (add3_pow_le_three_pow hp _ _ _)
          (by have := obj.L_pos; positivity)
    _ = 3 ^ (p - 1) * (γ * (H : ℝ) * obj.L) ^ p *
          (obj.L ^ p * z.1 ^ p + |z.2.1 c| ^ p + noise.Bε ^ p) := by
        rw [mul_pow obj.L |z.1|, hev.pow_abs z.1]; ring

end AlgebraicAndMeasureHelpers

section GlobalDecomposition

/-- Deterministic $H$-step server gradient map $\Phi_\gamma(x) := x - \gamma H f'(x)$. -/
def phiMap (obj : SmoothObjective) (H : ℕ) (γ x : ℝ) : ℝ :=
  x - γ * (H : ℝ) * deriv obj.f x

/-- Unfolding equation for `phiMap`. -/
theorem phiMap_def (obj : SmoothObjective) (H : ℕ) (γ x : ℝ) :
    phiMap obj H γ x = x - γ * (H : ℝ) * deriv obj.f x := by
  rfl

/-- Round-summed averaged fresh noise $\zeta(\omega) := -\gamma \sum_{h=0}^{H-1}
\bar\varepsilon_h$. -/
def zetaNoise {N H : ℕ} (γ : ℝ) (ω : NoiseArray N H) : ℝ :=
  -γ * ∑ h : Fin H, avgNoise ω h

/-- Unfolding equation for `zetaNoise`. -/
theorem zetaNoise_def {N H : ℕ} (γ : ℝ) (ω : NoiseArray N H) :
    zetaNoise γ ω = -γ * ∑ h : Fin H, avgNoise ω h := by
  rfl

/-- Local-trajectory gradient deviation
$\mathcal{T}(z, \omega) := -\gamma \sum_{h=0}^{H-1} (\overline{f'(\theta_h)} - f'(x))$. -/
def trajDev (obj : SmoothObjective) {N H : ℕ} (γ : ℝ)
    (z : ZeroSumState N) (ω : NoiseArray N H) : ℝ :=
  -γ * ∑ h : Fin H, (avgGrad obj γ z ω h.1 - deriv obj.f z.1)

/-- Unfolding equation for `trajDev`. -/
theorem trajDev_def (obj : SmoothObjective) {N H : ℕ} (γ : ℝ)
    (z : ZeroSumState N) (ω : NoiseArray N H) :
    trajDev obj γ z ω = -γ * ∑ h : Fin H, (avgGrad obj γ z ω h.1 - deriv obj.f z.1) := by
  rfl

/-- Continuity of `phiMap obj H γ`. -/
theorem continuous_phiMap (obj : SmoothObjective) (H : ℕ) (γ : ℝ) :
    Continuous (phiMap obj H γ) :=
  continuous_id.sub (continuous_const.mul obj.continuous_deriv)

/-- Continuity of `zetaNoise γ`. -/
theorem continuous_zetaNoise {N H : ℕ} (γ : ℝ) :
    Continuous (zetaNoise (N := N) (H := H) γ) := by
  change Continuous (fun ω : NoiseArray N H ↦ zetaNoise γ ω)
  simp_rw [zetaNoise_def, avgNoise_def]
  exact continuous_const.mul (continuous_sum_finset Finset.univ fun h _ ↦
    continuous_const.mul (continuous_sum_finset Finset.univ fun c _ ↦ continuous_apply (c, h)))

/-- Continuity of `(z, ω) ↦ trajDev obj γ z ω`. -/
theorem continuous_trajDev (obj : SmoothObjective) {N H : ℕ} (γ : ℝ) :
    Continuous (fun p : ZeroSumState N × NoiseArray N H ↦ trajDev obj γ p.1 p.2) := by
  simp_rw [trajDev_def, avgGrad_def]
  exact continuous_const.mul (continuous_sum_finset Finset.univ fun h _ ↦
    (continuous_const.mul (continuous_sum_finset Finset.univ fun c _ ↦
      obj.continuous_deriv.comp (continuous_localIter obj γ c h.1))).sub
        (obj.continuous_deriv.comp (continuous_fst.comp continuous_fst)))

/-- Expectation monotonicity under `stationaryRoundLaw` for continuous observables bounded on
$B_\varepsilon$-bounded noise realizations. -/
theorem integral_stationaryRoundLaw_le_of_bounded (obj : SmoothObjective)
    (noise : BoundedNoiseLaw) {N H : ℕ} {γ : ℝ}
    {G F : ZeroSumState N × NoiseArray N H → ℝ} (hG : Continuous G) (hF : Continuous F)
    (hle : ∀ z ω, (∀ i : Fin N × Fin H, |ω i| ≤ noise.Bε) → G (z, ω) ≤ F (z, ω)) :
    ∫ q, G q ∂(stationaryRoundLaw obj noise N H γ) ≤
      ∫ q, F q ∂(stationaryRoundLaw obj noise N H γ) := by
  have hG_int : Integrable G ((stationaryLaw obj noise N H γ).prod (noiseProductLaw N H noise)) :=
    stationaryRoundLaw_def obj noise N H γ ▸
      integrable_stationaryRoundLaw_of_continuous obj noise hG
  have hF_int : Integrable F ((stationaryLaw obj noise N H γ).prod (noiseProductLaw N H noise)) :=
    stationaryRoundLaw_def obj noise N H γ ▸
      integrable_stationaryRoundLaw_of_continuous obj noise hF
  rw [integral_stationaryRoundLaw_fubini obj noise hG,
    integral_stationaryRoundLaw_fubini obj noise hF]
  refine integral_mono hG_int.integral_prod_left hF_int.integral_prod_left fun z ↦ ?_
  refine integral_mono_ae
    (integrable_noiseProductLaw_of_continuous noise
      (hG.comp (continuous_const.prodMk continuous_id)))
    (integrable_noiseProductLaw_of_continuous noise
      (hF.comp (continuous_const.prodMk continuous_id))) ?_
  filter_upwards [ae_bounded_noiseProductLaw N H noise] with ω hω
  exact hle z ω hω

/-- Exact round-end server decomposition $x^+ = \Phi_\gamma(x) + \zeta + \mathcal{T}$. -/
theorem nextGlobal_eq_phi_add_zeta_add_trajDev (obj : SmoothObjective) {N H : ℕ}
    (hN : 0 < N) (γ : ℝ) (z : ZeroSumState N) (ω : NoiseArray N H) :
    nextGlobal obj γ z ω = phiMap obj H γ z.1 + zetaNoise γ ω + trajDev obj γ z ω := by
  have h1 := nextGlobal_sub_fst obj hN γ z ω
  rw [phiMap_def, zetaNoise_def, trajDev_def, show ∑ h : Fin H,
      (avgGrad obj γ z ω h.1 - deriv obj.f z.1) =
    (∑ h : Fin H, avgGrad obj γ z ω h.1) - (H : ℝ) * deriv obj.f z.1 by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]]
  linarith

/-- Contraction bound $|\Phi_\gamma(x)| \le (1 - \mu H \gamma)|x|$ when
$0 \le \gamma$ and $\gamma H L \le 1$. -/
theorem abs_phiMap_le (obj : SmoothObjective) {H : ℕ} {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγHL : γ * (H : ℝ) * obj.L ≤ 1) (x : ℝ) :
    |phiMap obj H γ x| ≤ (1 - obj.μ * (H : ℝ) * γ) * |x| := by
  have hstep := obj.sub_step_contraction (γ := γ * (H : ℝ))
    (mul_nonneg hγ0 (Nat.cast_nonneg H)) hγHL x 0
  simp only [obj.deriv_zero, mul_zero, sub_zero] at hstep
  simpa only [phiMap, mul_comm, mul_left_comm] using hstep

/-- Quadratic contraction bound $\Phi_\gamma(x)^2 \le (1 - \mu H \gamma) x^2$ when
$0 \le \gamma$ and $\gamma H L \le 1$. -/
theorem sq_phiMap_le (obj : SmoothObjective) {H : ℕ} {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγHL : γ * (H : ℝ) * obj.L ≤ 1) (x : ℝ) :
    (phiMap obj H γ x) ^ 2 ≤ (1 - obj.μ * (H : ℝ) * γ) * x ^ 2 := by
  have hstep := obj.sq_sub_step_le (γ := γ * (H : ℝ))
    (mul_nonneg hγ0 (Nat.cast_nonneg H)) hγHL x
  simpa only [phiMap, mul_comm, mul_left_comm] using hstep

/-- Nonexpansive bound $|\Phi_\gamma(x)| \le |x|$ when $0 < H$, $0 < \gamma$, and
$\gamma H L \le 1$. -/
theorem abs_phiMap_le_self (obj : SmoothObjective) {H : ℕ} (hH0 : 0 < (H : ℝ)) {γ : ℝ}
    (hγ0 : 0 < γ) (hγHL : γ * (H : ℝ) * obj.L ≤ 1) (x : ℝ) :
    |phiMap obj H γ x| ≤ |x| :=
  (abs_phiMap_le obj hγ0.le hγHL x).trans (mul_le_of_le_one_left (abs_nonneg _)
    (by linarith [mul_pos (mul_pos obj.μ_pos hH0) hγ0]))

private lemma zetaNoise_eq_linear {N H : ℕ} (γ : ℝ) (ω : NoiseArray N H) :
    zetaNoise γ ω = ∑ i : Fin N × Fin H, (-(γ * (N : ℝ)⁻¹)) * ω i := by
  rw [zetaNoise_def]
  simp_rw [avgNoise_def, Finset.mul_sum]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma integral_zetaNoise_eq_zero (noise : BoundedNoiseLaw) {N H : ℕ} (γ : ℝ) :
    ∫ ω : NoiseArray N H, zetaNoise γ ω ∂(noiseProductLaw N H noise) = 0 := by
  simp_rw [zetaNoise_eq_linear]
  exact integral_linear_noiseProductLaw noise _

private lemma integral_sq_zetaNoise_eq (noise : BoundedNoiseLaw) {N H : ℕ} (hN : 0 < N) (γ : ℝ) :
    ∫ ω : NoiseArray N H, (zetaNoise γ ω) ^ 2 ∂(noiseProductLaw N H noise) =
      γ ^ 2 * (H : ℝ) * noise.σ ^ 2 / (N : ℝ) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp_rw [zetaNoise_eq_linear]
  rw [integral_sq_linear_noiseProductLaw noise, Finset.sum_const, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
  field_simp [hN0]

/-- Vanishing expectation $\mathbb{E}[\Phi_\gamma(x)^k \zeta] = 0$ under `stationaryRoundLaw`. -/
theorem integral_phiMap_pow_mul_zetaNoise_eq_zero (obj : SmoothObjective)
    (noise : BoundedNoiseLaw) (N H : ℕ) (γ : ℝ) (k : ℕ) :
    ∫ p, (phiMap obj H γ p.1.1) ^ k * zetaNoise γ p.2
        ∂(stationaryRoundLaw obj noise N H γ) = 0 := by
  have hcont : Continuous (fun p : ZeroSumState N × NoiseArray N H ↦
      (phiMap obj H γ p.1.1) ^ k * zetaNoise γ p.2) :=
    (((continuous_phiMap obj H γ).comp (continuous_fst.comp continuous_fst)).pow k).mul
      ((continuous_zetaNoise γ).comp continuous_snd)
  rw [integral_stationaryRoundLaw_fubini obj noise hcont]
  simp_rw [integral_const_mul, integral_zetaNoise_eq_zero noise γ, mul_zero, integral_zero]

/-- Exact variance $\mathbb{E}[\zeta^2] = \frac{\gamma^2 H \sigma^2}{N}$ of the round-summed
averaged fresh noise under `stationaryRoundLaw`. -/
theorem integral_sq_zetaNoise_stationaryRoundLaw (obj : SmoothObjective)
    (noise : BoundedNoiseLaw) {N : ℕ} (hN : 0 < N) (H : ℕ) (γ : ℝ) :
    ∫ p, (zetaNoise γ p.2) ^ 2 ∂(stationaryRoundLaw obj noise N H γ) =
      γ ^ 2 * (H : ℝ) * noise.σ ^ 2 / (N : ℝ) := by
  rw [integral_stationaryRoundLaw_snd obj noise (g := fun ω ↦ (zetaNoise γ ω) ^ 2)
    ((continuous_zetaNoise γ).pow 2)]
  exact integral_sq_zetaNoise_eq noise hN γ

/-- Orthogonality $\mathbb{E}[\Phi_\gamma(x)\zeta] = 0$ between the deterministic round-start
server map and fresh round noise under `stationaryRoundLaw`. -/
theorem integral_phiMap_mul_zetaNoise_stationaryRoundLaw (obj : SmoothObjective)
    (noise : BoundedNoiseLaw) (N H : ℕ) (γ : ℝ) :
    ∫ p, phiMap obj H γ p.1.1 * zetaNoise γ p.2 ∂(stationaryRoundLaw obj noise N H γ) = 0 := by
  simpa only [pow_one] using integral_phiMap_pow_mul_zetaNoise_eq_zero obj noise N H γ 1

/-- Pathwise envelope bound $|\zeta(\omega)| \le H B_\varepsilon \gamma$ on $B_\varepsilon$-bounded
noise realizations. -/
theorem abs_zetaNoise_le_of_bounded (noise : BoundedNoiseLaw) {N H : ℕ} (hN : 0 < N)
    {γ : ℝ} (hγ0 : 0 ≤ γ) {ω : NoiseArray N H}
    (hω : ∀ i : Fin N × Fin H, |ω i| ≤ noise.Bε) :
    |zetaNoise γ ω| ≤ (H : ℝ) * noise.Bε * γ := by
  dsimp only [zetaNoise]
  rw [abs_mul, abs_neg, abs_of_nonneg hγ0]
  calc γ * |∑ h : Fin H, avgNoise ω h|
      ≤ γ * ∑ h : Fin H, |avgNoise ω h| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hγ0
    _ ≤ γ * ∑ _ : Fin H, noise.Bε :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun h _ ↦ avgNoise_abs_le noise hN hω h) hγ0
    _ = (H : ℝ) * noise.Bε * γ := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring

/-- Pathwise bound on mixed monomials $\Phi_\gamma(x)^a \zeta(\omega)^b$ under bounded noise. -/
theorem abs_phiMap_pow_mul_zetaNoise_pow_le (obj : SmoothObjective) (noise : BoundedNoiseLaw)
    {N H : ℕ} (hN : 0 < N) (hH0 : 0 < (H : ℝ)) {γ : ℝ} (hγ0 : 0 < γ)
    (hγHL : γ * (H : ℝ) * obj.L ≤ 1) {z : ZeroSumState N} {ω : NoiseArray N H}
    (hω : ∀ i : Fin N × Fin H, |ω i| ≤ noise.Bε) (a b : ℕ) :
    (phiMap obj H γ z.1) ^ a * (zetaNoise γ ω) ^ b ≤
      |z.1| ^ a * (((H : ℝ) * noise.Bε) * γ) ^ b := by
  refine (le_abs_self _).trans ?_
  rw [abs_mul, abs_pow, abs_pow]
  exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (abs_phiMap_le_self obj hH0 hγ0 hγHL z.1) a)
    (pow_le_pow_left₀ (abs_nonneg _) (abs_zetaNoise_le_of_bounded noise hN hγ0.le hω) b)
    (by positivity) (by positivity)

/-- Linearity formula for integrating $a x^p + \frac{1}{N}\sum_c |\xi_c|^p + b$ against
`stationaryLaw`. -/
theorem integral_state_ctrl_stationaryLaw (obj : SmoothObjective)
    (noise : BoundedNoiseLaw) (N H : ℕ) (γ : ℝ) (p : ℕ) (a b : ℝ) :
    ∫ z, (a * z.1 ^ p + ((N : ℝ)⁻¹ * ∑ c : Fin N, |z.2.1 c| ^ p) + b)
        ∂(stationaryLaw obj noise N H γ) =
      a * stationaryMoment obj noise N H γ p +
        stationaryControlMoment obj noise N H γ p + b := by
  let π := stationaryLaw obj noise N H γ
  have hcoord : ∀ c : Fin N, Continuous (fun z : ZeroSumState N ↦ |z.2.1 c| ^ p) :=
    fun c ↦ ((continuous_controlCoord c).abs).pow p
  have hx : Integrable (fun z : ZeroSumState N ↦ a * z.1 ^ p) π :=
    integrable_stationaryLaw_of_continuous obj noise (continuous_const.mul (continuous_fst.pow p))
  have hξ : Integrable (fun z : ZeroSumState N ↦ (N : ℝ)⁻¹ * ∑ c : Fin N, |z.2.1 c| ^ p) π :=
    integrable_stationaryLaw_of_continuous obj noise
      (continuous_const.mul (continuous_sum_finset Finset.univ fun c _ ↦ hcoord c))
  have h12 : Integrable (fun z : ZeroSumState N ↦
      a * z.1 ^ p + ((N : ℝ)⁻¹ * ∑ c : Fin N, |z.2.1 c| ^ p)) π := hx.add hξ
  change ∫ z, (a * z.1 ^ p + ((N : ℝ)⁻¹ * ∑ c : Fin N, |z.2.1 c| ^ p) + b) ∂π = _
  rw [integral_add h12 (integrable_const b), integral_add hx hξ, integral_const_mul,
    ← stationaryMoment_def, integral_const_mul, integral_finsetSum Finset.univ (fun c _ ↦
      integrable_stationaryLaw_of_continuous obj noise (hcoord c)),
    ← stationaryControlMoment_def, integral_const]
  simp

/-- Linearity formula for integrating $a x^4 + b x^2 + d$ against `stationaryRoundLaw`. -/
theorem integral_state_poly_stationaryRoundLaw (obj : SmoothObjective)
    (noise : BoundedNoiseLaw) (N H : ℕ) (γ : ℝ) (a b d : ℝ) :
    ∫ q, (a * q.1.1 ^ 4 + b * q.1.1 ^ 2 + d) ∂(stationaryRoundLaw obj noise N H γ) =
      a * stationaryMoment obj noise N H γ 4 + b * stationaryMoment obj noise N H γ 2 + d := by
  let π := stationaryLaw obj noise N H γ
  have hcont : Continuous (fun z : ZeroSumState N ↦ a * z.1 ^ 4 + b * z.1 ^ 2 + d) :=
    ((continuous_const.mul (continuous_fst.pow 4)).add
      (continuous_const.mul (continuous_fst.pow 2))).add continuous_const
  change ∫ q : ZeroSumState N × NoiseArray N H,
    (fun z : ZeroSumState N ↦ a * z.1 ^ 4 + b * z.1 ^ 2 + d) q.1 ∂_ = _
  rw [integral_stationaryRoundLaw_fst obj noise hcont]
  have h4 : Integrable (fun z : ZeroSumState N ↦ a * z.1 ^ 4) π :=
    integrable_stationaryLaw_of_continuous obj noise (continuous_const.mul (continuous_fst.pow 4))
  have h2 : Integrable (fun z : ZeroSumState N ↦ b * z.1 ^ 2) π :=
    integrable_stationaryLaw_of_continuous obj noise (continuous_const.mul (continuous_fst.pow 2))
  have h42 : Integrable (fun z : ZeroSumState N ↦ a * z.1 ^ 4 + b * z.1 ^ 2) π := h4.add h2
  change ∫ z, (a * z.1 ^ 4 + b * z.1 ^ 2 + d) ∂π = _
  rw [integral_add h42 (integrable_const d), integral_add h4 h2, integral_const_mul,
    integral_const_mul, ← stationaryMoment_def, ← stationaryMoment_def, integral_const]
  simp

end GlobalDecomposition

end Papers.arxiv_2608_26765
