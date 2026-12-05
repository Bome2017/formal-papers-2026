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

public import Papers.arxiv_2608_26765.CoarseMoments

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Coarse Mean Bootstrap, Exact Linear/Nonlinear Split, and Nonlinear-Increment Moments

This module formalizes Appendix E.1 and E.2 (`appendix/E_mean_and_global_moments.tex` lines
1--180) of `arXiv:2608.26765v1` unconditionally under standard Lean axioms, with uniform constants
independent of $N$ and $\gamma$.

## Main declarations

* `localMean`, `localNonlinearMean`, `linearFactor`, `geomSeriesSum`: local client mean $m_h$,
  nonlinear remainder mean $\nu_h$, linear contraction factor $\lambda_\gamma = 1 - a \gamma$, and
  geometric series weight $A_H(\lambda) = \sum_{k=0}^{H-1} \lambda^k$.
* `localMean_zero`, `localMean_H`, `localMean_succ`, `localMean_eq_unroll`,
  `stationaryBias_eq_weighted_sum`, `abs_localNonlinearMean_le_smallScale`,
  `abs_stationaryBias_le_smallScale`, `sum_localMean_sub_le`: coarse mean bootstrap without signed
  third-moment circularity (`\label{lem:G8}`, `\label{eq:nu-coarse}`--`\label{eq:G8-sum}`).
* `roundLinearFactor`, `roundLinearNoise`, `avgNonlinearGrad`, `roundNonlinearIncr`,
  `nextGlobal_eq_linear_add_noise_add_incr`: exact round-end linear/nonlinear split
  $x^+ = \rho_\gamma x + \eta + \Delta$.
* `integral_roundLinearNoise_eq_zero`, `integral_sq_roundLinearNoise`,
  `abs_integral_cube_roundLinearNoise_le`, `integral_pow_four_roundLinearNoise_le`: exact first
  and second moments and sharp third- and fourth-moment bounds for $\eta$ without noise symmetry
  (`\label{eq:eta-mean}`--`\label{eq:eta4}`).
* `roundNonlinearIncr_sq_moment_le`, `roundNonlinearIncr_sq_moment_le_smallScale`,
  `roundNonlinearIncr_fourth_moment_le_sharp`, `roundNonlinearIncr_sixth_moment_le`,
  `roundNonlinearIncr_fourth_moment_le_M4`: moments of $\Delta$ including the sharpened
  $O_H(\gamma^7)$ fourth-moment bound and the $M_4$-based bound (`\label{lem:Delta-moments}`,
  `\label{eq:Delta2}`--`\label{eq:Delta4-M4}`).

## Source correspondence

* `appendix/E_mean_and_global_moments.tex`: Lemma `\label{lem:G8}` (Appendix E.1) and Equations
  `\label{eq:global-linear-nonlinear}`--`\label{eq:eta4}` and Lemma `\label{lem:Delta-moments}`
  (Appendix E.2).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory
open scoped BigOperators

namespace Papers.arxiv_2608_26765

attribute [local instance] BoundedNoiseLaw.isProb
section Helpers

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

private lemma pow_le_pow_of_le_one {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) {a b : ℕ}
    (hab : a ≤ b) : γ ^ b ≤ γ ^ a := by
  calc γ ^ b = γ ^ a * γ ^ (b - a) := by rw [← pow_add, Nat.add_sub_of_le hab]
    _ ≤ γ ^ a * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hγ0 hγ1) (pow_nonneg hγ0 a)
    _ = γ ^ a := mul_one _

private lemma add_pow_le_two_pow {p : ℕ} (hp : p = 2 ∨ p = 4 ∨ p = 6) (a b : ℝ) :
    (a + b) ^ p ≤ 2 ^ (p - 1) * (a ^ p + b ^ p) := by
  have h := Real.pow_arith_mean_le_arith_mean_pow_of_even
    (s := (Finset.univ : Finset (Fin 2))) (fun _ ↦ (1 / 2 : ℝ)) ![a, b]
    (fun _ _ ↦ by norm_num) (by norm_num) (even_of_mem_246 hp)
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at h
  rw [show (1 / 2 : ℝ) * a + 1 / 2 * b = (a + b) / 2 by ring,
    show (1 / 2 : ℝ) * a ^ p + 1 / 2 * b ^ p = (a ^ p + b ^ p) / 2 by ring, div_pow] at h
  rcases hp with rfl | rfl | rfl <;> norm_num at h ⊢ <;> linarith

private lemma add3_pow_le_three_pow {p : ℕ} (hp : p = 2 ∨ p = 4 ∨ p = 6) (a b d : ℝ) :
    (a + b + d) ^ p ≤ 3 ^ (p - 1) * (a ^ p + b ^ p + d ^ p) := by
  have h := Real.pow_arith_mean_le_arith_mean_pow_of_even
    (s := (Finset.univ : Finset (Fin 3))) (fun _ ↦ (1 / 3 : ℝ)) ![a, b, d]
    (fun _ _ ↦ by norm_num) (by norm_num) (even_of_mem_246 hp)
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h
  rw [show (1 / 3 : ℝ) * a + 1 / 3 * b + 1 / 3 * d = (a + b + d) / 3 by ring,
    show (1 / 3 : ℝ) * a ^ p + 1 / 3 * b ^ p + 1 / 3 * d ^ p =
      (a ^ p + b ^ p + d ^ p) / 3 by ring, div_pow] at h
  rcases hp with rfl | rfl | rfl <;> norm_num at h ⊢ <;> linarith

private lemma avg_pow_le_avg {m p : ℕ} (hp : p = 2 ∨ p = 4 ∨ p = 6) (v : Fin m → ℝ) :
    ((m : ℝ)⁻¹ * ∑ i : Fin m, v i) ^ p ≤ (m : ℝ)⁻¹ * ∑ i : Fin m, (v i) ^ p := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rcases hp with rfl | rfl | rfl <;> simp
  · have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hsum : ∑ _ : Fin m, (m : ℝ)⁻¹ = 1 := by
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hm0.ne']
    simpa only [Finset.mul_sum] using Real.pow_arith_mean_le_arith_mean_pow_of_even
      (s := (Finset.univ : Finset (Fin m))) (fun _ ↦ (m : ℝ)⁻¹) v
      (fun _ _ ↦ inv_nonneg.mpr hm0.le) hsum (even_of_mem_246 hp)

private lemma one_sub_pow_le {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    ∀ h : ℕ, 0 ≤ 1 - lam ^ h ∧ 1 - lam ^ h ≤ (h : ℝ) * (1 - lam)
  | 0 => by simp
  | h + 1 => by
    have ih := one_sub_pow_le h0 h1 h
    have hpow0 : 0 ≤ lam ^ h := pow_nonneg h0 h
    have hpow1 : lam ^ h ≤ 1 := pow_le_one₀ h0 h1
    have hid : 1 - lam ^ (h + 1) = (1 - lam ^ h) + lam ^ h * (1 - lam) := by ring
    have hmul0 : 0 ≤ lam ^ h * (1 - lam) := mul_nonneg hpow0 (sub_nonneg.mpr h1)
    have hmul1 : lam ^ h * (1 - lam) ≤ 1 * (1 - lam) :=
      mul_le_mul_of_nonneg_right hpow1 (sub_nonneg.mpr h1)
    rw [hid, Nat.cast_add, Nat.cast_one]
    exact ⟨add_nonneg ih.1 hmul0, by linarith⟩

private lemma abs_pow_sub_one_le {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (h : ℕ) :
    |lam ^ h - 1| ≤ (h : ℝ) * (1 - lam) := by
  have hle := one_sub_pow_le h0 h1 h
  rw [show lam ^ h - 1 = -(1 - lam ^ h) by ring, abs_neg, abs_of_nonneg hle.1]
  exact hle.2

end Helpers

section MeanBootstrap

/-- Client-averaged stationary local iterate mean
$m_h := \frac{1}{N} \sum_{c=1}^N \mathbb{E}[\theta_{c,h}]$. -/
def localMean (obj : SmoothObjective) (noise : BoundedNoiseLaw) (N H : ℕ) (γ : ℝ)
    (h : ℕ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ c : Fin N, ∫ p, localIter obj γ p.1 p.2 c h ∂(stationaryRoundLaw obj noise N H γ)

/-- Unfolding equation for `localMean`. -/
theorem localMean_def (obj : SmoothObjective) (noise : BoundedNoiseLaw) (N H : ℕ) (γ : ℝ)
    (h : ℕ) :
    localMean obj noise N H γ h =
      (N : ℝ)⁻¹ * ∑ c : Fin N,
        ∫ p, localIter obj γ p.1 p.2 c h ∂(stationaryRoundLaw obj noise N H γ) := by
  rfl

/-- Client-averaged stationary nonlinear gradient remainder mean
$\nu_h := \frac{1}{N} \sum_{c=1}^N \mathbb{E}[q(\theta_{c,h})]$. -/
def localNonlinearMean (obj : SmoothObjective) (noise : BoundedNoiseLaw) (N H : ℕ) (γ : ℝ)
    (h : ℕ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ c : Fin N,
    ∫ p, obj.q (localIter obj γ p.1 p.2 c h) ∂(stationaryRoundLaw obj noise N H γ)

/-- Unfolding equation for `localNonlinearMean`. -/
theorem localNonlinearMean_def (obj : SmoothObjective) (noise : BoundedNoiseLaw) (N H : ℕ)
    (γ : ℝ) (h : ℕ) :
    localNonlinearMean obj noise N H γ h =
      (N : ℝ)⁻¹ * ∑ c : Fin N,
        ∫ p, obj.q (localIter obj γ p.1 p.2 c h) ∂(stationaryRoundLaw obj noise N H γ) := by
  rfl

/-- Local linear contraction factor $\lambda_\gamma := 1 - a \gamma$ where $a = f''(0)$. -/
def linearFactor (obj : SmoothObjective) (γ : ℝ) : ℝ :=
  1 - obj.a * γ

/-- Unfolding equation for `linearFactor`. -/
theorem linearFactor_def (obj : SmoothObjective) (γ : ℝ) :
    linearFactor obj γ = 1 - obj.a * γ := by
  rfl

/-- Nonnegativity $0 \le \lambda_\gamma$ when $1 \le H$ and
$\gamma \le \gamma_{\mathrm{stat}}(H)$. -/
theorem linearFactor_nonneg (obj : SmoothObjective) {H : ℕ} (hH : 1 ≤ H) {γ : ℝ}
    (hγ : γ ≤ gammaStationary obj H) :
    0 ≤ linearFactor obj γ := by
  rw [linearFactor_def]
  linarith [a_mul_gamma_le_quarter obj hH hγ]

/-- Upper bound $\lambda_\gamma \le 1$ when $0 \le \gamma$. -/
theorem linearFactor_le_one (obj : SmoothObjective) {γ : ℝ} (hγ0 : 0 ≤ γ) :
    linearFactor obj γ ≤ 1 := by
  rw [linearFactor_def]
  linarith [mul_nonneg obj.a_pos.le hγ0]

/-- Finite geometric series weight $A_H(\lambda) := \sum_{k=0}^{H-1} \lambda^k$. -/
def geomSeriesSum (lam : ℝ) (H : ℕ) : ℝ :=
  ∑ k : Fin H, lam ^ k.1

/-- Unfolding equation for `geomSeriesSum`. -/
theorem geomSeriesSum_def (lam : ℝ) (H : ℕ) :
    geomSeriesSum lam H = ∑ k : Fin H, lam ^ k.1 := by
  rfl

/-- Algebraic telescoping identity $(1 - \lambda) A_H(\lambda) = 1 - \lambda^H$. -/
theorem one_sub_mul_geomSeriesSum (lam : ℝ) (H : ℕ) :
    (1 - lam) * geomSeriesSum lam H = 1 - lam ^ H := by
  induction H with
  | zero => simp [geomSeriesSum_def]
  | succ H ih =>
    rw [geomSeriesSum_def, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [← geomSeriesSum_def, mul_add, ih]
    ring

/-- Lower bound $1 \le A_H(\lambda)$ when $0 \le \lambda$ and $0 < H$. -/
theorem one_le_geomSeriesSum {lam : ℝ} (hlam : 0 ≤ lam) {H : ℕ} (hH : 0 < H) :
    1 ≤ geomSeriesSum lam H := by
  rw [geomSeriesSum_def]
  have h0 : lam ^ ((⟨0, hH⟩ : Fin H).1) ≤ ∑ k : Fin H, lam ^ k.1 :=
    Finset.single_le_sum (fun k _ ↦ pow_nonneg hlam k.1) (Finset.mem_univ (⟨0, hH⟩ : Fin H))
  simpa using h0

/-- Reversal identity $\sum_{j=0}^{H-1} \lambda^{H-1-j} = A_H(\lambda)$. -/
theorem sum_rev_pow_eq_geomSeriesSum (lam : ℝ) (H : ℕ) :
    (∑ j : Fin H, lam ^ (H - 1 - j.1)) = geomSeriesSum lam H := by
  rw [geomSeriesSum_def]
  refine Fintype.sum_equiv Fin.revPerm _ _ fun j ↦ ?_
  simp only [Fin.revPerm_apply, Fin.val_rev]
  congr 1
  omega

/-- At local step $h = 0$, $m_0 = b_{\mathrm{stat}}$ for $0 < N$. -/
theorem localMean_zero (obj : SmoothObjective) (noise : BoundedNoiseLaw)
    {N H : ℕ} (hN : 0 < N) (γ : ℝ) :
    localMean obj noise N H γ 0 = stationaryBias obj noise N H γ := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [localMean_def, stationaryBias_def]
  simp_rw [localIter_zero,
    integral_stationaryRoundLaw_fst obj noise (H := H) (γ := γ) (g := fun z ↦ z.1) continuous_fst,
    Finset.sum_const, Finset.card_fin, nsmul_eq_mul, inv_mul_cancel_left₀ hN0]

/-- At round end $h = H$, stationarity gives $m_H = b_{\mathrm{stat}}$ in the contraction
regime. -/
theorem localMean_H (obj : SmoothObjective) (noise : BoundedNoiseLaw)
    {N H : ℕ} (hN : 2 ≤ N) (hH : 2 ≤ H) {γ : ℝ} (hγ0 : 0 < γ)
    (hγ : γ ≤ gammaStationary obj H) :
    localMean obj noise N H γ H = stationaryBias obj noise N H γ := by
  let ν := stationaryRoundLaw obj noise N H γ
  have hinv := integral_nextState_stationaryRoundLaw obj noise hN hH hγ0 hγ
    (φ := fun z ↦ z.1) continuous_fst
  simp only [nextState_fst] at hinv
  have hint : ∀ c : Fin N, Integrable
      (fun p : ZeroSumState N × NoiseArray N H ↦ localIter obj γ p.1 p.2 c H) ν := fun c ↦
    integrable_stationaryRoundLaw_of_continuous obj noise (continuous_localIter obj γ c H)
  rw [localMean_def, stationaryBias_def, ← hinv]
  change _ = ∫ p, nextGlobal obj γ p.1 p.2 ∂ν
  simp_rw [nextGlobal_def]
  rw [integral_const_mul, integral_finsetSum Finset.univ fun c _ ↦ hint c]

/-- Exact mean recursion $m_{h+1} = \lambda_\gamma m_h - \gamma \nu_h$ for $h < H$. -/
theorem localMean_succ (obj : SmoothObjective) (noise : BoundedNoiseLaw) (N : ℕ)
    {H : ℕ} (γ : ℝ) {h : ℕ} (hh : h < H) :
    localMean obj noise N H γ (h + 1) =
      linearFactor obj γ * localMean obj noise N H γ h -
        γ * localNonlinearMean obj noise N H γ h := by
  let ν := stationaryRoundLaw obj noise N H γ
  have hθ_int : ∀ c : Fin N, Integrable
      (fun p : ZeroSumState N × NoiseArray N H ↦ localIter obj γ p.1 p.2 c h) ν := fun c ↦
    integrable_stationaryRoundLaw_of_continuous obj noise (continuous_localIter obj γ c h)
  have hq_int : ∀ c : Fin N, Integrable
      (fun p : ZeroSumState N × NoiseArray N H ↦ obj.q (localIter obj γ p.1 p.2 c h)) ν :=
    fun c ↦ integrable_stationaryRoundLaw_of_continuous obj noise
      (obj.continuous_q.comp (continuous_localIter obj γ c h))
  have hξ_int : ∀ c : Fin N, Integrable
      (fun p : ZeroSumState N × NoiseArray N H ↦ p.1.2.1 c) ν := fun c ↦
    integrable_stationaryRoundLaw_of_continuous obj noise
      ((continuous_controlCoord c).comp continuous_fst)
  have hω_int : ∀ c : Fin N, Integrable
      (fun p : ZeroSumState N × NoiseArray N H ↦ p.2 (c, ⟨h, hh⟩)) ν := fun c ↦
    integrable_stationaryRoundLaw_of_continuous obj noise
      ((continuous_apply (c, (⟨h, hh⟩ : Fin H))).comp continuous_snd)
  have hstep : ∀ c : Fin N,
      (fun p : ZeroSumState N × NoiseArray N H ↦ localIter obj γ p.1 p.2 c (h + 1)) =
        fun p ↦ linearFactor obj γ * localIter obj γ p.1 p.2 c h -
          γ * obj.q (localIter obj γ p.1 p.2 c h) - γ * p.1.2.1 c -
          γ * p.2 (c, ⟨h, hh⟩) := by
    intro c
    ext p
    rw [localIter_succ_of_lt obj γ p.1 p.2 c hh, obj.deriv_eq_add_q, linearFactor_def]
    ring
  have hc_int : ∀ c : Fin N,
      ∫ p, localIter obj γ p.1 p.2 c (h + 1) ∂ν =
        linearFactor obj γ * (∫ p, localIter obj γ p.1 p.2 c h ∂ν) -
          γ * (∫ p, obj.q (localIter obj γ p.1 p.2 c h) ∂ν) -
          γ * (∫ p, p.1.2.1 c ∂ν) - γ * (∫ p, p.2 (c, ⟨h, hh⟩) ∂ν) := by
    intro c
    rw [hstep c]
    have h1 := (hθ_int c).const_mul (linearFactor obj γ)
    have h2 := (hq_int c).const_mul γ
    have h3 := (hξ_int c).const_mul γ
    have h4 := (hω_int c).const_mul γ
    have h12 : Integrable (fun p : ZeroSumState N × NoiseArray N H ↦
        linearFactor obj γ * localIter obj γ p.1 p.2 c h -
          γ * obj.q (localIter obj γ p.1 p.2 c h)) ν := h1.sub h2
    have h123 : Integrable (fun p : ZeroSumState N × NoiseArray N H ↦
        linearFactor obj γ * localIter obj γ p.1 p.2 c h -
          γ * obj.q (localIter obj γ p.1 p.2 c h) - γ * p.1.2.1 c) ν := h12.sub h3
    rw [integral_sub h123 h4, integral_sub h12 h3, integral_sub h1 h2,
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
  have hsum_ξ : ∑ c : Fin N, ∫ p, p.1.2.1 c ∂ν = 0 := by
    rw [← integral_finsetSum Finset.univ fun c _ ↦ hξ_int c]
    simp_rw [sum_zeroSumSubspace, integral_zero]
  have hsum_ω : ∑ c : Fin N, ∫ p, p.2 (c, ⟨h, hh⟩) ∂ν = 0 := by
    rw [← integral_finsetSum Finset.univ fun c _ ↦ hω_int c]
    change ∫ p : ZeroSumState N × NoiseArray N H, (∑ c : Fin N, p.2 (c, ⟨h, hh⟩)) ∂ν = 0
    rw [integral_stationaryRoundLaw_snd obj noise (g := fun ω : NoiseArray N H ↦
      ∑ c : Fin N, ω (c, ⟨h, hh⟩)) (continuous_sum_finset Finset.univ fun c _ ↦
        continuous_apply (c, (⟨h, hh⟩ : Fin H)))]
    let α : Fin N × Fin H → ℝ := fun i ↦ if i.2 = ⟨h, hh⟩ then 1 else 0
    have hlin : (fun ω : NoiseArray N H ↦ ∑ c : Fin N, ω (c, ⟨h, hh⟩)) =
        fun ω ↦ ∑ i : Fin N × Fin H, α i * ω i := by
      ext ω
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      have hid : ∀ j : Fin H, α (c, j) * ω (c, j) =
          if j = ⟨h, hh⟩ then ω (c, ⟨h, hh⟩) else 0 := fun j ↦ by
        by_cases hj : j = ⟨h, hh⟩ <;> simp [α, hj]
      simp [hid]
    rw [hlin]
    exact integral_linear_noiseProductLaw noise α
  dsimp only [ν] at hc_int hsum_ξ hsum_ω
  rw [localMean_def, localMean_def, localNonlinearMean_def]
  simp_rw [hc_int, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_ξ, hsum_ω, mul_zero, sub_zero]
  ring

/-- Unrolled mean identity
$m_h = \lambda_\gamma^h b_{\mathrm{stat}} - \gamma \sum_{j=0}^{h-1} \lambda_\gamma^{h-1-j} \nu_j$
for $h \le H$ and $0 < N$. -/
theorem localMean_eq_unroll (obj : SmoothObjective) (noise : BoundedNoiseLaw)
    {N H : ℕ} (hN : 0 < N) (γ : ℝ) :
    ∀ {h : ℕ}, h ≤ H →
      localMean obj noise N H γ h =
        (linearFactor obj γ) ^ h * stationaryBias obj noise N H γ -
          γ * ∑ j : Fin h, (linearFactor obj γ) ^ (h - 1 - j.1) *
            localNonlinearMean obj noise N H γ j.1
  | 0, _ => by simp [localMean_zero obj noise hN γ]
  | h + 1, hh => by
    have hh_lt : h < H := Nat.lt_of_succ_le hh
    have ih := localMean_eq_unroll obj noise hN γ hh_lt.le
    rw [localMean_succ obj noise N γ hh_lt, ih, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.add_sub_cancel, Nat.sub_self, pow_zero,
      one_mul]
    have hsum : ∑ j : Fin h, linearFactor obj γ *
          ((linearFactor obj γ) ^ (h - 1 - j.1) * localNonlinearMean obj noise N H γ j.1) =
        ∑ j : Fin h, (linearFactor obj γ) ^ (h - j.1) *
          localNonlinearMean obj noise N H γ j.1 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj : 1 ≤ h - j.1 := Nat.sub_pos_of_lt j.2
      rw [← mul_assoc, ← pow_succ', show h - 1 - j.1 + 1 = h - j.1 by omega]
    rw [mul_sub, mul_left_comm (linearFactor obj γ) γ, Finset.mul_sum, hsum]
    ring

/-- Exact weighted-average representation of stationary bias
$b_{\mathrm{stat}} = -\frac{1}{a A_H(\lambda_\gamma)}
\sum_{j=0}^{H-1} \lambda_\gamma^{H-1-j} \nu_j$
in the contraction regime. -/
theorem stationaryBias_eq_weighted_sum (obj : SmoothObjective) (noise : BoundedNoiseLaw)
    {N H : ℕ} (hN : 2 ≤ N) (hH : 2 ≤ H) {γ : ℝ} (hγ0 : 0 < γ)
    (hγ : γ ≤ gammaStationary obj H) :
    stationaryBias obj noise N H γ =
      -(1 / (obj.a * geomSeriesSum (linearFactor obj γ) H)) *
        ∑ j : Fin H, (linearFactor obj γ) ^ (H - 1 - j.1) *
          localNonlinearMean obj noise N H γ j.1 := by
  have hunroll := localMean_eq_unroll obj noise (by omega : 0 < N) γ (le_refl H)
  rw [localMean_H obj noise hN hH hγ0 hγ] at hunroll
  have h1m : 1 - (linearFactor obj γ) ^ H =
      obj.a * γ * geomSeriesSum (linearFactor obj γ) H := by
    rw [← one_sub_mul_geomSeriesSum, linearFactor_def]
    ring
  have hmul : (obj.a * γ * geomSeriesSum (linearFactor obj γ) H) *
      stationaryBias obj noise N H γ =
      -(γ * ∑ j : Fin H, (linearFactor obj γ) ^ (H - 1 - j.1) *
        localNonlinearMean obj noise N H γ j.1) := by
    rw [← h1m]
    linarith
  have hlam0 : 0 ≤ linearFactor obj γ := linearFactor_nonneg obj (by omega) hγ
  have hA1 : 1 ≤ geomSeriesSum (linearFactor obj γ) H := one_le_geomSeriesSum hlam0 (by omega)
  have ha0 : obj.a ≠ 0 := obj.a_pos.ne'
  have hA0 : geomSeriesSum (linearFactor obj γ) H ≠ 0 := by linarith
  have hEq : γ * ((obj.a * geomSeriesSum (linearFactor obj γ) H) *
      stationaryBias obj noise N H γ) =
      γ * -(∑ j : Fin H, (linearFactor obj γ) ^ (H - 1 - j.1) *
        localNonlinearMean obj noise N H γ j.1) := by
    linarith
  have hcancel := mul_left_cancel₀ hγ0.ne' hEq
  field_simp [ha0, hA0]
  linarith

/-- Coarse nonlinear-mean bound $|\nu_h| \le C_H s_{\gamma,N}$. -/
theorem abs_localNonlinearMean_le_smallScale (obj : SmoothObjective) (noise : BoundedNoiseLaw)
    {H : ℕ} (hH : 2 ≤ H) :
    ∃ C ≥ 0, ∀ ⦃N : ℕ⦄, 2 ≤ N → ∀ ⦃γ : ℝ⦄, 0 < γ → γ ≤ gammaCoarse obj H →
      ∀ ⦃h : ℕ⦄, h ≤ H → |localNonlinearMean obj noise N H γ h| ≤ C * smallScale γ N := by
  obtain ⟨C₂, hC₂0, hC₂⟩ := local_second_moment_le_smallScale obj noise hH
  have hK₃0 : 0 ≤ obj.K₃ := obj.K₃_nonneg
  refine ⟨(obj.K₃ / 2) * C₂, by positivity, ?_⟩
  intro N hN γ hγ0 hγ h hh
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  let ν := stationaryRoundLaw obj noise N H γ
  have hc_le : ∀ c : Fin N, |∫ p, obj.q (localIter obj γ p.1 p.2 c h) ∂ν| ≤
      (obj.K₃ / 2) * ∫ p, (localIter obj γ p.1 p.2 c h) ^ 2 ∂ν := fun c ↦ by
    have hq_int : Integrable
        (fun p : ZeroSumState N × NoiseArray N H ↦ obj.q (localIter obj γ p.1 p.2 c h)) ν :=
      integrable_stationaryRoundLaw_of_continuous obj noise
        (obj.continuous_q.comp (continuous_localIter obj γ c h))
    have hq_abs_int : Integrable
        (fun p : ZeroSumState N × NoiseArray N H ↦ |obj.q (localIter obj γ p.1 p.2 c h)|) ν :=
      hq_int.norm
    have h2_int : Integrable (fun p : ZeroSumState N × NoiseArray N H ↦
        (obj.K₃ / 2) * (localIter obj γ p.1 p.2 c h) ^ 2) ν :=
      integrable_stationaryRoundLaw_of_continuous obj noise
        (continuous_const.mul ((continuous_localIter obj γ c h).pow 2))
    calc |∫ p, obj.q (localIter obj γ p.1 p.2 c h) ∂ν|
        ≤ ∫ p, |obj.q (localIter obj γ p.1 p.2 c h)| ∂ν := by
          simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
            (fun p : ZeroSumState N × NoiseArray N H ↦ obj.q (localIter obj γ p.1 p.2 c h))
      _ ≤ ∫ p, (obj.K₃ / 2) * (localIter obj γ p.1 p.2 c h) ^ 2 ∂ν :=
          integral_mono hq_abs_int h2_int fun p ↦ obj.abs_q_le_quad _
      _ = (obj.K₃ / 2) * ∫ p, (localIter obj γ p.1 p.2 c h) ^ 2 ∂ν :=
          integral_const_mul _ _
  calc |localNonlinearMean obj noise N H γ h|
      = (N : ℝ)⁻¹ * |∑ c : Fin N, ∫ p, obj.q (localIter obj γ p.1 p.2 c h) ∂ν| := by
        rw [localNonlinearMean_def, abs_mul, abs_of_pos (inv_pos.mpr hN0)]
    _ ≤ (N : ℝ)⁻¹ * ∑ c : Fin N, |∫ p, obj.q (localIter obj γ p.1 p.2 c h) ∂ν| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hN0.le)
    _ ≤ (N : ℝ)⁻¹ * ∑ c : Fin N, (obj.K₃ / 2) * ∫ p, (localIter obj γ p.1 p.2 c h) ^ 2 ∂ν :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ ↦ hc_le c) (inv_nonneg.mpr hN0.le)
    _ = (obj.K₃ / 2) * ((N : ℝ)⁻¹ * ∑ c : Fin N, ∫ p, (localIter obj γ p.1 p.2 c h) ^ 2 ∂ν) := by
        rw [← Finset.mul_sum]; ring
    _ ≤ (obj.K₃ / 2) * (C₂ * smallScale γ N) :=
        mul_le_mul_of_nonneg_left (hC₂ hN hγ0 hγ hh) (by positivity)
    _ = (obj.K₃ / 2) * C₂ * smallScale γ N := by ring

/-- Coarse stationary-bias bound $|b_{\mathrm{stat}}| \le C_H s_{\gamma,N}$ without signed
third-moment input. -/
theorem abs_stationaryBias_le_smallScale (obj : SmoothObjective) (noise : BoundedNoiseLaw)
    {H : ℕ} (hH : 2 ≤ H) :
    ∃ C ≥ 0, ∀ ⦃N : ℕ⦄, 2 ≤ N → ∀ ⦃γ : ℝ⦄, 0 < γ → γ ≤ gammaCoarse obj H →
      |stationaryBias obj noise N H γ| ≤ C * smallScale γ N := by
  obtain ⟨C_ν, hCν0, hCν⟩ := abs_localNonlinearMean_le_smallScale obj noise hH
  have ha0 : 0 < obj.a := obj.a_pos
  refine ⟨C_ν / obj.a, div_nonneg hCν0 ha0.le, ?_⟩
  intro N hN γ hγ0 hγ
  have hγ_stat : γ ≤ gammaStationary obj H := hγ.trans (gammaCoarse_le_gammaStationary obj H)
  have hlam0 : 0 ≤ linearFactor obj γ := linearFactor_nonneg obj (by omega) hγ_stat
  have hA1 : 1 ≤ geomSeriesSum (linearFactor obj γ) H := one_le_geomSeriesSum hlam0 (by omega)
  have hA0 : 0 < geomSeriesSum (linearFactor obj γ) H := by linarith
  have hden0 : 0 < obj.a * geomSeriesSum (linearFactor obj γ) H := mul_pos ha0 hA0
  rw [stationaryBias_eq_weighted_sum obj noise hN hH hγ0 hγ_stat, abs_mul, abs_neg,
    abs_of_pos (one_div_pos.mpr hden0)]
  have hsum_le :
      |∑ j : Fin H, (linearFactor obj γ) ^ (H - 1 - j.1) *
          localNonlinearMean obj noise N H γ j.1| ≤
        geomSeriesSum (linearFactor obj γ) H * (C_ν * smallScale γ N) := by
    calc |∑ j : Fin H, (linearFactor obj γ) ^ (H - 1 - j.1) *
            localNonlinearMean obj noise N H γ j.1|
        ≤ ∑ j : Fin H, |(linearFactor obj γ) ^ (H - 1 - j.1) *
            localNonlinearMean obj noise N H γ j.1| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin H, (linearFactor obj γ) ^ (H - 1 - j.1) * (C_ν * smallScale γ N) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (pow_nonneg hlam0 _)]
          exact mul_le_mul_of_nonneg_left (hCν hN hγ0 hγ j.2.le) (pow_nonneg hlam0 _)
      _ = geomSeriesSum (linearFactor obj γ) H * (C_ν * smallScale γ N) := by
          rw [← Finset.sum_mul, sum_rev_pow_eq_geomSeriesSum]
  refine (mul_le_mul_of_nonneg_left hsum_le (one_div_nonneg.mpr hden0.le)).trans_eq ?_
  field_simp [ha0.ne', hA0.ne']

/-- Local mean deviation bound $|m_h - b_{\mathrm{stat}}| \le C_H r_{\gamma,N}$ for all
$h \le H$. -/
theorem abs_localMean_sub_stationaryBias_le (obj : SmoothObjective) (noise : BoundedNoiseLaw)
    {H : ℕ} (hH : 2 ≤ H) :
    ∃ C ≥ 0, ∀ ⦃N : ℕ⦄, 2 ≤ N → ∀ ⦃γ : ℝ⦄, 0 < γ → γ ≤ gammaCoarse obj H →
      ∀ ⦃h : ℕ⦄, h ≤ H →
        |localMean obj noise N H γ h - stationaryBias obj noise N H γ| ≤ C * remScale γ N := by
  obtain ⟨C_ν, hCν0, hCν⟩ := abs_localNonlinearMean_le_smallScale obj noise hH
  obtain ⟨C_b, hCb0, hCb⟩ := abs_stationaryBias_le_smallScale obj noise hH
  have ha0 : 0 < obj.a := obj.a_pos
  refine ⟨obj.a * (H : ℝ) * C_b + (H : ℝ) * C_ν, by positivity, ?_⟩
  intro N hN γ hγ0 hγ h hh
  have hγ_stat : γ ≤ gammaStationary obj H := hγ.trans (gammaCoarse_le_gammaStationary obj H)
  have hlam0 : 0 ≤ linearFactor obj γ := linearFactor_nonneg obj (by omega) hγ_stat
  have hlam1 : linearFactor obj γ ≤ 1 := linearFactor_le_one obj hγ0.le
  have hhH : (h : ℝ) ≤ H := Nat.cast_le.mpr hh
  have hdiff : localMean obj noise N H γ h - stationaryBias obj noise N H γ =
      ((linearFactor obj γ) ^ h - 1) * stationaryBias obj noise N H γ -
        γ * ∑ j : Fin h, (linearFactor obj γ) ^ (h - 1 - j.1) *
          localNonlinearMean obj noise N H γ j.1 := by
    rw [localMean_eq_unroll obj noise (by omega) γ hh]
    ring
  have hterm1 : |((linearFactor obj γ) ^ h - 1) * stationaryBias obj noise N H γ| ≤
      obj.a * (H : ℝ) * C_b * remScale γ N := by
    have h1m : 1 - linearFactor obj γ = obj.a * γ := by rw [linearFactor_def]; ring
    have hpow' : |(linearFactor obj γ) ^ h - 1| ≤ obj.a * (H : ℝ) * γ := by
      calc |(linearFactor obj γ) ^ h - 1|
          ≤ (h : ℝ) * (1 - linearFactor obj γ) := abs_pow_sub_one_le hlam0 hlam1 h
        _ ≤ (H : ℝ) * (1 - linearFactor obj γ) :=
            mul_le_mul_of_nonneg_right hhH (sub_nonneg.mpr hlam1)
        _ = obj.a * (H : ℝ) * γ := by rw [h1m]; ring
    rw [abs_mul]
    calc |(linearFactor obj γ) ^ h - 1| * |stationaryBias obj noise N H γ|
        ≤ (obj.a * (H : ℝ) * γ) * (C_b * smallScale γ N) :=
          mul_le_mul hpow' (hCb hN hγ0 hγ) (abs_nonneg _) (by positivity)
      _ = obj.a * (H : ℝ) * C_b * remScale γ N := by
          rw [remScale_eq_mul_smallScale]; ring
  have hterm2 :
      |γ * ∑ j : Fin h, (linearFactor obj γ) ^ (h - 1 - j.1) *
          localNonlinearMean obj noise N H γ j.1| ≤
        (H : ℝ) * C_ν * remScale γ N := by
    have hsum :
        |∑ j : Fin h, (linearFactor obj γ) ^ (h - 1 - j.1) *
            localNonlinearMean obj noise N H γ j.1| ≤
          (H : ℝ) * (C_ν * smallScale γ N) := by
      calc |∑ j : Fin h, (linearFactor obj γ) ^ (h - 1 - j.1) *
              localNonlinearMean obj noise N H γ j.1|
          ≤ ∑ j : Fin h, |(linearFactor obj γ) ^ (h - 1 - j.1) *
              localNonlinearMean obj noise N H γ j.1| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin h, (C_ν * smallScale γ N) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [abs_mul, abs_of_nonneg (pow_nonneg hlam0 _)]
            have hj_le : j.1 ≤ H := j.2.le.trans hh
            exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hlam0 hlam1)).trans
              (hCν hN hγ0 hγ hj_le)
        _ = (h : ℝ) * (C_ν * smallScale γ N) := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        _ ≤ (H : ℝ) * (C_ν * smallScale γ N) :=
            mul_le_mul_of_nonneg_right hhH (mul_nonneg hCν0 (smallScale_nonneg hγ0.le N))
    rw [abs_mul, abs_of_pos hγ0]
    calc γ * |∑ j : Fin h, (linearFactor obj γ) ^ (h - 1 - j.1) *
            localNonlinearMean obj noise N H γ j.1|
        ≤ γ * ((H : ℝ) * (C_ν * smallScale γ N)) := mul_le_mul_of_nonneg_left hsum hγ0.le
      _ = (H : ℝ) * C_ν * remScale γ N := by rw [remScale_eq_mul_smallScale]; ring
  rw [hdiff]
  exact (abs_sub _ _).trans ((add_le_add hterm1 hterm2).trans_eq (by ring))

/-- Summed coarse local-mean estimate
$|\sum_{h=0}^{H-1} m_h - H b_{\mathrm{stat}}| \le C_H r_{\gamma,N}$. -/
theorem sum_localMean_sub_le (obj : SmoothObjective) (noise : BoundedNoiseLaw)
    {H : ℕ} (hH : 2 ≤ H) :
    ∃ C ≥ 0, ∀ ⦃N : ℕ⦄, 2 ≤ N → ∀ ⦃γ : ℝ⦄, 0 < γ → γ ≤ gammaCoarse obj H →
      |∑ h : Fin H, localMean obj noise N H γ h.1 - (H : ℝ) * stationaryBias obj noise N H γ| ≤
        C * remScale γ N := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := abs_localMean_sub_stationaryBias_le obj noise hH
  refine ⟨(H : ℝ) * C₁, by positivity, ?_⟩
  intro N hN γ hγ0 hγ
  have hrew :
      ∑ h : Fin H, localMean obj noise N H γ h.1 - (H : ℝ) * stationaryBias obj noise N H γ =
        ∑ h : Fin H, (localMean obj noise N H γ h.1 - stationaryBias obj noise N H γ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  rw [hrew]
  calc |∑ h : Fin H, (localMean obj noise N H γ h.1 - stationaryBias obj noise N H γ)|
      ≤ ∑ h : Fin H, |localMean obj noise N H γ h.1 - stationaryBias obj noise N H γ| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _h : Fin H, (C₁ * remScale γ N) :=
        Finset.sum_le_sum fun h _ ↦ hC₁ hN hγ0 hγ h.2.le
    _ = (H : ℝ) * C₁ * remScale γ N := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring

end MeanBootstrap

section GlobalLinearNonlinearSplit

/-- Round-end linear contraction factor $\rho_\gamma := \lambda_\gamma^H$. -/
def roundLinearFactor (obj : SmoothObjective) (H : ℕ) (γ : ℝ) : ℝ :=
  (linearFactor obj γ) ^ H

/-- Unfolding equation for `roundLinearFactor`. -/
theorem roundLinearFactor_def (obj : SmoothObjective) (H : ℕ) (γ : ℝ) :
    roundLinearFactor obj H γ = (linearFactor obj γ) ^ H := by
  rfl

/-- Exponentially weighted round-end fresh-noise increment
$\eta(\omega) := -\gamma \sum_{j=0}^{H-1} \lambda_\gamma^{H-1-j} \bar\varepsilon_{j+1}$. -/
def roundLinearNoise (obj : SmoothObjective) {N H : ℕ} (γ : ℝ) (ω : NoiseArray N H) : ℝ :=
  -γ * ∑ j : Fin H, (linearFactor obj γ) ^ (H - 1 - j.1) * avgNoise ω j

/-- Unfolding equation for `roundLinearNoise`. -/
theorem roundLinearNoise_def (obj : SmoothObjective) {N H : ℕ} (γ : ℝ) (ω : NoiseArray N H) :
    roundLinearNoise obj γ ω =
      -γ * ∑ j : Fin H, (linearFactor obj γ) ^ (H - 1 - j.1) * avgNoise ω j := by
  rfl

/-- Client-averaged nonlinear gradient remainder $\bar q_h := \frac{1}{N} \sum_{c=1}^N
q(\theta_{c,h})$ at local step $h$. -/
def avgNonlinearGrad (obj : SmoothObjective) {N H : ℕ} (γ : ℝ) (z : ZeroSumState N)
    (ω : NoiseArray N H) (h : ℕ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ c : Fin N, obj.q (localIter obj γ z ω c h)

/-- Unfolding equation for `avgNonlinearGrad`. -/
theorem avgNonlinearGrad_def (obj : SmoothObjective) {N H : ℕ} (γ : ℝ) (z : ZeroSumState N)
    (ω : NoiseArray N H) (h : ℕ) :
    avgNonlinearGrad obj γ z ω h =
      (N : ℝ)⁻¹ * ∑ c : Fin N, obj.q (localIter obj γ z ω c h) := by
  rfl

/-- Round-end nonlinear gradient increment
$\Delta(z, \omega) := -\gamma \sum_{h=0}^{H-1} \lambda_\gamma^{H-1-h} \bar q_h$. -/
def roundNonlinearIncr (obj : SmoothObjective) {N H : ℕ} (γ : ℝ) (z : ZeroSumState N)
    (ω : NoiseArray N H) : ℝ :=
  -γ * ∑ h : Fin H, (linearFactor obj γ) ^ (H - 1 - h.1) * avgNonlinearGrad obj γ z ω h.1

/-- Unfolding equation for `roundNonlinearIncr`. -/
theorem roundNonlinearIncr_def (obj : SmoothObjective) {N H : ℕ} (γ : ℝ) (z : ZeroSumState N)
    (ω : NoiseArray N H) :
    roundNonlinearIncr obj γ z ω =
      -γ * ∑ h : Fin H,
        (linearFactor obj γ) ^ (H - 1 - h.1) * avgNonlinearGrad obj γ z ω h.1 := by
  rfl

/-- Continuity of `roundLinearNoise obj γ`. -/
theorem continuous_roundLinearNoise (obj : SmoothObjective) {N H : ℕ} (γ : ℝ) :
    Continuous (roundLinearNoise obj (N := N) (H := H) γ) := by
  change Continuous (fun ω : NoiseArray N H ↦ roundLinearNoise obj γ ω)
  simp_rw [roundLinearNoise_def, avgNoise_def]
  exact continuous_const.mul (continuous_sum_finset Finset.univ fun j _ ↦
    continuous_const.mul (continuous_const.mul
      (continuous_sum_finset Finset.univ fun c _ ↦ continuous_apply (c, j))))

/-- Joint continuity of `(z, ω) ↦ avgNonlinearGrad obj γ z ω h`. -/
theorem continuous_avgNonlinearGrad (obj : SmoothObjective) {N H : ℕ} (γ : ℝ) (h : ℕ) :
    Continuous (fun p : ZeroSumState N × NoiseArray N H ↦ avgNonlinearGrad obj γ p.1 p.2 h) := by
  simp_rw [avgNonlinearGrad_def]
  exact continuous_const.mul (continuous_sum_finset Finset.univ fun c _ ↦
    obj.continuous_q.comp (continuous_localIter obj γ c h))

/-- Joint continuity of `(z, ω) ↦ roundNonlinearIncr obj γ z ω`. -/
theorem continuous_roundNonlinearIncr (obj : SmoothObjective) {N H : ℕ} (γ : ℝ) :
    Continuous (fun p : ZeroSumState N × NoiseArray N H ↦ roundNonlinearIncr obj γ p.1 p.2) := by
  simp_rw [roundNonlinearIncr_def]
  exact continuous_const.mul (continuous_sum_finset Finset.univ fun h _ ↦
    continuous_const.mul (continuous_avgNonlinearGrad obj γ h.1))

private lemma avgLocalIter_unroll (obj : SmoothObjective) {N H : ℕ} (hN : 0 < N) (γ : ℝ)
    (z : ZeroSumState N) (ω : NoiseArray N H) :
    ∀ {m : ℕ} (hm : m ≤ H),
      (N : ℝ)⁻¹ * ∑ c : Fin N, localIter obj γ z ω c m =
        (linearFactor obj γ) ^ m * z.1 -
          γ * ∑ j : Fin m, (linearFactor obj γ) ^ (m - 1 - j.1) *
            avgNoise ω ⟨j.1, j.2.trans_le hm⟩ -
          γ * ∑ h : Fin m, (linearFactor obj γ) ^ (m - 1 - h.1) *
            avgNonlinearGrad obj γ z ω h.1
  | 0, _ => by
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    simp [Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hN0]
  | m + 1, hm => by
    have hm_lt : m < H := Nat.lt_of_succ_le hm
    have ih := avgLocalIter_unroll obj hN γ z ω hm_lt.le
    have hstep_c : ∀ c : Fin N,
        localIter obj γ z ω c (m + 1) =
          linearFactor obj γ * localIter obj γ z ω c m -
            γ * obj.q (localIter obj γ z ω c m) - γ * z.2.1 c - γ * ω (c, ⟨m, hm_lt⟩) :=
      fun c ↦ by
        rw [localIter_succ_of_lt obj γ z ω c hm_lt, obj.deriv_eq_add_q, linearFactor_def]
        ring
    have havg :
        (N : ℝ)⁻¹ * ∑ c : Fin N, localIter obj γ z ω c (m + 1) =
          linearFactor obj γ * ((N : ℝ)⁻¹ * ∑ c : Fin N, localIter obj γ z ω c m) -
            γ * avgNonlinearGrad obj γ z ω m - γ * avgNoise ω ⟨m, hm_lt⟩ := by
      simp_rw [hstep_c, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_zeroSumSubspace, mul_zero,
        sub_zero]
      rw [avgNonlinearGrad_def, avgNoise_def]
      ring
    rw [havg, ih, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.add_sub_cancel, Nat.sub_self, pow_zero,
      one_mul]
    have hsum_ω : ∑ j : Fin m, linearFactor obj γ *
          ((linearFactor obj γ) ^ (m - 1 - j.1) * avgNoise ω ⟨j.1, j.2.trans_le hm_lt.le⟩) =
        ∑ j : Fin m, (linearFactor obj γ) ^ (m - j.1) *
          avgNoise ω ⟨j.1, j.2.trans_le hm_lt.le⟩ := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj : 1 ≤ m - j.1 := Nat.sub_pos_of_lt j.2
      rw [← mul_assoc, ← pow_succ', show m - 1 - j.1 + 1 = m - j.1 by omega]
    have hsum_q : ∑ h : Fin m, linearFactor obj γ *
          ((linearFactor obj γ) ^ (m - 1 - h.1) * avgNonlinearGrad obj γ z ω h.1) =
        ∑ h : Fin m, (linearFactor obj γ) ^ (m - h.1) *
          avgNonlinearGrad obj γ z ω h.1 := by
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      have hh : 1 ≤ m - h.1 := Nat.sub_pos_of_lt h.2
      rw [← mul_assoc, ← pow_succ', show m - 1 - h.1 + 1 = m - h.1 by omega]
    rw [← Finset.mul_sum] at hsum_ω hsum_q
    rw [mul_sub, mul_sub, mul_left_comm (linearFactor obj γ) γ,
      mul_left_comm (linearFactor obj γ) γ, hsum_ω, hsum_q]
    ring

/-- Exact round-end linear/nonlinear split
$x^+ = \rho_\gamma x + \eta + \Delta$. -/
theorem nextGlobal_eq_linear_add_noise_add_incr (obj : SmoothObjective) {N H : ℕ}
    (hN : 0 < N) (γ : ℝ) (z : ZeroSumState N) (ω : NoiseArray N H) :
    nextGlobal obj γ z ω =
      roundLinearFactor obj H γ * z.1 + roundLinearNoise obj γ ω +
        roundNonlinearIncr obj γ z ω := by
  rw [nextGlobal_def, avgLocalIter_unroll obj hN γ z ω le_rfl, roundLinearFactor_def,
    roundLinearNoise_def, roundNonlinearIncr_def]
  ring

private lemma roundLinearNoise_eq_linear (obj : SmoothObjective) {N H : ℕ} (γ : ℝ)
    (ω : NoiseArray N H) :
    roundLinearNoise obj γ ω =
      ∑ i : Fin N × Fin H, (-(γ * (N : ℝ)⁻¹ * (linearFactor obj γ) ^ (H - 1 - i.2.1))) * ω i := by
  rw [roundLinearNoise_def]
  simp_rw [avgNoise_def, Finset.mul_sum]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring

/-- Exact mean $\mathbb{E}[\eta] = 0$ under `noiseProductLaw`. -/
theorem integral_roundLinearNoise_noiseProductLaw (obj : SmoothObjective)
    (noise : BoundedNoiseLaw) (N H : ℕ) (γ : ℝ) :
    ∫ ω : NoiseArray N H, roundLinearNoise obj γ ω ∂(noiseProductLaw N H noise) = 0 := by
  simp_rw [roundLinearNoise_eq_linear]
  exact integral_linear_noiseProductLaw noise _

/-- Exact mean $\mathbb{E}[\eta] = 0$ under `stationaryRoundLaw`. -/
theorem integral_roundLinearNoise_eq_zero (obj : SmoothObjective) (noise : BoundedNoiseLaw)
    (N H : ℕ) (γ : ℝ) :
    ∫ p, roundLinearNoise obj γ p.2 ∂(stationaryRoundLaw obj noise N H γ) = 0 := by
  rw [integral_stationaryRoundLaw_snd obj noise (g := roundLinearNoise obj (N := N) (H := H) γ)
    (continuous_roundLinearNoise obj γ)]
  exact integral_roundLinearNoise_noiseProductLaw obj noise N H γ

/-- Exact variance $\mathbb{E}[\eta^2] = \frac{\gamma^2 \sigma^2}{N} \sum_{k=0}^{H-1}
\lambda_\gamma^{2k}$ under `noiseProductLaw`. -/
theorem integral_sq_roundLinearNoise_noiseProductLaw (obj : SmoothObjective)
    (noise : BoundedNoiseLaw) {N : ℕ} (hN : 0 < N) (H : ℕ) (γ : ℝ) :
    ∫ ω : NoiseArray N H, (roundLinearNoise obj γ ω) ^ 2 ∂(noiseProductLaw N H noise) =
      γ ^ 2 * noise.σ ^ 2 / (N : ℝ) * ∑ k : Fin H, (linearFactor obj γ) ^ (2 * k.1) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp_rw [roundLinearNoise_eq_linear]
  rw [integral_sq_linear_noiseProductLaw noise, Fintype.sum_prod_type, Finset.sum_comm]
  have hrow : ∀ j : Fin H,
      ∑ _c : Fin N, (-(γ * (N : ℝ)⁻¹ * (linearFactor obj γ) ^ (H - 1 - j.1))) ^ 2 =
        γ ^ 2 / (N : ℝ) * (linearFactor obj γ) ^ (2 * (H - 1 - j.1)) := fun j ↦ by
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, neg_sq, mul_pow, mul_pow, ← pow_mul,
      mul_comm (H - 1 - j.1) 2]
    field_simp [hN0]
  simp_rw [hrow, ← Finset.mul_sum]
  have hrev : ∑ j : Fin H, (linearFactor obj γ) ^ (2 * (H - 1 - j.1)) =
      ∑ k : Fin H, (linearFactor obj γ) ^ (2 * k.1) := by
    refine Fintype.sum_equiv Fin.revPerm _ _ fun j ↦ ?_
    simp only [Fin.revPerm_apply, Fin.val_rev]
    congr 2
    omega
  rw [hrev]
  ring

/-- Exact variance $\mathbb{E}[\eta^2] = \frac{\gamma^2 \sigma^2}{N} \sum_{k=0}^{H-1}
\lambda_\gamma^{2k}$ under `stationaryRoundLaw`. -/
theorem integral_sq_roundLinearNoise (obj : SmoothObjective) (noise : BoundedNoiseLaw)
    {N : ℕ} (hN : 0 < N) (H : ℕ) (γ : ℝ) :
    ∫ p, (roundLinearNoise obj γ p.2) ^ 2 ∂(stationaryRoundLaw obj noise N H γ) =
      γ ^ 2 * noise.σ ^ 2 / (N : ℝ) * ∑ k : Fin H, (linearFactor obj γ) ^ (2 * k.1) := by
  rw [integral_stationaryRoundLaw_snd obj noise
    (g := fun ω ↦ (roundLinearNoise obj (N := N) (H := H) γ ω) ^ 2)
    ((continuous_roundLinearNoise obj γ).pow 2)]
  exact integral_sq_roundLinearNoise_noiseProductLaw obj noise hN H γ

/-- Third-moment bound $|\mathbb{E}[\eta^3]| \le H B_\varepsilon^3 \frac{\gamma^3}{N^2}$ under
`noiseProductLaw` without noise symmetry. -/
theorem abs_integral_cube_roundLinearNoise_noiseProductLaw_le (obj : SmoothObjective)
    (noise : BoundedNoiseLaw) {N H : ℕ} (hN : 0 < N) {γ : ℝ} (hγ0 : 0 ≤ γ)
    (hlam : |linearFactor obj γ| ≤ 1) :
    |∫ ω : NoiseArray N H, (roundLinearNoise obj γ ω) ^ 3 ∂(noiseProductLaw N H noise)| ≤
      (H : ℝ) * noise.Bε ^ 3 * γ ^ 3 / (N : ℝ) ^ 2 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp_rw [roundLinearNoise_eq_linear]
  refine (abs_integral_cube_linear_noiseProductLaw_le noise _).trans ?_
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  have hrow : ∀ j : Fin H,
      ∑ _c : Fin N, |-(γ * (N : ℝ)⁻¹ * (linearFactor obj γ) ^ (H - 1 - j.1))| ^ 3 ≤
        γ ^ 3 / (N : ℝ) ^ 2 := fun j ↦ by
    have hterm : |-(γ * (N : ℝ)⁻¹ * (linearFactor obj γ) ^ (H - 1 - j.1))| ^ 3 ≤
        γ ^ 3 * (N : ℝ)⁻¹ ^ 3 := by
      rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg hγ0,
        abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)), abs_pow, mul_pow, mul_pow]
      exact mul_le_of_le_one_right (by positivity)
        (pow_le_one₀ (pow_nonneg (abs_nonneg _) _) (pow_le_one₀ (abs_nonneg _) hlam))
    refine (Finset.sum_le_sum fun _ _ ↦ hterm).trans_eq ?_
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    field_simp [hN0]
  calc noise.Bε ^ 3 * ∑ j : Fin H,
          ∑ c : Fin N, |-(γ * (N : ℝ)⁻¹ * (linearFactor obj γ) ^ (H - 1 - j.1))| ^ 3
      ≤ noise.Bε ^ 3 * ∑ _j : Fin H, (γ ^ 3 / (N : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hrow j)
          (pow_nonneg noise.Bε_nonneg 3)
    _ = (H : ℝ) * noise.Bε ^ 3 * γ ^ 3 / (N : ℝ) ^ 2 := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring

/-- Third-moment bound $|\mathbb{E}[\eta^3]| \le C_H \frac{\gamma^3}{N^2}$ under
`stationaryRoundLaw` without noise symmetry. -/
theorem abs_integral_cube_roundLinearNoise_le (obj : SmoothObjective) (noise : BoundedNoiseLaw)
    {H : ℕ} (hH : 2 ≤ H) :
    ∃ C ≥ 0, ∀ ⦃N : ℕ⦄, 2 ≤ N → ∀ ⦃γ : ℝ⦄, 0 < γ → γ ≤ gammaCoarse obj H →
      |∫ p, (roundLinearNoise obj γ p.2) ^ 3 ∂(stationaryRoundLaw obj noise N H γ)| ≤
        C * γ ^ 3 / (N : ℝ) ^ 2 := by
  refine ⟨(H : ℝ) * noise.Bε ^ 3, mul_nonneg (Nat.cast_nonneg H) (pow_nonneg noise.Bε_nonneg 3),
    ?_⟩
  intro N hN γ hγ0 hγ
  have hγ_stat : γ ≤ gammaStationary obj H := hγ.trans (gammaCoarse_le_gammaStationary obj H)
  have hlam0 : 0 ≤ linearFactor obj γ := linearFactor_nonneg obj (by omega) hγ_stat
  have hlam1 : linearFactor obj γ ≤ 1 := linearFactor_le_one obj hγ0.le
  rw [integral_stationaryRoundLaw_snd obj noise
    (g := fun ω ↦ (roundLinearNoise obj (N := N) (H := H) γ ω) ^ 3)
    ((continuous_roundLinearNoise obj γ).pow 3)]
  exact abs_integral_cube_roundLinearNoise_noiseProductLaw_le obj noise (by omega) hγ0.le
    (abs_le.mpr ⟨by linarith, hlam1⟩)

/-- Fourth-moment bound $\mathbb{E}[\eta^4] \le 3 H^2 B_\varepsilon^4 \frac{\gamma^4}{N^2}$ under
`noiseProductLaw` without noise symmetry. -/
theorem integral_pow_four_roundLinearNoise_noiseProductLaw_le (obj : SmoothObjective)
    (noise : BoundedNoiseLaw) {N H : ℕ} (hN : 0 < N) {γ : ℝ} (hlam : |linearFactor obj γ| ≤ 1) :
    ∫ ω : NoiseArray N H, (roundLinearNoise obj γ ω) ^ 4 ∂(noiseProductLaw N H noise) ≤
      3 * (H : ℝ) ^ 2 * noise.Bε ^ 4 * γ ^ 4 / (N : ℝ) ^ 2 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp_rw [roundLinearNoise_eq_linear]
  refine (integral_pow_four_linear_noiseProductLaw_le noise _).trans ?_
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  have hrow : ∀ j : Fin H,
      ∑ _c : Fin N, (-(γ * (N : ℝ)⁻¹ * (linearFactor obj γ) ^ (H - 1 - j.1))) ^ 2 ≤
        γ ^ 2 / (N : ℝ) := fun j ↦ by
    have hlam_sq : ((linearFactor obj γ) ^ (H - 1 - j.1)) ^ 2 ≤ 1 := by
      rw [← sq_abs, abs_pow]
      exact pow_le_one₀ (pow_nonneg (abs_nonneg _) _) (pow_le_one₀ (abs_nonneg _) hlam)
    have hterm : (-(γ * (N : ℝ)⁻¹ * (linearFactor obj γ) ^ (H - 1 - j.1))) ^ 2 ≤
        γ ^ 2 * (N : ℝ)⁻¹ ^ 2 := by
      rw [neg_sq, mul_pow, mul_pow]
      exact mul_le_of_le_one_right (by positivity) hlam_sq
    refine (Finset.sum_le_sum fun _ _ ↦ hterm).trans_eq ?_
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    field_simp [hN0]
  have hsum : ∑ j : Fin H,
        ∑ c : Fin N, (-(γ * (N : ℝ)⁻¹ * (linearFactor obj γ) ^ (H - 1 - j.1))) ^ 2 ≤
      (H : ℝ) * (γ ^ 2 / (N : ℝ)) :=
    (Finset.sum_le_sum fun j _ ↦ hrow j).trans_eq (by
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul])
  have hsq : (∑ j : Fin H,
        ∑ c : Fin N, (-(γ * (N : ℝ)⁻¹ * (linearFactor obj γ) ^ (H - 1 - j.1))) ^ 2) ^ 2 ≤
      ((H : ℝ) * (γ ^ 2 / (N : ℝ))) ^ 2 :=
    pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hsum 2
  calc 3 * noise.Bε ^ 4 * (∑ j : Fin H, ∑ c : Fin N,
          (-(γ * (N : ℝ)⁻¹ * (linearFactor obj γ) ^ (H - 1 - j.1))) ^ 2) ^ 2
      ≤ 3 * noise.Bε ^ 4 * ((H : ℝ) * (γ ^ 2 / (N : ℝ))) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (by have := noise.Bε_nonneg; positivity)
    _ = 3 * (H : ℝ) ^ 2 * noise.Bε ^ 4 * γ ^ 4 / (N : ℝ) ^ 2 := by ring

/-- Fourth-moment bound $\mathbb{E}[\eta^4] \le C_H \frac{\gamma^4}{N^2}$ under
`stationaryRoundLaw` without noise symmetry. -/
theorem integral_pow_four_roundLinearNoise_le (obj : SmoothObjective) (noise : BoundedNoiseLaw)
    {H : ℕ} (hH : 2 ≤ H) :
    ∃ C ≥ 0, ∀ ⦃N : ℕ⦄, 2 ≤ N → ∀ ⦃γ : ℝ⦄, 0 < γ → γ ≤ gammaCoarse obj H →
      ∫ p, (roundLinearNoise obj γ p.2) ^ 4 ∂(stationaryRoundLaw obj noise N H γ) ≤
        C * γ ^ 4 / (N : ℝ) ^ 2 := by
  refine ⟨3 * (H : ℝ) ^ 2 * noise.Bε ^ 4, by have := noise.Bε_nonneg; positivity, ?_⟩
  intro N hN γ hγ0 hγ
  have hγ_stat : γ ≤ gammaStationary obj H := hγ.trans (gammaCoarse_le_gammaStationary obj H)
  have hlam0 : 0 ≤ linearFactor obj γ := linearFactor_nonneg obj (by omega) hγ_stat
  have hlam1 : linearFactor obj γ ≤ 1 := linearFactor_le_one obj hγ0.le
  rw [integral_stationaryRoundLaw_snd obj noise
    (g := fun ω ↦ (roundLinearNoise obj (N := N) (H := H) γ ω) ^ 4)
    ((continuous_roundLinearNoise obj γ).pow 4)]
  exact integral_pow_four_roundLinearNoise_noiseProductLaw_le obj noise (by omega)
    (abs_le.mpr ⟨by linarith, hlam1⟩)

end GlobalLinearNonlinearSplit

section NonlinearIncrementMoments

private lemma roundNonlinearIncr_pow_le (obj : SmoothObjective) {N H : ℕ} (hN : 0 < N)
    (hH : 0 < H) {γ : ℝ} (hγ0 : 0 ≤ γ) (hlam0 : 0 ≤ linearFactor obj γ)
    (hlam1 : linearFactor obj γ ≤ 1) (z : ZeroSumState N) (ω : NoiseArray N H)
    {p : ℕ} (hp : p = 2 ∨ p = 4 ∨ p = 6) :
    (roundNonlinearIncr obj γ z ω) ^ p ≤
      γ ^ p * (H : ℝ) ^ (p - 1) * ∑ h : Fin H, (N : ℝ)⁻¹ *
        ∑ c : Fin N, |obj.q (localIter obj γ z ω c h.1)| ^ p := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hH0 : (0 : ℝ) < H := Nat.cast_pos.mpr hH
  have hev : Even p := even_of_mem_246 hp
  have habs_le : |roundNonlinearIncr obj γ z ω| ≤
      γ * ∑ h : Fin H, (N : ℝ)⁻¹ * ∑ c : Fin N, |obj.q (localIter obj γ z ω c h.1)| := by
    rw [roundNonlinearIncr_def, abs_mul, abs_neg, abs_of_nonneg hγ0]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun h _ ↦ ?_)) hγ0
    rw [abs_mul, abs_of_nonneg (pow_nonneg hlam0 _)]
    refine (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hlam0 hlam1)).trans ?_
    rw [avgNonlinearGrad_def, abs_mul, abs_of_pos (inv_pos.mpr hN0)]
    exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hN0.le)
  have hsum_j : (γ * ∑ h : Fin H, (N : ℝ)⁻¹ *
        ∑ c : Fin N, |obj.q (localIter obj γ z ω c h.1)|) ^ p ≤
      γ ^ p * (H : ℝ) ^ (p - 1) * ∑ h : Fin H,
        ((N : ℝ)⁻¹ * ∑ c : Fin N, |obj.q (localIter obj γ z ω c h.1)|) ^ p := by
    rw [show γ * ∑ h : Fin H, (N : ℝ)⁻¹ * ∑ c : Fin N, |obj.q (localIter obj γ z ω c h.1)| =
      (γ * (H : ℝ)) * ((H : ℝ)⁻¹ * ∑ h : Fin H,
        (N : ℝ)⁻¹ * ∑ c : Fin N, |obj.q (localIter obj γ z ω c h.1)|) by
      field_simp [hH0.ne'], mul_pow]
    refine (mul_le_mul_of_nonneg_left (avg_pow_le_avg hp _) (by positivity)).trans_eq ?_
    rw [mul_pow, ← mul_assoc]
    congr 1
    rcases hp with rfl | rfl | rfl <;> (norm_num; field_simp [hH0.ne'])
  have hclient : ∀ h : Fin H,
      ((N : ℝ)⁻¹ * ∑ c : Fin N, |obj.q (localIter obj γ z ω c h.1)|) ^ p ≤
        (N : ℝ)⁻¹ * ∑ c : Fin N, |obj.q (localIter obj γ z ω c h.1)| ^ p := fun h ↦
    avg_pow_le_avg hp _
  calc (roundNonlinearIncr obj γ z ω) ^ p
      = |roundNonlinearIncr obj γ z ω| ^ p := (hev.pow_abs _).symm
    _ ≤ (γ * ∑ h : Fin H, (N : ℝ)⁻¹ * ∑ c : Fin N, |obj.q (localIter obj γ z ω c h.1)|) ^ p :=
        pow_le_pow_left₀ (abs_nonneg _) habs_le p
    _ ≤ γ ^ p * (H : ℝ) ^ (p - 1) * ∑ h : Fin H,
          ((N : ℝ)⁻¹ * ∑ c : Fin N, |obj.q (localIter obj γ z ω c h.1)|) ^ p := hsum_j
    _ ≤ γ ^ p * (H : ℝ) ^ (p - 1) * ∑ h : Fin H,
          (N : ℝ)⁻¹ * ∑ c : Fin N, |obj.q (localIter obj γ z ω c h.1)| ^ p :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun h _ ↦ hclient h) (by positivity)

private lemma integral_roundNonlinearIncr_pow_le (obj : SmoothObjective) (noise : BoundedNoiseLaw)
    {N H : ℕ} (hN : 2 ≤ N) (hH : 2 ≤ H) {γ : ℝ} (hγ0 : 0 < γ)
    (hγ : γ ≤ gammaCoarse obj H) {p k : ℕ} (hp : p = 2 ∨ p = 4 ∨ p = 6)
    {A B : ℝ} (hA0 : 0 ≤ A)
    (hq_pow : ∀ y : ℝ, |obj.q y| ^ p ≤ A * y ^ k)
    (hloc : ∀ ⦃h : ℕ⦄, h ≤ H →
      (N : ℝ)⁻¹ * ∑ c : Fin N, ∫ q, (localIter obj γ q.1 q.2 c h) ^ k
        ∂(stationaryRoundLaw obj noise N H γ) ≤ B) :
    ∫ q, (roundNonlinearIncr obj γ q.1 q.2) ^ p ∂(stationaryRoundLaw obj noise N H γ) ≤
      γ ^ p * (H : ℝ) ^ p * A * B := by
  have hN_pos : 0 < N := by omega
  have hH_pos : 0 < H := by omega
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  have hγ_stat : γ ≤ gammaStationary obj H := hγ.trans (gammaCoarse_le_gammaStationary obj H)
  have hlam0 : 0 ≤ linearFactor obj γ := linearFactor_nonneg obj (by omega) hγ_stat
  have hlam1 : linearFactor obj γ ≤ 1 := linearFactor_le_one obj hγ0.le
  let ν := stationaryRoundLaw obj noise N H γ
  let K : ℝ := γ ^ p * (H : ℝ) ^ (p - 1) * A
  have hK0 : 0 ≤ K := by positivity
  have hrhs_c : Continuous (fun q : ZeroSumState N × NoiseArray N H ↦
      K * ∑ h : Fin H, (N : ℝ)⁻¹ * ∑ c : Fin N, (localIter obj γ q.1 q.2 c h.1) ^ k) :=
    continuous_const.mul (continuous_sum_finset Finset.univ fun h _ ↦
      continuous_const.mul (continuous_sum_finset Finset.univ fun c _ ↦
        (continuous_localIter obj γ c h.1).pow k))
  have hpt : ∀ q : ZeroSumState N × NoiseArray N H,
      (roundNonlinearIncr obj γ q.1 q.2) ^ p ≤
        K * ∑ h : Fin H, (N : ℝ)⁻¹ * ∑ c : Fin N, (localIter obj γ q.1 q.2 c h.1) ^ k :=
    fun q ↦ by
      refine (roundNonlinearIncr_pow_le obj hN_pos hH_pos hγ0.le hlam0 hlam1 q.1 q.2 hp).trans ?_
      have hsum_le :
          ∑ h : Fin H, (N : ℝ)⁻¹ * ∑ c : Fin N, |obj.q (localIter obj γ q.1 q.2 c h.1)| ^ p ≤
            A * ∑ h : Fin H, (N : ℝ)⁻¹ *
              ∑ c : Fin N, (localIter obj γ q.1 q.2 c h.1) ^ k := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun h _ ↦ ?_
        rw [mul_left_comm A (N : ℝ)⁻¹]
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hN0.le)
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun c _ ↦ hq_pow _
      exact (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq (by dsimp only [K]; ring)
  have hmono :
      ∫ q, (roundNonlinearIncr obj γ q.1 q.2) ^ p ∂ν ≤
        ∫ q, K * ∑ h : Fin H, (N : ℝ)⁻¹ *
          ∑ c : Fin N, (localIter obj γ q.1 q.2 c h.1) ^ k ∂ν :=
    integral_mono
      (integrable_stationaryRoundLaw_of_continuous obj noise (γ := γ)
        ((continuous_roundNonlinearIncr obj γ).pow p))
      (integrable_stationaryRoundLaw_of_continuous obj noise (γ := γ) hrhs_c) hpt
  have hrhs_eq : ∫ q, K * ∑ h : Fin H, (N : ℝ)⁻¹ *
        ∑ c : Fin N, (localIter obj γ q.1 q.2 c h.1) ^ k ∂ν =
      K * ∑ h : Fin H, (N : ℝ)⁻¹ * ∑ c : Fin N, ∫ q, (localIter obj γ q.1 q.2 c h.1) ^ k ∂ν := by
    have hint_c : ∀ (h : Fin H) (c : Fin N), Integrable
        (fun q : ZeroSumState N × NoiseArray N H ↦ (localIter obj γ q.1 q.2 c h.1) ^ k) ν :=
      fun h c ↦ integrable_stationaryRoundLaw_of_continuous obj noise (γ := γ)
        ((continuous_localIter obj γ c h.1).pow k)
    have hint_h : ∀ h : Fin H, Integrable
        (fun q : ZeroSumState N × NoiseArray N H ↦
          (N : ℝ)⁻¹ * ∑ c : Fin N, (localIter obj γ q.1 q.2 c h.1) ^ k) ν := fun h ↦
      integrable_stationaryRoundLaw_of_continuous obj noise (γ := γ)
        (continuous_const.mul (continuous_sum_finset Finset.univ fun c _ ↦
          (continuous_localIter obj γ c h.1).pow k))
    rw [integral_const_mul, integral_finsetSum Finset.univ fun h _ ↦ hint_h h]
    congr 1
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [integral_const_mul, integral_finsetSum Finset.univ fun c _ ↦ hint_c h c]
  rw [hrhs_eq] at hmono
  refine hmono.trans ((mul_le_mul_of_nonneg_left
    ((Finset.sum_le_sum fun h _ ↦ hloc h.2.le).trans_eq
      (by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul])) hK0).trans_eq ?_)
  dsimp only [K]
  rcases hp with rfl | rfl | rfl <;> ring

/-- Sharp second-moment bound $\mathbb{E}[\Delta^2] \le C_H \gamma^4$. -/
theorem roundNonlinearIncr_sq_moment_le (obj : SmoothObjective) (noise : BoundedNoiseLaw)
    {H : ℕ} (hH : 2 ≤ H) :
    ∃ C ≥ 0, ∀ ⦃N : ℕ⦄, 2 ≤ N → ∀ ⦃γ : ℝ⦄, 0 < γ → γ ≤ gammaCoarse obj H →
      ∫ p, (roundNonlinearIncr obj γ p.1 p.2) ^ 2 ∂(stationaryRoundLaw obj noise N H γ) ≤
        C * γ ^ 4 := by
  obtain ⟨C₄, hC₄0, hC₄⟩ := coarse_local_fourth_moment_le obj noise hH
  have hK₃0 : 0 ≤ obj.K₃ := obj.K₃_nonneg
  refine ⟨(H : ℝ) ^ 2 * (obj.K₃ / 2) ^ 2 * C₄, by positivity, ?_⟩
  intro N hN γ hγ0 hγ
  have hq2 : ∀ y : ℝ, |obj.q y| ^ 2 ≤ (obj.K₃ / 2) ^ 2 * y ^ 4 := fun y ↦ by
    calc |obj.q y| ^ 2 ≤ ((obj.K₃ / 2) * y ^ 2) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) (obj.abs_q_le_quad y) 2
      _ = (obj.K₃ / 2) ^ 2 * y ^ 4 := by ring
  refine (integral_roundNonlinearIncr_pow_le obj noise hN hH hγ0 hγ (Or.inl rfl)
    (by positivity) hq2 (hC₄ hN hγ0 hγ)).trans_eq ?_
  ring

/-- Second-moment bound $\mathbb{E}[\Delta^2] \le C_H \gamma^2 s_{\gamma,N}$. -/
theorem roundNonlinearIncr_sq_moment_le_smallScale (obj : SmoothObjective)
    (noise : BoundedNoiseLaw) {H : ℕ} (hH : 2 ≤ H) :
    ∃ C ≥ 0, ∀ ⦃N : ℕ⦄, 2 ≤ N → ∀ ⦃γ : ℝ⦄, 0 < γ → γ ≤ gammaCoarse obj H →
      ∫ p, (roundNonlinearIncr obj γ p.1 p.2) ^ 2 ∂(stationaryRoundLaw obj noise N H γ) ≤
        C * γ ^ 2 * smallScale γ N := by
  obtain ⟨C, hC0, hC⟩ := roundNonlinearIncr_sq_moment_le obj noise hH
  refine ⟨C, hC0, fun N hN γ hγ0 hγ ↦ ?_⟩
  calc ∫ p, (roundNonlinearIncr obj γ p.1 p.2) ^ 2 ∂(stationaryRoundLaw obj noise N H γ)
      ≤ C * γ ^ 4 := hC hN hγ0 hγ
    _ = C * γ ^ 2 * γ ^ 2 := by ring
    _ ≤ C * γ ^ 2 * smallScale γ N :=
        mul_le_mul_of_nonneg_left (gamma_sq_le_smallScale γ N hγ0.le) (by positivity)

/-- Sharpened fourth-moment bound $\mathbb{E}[\Delta^4] \le C_H \gamma^7$. -/
theorem roundNonlinearIncr_fourth_moment_le_sharp (obj : SmoothObjective)
    (noise : BoundedNoiseLaw) {H : ℕ} (hH : 2 ≤ H) :
    ∃ C ≥ 0, ∀ ⦃N : ℕ⦄, 2 ≤ N → ∀ ⦃γ : ℝ⦄, 0 < γ → γ ≤ gammaCoarse obj H →
      ∫ p, (roundNonlinearIncr obj γ p.1 p.2) ^ 4 ∂(stationaryRoundLaw obj noise N H γ) ≤
        C * γ ^ 7 := by
  obtain ⟨C₆, hC₆0, hC₆⟩ := coarse_local_sixth_moment_le obj noise hH
  have hL : 0 < obj.L := obj.L_pos
  have ha : 0 < obj.a := obj.a_pos
  have hK₃0 : 0 ≤ obj.K₃ := obj.K₃_nonneg
  refine ⟨(H : ℝ) ^ 4 * ((obj.L + obj.a) ^ 2 * (obj.K₃ / 2) ^ 2) * C₆, by positivity, ?_⟩
  intro N hN γ hγ0 hγ
  have hq4 : ∀ y : ℝ, |obj.q y| ^ 4 ≤ (obj.L + obj.a) ^ 2 * (obj.K₃ / 2) ^ 2 * y ^ 6 := fun y ↦ by
    have hlin := pow_le_pow_left₀ (abs_nonneg _) (obj.abs_q_le_lin y) 2
    have hquad := pow_le_pow_left₀ (abs_nonneg _) (obj.abs_q_le_quad y) 2
    calc |obj.q y| ^ 4 = |obj.q y| ^ 2 * |obj.q y| ^ 2 := by ring
      _ ≤ ((obj.L + obj.a) * |y|) ^ 2 * ((obj.K₃ / 2) * y ^ 2) ^ 2 :=
          mul_le_mul hlin hquad (sq_nonneg _) (by positivity)
      _ = (obj.L + obj.a) ^ 2 * (obj.K₃ / 2) ^ 2 * y ^ 6 := by
          rw [mul_pow, mul_pow, sq_abs]; ring
  refine (integral_roundNonlinearIncr_pow_le obj noise hN hH hγ0 hγ (Or.inr (Or.inl rfl))
    (by positivity) hq4 (hC₆ hN hγ0 hγ)).trans_eq ?_
  ring

/-- Sixth-moment bound $\mathbb{E}[\Delta^6] \le C_H \gamma^9$. -/
theorem roundNonlinearIncr_sixth_moment_le (obj : SmoothObjective) (noise : BoundedNoiseLaw)
    {H : ℕ} (hH : 2 ≤ H) :
    ∃ C ≥ 0, ∀ ⦃N : ℕ⦄, 2 ≤ N → ∀ ⦃γ : ℝ⦄, 0 < γ → γ ≤ gammaCoarse obj H →
      ∫ p, (roundNonlinearIncr obj γ p.1 p.2) ^ 6 ∂(stationaryRoundLaw obj noise N H γ) ≤
        C * γ ^ 9 := by
  obtain ⟨C₆, hC₆0, hC₆⟩ := coarse_local_sixth_moment_le obj noise hH
  have hL : 0 < obj.L := obj.L_pos
  have ha : 0 < obj.a := obj.a_pos
  refine ⟨(H : ℝ) ^ 6 * (obj.L + obj.a) ^ 6 * C₆, by positivity, ?_⟩
  intro N hN γ hγ0 hγ
  have hq6 : ∀ y : ℝ, |obj.q y| ^ 6 ≤ (obj.L + obj.a) ^ 6 * y ^ 6 := fun y ↦ by
    calc |obj.q y| ^ 6 ≤ ((obj.L + obj.a) * |y|) ^ 6 :=
          pow_le_pow_left₀ (abs_nonneg _) (obj.abs_q_le_lin y) 6
      _ = (obj.L + obj.a) ^ 6 * y ^ 6 := by
          rw [mul_pow, (by decide : Even 6).pow_abs]
  refine (integral_roundNonlinearIncr_pow_le obj noise hN hH hγ0 hγ (Or.inr (Or.inr rfl))
    (by positivity) hq6 (hC₆ hN hγ0 hγ)).trans_eq ?_
  ring

/-- Finite-step local displacement fourth-moment bound
$\frac{1}{N} \sum_{c=1}^N \mathbb{E}[(\theta_{c,h} - x)^4] \le C_H \gamma^4$ for $h \le H$
(used for `\label{eq:Delta4-M4}`). -/
theorem local_displacement_fourth_moment_le (obj : SmoothObjective) (noise : BoundedNoiseLaw)
    {H : ℕ} (hH : 2 ≤ H) :
    ∃ C ≥ 0, ∀ ⦃N : ℕ⦄, 2 ≤ N → ∀ ⦃γ : ℝ⦄, 0 < γ → γ ≤ gammaCoarse obj H →
      ∀ ⦃h : ℕ⦄, h ≤ H →
        (N : ℝ)⁻¹ * ∑ c : Fin N,
          ∫ p, (localIter obj γ p.1 p.2 c h - p.1.1) ^ 4
            ∂(stationaryRoundLaw obj noise N H γ) ≤ C * γ ^ 4 := by
  obtain ⟨C₄, hC₄0, hC₄⟩ := coarse_global_fourth_moment_le obj noise hH
  obtain ⟨Q₄, _, hQ₄⟩ := control_fourth_moment_le obj noise hH
  have hL : 0 < obj.L := obj.L_pos
  let C : ℝ := 27 * (H : ℝ) ^ 4 * (obj.L ^ 4 * C₄ + Q₄ + noise.Bε ^ 4)
  refine ⟨C, by dsimp only [C]; have := noise.Bε_nonneg; positivity, ?_⟩
  intro N hN γ hγ0 hγ h hh
  have hN_pos : 0 < N := by omega
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  have hγL : γ * obj.L ≤ 1 :=
    gamma_mul_L_le_one obj (by omega) hγ0.le (hγ.trans (gammaCoarse_le_gammaStationary obj H))
  let ν := stationaryRoundLaw obj noise N H γ
  let A : ℝ := 27 * γ ^ 4 * (H : ℝ) ^ 4
  have hA0 : 0 ≤ A := by dsimp only [A]; positivity
  have hc_le : ∀ c : Fin N, ∫ p, (localIter obj γ p.1 p.2 c h - p.1.1) ^ 4 ∂ν ≤
      A * (obj.L ^ 4 * stationaryMoment obj noise N H γ 4 +
        (∫ z, |z.2.1 c| ^ 4 ∂(stationaryLaw obj noise N H γ)) + noise.Bε ^ 4) := fun c ↦ by
    let Fz : ZeroSumState N → ℝ := fun z ↦
      A * (obj.L ^ 4 * z.1 ^ 4 + |z.2.1 c| ^ 4 + noise.Bε ^ 4)
    have hFz_cont : Continuous Fz := continuous_const.mul (((continuous_const.mul
      (continuous_fst.pow 4)).add (((continuous_controlCoord c).abs).pow 4)).add continuous_const)
    have hpt : ∀ z ω, (∀ i : Fin N × Fin H, |ω i| ≤ noise.Bε) →
        (localIter obj γ z ω c h - z.1) ^ 4 ≤ Fz z := fun z ω hω ↦ by
      have h1 := abs_localIter_sub_fst_le_of_bounded obj noise hγ0.le hγL z hω c hh
      calc (localIter obj γ z ω c h - z.1) ^ 4
          = |localIter obj γ z ω c h - z.1| ^ 4 := ((by decide : Even 4).pow_abs _).symm
        _ ≤ (γ * (H : ℝ) * (obj.L * |z.1| + |z.2.1 c| + noise.Bε)) ^ 4 :=
            pow_le_pow_left₀ (abs_nonneg _) h1 4
        _ = γ ^ 4 * (H : ℝ) ^ 4 * (obj.L * |z.1| + |z.2.1 c| + noise.Bε) ^ 4 := by ring
        _ ≤ γ ^ 4 * (H : ℝ) ^ 4 *
              (3 ^ (4 - 1) * ((obj.L * |z.1|) ^ 4 + |z.2.1 c| ^ 4 + noise.Bε ^ 4)) :=
            mul_le_mul_of_nonneg_left (add3_pow_le_three_pow (Or.inr (Or.inl rfl)) _ _ _)
              (by positivity)
        _ = Fz z := by
            dsimp only [Fz, A]
            rw [mul_pow, (by decide : Even 4).pow_abs]
            norm_num
            ring
    refine (integral_stationaryRoundLaw_le_of_bounded obj noise (γ := γ)
      (((continuous_localIter obj γ c h).sub (continuous_fst.comp continuous_fst)).pow 4)
      (hFz_cont.comp continuous_fst) hpt).trans_eq ?_
    change ∫ q : ZeroSumState N × NoiseArray N H, Fz q.1 ∂ν = _
    rw [integral_stationaryRoundLaw_fst obj noise hFz_cont]
    let π := stationaryLaw obj noise N H γ
    have hx_int : Integrable (fun z : ZeroSumState N ↦ obj.L ^ 4 * z.1 ^ 4) π :=
      integrable_stationaryLaw_of_continuous obj noise
        (continuous_const.mul (continuous_fst.pow 4))
    have hξ_int : Integrable (fun z : ZeroSumState N ↦ |z.2.1 c| ^ 4) π :=
      integrable_stationaryLaw_of_continuous obj noise (((continuous_controlCoord c).abs).pow 4)
    have hxy_int : Integrable (fun z : ZeroSumState N ↦
        obj.L ^ 4 * z.1 ^ 4 + |z.2.1 c| ^ 4) π := hx_int.add hξ_int
    have hB_int : Integrable (fun _ : ZeroSumState N ↦ noise.Bε ^ 4) π := integrable_const _
    change ∫ z : ZeroSumState N, A * (obj.L ^ 4 * z.1 ^ 4 + |z.2.1 c| ^ 4 + noise.Bε ^ 4) ∂π = _
    rw [integral_const_mul, integral_add hxy_int hB_int, integral_add hx_int hξ_int,
      integral_const_mul, integral_const]
    simp [stationaryMoment_def, π]
  have hsum : (N : ℝ)⁻¹ * ∑ c : Fin N, ∫ p, (localIter obj γ p.1 p.2 c h - p.1.1) ^ 4 ∂ν ≤
      A * (obj.L ^ 4 * stationaryMoment obj noise N H γ 4 +
        stationaryControlMoment obj noise N H γ 4 + noise.Bε ^ 4) := by
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ ↦ hc_le c)
      (inv_nonneg.mpr hN0.le)).trans_eq ?_
    rw [← Finset.mul_sum]
    simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    rw [stationaryControlMoment_def]
    field_simp [hN0.ne']
  have hM₄ : stationaryMoment obj noise N H γ 4 ≤ C₄ := by
    have hγ2_1 : γ ^ 2 ≤ 1 := pow_le_one₀ hγ0.le (hγ.trans (gammaCoarse_le_one obj H))
    nlinarith [hC₄ hN hγ0 hγ, mul_le_mul_of_nonneg_left hγ2_1 hC₄0]
  have hQ₄_le := hQ₄ hN hγ0 hγ
  have hinner : obj.L ^ 4 * stationaryMoment obj noise N H γ 4 +
      stationaryControlMoment obj noise N H γ 4 + noise.Bε ^ 4 ≤
      obj.L ^ 4 * C₄ + Q₄ + noise.Bε ^ 4 := by
    nlinarith [mul_le_mul_of_nonneg_left hM₄ (pow_nonneg hL.le 4)]
  exact hsum.trans ((mul_le_mul_of_nonneg_left hinner hA0).trans_eq (by dsimp only [A, C]; ring))

/-- $M_4$-based fourth-moment bound
$\mathbb{E}[\Delta^4] \le C_H \gamma^4 (M_4 + \gamma^4)$ without forward reference to later
displacement bounds. -/
theorem roundNonlinearIncr_fourth_moment_le_M4 (obj : SmoothObjective) (noise : BoundedNoiseLaw)
    {H : ℕ} (hH : 2 ≤ H) :
    ∃ C ≥ 0, ∀ ⦃N : ℕ⦄, 2 ≤ N → ∀ ⦃γ : ℝ⦄, 0 < γ → γ ≤ gammaCoarse obj H →
      ∫ p, (roundNonlinearIncr obj γ p.1 p.2) ^ 4 ∂(stationaryRoundLaw obj noise N H γ) ≤
        C * γ ^ 4 * (stationaryMoment obj noise N H γ 4 + γ ^ 4) := by
  obtain ⟨C_D, hCD0, hCD⟩ := local_displacement_fourth_moment_le obj noise hH
  have hL : 0 < obj.L := obj.L_pos
  have ha : 0 < obj.a := obj.a_pos
  let K_loc : ℝ := max 8 (8 * C_D)
  refine ⟨(H : ℝ) ^ 4 * (obj.L + obj.a) ^ 4 * K_loc, by positivity, ?_⟩
  intro N hN γ hγ0 hγ
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  let ν := stationaryRoundLaw obj noise N H γ
  have hloc4 : ∀ ⦃h : ℕ⦄, h ≤ H →
      (N : ℝ)⁻¹ * ∑ c : Fin N, ∫ p, (localIter obj γ p.1 p.2 c h) ^ 4 ∂ν ≤
        K_loc * (stationaryMoment obj noise N H γ 4 + γ ^ 4) := fun h hh ↦ by
    have hc_le : ∀ c : Fin N, ∫ p, (localIter obj γ p.1 p.2 c h) ^ 4 ∂ν ≤
        8 * stationaryMoment obj noise N H γ 4 +
          8 * ∫ p, (localIter obj γ p.1 p.2 c h - p.1.1) ^ 4 ∂ν := fun c ↦ by
      have h1 := integrable_stationaryRoundLaw_of_continuous obj noise
        (G := fun p : ZeroSumState N × NoiseArray N H ↦ (8 : ℝ) * p.1.1 ^ 4) (γ := γ)
        (continuous_const.mul ((continuous_fst.comp continuous_fst).pow 4))
      have h2 := integrable_stationaryRoundLaw_of_continuous obj noise
        (G := fun p : ZeroSumState N × NoiseArray N H ↦
          (8 : ℝ) * (localIter obj γ p.1 p.2 c h - p.1.1) ^ 4) (γ := γ)
        (continuous_const.mul (((continuous_localIter obj γ c h).sub
          (continuous_fst.comp continuous_fst)).pow 4))
      have hmono := (integral_mono (integrable_stationaryRoundLaw_of_continuous obj noise
        ((continuous_localIter obj γ c h).pow 4)) (h1.add h2) fun p ↦ by
          have hsp := add_pow_le_two_pow (Or.inr (Or.inl rfl)) p.1.1
            (localIter obj γ p.1 p.2 c h - p.1.1)
          rw [add_sub_cancel] at hsp
          norm_num at hsp
          simpa [Pi.add_apply, mul_add] using hsp).trans_eq (integral_add h1 h2)
      rw [integral_const_mul, integral_stationaryRoundLaw_fst obj noise
        (g := fun z : ZeroSumState N ↦ z.1 ^ 4) (continuous_fst.pow 4), ← stationaryMoment_def,
        integral_const_mul] at hmono
      exact hmono
    have hsum : (N : ℝ)⁻¹ * ∑ c : Fin N, ∫ p, (localIter obj γ p.1 p.2 c h) ^ 4 ∂ν ≤
        8 * stationaryMoment obj noise N H γ 4 +
          8 * ((N : ℝ)⁻¹ * ∑ c : Fin N, ∫ p, (localIter obj γ p.1 p.2 c h - p.1.1) ^ 4 ∂ν) := by
      refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ ↦ hc_le c)
        (inv_nonneg.mpr hN0.le)).trans_eq ?_
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
        ← Finset.mul_sum]
      field_simp [hN0.ne']
    have hM₄0 : 0 ≤ stationaryMoment obj noise N H γ 4 :=
      stationaryMoment_even_nonneg obj noise N H γ (Or.inr (Or.inl rfl))
    have hdisp := hCD hN hγ0 hγ hh
    have h1 : 8 * stationaryMoment obj noise N H γ 4 ≤
        K_loc * stationaryMoment obj noise N H γ 4 :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hM₄0
    have h2 : 8 * C_D * γ ^ 4 ≤ K_loc * γ ^ 4 :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hγ0.le 4)
    nlinarith
  have hq4 : ∀ y : ℝ, |obj.q y| ^ 4 ≤ (obj.L + obj.a) ^ 4 * y ^ 4 := fun y ↦ by
    calc |obj.q y| ^ 4 ≤ ((obj.L + obj.a) * |y|) ^ 4 :=
          pow_le_pow_left₀ (abs_nonneg _) (obj.abs_q_le_lin y) 4
      _ = (obj.L + obj.a) ^ 4 * y ^ 4 := by
          rw [mul_pow, (by decide : Even 4).pow_abs]
  refine (integral_roundNonlinearIncr_pow_le obj noise hN hH hγ0 hγ (Or.inr (Or.inl rfl))
    (by positivity) hq4 hloc4).trans_eq ?_
  ring

end NonlinearIncrementMoments

end Papers.arxiv_2608_26765
