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

public import Papers.arxiv_2608_26765.CoarseDecomposition

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Coupled Global and Control Moment Bootstrap for Coarse Iterate Moments

This module establishes the control-to-global absorption inequality and the coupled polynomial
bootstrap for the 2nd, 4th, and 6th stationary global moments under `gammaCoarse`
(`\label{prop:anchor-inputs}` L2) in `arXiv:2608.26765v1`, unconditionally under standard Lean
axioms with constants independent of $N$ and $\gamma$.

## Main declarations

* `stationaryControlMoment_le_linear_global`: uniform even-order control moment absorption
  $Q_p \le C_{Q,p}(H)\gamma^p M_p + 2^{2p+1} B_\varepsilon^p$ for $p \in \{2, 4, 6\}$.
* `coarse_global_second_moment_le`: coarse stationary global second-moment bound
  $M_2 = \mathbb{E}[x^2] \le C_H \gamma$ (`\label{prop:anchor-inputs}` L2).
* `coarse_global_fourth_moment_le`: coarse stationary global fourth-moment bound
  $M_4 = \mathbb{E}[x^4] \le C_H \gamma^2$ (`\label{prop:anchor-inputs}` L2).
* `coarse_global_sixth_moment_le`: coarse stationary global sixth-moment bound
  $M_6 = \mathbb{E}[x^6] \le C_H \gamma^3$ (`\label{prop:anchor-inputs}` L2).

## Source correspondence

* `appendix/A_scope_and_inputs.tex`: Coarse global iterate moment bounds (2nd, 4th, and 6th) in
  Proposition `\label{prop:anchor-inputs}` (L2).
* `appendix/C_control_and_coarse_moments.tex`: Control-moment and global-moment ingredients
  supporting Lemma `\label{lem:control-sixth}`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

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

private lemma pow_le_pow_of_le_one {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) {a b : ℕ} (hab : a ≤ b) :
    γ ^ b ≤ γ ^ a := by
  calc γ ^ b = γ ^ a * γ ^ (b - a) := by rw [← pow_add, Nat.add_sub_of_le hab]
    _ ≤ γ ^ a * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hγ0 hγ1) (pow_nonneg hγ0 a)
    _ = γ ^ a := mul_one _

private lemma am_gm_abs_mul_gamma_cube (x γ : ℝ) :
    2 * (|x| * γ ^ 3) ≤ x ^ 2 * γ ^ 2 + γ ^ 4 := by
  nlinarith [sq_nonneg (|x| * γ - γ ^ 2), sq_abs x]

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
    show (1 / 3 : ℝ) * a ^ p + 1 / 3 * b ^ p + 1 / 3 * d ^ p = (a ^ p + b ^ p + d ^ p) / 3 by ring,
    div_pow] at h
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

private lemma weighted_add_pow_le {p : ℕ} (hp : p = 2 ∨ p = 4 ∨ p = 6)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hsum : α + β = 1) (A B : ℝ) :
    (A + B) ^ p ≤ A ^ p / α ^ (p - 1) + B ^ p / β ^ (p - 1) := by
  have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin 2)), (0 : ℝ) ≤ ![α, β] i := fun i _ ↦ by
    fin_cases i <;> [exact hα.le; exact hβ.le]
  have h := Real.pow_arith_mean_le_arith_mean_pow_of_even
    (s := (Finset.univ : Finset (Fin 2))) ![α, β] ![A / α, B / β]
    hnonneg (by simp [hsum]) (even_of_mem_246 hp)
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at h
  rw [mul_div_cancel₀ _ hα.ne', mul_div_cancel₀ _ hβ.ne'] at h
  have hdiv : ∀ (x c : ℝ), c ≠ 0 → c * (x / c) ^ p = x ^ p / c ^ (p - 1) := fun x c hc ↦ by
    rcases hp with rfl | rfl | rfl <;> (norm_num; field_simp [hc])
  exact h.trans_eq (by rw [hdiv A α hα.ne', hdiv B β hβ.ne'])

end Helpers

section ControlAbsorptionAndTrajDev

/-- Control absorption estimate for even orders $p \in \{2, 4, 6\}$:
$Q_p \le C_{Q,p}(H) \gamma^p M_p + 2^{2p+1} B_\varepsilon^p$. -/
theorem stationaryControlMoment_le_linear_global (obj : SmoothObjective)
    (noise : BoundedNoiseLaw) {N H : ℕ} (hN : 2 ≤ N) (hH : 2 ≤ H)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ : γ ≤ gammaCoarse obj H)
    {p : ℕ} (hp : p = 2 ∨ p = 4 ∨ p = 6) :
    stationaryControlMoment obj noise N H γ p ≤
      coarseCtrlCoeff obj H p * γ ^ p * stationaryMoment obj noise N H γ p +
        2 ^ (2 * p + 1) * noise.Bε ^ p := by
  have hN_pos : 0 < N := by omega
  have hH_pos : 0 < H := by omega
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  have hH0 : (0 : ℝ) < H := Nat.cast_pos.mpr hH_pos
  have hγ_stat : γ ≤ gammaStationary obj H := hγ.trans (gammaCoarse_le_gammaStationary obj H)
  have hγL : γ * obj.L ≤ 1 := gamma_mul_L_le_one obj (by omega) hγ0.le hγ_stat
  have hγHL12 : γ * (H : ℝ) * obj.L ≤ 1 / 12 := gamma_mul_H_L_le_twelfth obj hH_pos hγ
  have hev : Even p := even_of_mem_246 hp
  let κ : ℝ := 2 * 12 ^ (p - 1) * (γ * (H : ℝ) * obj.L) ^ p
  have hpath : ∀ (z : ZeroSumState N) (ω : NoiseArray N H),
      (∀ i : Fin N × Fin H, |ω i| ≤ noise.Bε) →
      (N : ℝ)⁻¹ * ∑ c : Fin N, |nextControlVec obj γ z ω c| ^ p ≤
        κ * (obj.L ^ p * z.1 ^ p + ((N : ℝ)⁻¹ * ∑ c : Fin N, |z.2.1 c| ^ p) + noise.Bε ^ p) +
          2 ^ (2 * p - 1) * noise.Bε ^ p := by
    intro z ω hω
    let u : Fin N → Fin H → ℝ := fun c h ↦
      deriv obj.f (localIter obj γ z ω c h.1) - deriv obj.f z.1
    let uBar : Fin H → ℝ := fun h ↦ (N : ℝ)⁻¹ * ∑ c' : Fin N, u c' h
    let A : Fin N → ℝ := fun c ↦ (H : ℝ)⁻¹ * ∑ h : Fin H, (u c h - uBar h)
    let B : Fin N → ℝ := fun c ↦ (H : ℝ)⁻¹ * ∑ h : Fin H, (ω (c, h) - avgNoise ω h)
    have hξ_pow : ∀ c : Fin N,
        |nextControlVec obj γ z ω c| ^ p ≤ 2 ^ (p - 1) * ((A c) ^ p + (B c) ^ p) := fun c ↦ by
      have hdis : nextControlVec obj γ z ω c = -(A c + B c) := by
        rw [nextControlVec_eq_disagreement obj hN_pos hH_pos hγ0.ne' z ω c]
        have hA : ∑ h : Fin H, (deriv obj.f (localIter obj γ z ω c h.1) - avgGrad obj γ z ω h.1) =
            ∑ h : Fin H, (u c h - uBar h) := Finset.sum_congr rfl fun h _ ↦ by
          dsimp only [u, uBar]
          rw [avgGrad_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
            mul_sub, inv_mul_cancel_left₀ hN0.ne']; ring
        dsimp only [A, B]; rw [hA]; ring
      rw [hev.pow_abs, hdis, hev.neg_pow]
      exact add_pow_le_two_pow hp (A c) (B c)
    have hB_pow : ∀ c : Fin N, (B c) ^ p ≤ (2 * noise.Bε) ^ p := fun c ↦ by
      have hB_abs : |B c| ≤ 2 * noise.Bε := by
        dsimp only [B]; rw [abs_mul, abs_of_pos (inv_pos.mpr hH0)]
        have hstep : ∀ h : Fin H, |ω (c, h) - avgNoise ω h| ≤ 2 * noise.Bε := fun h ↦ by
          linarith [abs_sub (ω (c, h)) (avgNoise ω h), hω (c, h),
            avgNoise_abs_le noise hN_pos hω h]
        calc (H : ℝ)⁻¹ * |∑ h : Fin H, (ω (c, h) - avgNoise ω h)|
            ≤ (H : ℝ)⁻¹ * ∑ _ : Fin H, (2 * noise.Bε) := mul_le_mul_of_nonneg_left
              ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun h _ ↦ hstep h))
              (inv_nonneg.mpr hH0.le)
          _ = 2 * noise.Bε := by
              rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, inv_mul_cancel_left₀ hH0.ne']
      rw [← hev.pow_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hB_abs p
    have hA_avg : (N : ℝ)⁻¹ * ∑ c : Fin N, (A c) ^ p ≤
        2 ^ p * 3 ^ (p - 1) * (γ * (H : ℝ) * obj.L) ^ p *
          (obj.L ^ p * z.1 ^ p + ((N : ℝ)⁻¹ * ∑ c : Fin N, |z.2.1 c| ^ p) + noise.Bε ^ p) := by
      have hAc : ∀ c : Fin N,
          (A c) ^ p ≤ (H : ℝ)⁻¹ * ∑ h : Fin H, 2 ^ (p - 1) * ((u c h) ^ p + (uBar h) ^ p) :=
        fun c ↦ (avg_pow_le_avg hp (fun h : Fin H ↦ u c h - uBar h)).trans
          (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun h _ ↦ by
            simpa only [sub_eq_add_neg, hev.neg_pow] using add_pow_le_two_pow hp (u c h) (-uBar h))
            (inv_nonneg.mpr hH0.le))
      have hstep_h : ∀ h : Fin H,
          (N : ℝ)⁻¹ * ∑ c : Fin N, 2 ^ (p - 1) * ((u c h) ^ p + (uBar h) ^ p) ≤
            2 ^ p * 3 ^ (p - 1) * (γ * (H : ℝ) * obj.L) ^ p *
              (obj.L ^ p * z.1 ^ p + ((N : ℝ)⁻¹ * ∑ c : Fin N, |z.2.1 c| ^ p) + noise.Bε ^ p) := by
        intro h
        have huBar_p := avg_pow_le_avg hp (fun c ↦ u c h)
        have h1 : (N : ℝ)⁻¹ * ∑ c : Fin N, 2 ^ (p - 1) * ((u c h) ^ p + (uBar h) ^ p) ≤
            2 ^ p * ((N : ℝ)⁻¹ * ∑ c : Fin N, (u c h) ^ p) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin,
            nsmul_eq_mul]
          rw [show (N : ℝ)⁻¹ * ((2 : ℝ) ^ (p - 1) * ((∑ c : Fin N, (u c h) ^ p) +
              (N : ℝ) * (uBar h) ^ p)) =
              2 ^ (p - 1) * ((N : ℝ)⁻¹ * ∑ c : Fin N, (u c h) ^ p + (uBar h) ^ p) by
            field_simp [hN0.ne']]
          have h2 : (2 : ℝ) ^ (p - 1) * (2 * ((N : ℝ)⁻¹ * ∑ c : Fin N, (u c h) ^ p)) =
              2 ^ p * ((N : ℝ)⁻¹ * ∑ c : Fin N, (u c h) ^ p) := by
            rcases hp with rfl | rfl | rfl <;> ring
          linarith [mul_le_mul_of_nonneg_left huBar_p (show (0 : ℝ) ≤ 2 ^ (p - 1) by positivity)]
        have h2 : (N : ℝ)⁻¹ * ∑ c : Fin N, (u c h) ^ p ≤
            3 ^ (p - 1) * (γ * (H : ℝ) * obj.L) ^ p *
              (obj.L ^ p * z.1 ^ p + ((N : ℝ)⁻¹ * ∑ c : Fin N, |z.2.1 c| ^ p) + noise.Bε ^ p) := by
          refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ ↦
            abs_deriv_localIter_sub_le obj noise hγ0.le hγL z hω c h hp)
            (inv_nonneg.mpr hN0.le)).trans_eq ?_
          rw [← Finset.mul_sum]
          simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
          field_simp [hN0.ne']
        exact h1.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq (by ring))
      calc (N : ℝ)⁻¹ * ∑ c : Fin N, (A c) ^ p
          ≤ (H : ℝ)⁻¹ * ∑ h : Fin H,
              ((N : ℝ)⁻¹ * ∑ c : Fin N, 2 ^ (p - 1) * ((u c h) ^ p + (uBar h) ^ p)) := by
            refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ ↦ hAc c)
              (inv_nonneg.mpr hN0.le)).trans_eq ?_
            rw [← Finset.mul_sum, Finset.sum_comm]; simp_rw [← Finset.mul_sum]; ring
        _ ≤ (H : ℝ)⁻¹ * ∑ _ : Fin H, (2 ^ p * 3 ^ (p - 1) * (γ * (H : ℝ) * obj.L) ^ p *
              (obj.L ^ p * z.1 ^ p + ((N : ℝ)⁻¹ * ∑ c : Fin N, |z.2.1 c| ^ p) + noise.Bε ^ p)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun h _ ↦ hstep_h h)
              (inv_nonneg.mpr hH0.le)
        _ = _ := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, inv_mul_cancel_left₀ hH0.ne']
    calc (N : ℝ)⁻¹ * ∑ c : Fin N, |nextControlVec obj γ z ω c| ^ p
        ≤ 2 ^ (p - 1) * ((N : ℝ)⁻¹ * ∑ c : Fin N, (A c) ^ p) +
            2 ^ (p - 1) * ((N : ℝ)⁻¹ * ∑ c : Fin N, (B c) ^ p) := by
          refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ ↦ hξ_pow c)
            (inv_nonneg.mpr hN0.le)).trans_eq ?_
          rw [← Finset.mul_sum, Finset.sum_add_distrib]; ring
      _ ≤ 2 ^ (p - 1) * (2 ^ p * 3 ^ (p - 1) * (γ * (H : ℝ) * obj.L) ^ p *
            (obj.L ^ p * z.1 ^ p + ((N : ℝ)⁻¹ * ∑ c : Fin N, |z.2.1 c| ^ p) + noise.Bε ^ p)) +
            2 ^ (p - 1) * (2 * noise.Bε) ^ p := by
          refine add_le_add (mul_le_mul_of_nonneg_left hA_avg (by positivity))
            (mul_le_mul_of_nonneg_left ?_ (by positivity))
          refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ ↦ hB_pow c)
            (inv_nonneg.mpr hN0.le)).trans_eq ?_
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, inv_mul_cancel_left₀ hN0.ne']
      _ = _ := by dsimp only [κ]; rcases hp with rfl | rfl | rfl <;> ring
  let G : ZeroSumState N × NoiseArray N H → ℝ := fun q ↦
    (N : ℝ)⁻¹ * ∑ c : Fin N, |nextControlVec obj γ q.1 q.2 c| ^ p
  have hG_cont : Continuous G := continuous_const.mul (continuous_sum_finset Finset.univ fun c _ ↦
    ((continuous_nextControlVec obj γ c).abs).pow p)
  have hcoord_cont : ∀ c : Fin N, Continuous (fun z : ZeroSumState N ↦ |z.2.1 c| ^ p) :=
    fun c ↦ ((continuous_controlCoord c).abs).pow p
  have hstat_eq : ∫ q, G q ∂(stationaryRoundLaw obj noise N H γ) =
      stationaryControlMoment obj noise N H γ p := by
    have hinv := integral_nextState_stationaryRoundLaw obj noise hN hH hγ0 hγ_stat
      (φ := fun z : ZeroSumState N ↦ (N : ℝ)⁻¹ * ∑ c : Fin N, |z.2.1 c| ^ p)
      (continuous_const.mul (continuous_sum_finset Finset.univ fun c _ ↦ hcoord_cont c))
    simp only [nextState_snd, nextControlSubspace_coe_apply] at hinv
    rw [stationaryControlMoment_def, ← integral_finsetSum Finset.univ (fun c _ ↦
      integrable_stationaryLaw_of_continuous obj noise (hcoord_cont c)), ← integral_const_mul]
    exact hinv
  let R : ZeroSumState N → ℝ := fun z ↦
    κ * (obj.L ^ p * z.1 ^ p + ((N : ℝ)⁻¹ * ∑ c : Fin N, |z.2.1 c| ^ p) + noise.Bε ^ p) +
      2 ^ (2 * p - 1) * noise.Bε ^ p
  have hR_cont : Continuous R :=
    (continuous_const.mul (((continuous_const.mul (continuous_fst.pow p)).add
      (continuous_const.mul (continuous_sum_finset Finset.univ fun c _ ↦ hcoord_cont c))).add
        continuous_const)).add continuous_const
  have hint_le : stationaryControlMoment obj noise N H γ p ≤
      κ * (obj.L ^ p * stationaryMoment obj noise N H γ p +
        stationaryControlMoment obj noise N H γ p + noise.Bε ^ p) +
        2 ^ (2 * p - 1) * noise.Bε ^ p := by
    have hle := integral_stationaryRoundLaw_le_of_bounded obj noise (γ := γ) hG_cont
      (hR_cont.comp continuous_fst) hpath
    rw [hstat_eq] at hle
    refine hle.trans_eq ?_
    change ∫ q : ZeroSumState N × NoiseArray N H, R q.1 ∂_ = _
    rw [integral_stationaryRoundLaw_fst obj noise hR_cont]
    dsimp only [R]
    have hint_part : Integrable (fun z : ZeroSumState N ↦
        obj.L ^ p * z.1 ^ p + ((N : ℝ)⁻¹ * ∑ c : Fin N, |z.2.1 c| ^ p) + noise.Bε ^ p)
        (stationaryLaw obj noise N H γ) := integrable_stationaryLaw_of_continuous obj noise
      (((continuous_const.mul (continuous_fst.pow p)).add
        (continuous_const.mul (continuous_sum_finset Finset.univ fun c _ ↦ hcoord_cont c))).add
          continuous_const)
    rw [integral_add (hint_part.const_mul κ) (integrable_const _), integral_const_mul,
      integral_state_ctrl_stationaryLaw, integral_const]; simp
  have hκ_le : κ ≤ 1 / 6 := by
    have hpow := pow_le_pow_left₀ (by have := obj.L_pos; positivity) hγHL12 p
    have h12 : (2 : ℝ) * 12 ^ (p - 1) * (1 / 12 : ℝ) ^ p = 1 / 6 := by
      rcases hp with rfl | rfl | rfl <;> norm_num
    dsimp only [κ]
    linarith [mul_le_mul_of_nonneg_left hpow (show (0 : ℝ) ≤ 2 * 12 ^ (p - 1) by positivity)]
  have hκ_Q : κ * stationaryControlMoment obj noise N H γ p ≤
      (1 / 2 : ℝ) * stationaryControlMoment obj noise N H γ p :=
    mul_le_mul_of_nonneg_right (hκ_le.trans (by norm_num))
      (stationaryControlMoment_nonneg obj noise N H γ p)
  have hcoeff_B : (2 * κ + 2 * 2 ^ (2 * p - 1)) * noise.Bε ^ p ≤ 2 ^ (2 * p + 1) * noise.Bε ^ p :=
    mul_le_mul_of_nonneg_right (by rcases hp with rfl | rfl | rfl <;> norm_num at * <;> linarith)
      (pow_nonneg noise.Bε_nonneg p)
  have hM : 2 * ((κ * obj.L ^ p) * stationaryMoment obj noise N H γ p) =
      coarseCtrlCoeff obj H p * γ ^ p * stationaryMoment obj noise N H γ p := by
    dsimp only [κ]
    rw [coarseCtrlCoeff_def]
    rcases hp with rfl | rfl | rfl <;> ring
  linarith

/-- Even-order trajectory-deviation moment bound under `gammaCoarse`:
$\mathbb{E}[\mathcal{T}^p] \le \gamma^{2p} C_{\mathrm{traj}}(H, p) M_p + C_H \gamma^{2p}$. -/
theorem trajDev_pow_moment_le (obj : SmoothObjective) (noise : BoundedNoiseLaw)
    {N H : ℕ} (hN : 2 ≤ N) (hH : 2 ≤ H) {γ : ℝ} (hγ0 : 0 < γ) (hγ : γ ≤ gammaCoarse obj H)
    {p : ℕ} (hp : p = 2 ∨ p = 4 ∨ p = 6) :
    ∫ q, (trajDev obj γ q.1 q.2) ^ p ∂(stationaryRoundLaw obj noise N H γ) ≤
      γ ^ (2 * p) * coarseTrajCoeff obj H p * stationaryMoment obj noise N H γ p +
        3 ^ (p - 1) * ((H : ℝ) ^ 2 * obj.L) ^ p * (2 ^ (2 * p + 1) + 1) *
          noise.Bε ^ p * γ ^ (2 * p) := by
  have hN_pos : 0 < N := by omega
  have hH_pos : 0 < H := by omega
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  have hH0 : (0 : ℝ) < H := Nat.cast_pos.mpr hH_pos
  have hγL : γ * obj.L ≤ 1 :=
    gamma_mul_L_le_one obj (by omega) hγ0.le (hγ.trans (gammaCoarse_le_gammaStationary obj H))
  have hγ1 : γ ≤ 1 := hγ.trans (gammaCoarse_le_one obj H)
  have hev : Even p := even_of_mem_246 hp
  let K₀ : ℝ := 3 ^ (p - 1) * ((H : ℝ) ^ 2 * obj.L) ^ p * γ ^ (2 * p)
  have hK₀_nonneg : 0 ≤ K₀ := by dsimp only [K₀]; have := obj.L_pos; positivity
  have hpath : ∀ (z : ZeroSumState N) (ω : NoiseArray N H),
      (∀ i : Fin N × Fin H, |ω i| ≤ noise.Bε) →
      (trajDev obj γ z ω) ^ p ≤
        K₀ * (obj.L ^ p * z.1 ^ p + ((N : ℝ)⁻¹ * ∑ c : Fin N, |z.2.1 c| ^ p) + noise.Bε ^ p) := by
    intro z ω hω
    have hstep_h : ∀ h : Fin H, (avgGrad obj γ z ω h.1 - deriv obj.f z.1) ^ p ≤
        3 ^ (p - 1) * (γ * (H : ℝ) * obj.L) ^ p *
          (obj.L ^ p * z.1 ^ p + ((N : ℝ)⁻¹ * ∑ c : Fin N, |z.2.1 c| ^ p) + noise.Bε ^ p) := by
      intro h
      have hdiff : avgGrad obj γ z ω h.1 - deriv obj.f z.1 =
          (N : ℝ)⁻¹ * ∑ c : Fin N, (deriv obj.f (localIter obj γ z ω c h.1) - deriv obj.f z.1) := by
        rw [avgGrad_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
          mul_sub, inv_mul_cancel_left₀ hN0.ne']
      refine (hdiff ▸ avg_pow_le_avg hp _).trans ((mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun c _ ↦ abs_deriv_localIter_sub_le obj noise hγ0.le hγL z hω c h hp)
        (inv_nonneg.mpr hN0.le)).trans_eq ?_)
      rw [← Finset.mul_sum]; simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin,
        nsmul_eq_mul]; field_simp [hN0.ne']
    have hT_avg : (trajDev obj γ z ω) ^ p ≤ (γ * (H : ℝ)) ^ p *
        ((H : ℝ)⁻¹ * ∑ h : Fin H, (avgGrad obj γ z ω h.1 - deriv obj.f z.1) ^ p) := by
      rw [trajDev_def, neg_mul, hev.neg_pow, show γ * ∑ h : Fin H, (avgGrad obj γ z ω h.1 -
          deriv obj.f z.1) = (γ * (H : ℝ)) * ((H : ℝ)⁻¹ * ∑ h : Fin H,
            (avgGrad obj γ z ω h.1 - deriv obj.f z.1)) by field_simp [hH0.ne'], mul_pow]
      exact mul_le_mul_of_nonneg_left (avg_pow_le_avg hp _) (by positivity)
    refine hT_avg.trans ((mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun h _ ↦ hstep_h h) (inv_nonneg.mpr hH0.le)).trans_eq (by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, inv_mul_cancel_left₀ hH0.ne']))
      (by positivity)).trans_eq ?_)
    dsimp only [K₀]; rcases hp with rfl | rfl | rfl <;> ring
  let F : ZeroSumState N → ℝ := fun z ↦
    K₀ * (obj.L ^ p * z.1 ^ p + ((N : ℝ)⁻¹ * ∑ c : Fin N, |z.2.1 c| ^ p) + noise.Bε ^ p)
  have hF_cont : Continuous F := continuous_const.mul
    (((continuous_const.mul (continuous_fst.pow p)).add (continuous_const.mul
      (continuous_sum_finset Finset.univ fun c _ ↦ ((continuous_controlCoord c).abs).pow p))).add
        continuous_const)
  have hint_le : ∫ q, (trajDev obj γ q.1 q.2) ^ p ∂(stationaryRoundLaw obj noise N H γ) ≤
      K₀ * (obj.L ^ p * stationaryMoment obj noise N H γ p +
        stationaryControlMoment obj noise N H γ p + noise.Bε ^ p) := by
    refine (integral_stationaryRoundLaw_le_of_bounded obj noise (γ := γ)
      ((continuous_trajDev obj γ).pow p) (hF_cont.comp continuous_fst) hpath).trans_eq ?_
    change ∫ q : ZeroSumState N × NoiseArray N H, F q.1 ∂_ = _
    rw [integral_stationaryRoundLaw_fst obj noise hF_cont]
    dsimp only [F]; rw [integral_const_mul, integral_state_ctrl_stationaryLaw]
  have hQ := stationaryControlMoment_le_linear_global obj noise hN hH hγ0 hγ hp
  have hγp_le : coarseCtrlCoeff obj H p * γ ^ p * stationaryMoment obj noise N H γ p ≤
      coarseCtrlCoeff obj H p * stationaryMoment obj noise N H γ p :=
    mul_le_mul_of_nonneg_right (mul_le_of_le_one_right
      (coarseCtrlCoeff_pos obj hH_pos p).le (pow_le_one₀ (n := p) hγ0.le hγ1))
      (stationaryMoment_even_nonneg obj noise N H γ hp)
  have hinner_le : obj.L ^ p * stationaryMoment obj noise N H γ p +
      stationaryControlMoment obj noise N H γ p + noise.Bε ^ p ≤
      (obj.L ^ p + coarseCtrlCoeff obj H p) * stationaryMoment obj noise N H γ p +
        (2 ^ (2 * p + 1) + 1) * noise.Bε ^ p := by linarith
  refine hint_le.trans ((mul_le_mul_of_nonneg_left hinner_le hK₀_nonneg).trans_eq ?_)
  dsimp only [K₀]
  rw [coarseTrajCoeff_def]
  rcases hp with rfl | rfl | rfl <;> ring

end ControlAbsorptionAndTrajDev

section CoupledMomentBootstrap

private lemma stationaryMoment_absorption_step (obj : SmoothObjective) (noise : BoundedNoiseLaw)
    {N H : ℕ} (hN : 2 ≤ N) (hH : 2 ≤ H) {γ : ℝ} (hγ0 : 0 < γ) (hγ : γ ≤ gammaCoarse obj H)
    {p : ℕ} (hp : p = 2 ∨ p = 4 ∨ p = 6) {K : ℝ} (hK0 : 0 ≤ K)
    (hY_rem : ∫ q, ((phiMap obj H γ q.1.1 + zetaNoise γ q.2) ^ p - (phiMap obj H γ q.1.1) ^ p)
        ∂(stationaryRoundLaw obj noise N H γ) ≤ K) :
    ((1 / 2 : ℝ) * obj.μ * (H : ℝ) * γ) * stationaryMoment obj noise N H γ p ≤
      2 ^ (p - 1) * K +
        3 ^ (p - 1) * ((H : ℝ) ^ 2 * obj.L) ^ p * (2 ^ (2 * p + 1) + 1) * noise.Bε ^ p /
          (obj.μ * (H : ℝ) / 2) ^ (p - 1) * γ ^ (p + 1) := by
  have hN_pos : 0 < N := by omega
  have hH_pos : 0 < H := by omega
  have hH0 : (0 : ℝ) < H := Nat.cast_pos.mpr hH_pos
  have hμ : 0 < obj.μ := obj.μ_pos
  have hγ_stat : γ ≤ gammaStationary obj H := hγ.trans (gammaCoarse_le_gammaStationary obj H)
  have hγ1 : γ ≤ 1 := hγ.trans (gammaCoarse_le_one obj H)
  have hγHL12 : γ * (H : ℝ) * obj.L ≤ 1 / 12 := gamma_mul_H_L_le_twelfth obj hH_pos hγ
  have hev : Even p := even_of_mem_246 hp
  have hμHγ_le : obj.μ * (H : ℝ) * γ ≤ 1 / 12 := by
    linarith [mul_le_mul_of_nonneg_left obj.μ_le_L (mul_nonneg hγ0.le hH0.le)]
  set β : ℝ := (1 / 2 : ℝ) * obj.μ * (H : ℝ) * γ
  set α : ℝ := 1 - β
  have hβ_pos : 0 < β := by dsimp only [β]; positivity
  have hα_half : (1 / 2 : ℝ) ≤ α := by dsimp only [α, β]; linarith
  have hα_pos : 0 < α := by linarith
  let ν := stationaryRoundLaw obj noise N H γ
  let Y : ZeroSumState N × NoiseArray N H → ℝ := fun q ↦ phiMap obj H γ q.1.1 + zetaNoise γ q.2
  let T : ZeroSumState N × NoiseArray N H → ℝ := fun q ↦ trajDev obj γ q.1 q.2
  have hY_cont : Continuous Y := ((continuous_phiMap obj H γ).comp
    (continuous_fst.comp continuous_fst)).add ((continuous_zetaNoise γ).comp continuous_snd)
  have hYp_int : Integrable (fun q ↦ (Y q) ^ p) ν :=
    integrable_stationaryRoundLaw_of_continuous obj noise (hY_cont.pow p)
  have hTp_int : Integrable (fun q ↦ (T q) ^ p) ν :=
    integrable_stationaryRoundLaw_of_continuous obj noise ((continuous_trajDev obj γ).pow p)
  have hstat : stationaryMoment obj noise N H γ p = ∫ q, (nextGlobal obj γ q.1 q.2) ^ p ∂ν := by
    have hinv := integral_nextState_stationaryRoundLaw obj noise hN hH hγ0 hγ_stat
      (φ := fun z ↦ z.1 ^ p) (continuous_fst.pow p)
    simp only [nextState_fst] at hinv; rw [stationaryMoment_def, ← hinv]
  have hw_int : stationaryMoment obj noise N H γ p ≤
      (∫ q, (Y q) ^ p ∂ν) / α ^ (p - 1) + (∫ q, (T q) ^ p ∂ν) / β ^ (p - 1) := by
    rw [hstat]
    refine (integral_mono
      (integrable_stationaryRoundLaw_of_continuous obj noise ((continuous_nextGlobal obj γ).pow p))
      ((hYp_int.div_const (α ^ (p - 1))).add (hTp_int.div_const (β ^ (p - 1))))
      fun q ↦ ?_).trans_eq ?_
    · change (nextGlobal obj γ q.1 q.2) ^ p ≤ (Y q) ^ p / α ^ (p - 1) + (T q) ^ p / β ^ (p - 1)
      rw [nextGlobal_eq_phi_add_zeta_add_trajDev obj hN_pos γ q.1 q.2]
      exact weighted_add_pow_le hp hα_pos hβ_pos (by dsimp only [α]; ring) (Y q) (T q)
    · change ∫ q, ((Y q) ^ p / α ^ (p - 1) + (T q) ^ p / β ^ (p - 1)) ∂ν = _
      rw [integral_add (hYp_int.div_const _) (hTp_int.div_const _), integral_div, integral_div]
  have hPhi_int : Integrable (fun q : ZeroSumState N × NoiseArray N H ↦
      (phiMap obj H γ q.1.1) ^ p) ν := integrable_stationaryRoundLaw_of_continuous obj noise
    (((continuous_phiMap obj H γ).comp (continuous_fst.comp continuous_fst)).pow p)
  have hPhi_le : ∫ q, (phiMap obj H γ q.1.1) ^ p ∂ν ≤
      (1 - obj.μ * (H : ℝ) * γ) ^ p * stationaryMoment obj noise N H γ p := by
    change ∫ q : ZeroSumState N × NoiseArray N H,
      (fun z : ZeroSumState N ↦ (phiMap obj H γ z.1) ^ p) q.1 ∂ν ≤ _
    rw [integral_stationaryRoundLaw_fst obj noise
      (g := fun z : ZeroSumState N ↦ (phiMap obj H γ z.1) ^ p)
      (((continuous_phiMap obj H γ).comp continuous_fst).pow p)]
    refine (integral_mono
      (integrable_stationaryLaw_of_continuous obj noise
        (((continuous_phiMap obj H γ).comp continuous_fst).pow p))
      ((integrable_stationaryLaw_of_continuous obj noise (continuous_fst.pow p)).const_mul
        ((1 - obj.μ * (H : ℝ) * γ) ^ p)) fun z ↦ ?_).trans_eq ?_
    · have h1 := abs_phiMap_le obj hγ0.le (hγHL12.trans (by norm_num)) z.1
      calc (phiMap obj H γ z.1) ^ p = |phiMap obj H γ z.1| ^ p := (hev.pow_abs _).symm
        _ ≤ ((1 - obj.μ * (H : ℝ) * γ) * |z.1|) ^ p := pow_le_pow_left₀ (abs_nonneg _) h1 p
        _ = (1 - obj.μ * (H : ℝ) * γ) ^ p * z.1 ^ p := by rw [mul_pow, hev.pow_abs z.1]
    · change (∫ z : ZeroSumState N, (1 - obj.μ * (H : ℝ) * γ) ^ p * z.1 ^ p ∂_) = _
      rw [integral_const_mul, stationaryMoment_def]
  have hY_split : ∫ q, (Y q) ^ p ∂ν ≤
      (1 - obj.μ * (H : ℝ) * γ) ^ p * stationaryMoment obj noise N H γ p + K := by
    calc ∫ q, (Y q) ^ p ∂ν
        = ∫ q, ((phiMap obj H γ q.1.1) ^ p + ((Y q) ^ p - (phiMap obj H γ q.1.1) ^ p)) ∂ν :=
          integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)
      _ = (∫ q, (phiMap obj H γ q.1.1) ^ p ∂ν) +
            ∫ q, ((Y q) ^ p - (phiMap obj H γ q.1.1) ^ p) ∂ν :=
          integral_add hPhi_int (hYp_int.sub hPhi_int)
      _ ≤ _ := add_le_add hPhi_le hY_rem
  have hY_div : (∫ q, (Y q) ^ p ∂ν) / α ^ (p - 1) ≤
      (1 - obj.μ * (H : ℝ) * γ) * stationaryMoment obj noise N H γ p + 2 ^ (p - 1) * K := by
    have hαp_pos : 0 < α ^ (p - 1) := pow_pos hα_pos (p - 1)
    refine (div_le_div_of_nonneg_right hY_split hαp_pos.le).trans
      ((by ring : ((1 - obj.μ * (H : ℝ) * γ) ^ p * stationaryMoment obj noise N H γ p + K) /
        α ^ (p - 1) = ((1 - obj.μ * (H : ℝ) * γ) ^ p / α ^ (p - 1)) *
          stationaryMoment obj noise N H γ p + K / α ^ (p - 1)).le.trans (add_le_add ?_ ?_))
    · refine mul_le_mul_of_nonneg_right ?_ (stationaryMoment_even_nonneg obj noise N H γ hp)
      rw [div_le_iff₀ hαp_pos]
      have hc0 : 0 ≤ 1 - obj.μ * (H : ℝ) * γ := by linarith
      have hcα : 1 - obj.μ * (H : ℝ) * γ ≤ α := by
        have : 0 ≤ obj.μ * (H : ℝ) * γ := by positivity
        dsimp only [α, β]; linarith
      have hmul := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc0 hcα (p - 1)) hc0
      rcases hp with rfl | rfl | rfl
      · simpa only [pow_two, Nat.reduceSub, pow_one] using hmul
      · exact (by ring : (1 - obj.μ * (H : ℝ) * γ) ^ 4 =
          (1 - obj.μ * (H : ℝ) * γ) * (1 - obj.μ * (H : ℝ) * γ) ^ 3).symm ▸ hmul
      · exact (by ring : (1 - obj.μ * (H : ℝ) * γ) ^ 6 =
          (1 - obj.μ * (H : ℝ) * γ) * (1 - obj.μ * (H : ℝ) * γ) ^ 5).symm ▸ hmul
    · rw [div_le_iff₀ hαp_pos]
      have hmul := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hα_half (p - 1)) hK0
      rcases hp with rfl | rfl | rfl <;> norm_num at hmul ⊢ <;> linarith
  have hT_div : (∫ q, (T q) ^ p ∂ν) / β ^ (p - 1) ≤
      β * stationaryMoment obj noise N H γ p +
        3 ^ (p - 1) * ((H : ℝ) ^ 2 * obj.L) ^ p * (2 ^ (2 * p + 1) + 1) * noise.Bε ^ p /
          (obj.μ * (H : ℝ) / 2) ^ (p - 1) * γ ^ (p + 1) := by
    have hβp_pos : 0 < β ^ (p - 1) := pow_pos hβ_pos (p - 1)
    have hdiv2 := div_le_div_of_nonneg_right (trajDev_pow_moment_le obj noise hN hH hγ0 hγ hp)
      hβp_pos.le
    rw [add_div] at hdiv2
    refine hdiv2.trans (add_le_add ?_ (le_of_eq ?_))
    · rw [mul_div_right_comm]
      refine mul_le_mul_of_nonneg_right ?_ (stationaryMoment_even_nonneg obj noise N H γ hp)
      rw [div_le_iff₀ hβp_pos]
      have h1 := (le_div_iff₀ (coarseTrajCoeff_pos obj hH_pos p)).mp
        (gamma_le_absorption_ratio obj H hp hγ)
      have h2 : γ ^ (p - 1) * (γ * coarseTrajCoeff obj H p) ≤ 1 * (obj.μ * (H : ℝ) / 2) ^ p :=
        mul_le_mul (pow_le_one₀ (n := p - 1) hγ0.le hγ1) h1
          (mul_nonneg hγ0.le (coarseTrajCoeff_pos obj hH_pos p).le) zero_le_one
      have h3 := mul_le_mul_of_nonneg_left h2 (pow_nonneg hγ0.le p)
      have hlhs : γ ^ (2 * p) * coarseTrajCoeff obj H p =
          γ ^ p * (γ ^ (p - 1) * (γ * coarseTrajCoeff obj H p)) := by
        rcases hp with rfl | rfl | rfl <;> ring
      have hrhs : γ ^ p * (1 * (obj.μ * (H : ℝ) / 2) ^ p) = β * β ^ (p - 1) := by
        dsimp only [β]; rcases hp with rfl | rfl | rfl <;> ring
      linarith
    · have hden_ne : obj.μ * (H : ℝ) / 2 ≠ 0 := by positivity
      rcases hp with rfl | rfl | rfl <;>
        (dsimp only [β]; norm_num; field_simp [hγ0.ne', hden_ne])
  have hcancel : stationaryMoment obj noise N H γ p -
      (1 - obj.μ * (H : ℝ) * γ) * stationaryMoment obj noise N H γ p -
      β * stationaryMoment obj noise N H γ p =
      ((1 / 2 : ℝ) * obj.μ * (H : ℝ) * γ) * stationaryMoment obj noise N H γ p := by
    dsimp only [β]; ring
  linarith

private lemma finish_absorption_bound (obj : SmoothObjective) (noise : BoundedNoiseLaw)
    {N H p : ℕ} {γ C_num : ℝ} (hH0 : 0 < (H : ℝ)) (hγ0 : 0 < γ)
    (habs : ((1 / 2 : ℝ) * obj.μ * (H : ℝ) * γ) * stationaryMoment obj noise N H γ p ≤
      C_num * γ ^ (p / 2 + 1)) :
    stationaryMoment obj noise N H γ p ≤
      (C_num / ((1 / 2 : ℝ) * obj.μ * (H : ℝ))) * γ ^ (p / 2) := by
  have hμ := obj.μ_pos
  have hne : (1 / 2 : ℝ) * obj.μ * (H : ℝ) ≠ 0 := by positivity
  refine le_of_mul_le_mul_left (habs.trans_eq ?_) (by positivity)
  rw [pow_succ']; field_simp [hne]

/-- Coarse stationary global second-moment bound $M_2 = \mathbb{E}[x^2] \le C_H \gamma$
(`\label{prop:anchor-inputs}` L2). -/
theorem coarse_global_second_moment_le (obj : SmoothObjective) (noise : BoundedNoiseLaw)
    {H : ℕ} (hH : 2 ≤ H) :
    ∃ C ≥ 0, ∀ ⦃N : ℕ⦄, 2 ≤ N → ∀ ⦃γ : ℝ⦄, 0 < γ → γ ≤ gammaCoarse obj H →
      stationaryMoment obj noise N H γ 2 ≤ C * γ := by
  have hH_pos : 0 < H := by omega
  have hH0 : (0 : ℝ) < H := Nat.cast_pos.mpr hH_pos
  have hμ : 0 < obj.μ := obj.μ_pos
  have hL : 0 < obj.L := obj.L_pos
  let C_num : ℝ := 2 * (H : ℝ) * noise.σ ^ 2 +
    3 * ((H : ℝ) ^ 2 * obj.L) ^ 2 * 33 * noise.Bε ^ 2 / (obj.μ * (H : ℝ) / 2)
  refine ⟨C_num / ((1 / 2 : ℝ) * obj.μ * (H : ℝ)), by dsimp only [C_num]; positivity, ?_⟩
  intro N hN γ hγ0 hγ
  have hN_pos : 0 < N := by omega
  have hγ1 : γ ≤ 1 := hγ.trans (gammaCoarse_le_one obj H)
  let ν := stationaryRoundLaw obj noise N H γ
  have hY_rem : ∫ q, ((phiMap obj H γ q.1.1 + zetaNoise γ q.2) ^ 2 - (phiMap obj H γ q.1.1) ^ 2)
      ∂ν ≤ (H : ℝ) * noise.σ ^ 2 * γ ^ 2 := by
    have hid : (fun q : ZeroSumState N × NoiseArray N H ↦
          (phiMap obj H γ q.1.1 + zetaNoise γ q.2) ^ 2 - (phiMap obj H γ q.1.1) ^ 2) =
        fun q ↦ 2 * (phiMap obj H γ q.1.1 * zetaNoise γ q.2) + (zetaNoise γ q.2) ^ 2 := by
      ext q; ring
    have hint1 : Integrable (fun q : ZeroSumState N × NoiseArray N H ↦
        2 * (phiMap obj H γ q.1.1 * zetaNoise γ q.2)) ν :=
      integrable_stationaryRoundLaw_of_continuous obj noise
        (continuous_const.mul (((continuous_phiMap obj H γ).comp
          (continuous_fst.comp continuous_fst)).mul ((continuous_zetaNoise γ).comp continuous_snd)))
    have hint2 : Integrable (fun q : ZeroSumState N × NoiseArray N H ↦
        (zetaNoise γ q.2) ^ 2) ν :=
      integrable_stationaryRoundLaw_of_continuous obj noise
        (((continuous_zetaNoise γ).comp continuous_snd).pow 2)
    rw [hid, integral_add hint1 hint2, integral_const_mul,
      integral_phiMap_mul_zetaNoise_stationaryRoundLaw, mul_zero, zero_add,
      integral_sq_zetaNoise_stationaryRoundLaw obj noise hN_pos H γ]
    exact (div_le_self (by positivity) (by exact_mod_cast hN_pos)).trans_eq (by ring)
  have habs := stationaryMoment_absorption_step obj noise hN hH hγ0 hγ (Or.inl rfl)
    (by positivity) hY_rem
  norm_num at habs
  have hγ3 := pow_le_pow_of_le_one hγ0.le hγ1 (show 2 ≤ 3 by decide)
  have hpos : 0 ≤ 3 * ((H : ℝ) ^ 2 * obj.L) ^ 2 * 33 * noise.Bε ^ 2 / (obj.μ * (H : ℝ) / 2) := by
    positivity
  simpa only [Nat.reduceDiv, pow_one] using finish_absorption_bound obj noise hH0 hγ0
    (habs.trans (by dsimp only [C_num]; linarith [mul_le_mul_of_nonneg_left hγ3 hpos]))

/-- Coarse stationary global fourth-moment bound $M_4 = \mathbb{E}[x^4] \le C_H \gamma^2$
(`\label{prop:anchor-inputs}` L2). -/
theorem coarse_global_fourth_moment_le (obj : SmoothObjective) (noise : BoundedNoiseLaw)
    {H : ℕ} (hH : 2 ≤ H) :
    ∃ C ≥ 0, ∀ ⦃N : ℕ⦄, 2 ≤ N → ∀ ⦃γ : ℝ⦄, 0 < γ → γ ≤ gammaCoarse obj H →
      stationaryMoment obj noise N H γ 4 ≤ C * γ ^ 2 := by
  obtain ⟨C₂, _, hC₂⟩ := coarse_global_second_moment_le obj noise hH
  have hH_pos : 0 < H := by omega
  have hH0 : (0 : ℝ) < H := Nat.cast_pos.mpr hH_pos
  have hμ : 0 < obj.μ := obj.μ_pos
  have hL : 0 < obj.L := obj.L_pos
  let B : ℝ := (H : ℝ) * noise.Bε
  have hB0 : 0 ≤ B := mul_nonneg hH0.le noise.Bε_nonneg
  let K₄ : ℝ := (6 * B ^ 2 + 2 * B ^ 3) * C₂ + 2 * B ^ 3 + B ^ 4
  let C_num : ℝ := 8 * K₄ +
    27 * ((H : ℝ) ^ 2 * obj.L) ^ 4 * 513 * noise.Bε ^ 4 / (obj.μ * (H : ℝ) / 2) ^ 3
  refine ⟨C_num / ((1 / 2 : ℝ) * obj.μ * (H : ℝ)), by dsimp only [C_num, K₄]; positivity, ?_⟩
  intro N hN γ hγ0 hγ
  have hN_pos : 0 < N := by omega
  have hγ1 : γ ≤ 1 := hγ.trans (gammaCoarse_le_one obj H)
  have hγHL12 : γ * (H : ℝ) * obj.L ≤ 1 / 12 := gamma_mul_H_L_le_twelfth obj hH_pos hγ
  let ν := stationaryRoundLaw obj noise N H γ
  have hY_rem : ∫ q, ((phiMap obj H γ q.1.1 + zetaNoise γ q.2) ^ 4 - (phiMap obj H γ q.1.1) ^ 4)
      ∂ν ≤ K₄ * γ ^ 3 := by
    let G₁ : ZeroSumState N × NoiseArray N H → ℝ := fun q ↦
      4 * ((phiMap obj H γ q.1.1) ^ 3 * zetaNoise γ q.2)
    let G₂ : ZeroSumState N × NoiseArray N H → ℝ := fun q ↦
      6 * (phiMap obj H γ q.1.1) ^ 2 * (zetaNoise γ q.2) ^ 2 +
        4 * phiMap obj H γ q.1.1 * (zetaNoise γ q.2) ^ 3 + (zetaNoise γ q.2) ^ 4
    let F₂ : ZeroSumState N × NoiseArray N H → ℝ := fun q ↦
      0 * q.1.1 ^ 4 + ((6 * B ^ 2 + 2 * B ^ 3) * γ ^ 2) * q.1.1 ^ 2 + (2 * B ^ 3 + B ^ 4) * γ ^ 4
    have hPhi_c : Continuous (fun q : ZeroSumState N × NoiseArray N H ↦ phiMap obj H γ q.1.1) :=
      (continuous_phiMap obj H γ).comp (continuous_fst.comp continuous_fst)
    have hZ_c : Continuous (fun q : ZeroSumState N × NoiseArray N H ↦ zetaNoise γ q.2) :=
      (continuous_zetaNoise γ).comp continuous_snd
    have hG₂_c : Continuous G₂ := (((continuous_const.mul (hPhi_c.pow 2)).mul (hZ_c.pow 2)).add
      ((continuous_const.mul hPhi_c).mul (hZ_c.pow 3))).add (hZ_c.pow 4)
    have hF₂_c : Continuous F₂ := ((continuous_const.mul ((continuous_fst.comp continuous_fst).pow
      4)).add (continuous_const.mul ((continuous_fst.comp continuous_fst).pow 2))).add
        continuous_const
    have hid : (fun q : ZeroSumState N × NoiseArray N H ↦
          (phiMap obj H γ q.1.1 + zetaNoise γ q.2) ^ 4 - (phiMap obj H γ q.1.1) ^ 4) =
        fun q ↦ G₁ q + G₂ q := by ext q; dsimp only [G₁, G₂]; ring
    have hG₁_int : Integrable G₁ ν := integrable_stationaryRoundLaw_of_continuous obj noise
      (continuous_const.mul ((hPhi_c.pow 3).mul hZ_c))
    have hG₂_int : Integrable G₂ ν := integrable_stationaryRoundLaw_of_continuous obj noise hG₂_c
    rw [hid, integral_add hG₁_int hG₂_int,
      show ∫ q, G₁ q ∂ν = 0 by
        dsimp only [G₁]
        rw [integral_const_mul, integral_phiMap_pow_mul_zetaNoise_eq_zero, mul_zero],
      zero_add]
    have hG₂_le : ∫ q, G₂ q ∂ν ≤
        ((6 * B ^ 2 + 2 * B ^ 3) * γ ^ 2) * stationaryMoment obj noise N H γ 2 +
          (2 * B ^ 3 + B ^ 4) * γ ^ 4 := by
      refine (integral_stationaryRoundLaw_le_of_bounded obj noise (γ := γ)
        hG₂_c hF₂_c ?_).trans_eq ?_
      · intro z ω hω
        have h22 := abs_phiMap_pow_mul_zetaNoise_pow_le obj noise hN_pos hH0 hγ0
          (hγHL12.trans (by norm_num)) (z := z) hω 2 2
        have h13 := abs_phiMap_pow_mul_zetaNoise_pow_le obj noise hN_pos hH0 hγ0
          (hγHL12.trans (by norm_num)) (z := z) hω 1 3
        have h04 := abs_phiMap_pow_mul_zetaNoise_pow_le obj noise hN_pos hH0 hγ0
          (hγHL12.trans (by norm_num)) (z := z) hω 0 4
        have ham := am_gm_abs_mul_gamma_cube z.1 γ
        have ht2 : 4 * (phiMap obj H γ z.1 * (zetaNoise γ ω) ^ 3) ≤
            2 * B ^ 3 * (z.1 ^ 2 * γ ^ 2 + γ ^ 4) := by
          have := mul_le_mul_of_nonneg_left h13 (by norm_num : (0 : ℝ) ≤ 4)
          have := mul_le_mul_of_nonneg_left ham (show 0 ≤ 2 * B ^ 3 by positivity)
          dsimp only [B] at *; simp only [pow_one] at h13; linarith
        dsimp only [G₂, F₂, B] at *; rw [sq_abs] at h22
        nlinarith [show |z.1| ^ 1 * (B * γ) ^ 3 = B ^ 3 * (|z.1| * γ ^ 3) by ring]
      · exact (integral_state_poly_stationaryRoundLaw obj noise N H γ 0 _ _).trans (by ring)
    have hM₂ := hC₂ hN hγ0 hγ
    have hγ4 := pow_le_pow_of_le_one hγ0.le hγ1 (show 3 ≤ 4 by decide)
    refine hG₂_le.trans ?_; dsimp only [K₄]
    nlinarith [mul_le_mul_of_nonneg_left hM₂
        (show 0 ≤ (6 * B ^ 2 + 2 * B ^ 3) * γ ^ 2 by positivity),
      mul_le_mul_of_nonneg_left hγ4 (show 0 ≤ 2 * B ^ 3 + B ^ 4 by positivity)]
  have habs := stationaryMoment_absorption_step obj noise hN hH hγ0 hγ (Or.inr (Or.inl rfl))
    (by dsimp only [K₄]; positivity) hY_rem
  norm_num at habs
  have hγ5 := pow_le_pow_of_le_one hγ0.le hγ1 (show 3 ≤ 5 by decide)
  have hpos : 0 ≤ 27 * ((H : ℝ) ^ 2 * obj.L) ^ 4 * 513 * noise.Bε ^ 4 /
      (obj.μ * (H : ℝ) / 2) ^ 3 := by positivity
  exact finish_absorption_bound obj noise hH0 hγ0
    (habs.trans (by dsimp only [C_num]; linarith [mul_le_mul_of_nonneg_left hγ5 hpos]))

/-- Coarse stationary global sixth-moment bound $M_6 = \mathbb{E}[x^6] \le C_H \gamma^3$
(`\label{prop:anchor-inputs}` L2). -/
theorem coarse_global_sixth_moment_le (obj : SmoothObjective) (noise : BoundedNoiseLaw)
    {H : ℕ} (hH : 2 ≤ H) :
    ∃ C ≥ 0, ∀ ⦃N : ℕ⦄, 2 ≤ N → ∀ ⦃γ : ℝ⦄, 0 < γ → γ ≤ gammaCoarse obj H →
      stationaryMoment obj noise N H γ 6 ≤ C * γ ^ 3 := by
  obtain ⟨C₂, _, hC₂⟩ := coarse_global_second_moment_le obj noise hH
  obtain ⟨C₄, _, hC₄⟩ := coarse_global_fourth_moment_le obj noise hH
  have hH_pos : 0 < H := by omega
  have hH0 : (0 : ℝ) < H := Nat.cast_pos.mpr hH_pos
  have hμ : 0 < obj.μ := obj.μ_pos
  have hL : 0 < obj.L := obj.L_pos
  let B : ℝ := (H : ℝ) * noise.Bε
  have hB0 : 0 ≤ B := mul_nonneg hH0.le noise.Bε_nonneg
  let K₆ : ℝ := (15 * B ^ 2 + 10 * B ^ 3) * C₄ +
    (10 * B ^ 3 + 15 * B ^ 4 + 3 * B ^ 5) * C₂ + 3 * B ^ 5 + B ^ 6
  let C_num : ℝ := 32 * K₆ +
    243 * ((H : ℝ) ^ 2 * obj.L) ^ 6 * 8193 * noise.Bε ^ 6 / (obj.μ * (H : ℝ) / 2) ^ 5
  refine ⟨C_num / ((1 / 2 : ℝ) * obj.μ * (H : ℝ)), by dsimp only [C_num, K₆]; positivity, ?_⟩
  intro N hN γ hγ0 hγ
  have hN_pos : 0 < N := by omega
  have hγ1 : γ ≤ 1 := hγ.trans (gammaCoarse_le_one obj H)
  have hγHL12 : γ * (H : ℝ) * obj.L ≤ 1 / 12 := gamma_mul_H_L_le_twelfth obj hH_pos hγ
  let ν := stationaryRoundLaw obj noise N H γ
  have hY_rem : ∫ q, ((phiMap obj H γ q.1.1 + zetaNoise γ q.2) ^ 6 - (phiMap obj H γ q.1.1) ^ 6)
      ∂ν ≤ K₆ * γ ^ 4 := by
    let G₁ : ZeroSumState N × NoiseArray N H → ℝ := fun q ↦
      6 * ((phiMap obj H γ q.1.1) ^ 5 * zetaNoise γ q.2)
    let G₂ : ZeroSumState N × NoiseArray N H → ℝ := fun q ↦
      15 * (phiMap obj H γ q.1.1) ^ 4 * (zetaNoise γ q.2) ^ 2 +
        20 * (phiMap obj H γ q.1.1) ^ 3 * (zetaNoise γ q.2) ^ 3 +
        15 * (phiMap obj H γ q.1.1) ^ 2 * (zetaNoise γ q.2) ^ 4 +
        6 * phiMap obj H γ q.1.1 * (zetaNoise γ q.2) ^ 5 + (zetaNoise γ q.2) ^ 6
    let F₂ : ZeroSumState N × NoiseArray N H → ℝ := fun q ↦
      ((15 * B ^ 2 + 10 * B ^ 3) * γ ^ 2) * q.1.1 ^ 4 +
        ((10 * B ^ 3 + 15 * B ^ 4 + 3 * B ^ 5) * γ ^ 4) * q.1.1 ^ 2 +
        (3 * B ^ 5 + B ^ 6) * γ ^ 6
    have hPhi_c : Continuous (fun q : ZeroSumState N × NoiseArray N H ↦ phiMap obj H γ q.1.1) :=
      (continuous_phiMap obj H γ).comp (continuous_fst.comp continuous_fst)
    have hZ_c : Continuous (fun q : ZeroSumState N × NoiseArray N H ↦ zetaNoise γ q.2) :=
      (continuous_zetaNoise γ).comp continuous_snd
    have hG₂_c : Continuous G₂ := (((((continuous_const.mul (hPhi_c.pow 4)).mul (hZ_c.pow 2)).add
      ((continuous_const.mul (hPhi_c.pow 3)).mul (hZ_c.pow 3))).add
      ((continuous_const.mul (hPhi_c.pow 2)).mul (hZ_c.pow 4))).add
      ((continuous_const.mul hPhi_c).mul (hZ_c.pow 5))).add (hZ_c.pow 6)
    have hF₂_c : Continuous F₂ := ((continuous_const.mul ((continuous_fst.comp continuous_fst).pow
      4)).add (continuous_const.mul ((continuous_fst.comp continuous_fst).pow 2))).add
        continuous_const
    have hid : (fun q : ZeroSumState N × NoiseArray N H ↦
          (phiMap obj H γ q.1.1 + zetaNoise γ q.2) ^ 6 - (phiMap obj H γ q.1.1) ^ 6) =
        fun q ↦ G₁ q + G₂ q := by ext q; dsimp only [G₁, G₂]; ring
    have hG₁_int : Integrable G₁ ν := integrable_stationaryRoundLaw_of_continuous obj noise
      (continuous_const.mul ((hPhi_c.pow 5).mul hZ_c))
    have hG₂_int : Integrable G₂ ν := integrable_stationaryRoundLaw_of_continuous obj noise hG₂_c
    rw [hid, integral_add hG₁_int hG₂_int,
      show ∫ q, G₁ q ∂ν = 0 by
        dsimp only [G₁]
        rw [integral_const_mul, integral_phiMap_pow_mul_zetaNoise_eq_zero, mul_zero],
      zero_add]
    have hG₂_le : ∫ q, G₂ q ∂ν ≤
        ((15 * B ^ 2 + 10 * B ^ 3) * γ ^ 2) * stationaryMoment obj noise N H γ 4 +
          ((10 * B ^ 3 + 15 * B ^ 4 + 3 * B ^ 5) * γ ^ 4) * stationaryMoment obj noise N H γ 2 +
          (3 * B ^ 5 + B ^ 6) * γ ^ 6 := by
      refine (integral_stationaryRoundLaw_le_of_bounded obj noise (γ := γ)
        hG₂_c hF₂_c ?_).trans_eq ?_
      · intro z ω hω
        have h42 := abs_phiMap_pow_mul_zetaNoise_pow_le obj noise hN_pos hH0 hγ0
          (hγHL12.trans (by norm_num)) (z := z) hω 4 2
        have h33 := abs_phiMap_pow_mul_zetaNoise_pow_le obj noise hN_pos hH0 hγ0
          (hγHL12.trans (by norm_num)) (z := z) hω 3 3
        have h24 := abs_phiMap_pow_mul_zetaNoise_pow_le obj noise hN_pos hH0 hγ0
          (hγHL12.trans (by norm_num)) (z := z) hω 2 4
        have h15 := abs_phiMap_pow_mul_zetaNoise_pow_le obj noise hN_pos hH0 hγ0
          (hγHL12.trans (by norm_num)) (z := z) hω 1 5
        have h06 := abs_phiMap_pow_mul_zetaNoise_pow_le obj noise hN_pos hH0 hγ0
          (hγHL12.trans (by norm_num)) (z := z) hω 0 6
        have ham3 : 2 * (|z.1| ^ 3 * γ ^ 3) ≤ z.1 ^ 4 * γ ^ 2 + z.1 ^ 2 * γ ^ 4 := by
          have hz3 : z.1 ^ 2 * |z.1| = |z.1| ^ 3 := by rw [← sq_abs z.1]; ring
          calc 2 * (|z.1| ^ 3 * γ ^ 3) = z.1 ^ 2 * (2 * (|z.1| * γ ^ 3)) := by
                rw [← hz3]; ring
            _ ≤ z.1 ^ 2 * (z.1 ^ 2 * γ ^ 2 + γ ^ 4) :=
                mul_le_mul_of_nonneg_left (am_gm_abs_mul_gamma_cube z.1 γ) (sq_nonneg z.1)
            _ = z.1 ^ 4 * γ ^ 2 + z.1 ^ 2 * γ ^ 4 := by ring
        have ham5 : 2 * (|z.1| * γ ^ 5) ≤ z.1 ^ 2 * γ ^ 4 + γ ^ 6 := by
          have := mul_le_mul_of_nonneg_right (am_gm_abs_mul_gamma_cube z.1 γ) (sq_nonneg γ)
          linarith
        dsimp only [G₂, F₂, B] at *
        rw [(by decide : Even 4).pow_abs z.1] at h42
        rw [sq_abs] at h24
        rw [pow_one] at h15
        rw [pow_zero, one_mul] at h06
        have ht42 : 15 * (phiMap obj H γ z.1) ^ 4 * (zetaNoise γ ω) ^ 2 ≤
            15 * B ^ 2 * γ ^ 2 * z.1 ^ 4 := by nlinarith
        have ht33 : 20 * (phiMap obj H γ z.1) ^ 3 * (zetaNoise γ ω) ^ 3 ≤
            10 * B ^ 3 * (z.1 ^ 4 * γ ^ 2 + z.1 ^ 2 * γ ^ 4) := by
          have h33' := mul_le_mul_of_nonneg_left h33 (by norm_num : (0 : ℝ) ≤ 20)
          have hmul := mul_le_mul_of_nonneg_left ham3 (show 0 ≤ 10 * B ^ 3 by positivity)
          linarith [show 20 * (|z.1| ^ 3 * (B * γ) ^ 3) =
            10 * B ^ 3 * (2 * (|z.1| ^ 3 * γ ^ 3)) by ring]
        have ht24 : 15 * (phiMap obj H γ z.1) ^ 2 * (zetaNoise γ ω) ^ 4 ≤
            15 * B ^ 4 * γ ^ 4 * z.1 ^ 2 := by nlinarith
        have ht15 : 6 * phiMap obj H γ z.1 * (zetaNoise γ ω) ^ 5 ≤
            3 * B ^ 5 * (z.1 ^ 2 * γ ^ 4 + γ ^ 6) := by
          have h15' := mul_le_mul_of_nonneg_left h15 (by norm_num : (0 : ℝ) ≤ 6)
          have hmul := mul_le_mul_of_nonneg_left ham5 (show 0 ≤ 3 * B ^ 5 by positivity)
          linarith [show 6 * (|z.1| * (B * γ) ^ 5) = 3 * B ^ 5 * (2 * (|z.1| * γ ^ 5)) by ring]
        have ht06 : (zetaNoise γ ω) ^ 6 ≤ B ^ 6 * γ ^ 6 := by
          nlinarith [h06, show (B * γ) ^ 6 = B ^ 6 * γ ^ 6 by ring]
        linarith
      · exact integral_state_poly_stationaryRoundLaw obj noise N H γ _ _ _
    have hM₄ := hC₄ hN hγ0 hγ
    have hM₂ := hC₂ hN hγ0 hγ
    have hγ5 := pow_le_pow_of_le_one hγ0.le hγ1 (show 4 ≤ 5 by decide)
    have hγ6 := pow_le_pow_of_le_one hγ0.le hγ1 (show 4 ≤ 6 by decide)
    have h4 : ((15 * B ^ 2 + 10 * B ^ 3) * γ ^ 2) * stationaryMoment obj noise N H γ 4 ≤
        (15 * B ^ 2 + 10 * B ^ 3) * C₄ * γ ^ 4 :=
      (mul_le_mul_of_nonneg_left hM₄ (by positivity)).trans_eq (by ring)
    have h2 : ((10 * B ^ 3 + 15 * B ^ 4 + 3 * B ^ 5) * γ ^ 4) *
          stationaryMoment obj noise N H γ 2 ≤
        (10 * B ^ 3 + 15 * B ^ 4 + 3 * B ^ 5) * C₂ * γ ^ 4 :=
      ((mul_le_mul_of_nonneg_left hM₂ (by positivity)).trans_eq (by ring)).trans
        (mul_le_mul_of_nonneg_left hγ5 (by positivity))
    have h0 : (3 * B ^ 5 + B ^ 6) * γ ^ 6 ≤ (3 * B ^ 5 + B ^ 6) * γ ^ 4 :=
      mul_le_mul_of_nonneg_left hγ6 (by positivity)
    exact hG₂_le.trans (by dsimp only [K₆]; linarith)
  have habs := stationaryMoment_absorption_step obj noise hN hH hγ0 hγ (Or.inr (Or.inr rfl))
    (by dsimp only [K₆]; positivity) hY_rem
  norm_num at habs
  have hγ7 := pow_le_pow_of_le_one hγ0.le hγ1 (show 4 ≤ 7 by decide)
  have hpos : 0 ≤ 243 * ((H : ℝ) ^ 2 * obj.L) ^ 6 * 8193 * noise.Bε ^ 6 /
      (obj.μ * (H : ℝ) / 2) ^ 5 := by positivity
  exact finish_absorption_bound obj noise hH0 hγ0
    (habs.trans (by dsimp only [C_num]; linarith [mul_le_mul_of_nonneg_left hγ7 hpos]))

end CoupledMomentBootstrap

end Papers.arxiv_2608_26765
