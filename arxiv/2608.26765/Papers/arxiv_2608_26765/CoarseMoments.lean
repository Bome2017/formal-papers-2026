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

public import Papers.arxiv_2608_26765.CoarseBootstrap

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Control Moment Expansion and Coarse Global and Local Moment Bounds

This module completes Appendix A `\label{prop:anchor-inputs}` (L2, L3) and Appendix C of
`arXiv:2608.26765v1` unconditionally under standard Lean axioms, with
uniform constants independent of $N$ and $\gamma$.

## Main declarations

* `control_sixth_moment_le`, `control_sixth_moment_exists_threshold`, `control_fourth_moment_le`,
  `control_second_moment_le`: uniform client-averaged 6th, 4th, and 2nd control moment bounds.
* `local_displacement_second_moment_le`: finite-step local displacement second-moment bound
  $\frac{1}{N}\sum_{c=1}^N \mathbb{E}[(\theta_{c,h} - x)^2] \le C_H \gamma^2$.
* `control_second_moment_expansion`: uniform restricted control second-moment expansion
  $Q_{\gamma,N,H} = \frac{\sigma^2}{H}(1 - \frac{1}{N}) + O_H(\gamma)$
  (`\label{lem:QH-uniform}`, `\label{prop:anchor-inputs}` L3).
* `coarse_local_second_moment_le`, `coarse_local_fourth_moment_le`,
  `coarse_local_sixth_moment_le`: uniform coarse local 2nd, 4th, and 6th moment bounds
  (`\label{prop:anchor-inputs}` L2).
* `trajDev_second_moment_le`, `stationaryMoment_two_le_smallScale`,
  `local_second_moment_le_smallScale`: trajectory-deviation second-moment bound
  and bivariate-scale $s_{\gamma,N} = \frac{\gamma}{N} + \gamma^2$ coarse global and local
  second-moment bounds.

## Source correspondence

* `appendix/A_scope_and_inputs.tex`: Proposition `\label{prop:anchor-inputs}` (L2, L3).
* `appendix/C_control_and_coarse_moments.tex`: Lemmas `\label{lem:control-sixth}`, and
  `\label{lem:G5a}`.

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

private lemma pow_le_pow_of_le_one {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) {a b : ℕ}
    (hab : a ≤ b) : γ ^ b ≤ γ ^ a := by
  calc γ ^ b = γ ^ a * γ ^ (b - a) := by rw [← pow_add, Nat.add_sub_of_le hab]
    _ ≤ γ ^ a * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hγ0 hγ1) (pow_nonneg hγ0 a)
    _ = γ ^ a := mul_one _

private lemma integral_add_pt {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    ∫ x, (f x + g x) ∂μ = (∫ x, f x ∂μ) + ∫ x, g x ∂μ :=
  integral_add hf hg

private lemma integral_add3_pt {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g h : α → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) (hh : Integrable h μ) :
    ∫ x, (f x + g x + h x) ∂μ = (∫ x, f x ∂μ) + (∫ x, g x ∂μ) + ∫ x, h x ∂μ :=
  (integral_add (hf.add hg) hh).trans (congrArg (· + ∫ x, h x ∂μ) (integral_add hf hg))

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

private lemma avg_sq_le_avg {m : ℕ} (v : Fin m → ℝ) :
    ((m : ℝ)⁻¹ * ∑ i : Fin m, v i) ^ 2 ≤ (m : ℝ)⁻¹ * ∑ i : Fin m, (v i) ^ 2 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hsum : ∑ _ : Fin m, (m : ℝ)⁻¹ = 1 := by
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hm0.ne']
    simpa only [Finset.mul_sum] using Real.pow_arith_mean_le_arith_mean_pow_of_even
      (s := (Finset.univ : Finset (Fin m))) (fun _ ↦ (m : ℝ)⁻¹) v
      (fun _ _ ↦ inv_nonneg.mpr hm0.le) hsum (by decide : Even 2)

private lemma sum_centered_sq_le_coarse {N : ℕ} (hN : 0 < N) (w : Fin N → ℝ) :
    (∑ c : Fin N, (w c - (N : ℝ)⁻¹ * ∑ c' : Fin N, w c') ^ 2) ≤ ∑ c : Fin N, (w c) ^ 2 := by
  set avg := (N : ℝ)⁻¹ * ∑ c : Fin N, w c
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hsum_w : ∑ c : Fin N, w c = (N : ℝ) * avg := by
    dsimp only [avg]; rw [mul_inv_cancel_left₀ hN0]
  have hexp :
      (∑ c : Fin N, (w c - avg) ^ 2) = (∑ c : Fin N, (w c) ^ 2) - (N : ℝ) * avg ^ 2 := by
    have h1 : ∀ c : Fin N, (w c - avg) ^ 2 = (w c) ^ 2 - 2 * avg * w c + avg ^ 2 :=
      fun _ ↦ by ring
    simp_rw [h1]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_fin, nsmul_eq_mul, hsum_w]
    ring
  linarith [show 0 ≤ (N : ℝ) * avg ^ 2 by positivity]

private lemma two_mul_le_eps_mul_sq {ε : ℝ} (hε : 0 < ε) (a b : ℝ) :
    2 * (a * b) ≤ ε * a ^ 2 + ε⁻¹ * b ^ 2 := by
  have hsq : 0 ≤ (ε * a - b) ^ 2 / ε := div_nonneg (sq_nonneg _) hε.le
  have hid : (ε * a - b) ^ 2 / ε = ε * a ^ 2 + ε⁻¹ * b ^ 2 - 2 * (a * b) := by
    field_simp [hε.ne']; ring
  linarith

end Helpers

section ControlMoments

/-- Uniform client-averaged sixth control moment bound
$\frac{1}{N}\sum_{c=1}^N \mathbb{E}|\xi_c|^6 \le C_{\xi,6,H}$ for
$0 < \gamma \le \gamma_{\mathrm{coarse}}(H)$. -/
theorem control_sixth_moment_le (obj : SmoothObjective) (noise : BoundedNoiseLaw)
    {H : ℕ} (hH : 2 ≤ H) :
    ∃ C ≥ 0, ∀ ⦃N : ℕ⦄, 2 ≤ N → ∀ ⦃γ : ℝ⦄, 0 < γ → γ ≤ gammaCoarse obj H →
      stationaryControlMoment obj noise N H γ 6 ≤ C := by
  obtain ⟨C₆, hC₆0, hC₆⟩ := coarse_global_sixth_moment_le obj noise hH
  have hH_pos : 0 < H := by omega
  refine ⟨coarseCtrlCoeff obj H 6 * C₆ + 2 ^ (2 * 6 + 1) * noise.Bε ^ 6,
    by have := coarseCtrlCoeff_pos obj hH_pos 6; positivity, ?_⟩
  intro N hN γ hγ0 hγ
  have hlin := stationaryControlMoment_le_linear_global obj noise hN hH hγ0 hγ (Or.inr (Or.inr rfl))
  have hγ9 : γ ^ 6 * (C₆ * γ ^ 3) ≤ C₆ :=
    (by ring : γ ^ 6 * (C₆ * γ ^ 3) = C₆ * γ ^ 9) ▸
      mul_le_of_le_one_right hC₆0 (pow_le_one₀ hγ0.le (hγ.trans (gammaCoarse_le_one obj H)))
  have hprod := mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left (hC₆ hN hγ0 hγ) (pow_nonneg hγ0.le 6)).trans hγ9)
    (coarseCtrlCoeff_pos obj hH_pos 6).le
  linarith

/-- Existential step-size threshold formulation of the uniform sixth control moment bound. -/
theorem control_sixth_moment_exists_threshold (obj : SmoothObjective) (noise : BoundedNoiseLaw)
    {H : ℕ} (hH : 2 ≤ H) :
    ∃ γ₀ > 0, ∃ C ≥ 0, ∀ ⦃N : ℕ⦄, 2 ≤ N → ∀ ⦃γ : ℝ⦄, 0 < γ → γ ≤ γ₀ →
      stationaryControlMoment obj noise N H γ 6 ≤ C :=
  ⟨gammaCoarse obj H, gammaCoarse_pos obj (by omega), control_sixth_moment_le obj noise hH⟩

private lemma control_moment_le_sixth (obj : SmoothObjective) (noise : BoundedNoiseLaw)
    {N H : ℕ} (hN : 0 < N) (γ : ℝ) {k : ℕ} (hk : k = 2 ∨ k = 4) :
    stationaryControlMoment obj noise N H γ k ≤ stationaryControlMoment obj noise N H γ 6 + 1 := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let π := stationaryLaw obj noise N H γ
  have hc_le : ∀ c : Fin N, ∫ z, |z.2.1 c| ^ k ∂π ≤ (∫ z, |z.2.1 c| ^ 6 ∂π) + 1 := fun c ↦ by
    have h6 := integrable_stationaryLaw_of_continuous obj noise (H := H)
      (((continuous_controlCoord c).abs).pow 6) (γ := γ)
    refine (integral_mono (integrable_stationaryLaw_of_continuous obj noise (H := H)
        (((continuous_controlCoord c).abs).pow k))
      (h6.add (integrable_const 1)) fun z ↦ ?_).trans_eq
      ((integral_add h6 (integrable_const 1)).trans (by simp [π]))
    change |z.2.1 c| ^ k ≤ |z.2.1 c| ^ 6 + 1
    rcases le_total |z.2.1 c| 1 with h | h
    · linarith [pow_le_one₀ (abs_nonneg _) h (n := k), pow_nonneg (abs_nonneg (z.2.1 c)) 6]
    · linarith [pow_le_pow_right₀ h (by rcases hk with rfl | rfl <;> omega : k ≤ 6)]
  rw [stationaryControlMoment_def, stationaryControlMoment_def]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ ↦ hc_le c)
    (inv_nonneg.mpr hN0.le)).trans_eq ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_add, mul_one,
    inv_mul_cancel₀ hN0.ne']

/-- Uniform client-averaged fourth control moment bound
$\frac{1}{N}\sum_{c=1}^N \mathbb{E}|\xi_c|^4 \le C_{\xi,4,H}$. -/
theorem control_fourth_moment_le (obj : SmoothObjective) (noise : BoundedNoiseLaw)
    {H : ℕ} (hH : 2 ≤ H) :
    ∃ C ≥ 0, ∀ ⦃N : ℕ⦄, 2 ≤ N → ∀ ⦃γ : ℝ⦄, 0 < γ → γ ≤ gammaCoarse obj H →
      stationaryControlMoment obj noise N H γ 4 ≤ C := by
  obtain ⟨C₆, _, hC₆⟩ := control_sixth_moment_le obj noise hH
  exact ⟨C₆ + 1, by positivity, fun N hN γ hγ0 hγ ↦ by
    linarith [control_moment_le_sixth obj noise (N := N) (H := H) (by omega) γ (Or.inr rfl),
      hC₆ hN hγ0 hγ]⟩

/-- Uniform client-averaged second control moment bound
$\frac{1}{N}\sum_{c=1}^N \mathbb{E}|\xi_c|^2 \le C_{\xi,2,H}$. -/
theorem control_second_moment_le (obj : SmoothObjective) (noise : BoundedNoiseLaw)
    {H : ℕ} (hH : 2 ≤ H) :
    ∃ C ≥ 0, ∀ ⦃N : ℕ⦄, 2 ≤ N → ∀ ⦃γ : ℝ⦄, 0 < γ → γ ≤ gammaCoarse obj H →
      stationaryControlMoment obj noise N H γ 2 ≤ C := by
  obtain ⟨C₆, _, hC₆⟩ := control_sixth_moment_le obj noise hH
  exact ⟨C₆ + 1, by positivity, fun N hN γ hγ0 hγ ↦ by
    linarith [control_moment_le_sixth obj noise (N := N) (H := H) (by omega) γ (Or.inl rfl),
      hC₆ hN hγ0 hγ]⟩

end ControlMoments

section LocalAndSmallScaleMoments

/-- Finite-step local displacement second-moment bound: for every $h \le H$,
$\frac{1}{N}\sum_{c=1}^N \mathbb{E}[(\theta_{c,h} - x)^2] \le C_H \gamma^2$. -/
theorem local_displacement_second_moment_le (obj : SmoothObjective) (noise : BoundedNoiseLaw)
    {H : ℕ} (hH : 2 ≤ H) :
    ∃ C ≥ 0, ∀ ⦃N : ℕ⦄, 2 ≤ N → ∀ ⦃γ : ℝ⦄, 0 < γ → γ ≤ gammaCoarse obj H →
      ∀ ⦃h : ℕ⦄, h ≤ H →
        (N : ℝ)⁻¹ * ∑ c : Fin N,
          ∫ p, (localIter obj γ p.1 p.2 c h - p.1.1) ^ 2
            ∂(stationaryRoundLaw obj noise N H γ) ≤ C * γ ^ 2 := by
  obtain ⟨C₂, hC₂0, hC₂⟩ := coarse_global_second_moment_le obj noise hH
  obtain ⟨Q₂, _, hQ₂⟩ := control_second_moment_le obj noise hH
  have hL : 0 < obj.L := obj.L_pos
  let C : ℝ := 3 * (H : ℝ) ^ 2 * (obj.L ^ 2 * C₂ + Q₂ + noise.Bε ^ 2)
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  intro N hN γ hγ0 hγ h hh
  have hN_pos : 0 < N := by omega
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  have hγL : γ * obj.L ≤ 1 :=
    gamma_mul_L_le_one obj (by omega) hγ0.le (hγ.trans (gammaCoarse_le_gammaStationary obj H))
  let ν := stationaryRoundLaw obj noise N H γ
  let A : ℝ := 3 * γ ^ 2 * (H : ℝ) ^ 2
  have hA0 : 0 ≤ A := by dsimp only [A]; positivity
  have hc_le : ∀ c : Fin N, ∫ p, (localIter obj γ p.1 p.2 c h - p.1.1) ^ 2 ∂ν ≤
      A * (obj.L ^ 2 * stationaryMoment obj noise N H γ 2 +
        (∫ z, |z.2.1 c| ^ 2 ∂(stationaryLaw obj noise N H γ)) + noise.Bε ^ 2) := fun c ↦ by
    let Fz : ZeroSumState N → ℝ := fun z ↦ A * (obj.L ^ 2 * z.1 ^ 2 + |z.2.1 c| ^ 2 + noise.Bε ^ 2)
    have hFz_cont : Continuous Fz := continuous_const.mul (((continuous_const.mul
      (continuous_fst.pow 2)).add (((continuous_controlCoord c).abs).pow 2)).add continuous_const)
    have hpt : ∀ z ω, (∀ i : Fin N × Fin H, |ω i| ≤ noise.Bε) →
        (localIter obj γ z ω c h - z.1) ^ 2 ≤ Fz z := fun z ω hω ↦ by
      have h1 := abs_localIter_sub_fst_le_of_bounded obj noise hγ0.le hγL z hω c hh
      calc (localIter obj γ z ω c h - z.1) ^ 2 = |localIter obj γ z ω c h - z.1| ^ 2 :=
            (sq_abs _).symm
        _ ≤ (γ * (H : ℝ) * (obj.L * |z.1| + |z.2.1 c| + noise.Bε)) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) h1 2
        _ = γ ^ 2 * (H : ℝ) ^ 2 * (obj.L * |z.1| + |z.2.1 c| + noise.Bε) ^ 2 := by ring
        _ ≤ γ ^ 2 * (H : ℝ) ^ 2 *
              (3 ^ (2 - 1) * ((obj.L * |z.1|) ^ 2 + |z.2.1 c| ^ 2 + noise.Bε ^ 2)) :=
            mul_le_mul_of_nonneg_left (add3_pow_le_three_pow (Or.inl rfl) _ _ _) (by positivity)
        _ = Fz z := by dsimp only [Fz, A]; rw [mul_pow, sq_abs]; norm_num; ring
    refine (integral_stationaryRoundLaw_le_of_bounded obj noise (γ := γ)
      (((continuous_localIter obj γ c h).sub (continuous_fst.comp continuous_fst)).pow 2)
      (hFz_cont.comp continuous_fst) hpt).trans_eq ?_
    change ∫ q : ZeroSumState N × NoiseArray N H, Fz q.1 ∂ν = _
    rw [integral_stationaryRoundLaw_fst obj noise hFz_cont]
    let π := stationaryLaw obj noise N H γ
    have hx_int : Integrable (fun z : ZeroSumState N ↦ obj.L ^ 2 * z.1 ^ 2) π :=
      integrable_stationaryLaw_of_continuous obj noise (continuous_const.mul (continuous_fst.pow 2))
    have hξ_int : Integrable (fun z : ZeroSumState N ↦ |z.2.1 c| ^ 2) π :=
      integrable_stationaryLaw_of_continuous obj noise (((continuous_controlCoord c).abs).pow 2)
    change ∫ z : ZeroSumState N, A * (obj.L ^ 2 * z.1 ^ 2 + |z.2.1 c| ^ 2 + noise.Bε ^ 2) ∂π = _
    rw [integral_const_mul, integral_add3_pt hx_int hξ_int (integrable_const (noise.Bε ^ 2)),
      integral_const_mul, integral_const]
    simp [stationaryMoment_def, π]
  have hsum : (N : ℝ)⁻¹ * ∑ c : Fin N, ∫ p, (localIter obj γ p.1 p.2 c h - p.1.1) ^ 2 ∂ν ≤
      A * (obj.L ^ 2 * stationaryMoment obj noise N H γ 2 +
        stationaryControlMoment obj noise N H γ 2 + noise.Bε ^ 2) := by
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ ↦ hc_le c)
      (inv_nonneg.mpr hN0.le)).trans_eq ?_
    rw [← Finset.mul_sum]; simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul]; rw [stationaryControlMoment_def]; field_simp [hN0.ne']
  have hM₂ : stationaryMoment obj noise N H γ 2 ≤ C₂ := by
    nlinarith [hC₂ hN hγ0 hγ, mul_le_mul_of_nonneg_left (hγ.trans (gammaCoarse_le_one obj H)) hC₂0]
  have hQ₂_le := hQ₂ hN hγ0 hγ
  have hinner : obj.L ^ 2 * stationaryMoment obj noise N H γ 2 +
      stationaryControlMoment obj noise N H γ 2 + noise.Bε ^ 2 ≤
      obj.L ^ 2 * C₂ + Q₂ + noise.Bε ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hM₂ (sq_nonneg obj.L)]
  exact hsum.trans ((mul_le_mul_of_nonneg_left hinner hA0).trans_eq (by dsimp only [A, C]; ring))

/-- Uniform restricted control second-moment expansion: for $N \ge 2$ and
$0 < \gamma \le \gamma_{\mathrm{coarse}}(H)$,
$|Q_{\gamma,N,H} - \frac{\sigma^2}{H}(1 - \frac{1}{N})| \le C_{Q,H} \gamma$ with $C_{Q,H}$
independent of $N$ and $\gamma$ (`\label{lem:QH-uniform}`,
`\label{prop:anchor-inputs}` L3). -/
theorem control_second_moment_expansion (obj : SmoothObjective) (noise : BoundedNoiseLaw)
    {H : ℕ} (hH : 2 ≤ H) :
    ∃ C ≥ 0, ∀ ⦃N : ℕ⦄, 2 ≤ N → ∀ ⦃γ : ℝ⦄, 0 < γ → γ ≤ gammaCoarse obj H →
      |stationaryControlMoment2 obj noise N H γ -
          noise.σ ^ 2 / (H : ℝ) * (1 - 1 / (N : ℝ))| ≤ C * γ := by
  obtain ⟨C_D, hCD0, hCD⟩ := local_displacement_second_moment_le obj noise hH
  have hH_pos : 0 < H := by omega
  have hH0 : (0 : ℝ) < H := Nat.cast_pos.mpr hH_pos
  have hL : 0 < obj.L := obj.L_pos
  let C : ℝ := 2 * obj.L ^ 2 * C_D + noise.σ ^ 2 / (H : ℝ)
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  intro N hN γ hγ0 hγ
  have hN_pos : 0 < N := by omega
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  have hγ_stat : γ ≤ gammaStationary obj H := hγ.trans (gammaCoarse_le_gammaStationary obj H)
  have hγ1 : γ ≤ 1 := hγ.trans (gammaCoarse_le_one obj H)
  let ν := stationaryRoundLaw obj noise N H γ
  let G : Fin N → ZeroSumState N → NoiseArray N H → ℝ := fun c z ω ↦
    (H : ℝ)⁻¹ * ∑ h : Fin H, (deriv obj.f (localIter obj γ z ω c h.1) - avgGrad obj γ z ω h.1)
  let E : Fin N → NoiseArray N H → ℝ := fun c ω ↦
    (H : ℝ)⁻¹ * ∑ h : Fin H, (ω (c, h) - avgNoise ω h)
  have hG_cont : ∀ c : Fin N, Continuous (fun q : ZeroSumState N × NoiseArray N H ↦ G c q.1 q.2) :=
    fun c ↦ continuous_const.mul (continuous_sum_finset Finset.univ fun h _ ↦
      (obj.continuous_deriv.comp (continuous_localIter obj γ c h.1)).sub
        ((continuous_const.mul (continuous_sum_finset Finset.univ fun c' _ ↦
          obj.continuous_deriv.comp (continuous_localIter obj γ c' h.1))).congr
          fun q ↦ (avgGrad_def obj γ q.1 q.2 h.1).symm))
  have hE_cont : ∀ c : Fin N, Continuous (E c) := fun c ↦
    continuous_const.mul (continuous_sum_finset Finset.univ fun h _ ↦
      (continuous_apply (c, h)).sub
        ((continuous_const.mul (continuous_sum_finset Finset.univ fun c' _ ↦
          continuous_apply (c', h))).congr fun ω ↦ (avgNoise_def ω h).symm))
  have hdis : ∀ (c : Fin N) (z : ZeroSumState N) (ω : NoiseArray N H),
      (nextControlVec obj γ z ω c) ^ 2 = (G c z ω + E c ω) ^ 2 := fun c z ω ↦ by
    rw [nextControlVec_eq_disagreement obj hN_pos hH_pos hγ0.ne' z ω c]
    dsimp only [G, E]; ring
  have hstat : stationaryControlMoment2 obj noise N H γ =
      (N : ℝ)⁻¹ * ∑ c : Fin N, ∫ q, (G c q.1 q.2 + E c q.2) ^ 2 ∂ν := by
    have hinv := integral_nextState_stationaryRoundLaw obj noise hN hH hγ0 hγ_stat
      (φ := fun z : ZeroSumState N ↦ (N : ℝ)⁻¹ * ∑ c : Fin N, (z.2.1 c) ^ 2)
      (continuous_const.mul (continuous_sum_finset Finset.univ fun c _ ↦
        (continuous_controlCoord c).pow 2))
    simp only [nextState_snd, nextControlSubspace_coe_apply] at hinv
    rw [stationaryControlMoment2_def, ← integral_finsetSum Finset.univ (fun c _ ↦
      integrable_stationaryLaw_of_continuous obj noise
        (g := fun z : ZeroSumState N ↦ (z.2.1 c) ^ 2) ((continuous_controlCoord c).pow 2)),
      ← integral_const_mul, ← hinv]
    simp_rw [integral_const_mul, integral_finsetSum Finset.univ (fun c _ ↦
      integrable_stationaryRoundLaw_of_continuous obj noise
        (G := fun q : ZeroSumState N × NoiseArray N H ↦ (nextControlVec obj γ q.1 q.2 c) ^ 2)
        ((continuous_nextControlVec obj γ c).pow 2)), hdis]
    rfl
  have hEc_var : ∀ c : Fin N, ∫ q, (E c q.2) ^ 2 ∂ν =
      noise.σ ^ 2 / (H : ℝ) * (1 - 1 / (N : ℝ)) := fun c ↦ by
    let α : Fin N × Fin H → ℝ := fun i ↦
      if i.1 = c then (H : ℝ)⁻¹ * (1 - (N : ℝ)⁻¹) else (H : ℝ)⁻¹ * (-(N : ℝ)⁻¹)
    have hE_lin : ∀ ω : NoiseArray N H, E c ω = ∑ i : Fin N × Fin H, α i * ω i := fun ω ↦ by
      dsimp only [E]
      simp_rw [avgNoise_def]
      rw [Finset.mul_sum, Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      have hterm : (H : ℝ)⁻¹ * (ω (c, h) - (N : ℝ)⁻¹ * ∑ c' : Fin N, ω (c', h)) =
          ∑ c' : Fin N, α (c', h) * ω (c', h) := by
        have hsplit : ∑ c' : Fin N, α (c', h) * ω (c', h) =
            ∑ c' : Fin N, ((if c' = c then (H : ℝ)⁻¹ * ω (c', h) else 0) -
              (H : ℝ)⁻¹ * (N : ℝ)⁻¹ * ω (c', h)) :=
          Finset.sum_congr rfl fun c' _ ↦ by
            by_cases hcc : c' = c <;> simp [α, hcc]; ring
        rw [hsplit, Finset.sum_sub_distrib]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum]
        ring
      exact hterm
    have hsum_sq : ∑ i : Fin N × Fin H, (α i) ^ 2 = (H : ℝ)⁻¹ * (1 - (N : ℝ)⁻¹) := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      have hrow : ∀ _h : Fin H, ∑ c' : Fin N, (α (c', _h)) ^ 2 =
          (H : ℝ)⁻¹ ^ 2 * (1 - (N : ℝ)⁻¹) := fun _h ↦ by
        have hterm : ∀ c' : Fin N, (α (c', _h)) ^ 2 =
            (H : ℝ)⁻¹ ^ 2 * ((N : ℝ)⁻¹ ^ 2 + if c' = c then 1 - 2 * (N : ℝ)⁻¹ else 0) := by
          intro c'; by_cases hcc : c' = c <;> simp [α, hcc] <;> ring
        simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_fin, nsmul_eq_mul]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        congr 1; field_simp [hN0.ne']; ring
      simp_rw [hrow, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      field_simp [hH0.ne', hN0.ne']
    rw [integral_stationaryRoundLaw_snd obj noise
      (g := fun ω : NoiseArray N H ↦ (E c ω) ^ 2) (γ := γ) ((hE_cont c).pow 2)]
    simp_rw [hE_lin]
    rw [integral_sq_linear_noiseProductLaw noise α, hsum_sq]
    field_simp [hH0.ne', hN0.ne']
  have hE_avg : (N : ℝ)⁻¹ * ∑ c : Fin N, ∫ q, (E c q.2) ^ 2 ∂ν =
      noise.σ ^ 2 / (H : ℝ) * (1 - 1 / (N : ℝ)) := by
    simp_rw [hEc_var, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, inv_mul_cancel_left₀ hN0.ne']
  have hG_avg : (N : ℝ)⁻¹ * ∑ c : Fin N, ∫ q, (G c q.1 q.2) ^ 2 ∂ν ≤
      obj.L ^ 2 * C_D * γ ^ 2 := by
    have hpt : ∀ q : ZeroSumState N × NoiseArray N H,
        (N : ℝ)⁻¹ * ∑ c : Fin N, (G c q.1 q.2) ^ 2 ≤
          obj.L ^ 2 * ((H : ℝ)⁻¹ * ∑ h : Fin H, (N : ℝ)⁻¹ * ∑ c : Fin N,
            (localIter obj γ q.1 q.2 c h.1 - q.1.1) ^ 2) := fun q ↦ by
      let u : Fin H → Fin N → ℝ := fun h c ↦
        deriv obj.f (localIter obj γ q.1 q.2 c h.1) - deriv obj.f q.1.1
      have hG_sq : ∀ c : Fin N, (G c q.1 q.2) ^ 2 ≤
          (H : ℝ)⁻¹ * ∑ h : Fin H, (u h c - (N : ℝ)⁻¹ * ∑ c' : Fin N, u h c') ^ 2 := fun c ↦ by
        have hid : G c q.1 q.2 =
            (H : ℝ)⁻¹ * ∑ h : Fin H, (u h c - (N : ℝ)⁻¹ * ∑ c' : Fin N, u h c') := by
          dsimp only [G, u]; congr 1
          refine Finset.sum_congr rfl fun h _ ↦ ?_
          rw [avgGrad_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
            nsmul_eq_mul, mul_sub, inv_mul_cancel_left₀ hN0.ne']
          ring
        exact hid ▸ avg_sq_le_avg _
      have hu_sq : ∀ h : Fin H, ∑ c : Fin N, (u h c) ^ 2 ≤
          ∑ c : Fin N, obj.L ^ 2 * (localIter obj γ q.1 q.2 c h.1 - q.1.1) ^ 2 := fun h ↦ by
        refine Finset.sum_le_sum fun c _ ↦ ?_
        calc (u h c) ^ 2 = |u h c| ^ 2 := (sq_abs _).symm
          _ ≤ (obj.L * |localIter obj γ q.1 q.2 c h.1 - q.1.1|) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) (obj.abs_deriv_sub_le _ _) 2
          _ = obj.L ^ 2 * (localIter obj γ q.1 q.2 c h.1 - q.1.1) ^ 2 := by rw [mul_pow, sq_abs]
      calc (N : ℝ)⁻¹ * ∑ c : Fin N, (G c q.1 q.2) ^ 2
          ≤ (N : ℝ)⁻¹ * ∑ c : Fin N,
              ((H : ℝ)⁻¹ * ∑ h : Fin H, (u h c - (N : ℝ)⁻¹ * ∑ c' : Fin N, u h c') ^ 2) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ ↦ hG_sq c) (inv_nonneg.mpr hN0.le)
        _ = (H : ℝ)⁻¹ * ∑ h : Fin H, (N : ℝ)⁻¹ *
              ∑ c : Fin N, (u h c - (N : ℝ)⁻¹ * ∑ c' : Fin N, u h c') ^ 2 := by
            rw [← Finset.mul_sum, Finset.sum_comm]
            simp_rw [← Finset.mul_sum, mul_left_comm]
        _ ≤ (H : ℝ)⁻¹ * ∑ h : Fin H, (N : ℝ)⁻¹ * ∑ c : Fin N, (u h c) ^ 2 :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun h _ ↦ mul_le_mul_of_nonneg_left
              (sum_centered_sq_le_coarse hN_pos (u h)) (inv_nonneg.mpr hN0.le))
              (inv_nonneg.mpr hH0.le)
        _ ≤ (H : ℝ)⁻¹ * ∑ h : Fin H, (N : ℝ)⁻¹ *
              ∑ c : Fin N, obj.L ^ 2 * (localIter obj γ q.1 q.2 c h.1 - q.1.1) ^ 2 :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun h _ ↦ mul_le_mul_of_nonneg_left
              (hu_sq h) (inv_nonneg.mpr hN0.le)) (inv_nonneg.mpr hH0.le)
        _ = obj.L ^ 2 * ((H : ℝ)⁻¹ * ∑ h : Fin H, (N : ℝ)⁻¹ * ∑ c : Fin N,
              (localIter obj γ q.1 q.2 c h.1 - q.1.1) ^ 2) := by
            simp_rw [← Finset.mul_sum]; ring
    have hint_L : Continuous (fun q : ZeroSumState N × NoiseArray N H ↦
        (N : ℝ)⁻¹ * ∑ c : Fin N, (G c q.1 q.2) ^ 2) :=
      continuous_const.mul (continuous_sum_finset Finset.univ fun c _ ↦ (hG_cont c).pow 2)
    have hint_R : Continuous (fun q : ZeroSumState N × NoiseArray N H ↦
        obj.L ^ 2 * ((H : ℝ)⁻¹ * ∑ h : Fin H, (N : ℝ)⁻¹ * ∑ c : Fin N,
          (localIter obj γ q.1 q.2 c h.1 - q.1.1) ^ 2)) :=
      continuous_const.mul (continuous_const.mul (continuous_sum_finset Finset.univ fun h _ ↦
        continuous_const.mul (continuous_sum_finset Finset.univ fun c _ ↦
          ((continuous_localIter obj γ c h.1).sub (continuous_fst.comp continuous_fst)).pow 2)))
    have hmono := integral_mono (integrable_stationaryRoundLaw_of_continuous obj noise (γ := γ)
        hint_L) (integrable_stationaryRoundLaw_of_continuous obj noise (γ := γ) hint_R) hpt
    have hlhs_eq : ∫ q, ((N : ℝ)⁻¹ * ∑ c : Fin N, (G c q.1 q.2) ^ 2) ∂ν =
        (N : ℝ)⁻¹ * ∑ c : Fin N, ∫ q, (G c q.1 q.2) ^ 2 ∂ν := by
      rw [integral_const_mul, integral_finsetSum Finset.univ fun c _ ↦
        integrable_stationaryRoundLaw_of_continuous obj noise
          (G := fun q : ZeroSumState N × NoiseArray N H ↦ (G c q.1 q.2) ^ 2)
          (γ := γ) ((hG_cont c).pow 2)]
    have hrhs_eq : ∫ q, (obj.L ^ 2 * ((H : ℝ)⁻¹ * ∑ h : Fin H, (N : ℝ)⁻¹ * ∑ c : Fin N,
          (localIter obj γ q.1 q.2 c h.1 - q.1.1) ^ 2)) ∂ν =
        obj.L ^ 2 * ((H : ℝ)⁻¹ * ∑ h : Fin H, (N : ℝ)⁻¹ * ∑ c : Fin N,
          ∫ q, (localIter obj γ q.1 q.2 c h.1 - q.1.1) ^ 2 ∂ν) := by
      rw [integral_const_mul, integral_const_mul, integral_finsetSum Finset.univ fun h : Fin H ↦
        fun _ ↦ integrable_stationaryRoundLaw_of_continuous obj noise
          (G := fun q : ZeroSumState N × NoiseArray N H ↦
            (N : ℝ)⁻¹ * ∑ c : Fin N, (localIter obj γ q.1 q.2 c h.1 - q.1.1) ^ 2) (γ := γ)
          (continuous_const.mul (continuous_sum_finset Finset.univ fun c _ ↦
            ((continuous_localIter obj γ c h.1).sub (continuous_fst.comp continuous_fst)).pow 2))]
      congr 2; refine Finset.sum_congr rfl fun h _ ↦ ?_
      rw [integral_const_mul, integral_finsetSum Finset.univ fun c _ ↦
        integrable_stationaryRoundLaw_of_continuous obj noise
          (G := fun q : ZeroSumState N × NoiseArray N H ↦
            (localIter obj γ q.1 q.2 c h.1 - q.1.1) ^ 2) (γ := γ)
          (((continuous_localIter obj γ c h.1).sub (continuous_fst.comp continuous_fst)).pow 2)]
    rw [hlhs_eq, hrhs_eq] at hmono
    refine hmono.trans ((mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (Finset.sum_le_sum
      fun h _ ↦ hCD hN hγ0 hγ h.2.le) (inv_nonneg.mpr hH0.le)).trans_eq (by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, inv_mul_cancel_left₀ hH0.ne']))
      (sq_nonneg obj.L)).trans_eq (by ring))
  have hstat_split : stationaryControlMoment2 obj noise N H γ -
      noise.σ ^ 2 / (H : ℝ) * (1 - 1 / (N : ℝ)) =
      (N : ℝ)⁻¹ * ∑ c : Fin N, ∫ q, (G c q.1 q.2) ^ 2 ∂ν +
        (N : ℝ)⁻¹ * ∑ c : Fin N, 2 * ∫ q, G c q.1 q.2 * E c q.2 ∂ν := by
    rw [hstat, ← hE_avg]
    have hsplit_c : ∀ c : Fin N, ∫ q, (G c q.1 q.2 + E c q.2) ^ 2 ∂ν =
        ∫ q, (G c q.1 q.2) ^ 2 ∂ν + 2 * ∫ q, G c q.1 q.2 * E c q.2 ∂ν +
          ∫ q, (E c q.2) ^ 2 ∂ν := fun c ↦ by
      have hg2 : Integrable (fun q : ZeroSumState N × NoiseArray N H ↦ (G c q.1 q.2) ^ 2) ν :=
        integrable_stationaryRoundLaw_of_continuous obj noise ((hG_cont c).pow 2)
      have hge : Integrable (fun q : ZeroSumState N × NoiseArray N H ↦
          2 * (G c q.1 q.2 * E c q.2)) ν :=
        integrable_stationaryRoundLaw_of_continuous obj noise
          (continuous_const.mul ((hG_cont c).mul ((hE_cont c).comp continuous_snd)))
      have he2 : Integrable (fun q : ZeroSumState N × NoiseArray N H ↦ (E c q.2) ^ 2) ν :=
        integrable_stationaryRoundLaw_of_continuous obj noise
          (((hE_cont c).comp continuous_snd).pow 2)
      rw [show (fun q : ZeroSumState N × NoiseArray N H ↦ (G c q.1 q.2 + E c q.2) ^ 2) =
          fun q ↦ (G c q.1 q.2) ^ 2 + 2 * (G c q.1 q.2 * E c q.2) + (E c q.2) ^ 2 by ext; ring]
      rw [integral_add3_pt hg2 hge he2, integral_const_mul]
    simp_rw [hsplit_c, Finset.sum_add_distrib, mul_add]
    ring
  have hcross_abs : |(N : ℝ)⁻¹ * ∑ c : Fin N, 2 * ∫ q, G c q.1 q.2 * E c q.2 ∂ν| ≤
      γ⁻¹ * ((N : ℝ)⁻¹ * ∑ c : Fin N, ∫ q, (G c q.1 q.2) ^ 2 ∂ν) +
        γ * ((N : ℝ)⁻¹ * ∑ c : Fin N, ∫ q, (E c q.2) ^ 2 ∂ν) := by
    have hc_abs : ∀ c : Fin N, |2 * ∫ q, G c q.1 q.2 * E c q.2 ∂ν| ≤
        γ⁻¹ * (∫ q, (G c q.1 q.2) ^ 2 ∂ν) + γ * (∫ q, (E c q.2) ^ 2 ∂ν) := fun c ↦ by
      have hg2 : Integrable (fun q : ZeroSumState N × NoiseArray N H ↦ (G c q.1 q.2) ^ 2) ν :=
        integrable_stationaryRoundLaw_of_continuous obj noise ((hG_cont c).pow 2)
      have he2 : Integrable (fun q : ZeroSumState N × NoiseArray N H ↦ (E c q.2) ^ 2) ν :=
        integrable_stationaryRoundLaw_of_continuous obj noise
          (((hE_cont c).comp continuous_snd).pow 2)
      have hge : Integrable (fun q : ZeroSumState N × NoiseArray N H ↦
          2 * (G c q.1 q.2 * E c q.2)) ν :=
        integrable_stationaryRoundLaw_of_continuous obj noise
          (continuous_const.mul ((hG_cont c).mul ((hE_cont c).comp continuous_snd)))
      have hrhs : Integrable (fun q : ZeroSumState N × NoiseArray N H ↦
          γ⁻¹ * (G c q.1 q.2) ^ 2 + γ * (E c q.2) ^ 2) ν :=
        (hg2.const_mul γ⁻¹).add (he2.const_mul γ)
      have hid : 2 * ∫ q, G c q.1 q.2 * E c q.2 ∂ν =
          ∫ q, 2 * (G c q.1 q.2 * E c q.2) ∂ν := (integral_const_mul _ _).symm
      rw [hid]
      refine abs_le.mpr ⟨neg_le.mp ?_, ?_⟩
      · have hneg : -(∫ q, 2 * (G c q.1 q.2 * E c q.2) ∂ν) =
            ∫ q, 2 * ((-G c q.1 q.2) * E c q.2) ∂ν := by
          rw [← integral_neg]; congr 1; ext q; ring
        have hge_neg : Integrable (fun q : ZeroSumState N × NoiseArray N H ↦
            2 * ((-G c q.1 q.2) * E c q.2)) ν :=
          integrable_stationaryRoundLaw_of_continuous obj noise
            (continuous_const.mul (((hG_cont c).neg).mul ((hE_cont c).comp continuous_snd)))
        rw [hneg]
        refine (integral_mono hge_neg hrhs fun q ↦ ?_).trans_eq ?_
        · have h := two_mul_le_eps_mul_sq (inv_pos.mpr hγ0) (-G c q.1 q.2) (E c q.2)
          rw [inv_inv, neg_sq] at h
          exact h
        · rw [integral_add (hg2.const_mul γ⁻¹) (he2.const_mul γ), integral_const_mul,
            integral_const_mul]
      · refine (integral_mono hge hrhs fun q ↦ ?_).trans_eq ?_
        · exact two_mul_le_eps_mul_sq (inv_pos.mpr hγ0) (G c q.1 q.2) (E c q.2) |> fun h ↦ by
            rwa [inv_inv] at h
        · rw [integral_add (hg2.const_mul γ⁻¹) (he2.const_mul γ), integral_const_mul,
            integral_const_mul]
    calc |(N : ℝ)⁻¹ * ∑ c : Fin N, 2 * ∫ q, G c q.1 q.2 * E c q.2 ∂ν|
        = (N : ℝ)⁻¹ * |∑ c : Fin N, 2 * ∫ q, G c q.1 q.2 * E c q.2 ∂ν| := by
          rw [abs_mul, abs_of_pos (inv_pos.mpr hN0)]
      _ ≤ (N : ℝ)⁻¹ * ∑ c : Fin N, |2 * ∫ q, G c q.1 q.2 * E c q.2 ∂ν| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hN0.le)
      _ ≤ (N : ℝ)⁻¹ * ∑ c : Fin N,
            (γ⁻¹ * (∫ q, (G c q.1 q.2) ^ 2 ∂ν) + γ * (∫ q, (E c q.2) ^ 2 ∂ν)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ ↦ hc_abs c) (inv_nonneg.mpr hN0.le)
      _ = _ := by
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]; ring
  have hG_nonneg : 0 ≤ (N : ℝ)⁻¹ * ∑ c : Fin N, ∫ q, (G c q.1 q.2) ^ 2 ∂ν :=
    mul_nonneg (inv_nonneg.mpr hN0.le)
      (Finset.sum_nonneg fun c _ ↦ integral_nonneg fun q ↦ sq_nonneg _)
  have hE_le : (N : ℝ)⁻¹ * ∑ c : Fin N, ∫ q, (E c q.2) ^ 2 ∂ν ≤ noise.σ ^ 2 / (H : ℝ) := by
    rw [hE_avg]
    exact mul_le_of_le_one_right (by positivity) (by linarith [show (0 : ℝ) ≤ 1 / N by positivity])
  have hG_mul1 : (1 + γ⁻¹) * ((N : ℝ)⁻¹ * ∑ c : Fin N, ∫ q, (G c q.1 q.2) ^ 2 ∂ν) ≤
      2 * obj.L ^ 2 * C_D * γ := by
    have h1 := mul_le_mul_of_nonneg_left hG_avg (by positivity : 0 ≤ 1 + γ⁻¹)
    have h2 : (1 + γ⁻¹) * (obj.L ^ 2 * C_D * γ ^ 2) =
        obj.L ^ 2 * C_D * γ ^ 2 + obj.L ^ 2 * C_D * γ := by
      field_simp [hγ0.ne']
    have hγ2_1 : γ ^ 2 ≤ γ := (pow_le_pow_of_le_one hγ0.le hγ1 (show 1 ≤ 2 by decide)).trans_eq
      (pow_one γ)
    have h3 : obj.L ^ 2 * C_D * γ ^ 2 ≤ obj.L ^ 2 * C_D * γ :=
      mul_le_mul_of_nonneg_left hγ2_1 (by positivity)
    linarith
  rw [hstat_split]
  calc |(N : ℝ)⁻¹ * ∑ c : Fin N, ∫ q, (G c q.1 q.2) ^ 2 ∂ν +
          (N : ℝ)⁻¹ * ∑ c : Fin N, 2 * ∫ q, G c q.1 q.2 * E c q.2 ∂ν|
      ≤ |(N : ℝ)⁻¹ * ∑ c : Fin N, ∫ q, (G c q.1 q.2) ^ 2 ∂ν| +
          |(N : ℝ)⁻¹ * ∑ c : Fin N, 2 * ∫ q, G c q.1 q.2 * E c q.2 ∂ν| := abs_add_le _ _
    _ ≤ (1 + γ⁻¹) * ((N : ℝ)⁻¹ * ∑ c : Fin N, ∫ q, (G c q.1 q.2) ^ 2 ∂ν) +
          γ * ((N : ℝ)⁻¹ * ∑ c : Fin N, ∫ q, (E c q.2) ^ 2 ∂ν) := by
        rw [abs_of_nonneg hG_nonneg]; linarith
    _ ≤ 2 * obj.L ^ 2 * C_D * γ + γ * (noise.σ ^ 2 / (H : ℝ)) :=
        add_le_add hG_mul1 (mul_le_mul_of_nonneg_left hE_le hγ0.le)
    _ = C * γ := by dsimp only [C]; ring

private lemma coarse_local_even_moment_le (obj : SmoothObjective) (noise : BoundedNoiseLaw)
    {H : ℕ} (hH : 2 ≤ H) {p : ℕ} (hp : p = 2 ∨ p = 4 ∨ p = 6) :
    ∃ C ≥ 0, ∀ ⦃N : ℕ⦄, 2 ≤ N → ∀ ⦃γ : ℝ⦄, 0 < γ → γ ≤ gammaCoarse obj H →
      ∀ ⦃h : ℕ⦄, h ≤ H →
        (N : ℝ)⁻¹ * ∑ c : Fin N, ∫ q, (localIter obj γ q.1 q.2 c h) ^ p
            ∂(stationaryRoundLaw obj noise N H γ) ≤ C * γ ^ (p / 2) := by
  have hM : ∃ C_M ≥ 0, ∀ ⦃N : ℕ⦄, 2 ≤ N → ∀ ⦃γ : ℝ⦄, 0 < γ → γ ≤ gammaCoarse obj H →
      stationaryMoment obj noise N H γ p ≤ C_M * γ ^ (p / 2) := by
    rcases hp with rfl | rfl | rfl
    · simpa only [Nat.reduceDiv, pow_one] using coarse_global_second_moment_le obj noise hH
    · exact coarse_global_fourth_moment_le obj noise hH
    · exact coarse_global_sixth_moment_le obj noise hH
  have hQ : ∃ C_Q ≥ 0, ∀ ⦃N : ℕ⦄, 2 ≤ N → ∀ ⦃γ : ℝ⦄, 0 < γ → γ ≤ gammaCoarse obj H →
      stationaryControlMoment obj noise N H γ p ≤ C_Q := by
    rcases hp with rfl | rfl | rfl
    · exact control_second_moment_le obj noise hH
    · exact control_fourth_moment_le obj noise hH
    · exact control_sixth_moment_le obj noise hH
  obtain ⟨C_M, _, hCM⟩ := hM
  obtain ⟨C_Q, hCQ0, hCQ⟩ := hQ
  have hL : 0 < obj.L := obj.L_pos
  let K₁ : ℝ := 2 ^ (p - 1) * (1 + 3 ^ (p - 1) * (H : ℝ) ^ p * obj.L ^ p)
  let K₂ : ℝ := 2 ^ (p - 1) * 3 ^ (p - 1) * (H : ℝ) ^ p
  have hK₁0 : 0 ≤ K₁ := by dsimp only [K₁]; positivity
  have hK₂0 : 0 ≤ K₂ := by dsimp only [K₂]; positivity
  let C : ℝ := K₁ * C_M + K₂ * (C_Q + noise.Bε ^ p)
  refine ⟨C, by dsimp only [C]; have := noise.Bε_nonneg; positivity, ?_⟩
  intro N hN γ hγ0 hγ h hh
  have hN_pos : 0 < N := by omega
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  have hγL : γ * obj.L ≤ 1 :=
    gamma_mul_L_le_one obj (by omega) hγ0.le (hγ.trans (gammaCoarse_le_gammaStationary obj H))
  have hγ1 : γ ≤ 1 := hγ.trans (gammaCoarse_le_one obj H)
  have hev : Even p := even_of_mem_246 hp
  let ν := stationaryRoundLaw obj noise N H γ
  have hc_le : ∀ c : Fin N, ∫ q, (localIter obj γ q.1 q.2 c h) ^ p ∂ν ≤
      K₁ * stationaryMoment obj noise N H γ p +
        K₂ * γ ^ p * ((∫ z, |z.2.1 c| ^ p ∂(stationaryLaw obj noise N H γ)) + noise.Bε ^ p) :=
    fun c ↦ by
    let Fz : ZeroSumState N → ℝ := fun z ↦
      K₁ * z.1 ^ p + K₂ * γ ^ p * (|z.2.1 c| ^ p + noise.Bε ^ p)
    have hFz_c : Continuous Fz := (continuous_const.mul (continuous_fst.pow p)).add
      (continuous_const.mul ((((continuous_controlCoord c).abs).pow p).add continuous_const))
    have hpt : ∀ z ω, (∀ i : Fin N × Fin H, |ω i| ≤ noise.Bε) →
        (localIter obj γ z ω c h) ^ p ≤ Fz z := fun z ω hω ↦ by
      have hpow_d : (localIter obj γ z ω c h - z.1) ^ p ≤
          3 ^ (p - 1) * (γ * (H : ℝ)) ^ p *
            (obj.L ^ p * z.1 ^ p + |z.2.1 c| ^ p + noise.Bε ^ p) := by
        calc (localIter obj γ z ω c h - z.1) ^ p = |localIter obj γ z ω c h - z.1| ^ p :=
              (hev.pow_abs _).symm
          _ ≤ (γ * (H : ℝ) * (obj.L * |z.1| + |z.2.1 c| + noise.Bε)) ^ p := pow_le_pow_left₀
              (abs_nonneg _) (abs_localIter_sub_fst_le_of_bounded obj noise hγ0.le hγL z hω c hh) p
          _ = (γ * (H : ℝ)) ^ p * (obj.L * |z.1| + |z.2.1 c| + noise.Bε) ^ p := mul_pow _ _ p
          _ ≤ (γ * (H : ℝ)) ^ p *
                (3 ^ (p - 1) * ((obj.L * |z.1|) ^ p + |z.2.1 c| ^ p + noise.Bε ^ p)) :=
              mul_le_mul_of_nonneg_left (add3_pow_le_three_pow hp _ _ _) (by positivity)
          _ = 3 ^ (p - 1) * (γ * (H : ℝ)) ^ p *
                (obj.L ^ p * z.1 ^ p + |z.2.1 c| ^ p + noise.Bε ^ p) := by
              rw [mul_pow obj.L |z.1|, hev.pow_abs z.1]; ring
      have hsp := add_pow_le_two_pow hp z.1 (localIter obj γ z ω c h - z.1)
      rw [add_sub_cancel] at hsp
      have hmul := mul_le_mul_of_nonneg_left (add_le_add_right hpow_d (z.1 ^ p))
        (show 0 ≤ (2 : ℝ) ^ (p - 1) by positivity)
      have h3 : (γ * (H : ℝ)) ^ p ≤ (H : ℝ) ^ p :=
        (mul_pow γ (H : ℝ) p).symm ▸ mul_le_of_le_one_left (pow_nonneg (Nat.cast_nonneg H) p)
          (pow_le_one₀ hγ0.le hγ1)
      have hterm1 : 2 ^ (p - 1) * 3 ^ (p - 1) * (γ * (H : ℝ)) ^ p * obj.L ^ p * z.1 ^ p ≤
          2 ^ (p - 1) * 3 ^ (p - 1) * (H : ℝ) ^ p * obj.L ^ p * z.1 ^ p :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h3 (by positivity)) (pow_nonneg hL.le p))
          (hev.pow_nonneg z.1)
      have hmid : (2 : ℝ) ^ (p - 1) * (z.1 ^ p + 3 ^ (p - 1) * (γ * (H : ℝ)) ^ p *
            (obj.L ^ p * z.1 ^ p + |z.2.1 c| ^ p + noise.Bε ^ p)) =
          2 ^ (p - 1) * z.1 ^ p + 2 ^ (p - 1) * 3 ^ (p - 1) * (γ * (H : ℝ)) ^ p * obj.L ^ p *
            z.1 ^ p + K₂ * γ ^ p * (|z.2.1 c| ^ p + noise.Bε ^ p) := by
        dsimp only [K₂]; rw [mul_pow γ (H : ℝ)]; ring
      have hfz : Fz z = 2 ^ (p - 1) * z.1 ^ p +
          2 ^ (p - 1) * 3 ^ (p - 1) * (H : ℝ) ^ p * obj.L ^ p * z.1 ^ p +
          K₂ * γ ^ p * (|z.2.1 c| ^ p + noise.Bε ^ p) := by dsimp only [Fz, K₁, K₂]; ring
      linarith
    refine (integral_stationaryRoundLaw_le_of_bounded obj noise (γ := γ)
      ((continuous_localIter obj γ c h).pow p) (hFz_c.comp continuous_fst) hpt).trans_eq ?_
    change ∫ q : ZeroSumState N × NoiseArray N H, Fz q.1 ∂ν = _
    rw [integral_stationaryRoundLaw_fst obj noise hFz_c]
    let π := stationaryLaw obj noise N H γ
    have hx_int : Integrable (fun z : ZeroSumState N ↦ K₁ * z.1 ^ p) π :=
      integrable_stationaryLaw_of_continuous obj noise (continuous_const.mul (continuous_fst.pow p))
    have hξ_int : Integrable (fun z : ZeroSumState N ↦ |z.2.1 c| ^ p) π :=
      integrable_stationaryLaw_of_continuous obj noise (((continuous_controlCoord c).abs).pow p)
    change ∫ z : ZeroSumState N,
      (K₁ * z.1 ^ p + K₂ * γ ^ p * (|z.2.1 c| ^ p + noise.Bε ^ p)) ∂π = _
    refine (integral_add hx_int
      ((hξ_int.add (integrable_const (noise.Bε ^ p))).const_mul (K₂ * γ ^ p))).trans ?_
    simp only [Pi.add_apply]
    rw [integral_const_mul, integral_const_mul, integral_add hξ_int (integrable_const _),
      integral_const]
    simp [stationaryMoment_def, π]
  have hsum : (N : ℝ)⁻¹ * ∑ c : Fin N, ∫ q, (localIter obj γ q.1 q.2 c h) ^ p ∂ν ≤
      K₁ * stationaryMoment obj noise N H γ p +
        K₂ * γ ^ p * (stationaryControlMoment obj noise N H γ p + noise.Bε ^ p) := by
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ ↦ hc_le c)
      (inv_nonneg.mpr hN0.le)).trans_eq ?_
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_fin, nsmul_eq_mul]
    rw [stationaryControlMoment_def]
    field_simp [hN0.ne']
  have hγp_le := pow_le_pow_of_le_one hγ0.le hγ1 (by rcases hp with rfl | rfl | rfl <;> decide :
    p / 2 ≤ p)
  have h1 : K₁ * stationaryMoment obj noise N H γ p ≤ K₁ * C_M * γ ^ (p / 2) :=
    (mul_le_mul_of_nonneg_left (hCM hN hγ0 hγ) hK₁0).trans_eq (by ring)
  have h2a := mul_le_mul_of_nonneg_left (add_le_add_left (hCQ hN hγ0 hγ) (noise.Bε ^ p))
    (mul_nonneg hK₂0 (pow_nonneg hγ0.le p))
  have h2b : K₂ * γ ^ p * (C_Q + noise.Bε ^ p) ≤ K₂ * (C_Q + noise.Bε ^ p) * γ ^ (p / 2) :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hγp_le hK₂0)
      (add_nonneg hCQ0 (pow_nonneg noise.Bε_nonneg p))).trans_eq (by ring)
  dsimp only [C]; linarith

/-- Coarse client-averaged local second-moment bound
$\frac{1}{N}\sum_{c=1}^N \mathbb{E}[\theta_{c,h}^2] \le C_H \gamma$
(`\label{prop:anchor-inputs}` L2). -/
theorem coarse_local_second_moment_le (obj : SmoothObjective) (noise : BoundedNoiseLaw)
    {H : ℕ} (hH : 2 ≤ H) :
    ∃ C ≥ 0, ∀ ⦃N : ℕ⦄, 2 ≤ N → ∀ ⦃γ : ℝ⦄, 0 < γ → γ ≤ gammaCoarse obj H →
      ∀ ⦃h : ℕ⦄, h ≤ H →
        (N : ℝ)⁻¹ * ∑ c : Fin N, ∫ p, (localIter obj γ p.1 p.2 c h) ^ 2
            ∂(stationaryRoundLaw obj noise N H γ) ≤ C * γ := by
  simpa using coarse_local_even_moment_le obj noise hH (Or.inl rfl)

/-- Coarse client-averaged local fourth-moment bound
$\frac{1}{N}\sum_{c=1}^N \mathbb{E}[\theta_{c,h}^4] \le C_H \gamma^2$
(`\label{prop:anchor-inputs}` L2). -/
theorem coarse_local_fourth_moment_le (obj : SmoothObjective) (noise : BoundedNoiseLaw)
    {H : ℕ} (hH : 2 ≤ H) :
    ∃ C ≥ 0, ∀ ⦃N : ℕ⦄, 2 ≤ N → ∀ ⦃γ : ℝ⦄, 0 < γ → γ ≤ gammaCoarse obj H →
      ∀ ⦃h : ℕ⦄, h ≤ H →
        (N : ℝ)⁻¹ * ∑ c : Fin N, ∫ p, (localIter obj γ p.1 p.2 c h) ^ 4
            ∂(stationaryRoundLaw obj noise N H γ) ≤ C * γ ^ 2 := by
  simpa using coarse_local_even_moment_le obj noise hH (Or.inr (Or.inl rfl))

/-- Coarse client-averaged local sixth-moment bound
$\frac{1}{N}\sum_{c=1}^N \mathbb{E}[\theta_{c,h}^6] \le C_H \gamma^3$
(`\label{prop:anchor-inputs}` L2). -/
theorem coarse_local_sixth_moment_le (obj : SmoothObjective) (noise : BoundedNoiseLaw)
    {H : ℕ} (hH : 2 ≤ H) :
    ∃ C ≥ 0, ∀ ⦃N : ℕ⦄, 2 ≤ N → ∀ ⦃γ : ℝ⦄, 0 < γ → γ ≤ gammaCoarse obj H →
      ∀ ⦃h : ℕ⦄, h ≤ H →
        (N : ℝ)⁻¹ * ∑ c : Fin N, ∫ p, (localIter obj γ p.1 p.2 c h) ^ 6
            ∂(stationaryRoundLaw obj noise N H γ) ≤ C * γ ^ 3 := by
  simpa using coarse_local_even_moment_le obj noise hH (Or.inr (Or.inr rfl))

/-- Trajectory-deviation second-moment bound $\mathbb{E}[\mathcal{T}^2] \le C_H \gamma^4$. -/
theorem trajDev_second_moment_le (obj : SmoothObjective) (noise : BoundedNoiseLaw)
    {H : ℕ} (hH : 2 ≤ H) :
    ∃ C ≥ 0, ∀ ⦃N : ℕ⦄, 2 ≤ N → ∀ ⦃γ : ℝ⦄, 0 < γ → γ ≤ gammaCoarse obj H →
      ∫ p, (trajDev obj γ p.1 p.2) ^ 2 ∂(stationaryRoundLaw obj noise N H γ) ≤ C * γ ^ 4 := by
  obtain ⟨C₂, hC₂0, hC₂⟩ := coarse_global_second_moment_le obj noise hH
  have hH_pos : 0 < H := by omega
  have hL : 0 < obj.L := obj.L_pos
  let C : ℝ := coarseTrajCoeff obj H 2 * C₂ + 3 * ((H : ℝ) ^ 2 * obj.L) ^ 2 * 33 * noise.Bε ^ 2
  refine ⟨C, by dsimp only [C]; have := coarseTrajCoeff_pos obj hH_pos 2; positivity, ?_⟩
  intro N hN γ hγ0 hγ
  have hT := trajDev_pow_moment_le obj noise hN hH hγ0 hγ (Or.inl rfl)
  norm_num at hT
  have hM₂_1 : stationaryMoment obj noise N H γ 2 ≤ C₂ := by
    nlinarith [hC₂ hN hγ0 hγ, mul_le_mul_of_nonneg_left (hγ.trans (gammaCoarse_le_one obj H)) hC₂0]
  have hprod := (mul_le_mul_of_nonneg_left hM₂_1
    (mul_nonneg (pow_nonneg hγ0.le 4) (coarseTrajCoeff_pos obj hH_pos 2).le)).trans_eq (by ring :
      γ ^ 4 * coarseTrajCoeff obj H 2 * C₂ = coarseTrajCoeff obj H 2 * C₂ * γ ^ 4)
  dsimp only [C]; linarith

/-- Coarse global second-moment bound at the bivariate scale $s_{\gamma,N} = \frac{\gamma}{N} +
\gamma^2$: $M_2 = \mathbb{E}[x^2] \le C_H s_{\gamma,N}$. -/
theorem stationaryMoment_two_le_smallScale (obj : SmoothObjective) (noise : BoundedNoiseLaw)
    {H : ℕ} (hH : 2 ≤ H) :
    ∃ C ≥ 0, ∀ ⦃N : ℕ⦄, 2 ≤ N → ∀ ⦃γ : ℝ⦄, 0 < γ → γ ≤ gammaCoarse obj H →
      stationaryMoment obj noise N H γ 2 ≤ C * smallScale γ N := by
  obtain ⟨C_T, hCT0, hCT⟩ := trajDev_second_moment_le obj noise hH
  have hH_pos : 0 < H := by omega
  have hH0 : (0 : ℝ) < H := Nat.cast_pos.mpr hH_pos
  have hμ : 0 < obj.μ := obj.μ_pos
  let C_num : ℝ := 2 * (H : ℝ) * noise.σ ^ 2 + (2 / (obj.μ * (H : ℝ)) + 2) * C_T
  refine ⟨C_num / ((1 / 2 : ℝ) * obj.μ * (H : ℝ)), by dsimp only [C_num]; positivity, ?_⟩
  intro N hN γ hγ0 hγ
  have hN_pos : 0 < N := by omega
  have hγ_stat : γ ≤ gammaStationary obj H := hγ.trans (gammaCoarse_le_gammaStationary obj H)
  have hγ1 : γ ≤ 1 := hγ.trans (gammaCoarse_le_one obj H)
  have hγHL12 : γ * (H : ℝ) * obj.L ≤ 1 / 12 := gamma_mul_H_L_le_twelfth obj hH_pos hγ
  let ν := stationaryRoundLaw obj noise N H γ
  have hstat : stationaryMoment obj noise N H γ 2 = ∫ q, (nextGlobal obj γ q.1 q.2) ^ 2 ∂ν := by
    have hinv := integral_nextState_stationaryRoundLaw obj noise hN hH hγ0 hγ_stat
      (φ := fun z ↦ z.1 ^ 2) (continuous_fst.pow 2)
    simp only [nextState_fst] at hinv; rw [stationaryMoment_def, ← hinv]
  have hPhi_c : Continuous (fun q : ZeroSumState N × NoiseArray N H ↦ phiMap obj H γ q.1.1) :=
    (continuous_phiMap obj H γ).comp (continuous_fst.comp continuous_fst)
  have hZ_c : Continuous (fun q : ZeroSumState N × NoiseArray N H ↦ zetaNoise γ q.2) :=
    (continuous_zetaNoise γ).comp continuous_snd
  have hpt : ∀ q : ZeroSumState N × NoiseArray N H, (nextGlobal obj γ q.1 q.2) ^ 2 ≤
      (1 - (1 / 2 : ℝ) * obj.μ * (H : ℝ) * γ) * q.1.1 ^ 2 + (1 + γ) * (zetaNoise γ q.2) ^ 2 +
        (1 + 2 / (obj.μ * (H : ℝ) * γ) + γ⁻¹) * (trajDev obj γ q.1 q.2) ^ 2 +
        2 * (phiMap obj H γ q.1.1 * zetaNoise γ q.2) := fun q ↦ by
    have hPhi_sq := sq_phiMap_le obj hγ0.le (hγHL12.trans (by norm_num)) q.1.1
    have hPhi_sq1 : (phiMap obj H γ q.1.1) ^ 2 ≤ q.1.1 ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
        (abs_phiMap_le_self obj hH0 hγ0 (hγHL12.trans (by norm_num)) q.1.1) 2
    have hy1 := two_mul_le_eps_mul_sq (show 0 < obj.μ * (H : ℝ) * γ / 2 by positivity)
      (phiMap obj H γ q.1.1) (trajDev obj γ q.1 q.2)
    rw [inv_div] at hy1
    have hleft := mul_le_mul_of_nonneg_left hPhi_sq1
      (show 0 ≤ obj.μ * (H : ℝ) * γ / 2 by positivity)
    have hy2 := two_mul_le_eps_mul_sq hγ0 (zetaNoise γ q.2) (trajDev obj γ q.1 q.2)
    rw [nextGlobal_eq_phi_add_zeta_add_trajDev obj hN_pos γ q.1 q.2]
    linarith [show (phiMap obj H γ q.1.1 + zetaNoise γ q.2 + trajDev obj γ q.1 q.2) ^ 2 =
      (phiMap obj H γ q.1.1) ^ 2 + (zetaNoise γ q.2) ^ 2 + (trajDev obj γ q.1 q.2) ^ 2 +
        2 * (phiMap obj H γ q.1.1 * zetaNoise γ q.2) +
        2 * (phiMap obj H γ q.1.1 * trajDev obj γ q.1 q.2) +
        2 * (zetaNoise γ q.2 * trajDev obj γ q.1 q.2) by ring,
      show (1 - (1 / 2 : ℝ) * obj.μ * (H : ℝ) * γ) * q.1.1 ^ 2 =
        (1 - obj.μ * (H : ℝ) * γ) * q.1.1 ^ 2 + obj.μ * (H : ℝ) * γ / 2 * q.1.1 ^ 2 by ring,
      show (1 + γ) * (zetaNoise γ q.2) ^ 2 =
        (zetaNoise γ q.2) ^ 2 + γ * (zetaNoise γ q.2) ^ 2 by ring,
      show (1 + 2 / (obj.μ * (H : ℝ) * γ) + γ⁻¹) * (trajDev obj γ q.1 q.2) ^ 2 =
        (trajDev obj γ q.1 q.2) ^ 2 + (2 / (obj.μ * (H : ℝ) * γ)) * (trajDev obj γ q.1 q.2) ^ 2 +
          γ⁻¹ * (trajDev obj γ q.1 q.2) ^ 2 by ring]
  have hx_i : Integrable (fun q : ZeroSumState N × NoiseArray N H ↦
      (1 - (1 / 2 : ℝ) * obj.μ * (H : ℝ) * γ) * q.1.1 ^ 2) ν :=
    integrable_stationaryRoundLaw_of_continuous obj noise
      (continuous_const.mul ((continuous_fst.comp continuous_fst).pow 2))
  have hz_i : Integrable (fun q : ZeroSumState N × NoiseArray N H ↦
      (1 + γ) * (zetaNoise γ q.2) ^ 2) ν :=
    integrable_stationaryRoundLaw_of_continuous obj noise (continuous_const.mul (hZ_c.pow 2))
  have ht_i : Integrable (fun q : ZeroSumState N × NoiseArray N H ↦
      (1 + 2 / (obj.μ * (H : ℝ) * γ) + γ⁻¹) * (trajDev obj γ q.1 q.2) ^ 2) ν :=
    integrable_stationaryRoundLaw_of_continuous obj noise
      (continuous_const.mul ((continuous_trajDev obj γ).pow 2))
  have hcross_i : Integrable (fun q : ZeroSumState N × NoiseArray N H ↦
      2 * (phiMap obj H γ q.1.1 * zetaNoise γ q.2)) ν :=
    integrable_stationaryRoundLaw_of_continuous obj noise (continuous_const.mul (hPhi_c.mul hZ_c))
  have h12 : Integrable (fun q : ZeroSumState N × NoiseArray N H ↦
      (1 - (1 / 2 : ℝ) * obj.μ * (H : ℝ) * γ) * q.1.1 ^ 2 +
        (1 + γ) * (zetaNoise γ q.2) ^ 2) ν := hx_i.add hz_i
  have h123 : Integrable (fun q : ZeroSumState N × NoiseArray N H ↦
      (1 - (1 / 2 : ℝ) * obj.μ * (H : ℝ) * γ) * q.1.1 ^ 2 +
        (1 + γ) * (zetaNoise γ q.2) ^ 2 +
        (1 + 2 / (obj.μ * (H : ℝ) * γ) + γ⁻¹) * (trajDev obj γ q.1 q.2) ^ 2) ν :=
    h12.add ht_i
  have h1234 : Integrable (fun q : ZeroSumState N × NoiseArray N H ↦
      (1 - (1 / 2 : ℝ) * obj.μ * (H : ℝ) * γ) * q.1.1 ^ 2 +
        (1 + γ) * (zetaNoise γ q.2) ^ 2 +
        (1 + 2 / (obj.μ * (H : ℝ) * γ) + γ⁻¹) * (trajDev obj γ q.1 q.2) ^ 2 +
        2 * (phiMap obj H γ q.1.1 * zetaNoise γ q.2)) ν := h123.add hcross_i
  have hlhs_i : Integrable (fun q : ZeroSumState N × NoiseArray N H ↦
      (nextGlobal obj γ q.1 q.2) ^ 2) ν :=
    integrable_stationaryRoundLaw_of_continuous obj noise
      (G := fun q : ZeroSumState N × NoiseArray N H ↦ (nextGlobal obj γ q.1 q.2) ^ 2)
      ((continuous_nextGlobal obj γ).pow 2)
  have hnext := (integral_mono hlhs_i h1234 hpt).trans_eq
    ((integral_add h123 hcross_i).trans (congrArg (· + _)
      ((integral_add h12 ht_i).trans (congrArg (· + _) (integral_add hx_i hz_i)))))
  have hfst : ∫ q, (1 - (1 / 2 : ℝ) * obj.μ * (H : ℝ) * γ) * q.1.1 ^ 2 ∂ν =
      (1 - (1 / 2 : ℝ) * obj.μ * (H : ℝ) * γ) * stationaryMoment obj noise N H γ 2 := by
    rw [integral_const_mul, integral_stationaryRoundLaw_fst obj noise
      (g := fun z : ZeroSumState N ↦ z.1 ^ 2) (continuous_fst.pow 2), stationaryMoment_def]
  have hZ : ∫ q, (1 + γ) * (zetaNoise γ q.2) ^ 2 ∂ν =
      (1 + γ) * (γ ^ 2 * (H : ℝ) * noise.σ ^ 2 / (N : ℝ)) := by
    rw [integral_const_mul, integral_sq_zetaNoise_stationaryRoundLaw obj noise hN_pos H γ]
  have hC : ∫ q, 2 * (phiMap obj H γ q.1.1 * zetaNoise γ q.2) ∂ν = 0 := by
    rw [integral_const_mul, integral_phiMap_mul_zetaNoise_stationaryRoundLaw, mul_zero]
  have hT_int : ∫ q, (1 + 2 / (obj.μ * (H : ℝ) * γ) + γ⁻¹) * (trajDev obj γ q.1 q.2) ^ 2 ∂ν ≤
      (1 + 2 / (obj.μ * (H : ℝ) * γ) + γ⁻¹) * (C_T * γ ^ 4) := by
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hCT hN hγ0 hγ) (by positivity)
  have h1pγ : (1 + γ) * (γ ^ 2 * (H : ℝ) * noise.σ ^ 2 / (N : ℝ)) ≤
      2 * (H : ℝ) * noise.σ ^ 2 * (γ ^ 2 / (N : ℝ)) :=
    (mul_le_mul_of_nonneg_right (show 1 + γ ≤ 2 by linarith) (by positivity)).trans_eq (by ring)
  have hT_sim : (1 + 2 / (obj.μ * (H : ℝ) * γ) + γ⁻¹) * (C_T * γ ^ 4) ≤
      (2 / (obj.μ * (H : ℝ)) + 2) * C_T * γ ^ 3 := by
    have hγ4_3 := pow_le_pow_of_le_one hγ0.le hγ1 (show 3 ≤ 4 by decide)
    have hden : obj.μ * (H : ℝ) ≠ 0 := by positivity
    have heq : (1 + 2 / (obj.μ * (H : ℝ) * γ) + γ⁻¹) * (C_T * γ ^ 4) =
        C_T * γ ^ 4 + (2 / (obj.μ * (H : ℝ)) + 1) * C_T * γ ^ 3 := by
      field_simp [hden, hγ0.ne']; ring
    linarith [mul_le_mul_of_nonneg_left hγ4_3 hCT0]
  have hγ2N : γ ^ 2 / (N : ℝ) ≤ γ * smallScale γ N := by
    rw [smallScale_def]; linarith [pow_nonneg hγ0.le 3, show γ ^ 2 / (N : ℝ) = γ * (γ / N) by ring]
  have hγ3 : γ ^ 3 ≤ γ * smallScale γ N := (by ring : γ ^ 3 = γ * γ ^ 2) ▸
    mul_le_mul_of_nonneg_left (gamma_sq_le_smallScale γ N hγ0.le) hγ0.le
  have hrhs : ((1 / 2 : ℝ) * obj.μ * (H : ℝ) * γ) * stationaryMoment obj noise N H γ 2 ≤
      C_num * (γ * smallScale γ N) := by
    dsimp only [C_num]
    nlinarith [mul_le_mul_of_nonneg_left hγ2N (show 0 ≤ 2 * (H : ℝ) * noise.σ ^ 2 by positivity),
      mul_le_mul_of_nonneg_left hγ3 (show 0 ≤ (2 / (obj.μ * (H : ℝ)) + 2) * C_T by positivity)]
  have hne : (1 / 2 : ℝ) * obj.μ * (H : ℝ) ≠ 0 := by positivity
  exact le_of_mul_le_mul_left (hrhs.trans_eq (by field_simp [hne])) (by positivity)

/-- Coarse client-averaged local second-moment bound at the bivariate scale
$s_{\gamma,N} = \frac{\gamma}{N} + \gamma^2$:
$\frac{1}{N}\sum_{c=1}^N \mathbb{E}[\theta_{c,h}^2] \le C_H s_{\gamma,N}$. -/
theorem local_second_moment_le_smallScale (obj : SmoothObjective) (noise : BoundedNoiseLaw)
    {H : ℕ} (hH : 2 ≤ H) :
    ∃ C ≥ 0, ∀ ⦃N : ℕ⦄, 2 ≤ N → ∀ ⦃γ : ℝ⦄, 0 < γ → γ ≤ gammaCoarse obj H →
      ∀ ⦃h : ℕ⦄, h ≤ H →
        (N : ℝ)⁻¹ * ∑ c : Fin N, ∫ p, (localIter obj γ p.1 p.2 c h) ^ 2
            ∂(stationaryRoundLaw obj noise N H γ) ≤ C * smallScale γ N := by
  obtain ⟨C_G, _, hCG⟩ := stationaryMoment_two_le_smallScale obj noise hH
  obtain ⟨C_D, hCD0, hCD⟩ := local_displacement_second_moment_le obj noise hH
  refine ⟨2 * C_G + 2 * C_D, by positivity, ?_⟩
  intro N hN γ hγ0 hγ h hh
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  let ν := stationaryRoundLaw obj noise N H γ
  have hc_le : ∀ c : Fin N, ∫ p, (localIter obj γ p.1 p.2 c h) ^ 2 ∂ν ≤
      2 * stationaryMoment obj noise N H γ 2 +
        2 * ∫ p, (localIter obj γ p.1 p.2 c h - p.1.1) ^ 2 ∂ν := fun c ↦ by
    have h1 := integrable_stationaryRoundLaw_of_continuous obj noise
      (G := fun p : ZeroSumState N × NoiseArray N H ↦ (2 : ℝ) * p.1.1 ^ 2) (γ := γ)
      (continuous_const.mul ((continuous_fst.comp continuous_fst).pow 2))
    have h2 := integrable_stationaryRoundLaw_of_continuous obj noise
      (G := fun p : ZeroSumState N × NoiseArray N H ↦
        (2 : ℝ) * (localIter obj γ p.1 p.2 c h - p.1.1) ^ 2)
      (γ := γ) (continuous_const.mul (((continuous_localIter obj γ c h).sub
        (continuous_fst.comp continuous_fst)).pow 2))
    have hmono := (integral_mono (integrable_stationaryRoundLaw_of_continuous obj noise
      ((continuous_localIter obj γ c h).pow 2)) (h1.add h2) fun p ↦ by
        simp only [Pi.add_apply, Pi.pow_apply]
        nlinarith [sq_nonneg (2 * p.1.1 - localIter obj γ p.1 p.2 c h)]).trans_eq
      (integral_add h1 h2)
    simp only [Pi.pow_apply] at hmono
    rw [integral_const_mul, integral_stationaryRoundLaw_fst obj noise
      (g := fun z : ZeroSumState N ↦ z.1 ^ 2) (continuous_fst.pow 2), ← stationaryMoment_def,
      integral_const_mul] at hmono
    exact hmono
  have hsum : (N : ℝ)⁻¹ * ∑ c : Fin N, ∫ p, (localIter obj γ p.1 p.2 c h) ^ 2 ∂ν ≤
      2 * stationaryMoment obj noise N H γ 2 +
        2 * ((N : ℝ)⁻¹ * ∑ c : Fin N, ∫ p, (localIter obj γ p.1 p.2 c h - p.1.1) ^ 2 ∂ν) := by
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ ↦ hc_le c)
      (inv_nonneg.mpr hN0.le)).trans_eq ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    field_simp [hN0.ne']
  have hM := hCG hN hγ0 hγ
  have hD := hCD hN hγ0 hγ hh
  have hgs := gamma_sq_le_smallScale γ N hγ0.le
  nlinarith [mul_le_mul_of_nonneg_left hgs hCD0]

end LocalAndSmallScaleMoments

end Papers.arxiv_2608_26765
