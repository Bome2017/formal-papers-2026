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

public import Papers.arxiv_2608_26765.MeanBootstrap

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Global Fourth and Signed Third Moments and Averaged Local Displacement

This module formalizes Appendix E.3 and E.4 (`appendix/E_mean_and_global_moments.tex` lines
182--333) and the averaged local displacement lemma (`appendix/F_sharp_second_moment.tex`
Lemma `\label{lem:avg-delta}`) of `arXiv:2608.26765v1` unconditionally under standard Lean axioms,
with uniform constants independent of $N$ and $\gamma$.

## Main declarations

* `stationaryMoment_four_le_fourthScale`: global fourth-moment bound
  $M_4 = \mathbb{E}[x^4] \le C_H v_{\gamma,N}$ proved via fixed-$\epsilon$ Young absorption from
  the sharpened $O_H(\gamma^7)$ fourth-moment bound on $\Delta$.
* `abs_stationaryMoment_three_le_fourthScale`, `abs_stationaryMoment_three_le_remScale`:
  global signed third-moment bounds $|M_3| = |\mathbb{E}[x^3]| \le C_H v_{\gamma,N} \le
  C_H r_{\gamma,N}$ without noise symmetry.
* `avgLocalDiff`, `avgLocalDiff_eq_unroll`, `avgLocalDiff_sq_moment_le`,
  `abs_integral_fst_sq_mul_avgLocalDiff_le`: client-averaged local displacement $\bar\delta_h$, its
  $O_H(\gamma^2 (s_{\gamma,N} + 1 / N))$ second-moment bound, and the uniform remainder-scale
  cross bound
  $|\mathbb{E}[x^2 \bar\delta_h]| \le C_H r_{\gamma,N}$.

## Source correspondence

* `appendix/E_mean_and_global_moments.tex`: Lemmas `\label{lem:M4}` (Appendix E.3) and
  `\label{lem:M3}` (Appendix E.4).
* `appendix/F_sharp_second_moment.tex`: Lemma `\label{lem:avg-delta}`.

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

private lemma pow_le_pow_of_le_one {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) {a b : ℕ}
    (hab : a ≤ b) : γ ^ b ≤ γ ^ a := by
  calc γ ^ b = γ ^ a * γ ^ (b - a) := by rw [← pow_add, Nat.add_sub_of_le hab]
    _ ≤ γ ^ a * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hγ0 hγ1) (pow_nonneg hγ0 a)
    _ = γ ^ a := mul_one _

private lemma gamma_pow_four_le_gamma_fourthScale {γ : ℝ} (hγ0 : 0 ≤ γ) (N : ℕ) :
    γ ^ 4 ≤ γ * fourthScale γ N := by
  rw [fourthScale_def]
  have hrhs : γ * (γ ^ 2 / (N : ℝ) ^ 2 + γ ^ 3) = γ ^ 3 / (N : ℝ) ^ 2 + γ ^ 4 := by ring
  linarith [show 0 ≤ γ ^ 3 / (N : ℝ) ^ 2 by positivity]

private lemma young_cube_one {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    4 * (u ^ 3 * v) ≤ 3 * u ^ 4 + v ^ 4 := by
  have hfac : 0 ≤ (u - v) ^ 2 * (3 * u ^ 2 + 2 * u * v + v ^ 2) :=
    mul_nonneg (sq_nonneg _) (by positivity)
  linarith

private lemma young_3_1 {t : ℝ} (ht : 0 < t) (y d : ℝ) :
    4 * |y ^ 3 * d| ≤ 3 * t * y ^ 4 + t⁻¹ ^ 3 * d ^ 4 := by
  have h := young_cube_one (mul_nonneg ht.le (abs_nonneg y)) (abs_nonneg d)
  have h3 : 0 < t ^ 3 := pow_pos ht 3
  have hy4 : |y| ^ 4 = y ^ 4 := (by decide : Even 4).pow_abs y
  have hd4 : |d| ^ 4 = d ^ 4 := (by decide : Even 4).pow_abs d
  have hid : 4 * ((t * |y|) ^ 3 * |d|) = t ^ 3 * (4 * |y ^ 3 * d|) := by
    rw [abs_mul, abs_pow]
    ring
  have hrhs : 3 * (t * |y|) ^ 4 + |d| ^ 4 =
      t ^ 3 * (3 * t * y ^ 4 + t⁻¹ ^ 3 * d ^ 4) := by
    rw [mul_pow, hy4, hd4]
    field_simp [ht.ne']
  rw [hid, hrhs] at h
  exact le_of_mul_le_mul_left h h3

private lemma young_2_2 {t : ℝ} (ht : 0 < t) (y d : ℝ) :
    6 * (y ^ 2 * d ^ 2) ≤ 3 * t * y ^ 4 + 3 * t⁻¹ * d ^ 4 := by
  have hsq : 0 ≤ (t * y ^ 2 - d ^ 2) ^ 2 := sq_nonneg _
  have hmul : 6 * t * (y ^ 2 * d ^ 2) ≤ 3 * t ^ 2 * y ^ 4 + 3 * d ^ 4 := by linarith
  have hrhs : 3 * t ^ 2 * y ^ 4 + 3 * d ^ 4 = t * (3 * t * y ^ 4 + 3 * t⁻¹ * d ^ 4) := by
    field_simp [ht.ne']
  rw [show 6 * t * (y ^ 2 * d ^ 2) = t * (6 * (y ^ 2 * d ^ 2)) by ring, hrhs] at hmul
  exact le_of_mul_le_mul_left hmul ht

private lemma young_1_3 {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (y d : ℝ) :
    4 * |y * d ^ 3| ≤ t * y ^ 4 + 3 * t⁻¹ * d ^ 4 := by
  have h := young_cube_one (abs_nonneg d) (mul_nonneg ht.le (abs_nonneg y))
  have hy4 : |y| ^ 4 = y ^ 4 := (by decide : Even 4).pow_abs y
  have hd4 : |d| ^ 4 = d ^ 4 := (by decide : Even 4).pow_abs d
  have hid : 4 * (|d| ^ 3 * (t * |y|)) = t * (4 * |y * d ^ 3|) := by
    rw [abs_mul, abs_pow]
    ring
  have hrhs : 3 * |d| ^ 4 + (t * |y|) ^ 4 = t * (t ^ 3 * y ^ 4 + 3 * t⁻¹ * d ^ 4) := by
    rw [mul_pow, hy4, hd4]
    field_simp [ht.ne']
    ring
  rw [hid, hrhs] at h
  have h1 := le_of_mul_le_mul_left h ht
  have ht3 : t ^ 3 ≤ t :=
    (pow_le_pow_of_le_one ht.le ht1 (by decide : 1 ≤ 3)).trans_eq (pow_one t)
  linarith [mul_le_mul_of_nonneg_right ht3 (by positivity : 0 ≤ y ^ 4)]

private lemma roundLinearFactor_nonneg (obj : SmoothObjective) {H : ℕ} (hH : 1 ≤ H)
    {γ : ℝ} (hγ : γ ≤ gammaStationary obj H) :
    0 ≤ roundLinearFactor obj H γ := by
  rw [roundLinearFactor_def]
  exact pow_nonneg (linearFactor_nonneg obj hH hγ) H

private lemma roundLinearFactor_le_one (obj : SmoothObjective) (H : ℕ) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hH : 1 ≤ H) (hγ : γ ≤ gammaStationary obj H) :
    roundLinearFactor obj H γ ≤ 1 := by
  rw [roundLinearFactor_def]
  exact pow_le_one₀ (linearFactor_nonneg obj hH hγ) (linearFactor_le_one obj hγ0)

private lemma one_sub_roundLinearFactor_pow_ge (obj : SmoothObjective) {H k : ℕ}
    (hH : 1 ≤ H) (hk : 1 ≤ k) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ : γ ≤ gammaStationary obj H) :
    obj.a * γ ≤ 1 - (roundLinearFactor obj H γ) ^ k := by
  rw [roundLinearFactor_def, ← pow_mul]
  have hlam0 : 0 ≤ linearFactor obj γ := linearFactor_nonneg obj hH hγ
  have hHk : 0 < H * k := Nat.mul_pos (by omega) (by omega)
  have h1 := one_le_geomSeriesSum hlam0 hHk
  have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg obj.a_pos.le hγ0)
  rw [mul_one] at h2
  refine h2.trans_eq ?_
  rw [show obj.a * γ = 1 - linearFactor obj γ by rw [linearFactor_def]; ring]
  exact one_sub_mul_geomSeriesSum _ _

private lemma integral_fst_mul_noise_eq (obj : SmoothObjective) (noise : BoundedNoiseLaw)
    {N H : ℕ} (γ : ℝ) {g₁ : ZeroSumState N → ℝ} {g₂ : NoiseArray N H → ℝ}
    (hg₁ : Continuous g₁) (hg₂ : Continuous g₂) :
    ∫ p, g₁ p.1 * g₂ p.2 ∂(stationaryRoundLaw obj noise N H γ) =
      (∫ z, g₁ z ∂(stationaryLaw obj noise N H γ)) *
        (∫ ω, g₂ ω ∂(noiseProductLaw N H noise)) := by
  have hcont : Continuous (fun p : ZeroSumState N × NoiseArray N H ↦ g₁ p.1 * g₂ p.2) :=
    (hg₁.comp continuous_fst).mul (hg₂.comp continuous_snd)
  rw [integral_stationaryRoundLaw_fubini obj noise hcont]
  simp_rw [integral_const_mul, integral_mul_const]

private lemma integral_fst_pow_mul_roundLinearNoise_pow (obj : SmoothObjective)
    (noise : BoundedNoiseLaw) (N H : ℕ) (γ : ℝ) (k m : ℕ) :
    ∫ p, p.1.1 ^ k * (roundLinearNoise obj γ p.2) ^ m
        ∂(stationaryRoundLaw obj noise N H γ) =
      stationaryMoment obj noise N H γ k *
        ∫ p, (roundLinearNoise obj γ p.2) ^ m ∂(stationaryRoundLaw obj noise N H γ) := by
  rw [integral_fst_mul_noise_eq obj noise γ
      (g₁ := fun z : ZeroSumState N ↦ z.1 ^ k) (g₂ := fun ω ↦ (roundLinearNoise obj γ ω) ^ m)
      (continuous_fst.pow k) ((continuous_roundLinearNoise obj γ).pow m),
    ← stationaryMoment_def,
    ← integral_stationaryRoundLaw_snd obj noise
      (g := fun ω ↦ (roundLinearNoise obj (N := N) (H := H) γ ω) ^ m)
      ((continuous_roundLinearNoise obj γ).pow m)]

private lemma integral_sq_roundLinearNoise_le (obj : SmoothObjective) (noise : BoundedNoiseLaw)
    {N H : ℕ} (hN : 0 < N) (hH : 1 ≤ H) {γ : ℝ} (hγ0 : 0 ≤ γ)
    (hγ : γ ≤ gammaStationary obj H) :
    ∫ p, (roundLinearNoise obj γ p.2) ^ 2 ∂(stationaryRoundLaw obj noise N H γ) ≤
      (H : ℝ) * noise.σ ^ 2 * (γ ^ 2 / (N : ℝ)) := by
  rw [integral_sq_roundLinearNoise obj noise hN H γ]
  have hlam0 : 0 ≤ linearFactor obj γ := linearFactor_nonneg obj hH hγ
  have hlam1 : linearFactor obj γ ≤ 1 := linearFactor_le_one obj hγ0
  have hsum : ∑ k : Fin H, (linearFactor obj γ) ^ (2 * k.1) ≤ (H : ℝ) := by
    calc ∑ k : Fin H, (linearFactor obj γ) ^ (2 * k.1)
        ≤ ∑ _k : Fin H, (1 : ℝ) :=
          Finset.sum_le_sum fun k _ ↦ pow_le_one₀ hlam0 hlam1
      _ = (H : ℝ) := by simp
  refine (mul_le_mul_of_nonneg_left hsum (by have := noise.σ_nonneg; positivity)).trans_eq ?_
  ring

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

private lemma sq_add_mul_sq_add_le (ρ x η θ : ℝ) (hρ : ρ ^ 2 ≤ 1) :
    (ρ * x + η) ^ 2 * θ ^ 2 ≤ 8 * x ^ 4 + 4 * η ^ 4 + 4 * (θ - x) ^ 4 := by
  have hy2 : (ρ * x + η) ^ 2 ≤ 2 * x ^ 2 + 2 * η ^ 2 := by
    have h1 : (ρ * x + η) ^ 2 ≤ 2 * (ρ * x) ^ 2 + 2 * η ^ 2 := by
      nlinarith [sq_nonneg (ρ * x - η)]
    have hρ2 : (ρ * x) ^ 2 ≤ x ^ 2 := by
      rw [mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg x) hρ
    linarith
  have hθ2 : θ ^ 2 ≤ 2 * x ^ 2 + 2 * (θ - x) ^ 2 := by
    nlinarith [sq_nonneg (2 * x - θ)]
  have hmul := mul_le_mul hy2 hθ2 (sq_nonneg θ) (by positivity)
  nlinarith [sq_nonneg (x ^ 2 - (θ - x) ^ 2), sq_nonneg (η ^ 2 - x ^ 2),
    sq_nonneg (η ^ 2 - (θ - x) ^ 2)]

private lemma continuous_avgGrad (obj : SmoothObjective) {N H : ℕ} (γ : ℝ) (l : ℕ) :
    Continuous (fun p : ZeroSumState N × NoiseArray N H ↦ avgGrad obj γ p.1 p.2 l) := by
  simp_rw [avgGrad_def]
  exact continuous_const.mul (continuous_sum_finset Finset.univ fun c _ ↦
    obj.continuous_deriv.comp (continuous_localIter obj γ c l))

private lemma abs_mul_sq_le_cube_young {γ : ℝ} (hγ0 : 0 < γ) (y d : ℝ) :
    |y * d ^ 2| ≤ (1 / 2 : ℝ) * (γ ^ 3 * y ^ 2 + γ⁻¹ ^ 3 * d ^ 4) := by
  have hsq : 0 ≤ (γ ^ 3 * |y| - d ^ 2) ^ 2 := sq_nonneg _
  have hmul : 2 * γ ^ 3 * (|y| * d ^ 2) ≤ γ ^ 6 * y ^ 2 + d ^ 4 := by
    rw [← sq_abs y]
    linarith
  have hfac : γ ^ 6 * y ^ 2 + d ^ 4 = γ ^ 3 * (γ ^ 3 * y ^ 2 + γ⁻¹ ^ 3 * d ^ 4) := by
    field_simp [hγ0.ne']
  rw [show 2 * γ ^ 3 * (|y| * d ^ 2) = γ ^ 3 * (2 * (|y| * d ^ 2)) by ring, hfac] at hmul
  have hdiv := le_of_mul_le_mul_left hmul (pow_pos hγ0 3)
  rw [abs_mul, abs_of_nonneg (sq_nonneg d)]
  linarith

private lemma abs_cube_le_sixth_young {γ : ℝ} (hγ0 : 0 < γ) (d : ℝ) :
    |d ^ 3| ≤ (1 / 2 : ℝ) * (γ⁻¹ ^ 4 * d ^ 6 + γ ^ 4) := by
  have hsq : 0 ≤ (|d ^ 3| - γ ^ 4) ^ 2 := sq_nonneg _
  have hsq6 : |d ^ 3| ^ 2 = d ^ 6 := by rw [sq_abs]; ring
  have hmul : 2 * γ ^ 4 * |d ^ 3| ≤ d ^ 6 + γ ^ 8 := by nlinarith
  have hfac : d ^ 6 + γ ^ 8 = γ ^ 4 * (γ⁻¹ ^ 4 * d ^ 6 + γ ^ 4) := by
    field_simp [hγ0.ne']
  rw [show 2 * γ ^ 4 * |d ^ 3| = γ ^ 4 * (2 * |d ^ 3|) by ring, hfac] at hmul
  linarith [le_of_mul_le_mul_left hmul (pow_pos hγ0 4)]

private lemma sq_mul_abs_le_half_eps {eps : ℝ} (heps : 0 < eps) (a b : ℝ) :
    a ^ 2 * |b| ≤ (1 / 2 : ℝ) * (eps * a ^ 4 + eps⁻¹ * b ^ 2) := by
  have hsq : 0 ≤ (eps * a ^ 2 - |b|) ^ 2 / eps := div_nonneg (sq_nonneg _) heps.le
  rw [sub_sq, mul_pow, sq_abs] at hsq
  have hid : ((eps ^ 2 * (a ^ 2) ^ 2 - 2 * (eps * a ^ 2) * |b| + b ^ 2) / eps) =
      eps * a ^ 4 + eps⁻¹ * b ^ 2 - 2 * (a ^ 2 * |b|) := by
    field_simp [heps.ne']
    ring
  rw [hid] at hsq
  linarith

private lemma abs_mul_sq_le_half_eps {eps : ℝ} (heps : 0 < eps) (a b : ℝ) :
    |a| * b ^ 2 ≤ (1 / 2 : ℝ) * (eps * a ^ 2 + eps⁻¹ * b ^ 4) := by
  have hsq : 0 ≤ (eps * |a| - b ^ 2) ^ 2 / eps := div_nonneg (sq_nonneg _) heps.le
  rw [sub_sq, mul_pow, sq_abs] at hsq
  have hid : ((eps ^ 2 * a ^ 2 - 2 * (eps * |a|) * b ^ 2 + (b ^ 2) ^ 2) / eps) =
      eps * a ^ 2 + eps⁻¹ * b ^ 4 - 2 * (|a| * b ^ 2) := by
    field_simp [heps.ne']
    ring
  rw [hid] at hsq
  linarith

private lemma integral_add3 {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f₁ f₂ f₃ : α → ℝ} (h₁ : Integrable f₁ μ) (h₂ : Integrable f₂ μ) (h₃ : Integrable f₃ μ) :
    ∫ a, f₁ a + f₂ a + f₃ a ∂μ = ∫ a, f₁ a ∂μ + ∫ a, f₂ a ∂μ + ∫ a, f₃ a ∂μ := by
  have h₁₂ : Integrable (fun a ↦ f₁ a + f₂ a) μ := h₁.add h₂
  rw [integral_add h₁₂ h₃, integral_add h₁ h₂]

private lemma integral_add4 {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f₁ f₂ f₃ f₄ : α → ℝ} (h₁ : Integrable f₁ μ) (h₂ : Integrable f₂ μ)
    (h₃ : Integrable f₃ μ) (h₄ : Integrable f₄ μ) :
    ∫ a, f₁ a + f₂ a + f₃ a + f₄ a ∂μ =
      ∫ a, f₁ a ∂μ + ∫ a, f₂ a ∂μ + ∫ a, f₃ a ∂μ + ∫ a, f₄ a ∂μ := by
  have h₁₂₃ : Integrable (fun a ↦ f₁ a + f₂ a + f₃ a) μ := (h₁.add h₂).add h₃
  rw [integral_add h₁₂₃ h₄, integral_add3 h₁ h₂ h₃]

private lemma integral_add5 {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f₁ f₂ f₃ f₄ f₅ : α → ℝ} (h₁ : Integrable f₁ μ) (h₂ : Integrable f₂ μ)
    (h₃ : Integrable f₃ μ) (h₄ : Integrable f₄ μ) (h₅ : Integrable f₅ μ) :
    ∫ a, f₁ a + f₂ a + f₃ a + f₄ a + f₅ a ∂μ =
      ∫ a, f₁ a ∂μ + ∫ a, f₂ a ∂μ + ∫ a, f₃ a ∂μ + ∫ a, f₄ a ∂μ + ∫ a, f₅ a ∂μ := by
  have h₁₂₃₄ : Integrable (fun a ↦ f₁ a + f₂ a + f₃ a + f₄ a) μ :=
    ((h₁.add h₂).add h₃).add h₄
  rw [integral_add h₁₂₃₄ h₅, integral_add4 h₁ h₂ h₃ h₄]

private lemma continuous_roundLinPart (obj : SmoothObjective) (N H : ℕ) (γ : ℝ) :
    Continuous (fun p : ZeroSumState N × NoiseArray N H ↦
      roundLinearFactor obj H γ * p.1.1 + roundLinearNoise obj γ p.2) :=
  (continuous_const.mul (continuous_fst.comp continuous_fst)).add
    ((continuous_roundLinearNoise obj γ).comp continuous_snd)

end Helpers

section GlobalFourthMoment

/-- Global fourth-moment bound $M_4 = \mathbb{E}[x^4] \le C_H v_{\gamma,N} =
C_H \left(\frac{\gamma^2}{N^2} + \gamma^3\right)$. -/
theorem stationaryMoment_four_le_fourthScale (obj : SmoothObjective) (noise : BoundedNoiseLaw)
    {H : ℕ} (hH : 2 ≤ H) :
    ∃ C ≥ 0, ∀ ⦃N : ℕ⦄, 2 ≤ N → ∀ ⦃γ : ℝ⦄, 0 < γ → γ ≤ gammaCoarse obj H →
      stationaryMoment obj noise N H γ 4 ≤ C * fourthScale γ N := by
  obtain ⟨C₂, hC₂0, hC₂⟩ := stationaryMoment_two_le_smallScale obj noise hH
  obtain ⟨C_b, hCb0, hCb⟩ := abs_stationaryBias_le_smallScale obj noise hH
  obtain ⟨C_η3, hCη30, hCη3⟩ := abs_integral_cube_roundLinearNoise_le obj noise hH
  obtain ⟨C_η4, hCη40, hCη4⟩ := integral_pow_four_roundLinearNoise_le obj noise hH
  obtain ⟨C_Δ4, hCΔ40, hCΔ4⟩ := roundNonlinearIncr_fourth_moment_le_sharp obj noise hH
  have ha : 0 < obj.a := obj.a_pos
  let eps : ℝ := min 1 (obj.a / 112)
  have heps_pos : 0 < eps := lt_min zero_lt_one (div_pos ha (by norm_num))
  have heps_le_one : eps ≤ 1 := min_le_left _ _
  have h56_eps : 56 * eps ≤ obj.a / 2 := by
    have hle : eps ≤ obj.a / 112 := min_le_right _ _
    linarith
  let C_η2 : ℝ := (H : ℝ) * noise.σ ^ 2
  have hCη20 : 0 ≤ C_η2 := by dsimp only [C_η2]; positivity
  let C_Y : ℝ := 6 * C₂ * C_η2 + 4 * C_b * C_η3 + (1 + 56 * eps) * C_η4
  let C_Δ : ℝ := (eps⁻¹ ^ 3 + 6 * eps⁻¹ + 1) * C_Δ4
  let C_num : ℝ := C_Y + C_Δ
  refine ⟨C_num / (obj.a / 2), by dsimp only [C_num, C_Y, C_Δ]; positivity, ?_⟩
  intro N hN γ hγ0 hγ
  have hN_pos : 0 < N := by omega
  have hγ_stat : γ ≤ gammaStationary obj H := hγ.trans (gammaCoarse_le_gammaStationary obj H)
  have hγ1 : γ ≤ 1 := hγ.trans (gammaCoarse_le_one obj H)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  let ν := stationaryRoundLaw obj noise N H γ
  let ρ : ℝ := roundLinearFactor obj H γ
  have hρ0 : 0 ≤ ρ := roundLinearFactor_nonneg obj (by omega) hγ_stat
  have hρ1 : ρ ≤ 1 := roundLinearFactor_le_one obj H hγ0.le (by omega) hγ_stat
  let Y : ZeroSumState N × NoiseArray N H → ℝ := fun p ↦ ρ * p.1.1 + roundLinearNoise obj γ p.2
  let D : ZeroSumState N × NoiseArray N H → ℝ := fun p ↦ roundNonlinearIncr obj γ p.1 p.2
  have hY_cont : Continuous Y := continuous_roundLinPart obj N H γ
  have hD_cont : Continuous D := continuous_roundNonlinearIncr obj γ
  have hstat_eq : stationaryMoment obj noise N H γ 4 =
      ∫ p, Y p ^ 4 ∂ν +
        (4 * ∫ p, Y p ^ 3 * D p ∂ν + 6 * ∫ p, Y p ^ 2 * D p ^ 2 ∂ν +
          4 * ∫ p, Y p * D p ^ 3 ∂ν + ∫ p, D p ^ 4 ∂ν) := by
    have hinv := integral_nextState_stationaryRoundLaw obj noise hN hH hγ0 hγ_stat
      (φ := fun z : ZeroSumState N ↦ z.1 ^ 4) (continuous_fst.pow 4)
    simp only [nextState_fst] at hinv
    have hnext_eq : (fun p : ZeroSumState N × NoiseArray N H ↦
          (nextGlobal obj γ p.1 p.2) ^ 4) =
        fun p ↦ Y p ^ 4 + 4 * (Y p ^ 3 * D p) + 6 * (Y p ^ 2 * D p ^ 2) +
          4 * (Y p * D p ^ 3) + D p ^ 4 := by
      ext p; dsimp only [Y, D, ρ]
      rw [nextGlobal_eq_linear_add_noise_add_incr obj hN_pos γ p.1 p.2]; ring
    have hi0 : Integrable (fun p : ZeroSumState N × NoiseArray N H ↦ Y p ^ 4) ν :=
      integrable_stationaryRoundLaw_of_continuous obj noise (γ := γ) (hY_cont.pow 4)
    have hi1 : Integrable (fun p : ZeroSumState N × NoiseArray N H ↦ 4 * (Y p ^ 3 * D p)) ν :=
      (integrable_stationaryRoundLaw_of_continuous obj noise (γ := γ)
        ((hY_cont.pow 3).mul hD_cont)).const_mul 4
    have hi2 : Integrable (fun p : ZeroSumState N × NoiseArray N H ↦ 6 * (Y p ^ 2 * D p ^ 2)) ν :=
      (integrable_stationaryRoundLaw_of_continuous obj noise (γ := γ)
        ((hY_cont.pow 2).mul (hD_cont.pow 2))).const_mul 6
    have hi3 : Integrable (fun p : ZeroSumState N × NoiseArray N H ↦ 4 * (Y p * D p ^ 3)) ν :=
      (integrable_stationaryRoundLaw_of_continuous obj noise (γ := γ)
        (hY_cont.mul (hD_cont.pow 3))).const_mul 4
    have hi4 : Integrable (fun p : ZeroSumState N × NoiseArray N H ↦ D p ^ 4) ν :=
      integrable_stationaryRoundLaw_of_continuous obj noise (γ := γ) (hD_cont.pow 4)
    rw [stationaryMoment_def, ← hinv, hnext_eq, integral_add5 hi0 hi1 hi2 hi3 hi4,
      integral_const_mul, integral_const_mul, integral_const_mul]
    ring
  have hY4_eq : ∫ p, Y p ^ 4 ∂ν =
      ρ ^ 4 * stationaryMoment obj noise N H γ 4 +
        6 * ρ ^ 2 * (stationaryMoment obj noise N H γ 2 *
          ∫ p, (roundLinearNoise obj γ p.2) ^ 2 ∂ν) +
        4 * ρ * (stationaryBias obj noise N H γ *
          ∫ p, (roundLinearNoise obj γ p.2) ^ 3 ∂ν) +
        ∫ p, (roundLinearNoise obj γ p.2) ^ 4 ∂ν := by
    let η : ZeroSumState N × NoiseArray N H → ℝ := fun p ↦ roundLinearNoise obj γ p.2
    have hη_cont : Continuous η := (continuous_roundLinearNoise obj γ).comp continuous_snd
    have hx_cont : Continuous (fun p : ZeroSumState N × NoiseArray N H ↦ p.1.1) :=
      continuous_fst.comp continuous_fst
    have hid : (fun p : ZeroSumState N × NoiseArray N H ↦ Y p ^ 4) =
        fun p ↦ (ρ ^ 4 * p.1.1 ^ 4) + (4 * ρ ^ 3 * (p.1.1 ^ 3 * η p ^ 1)) +
          (6 * ρ ^ 2 * (p.1.1 ^ 2 * η p ^ 2)) + (4 * ρ * (p.1.1 ^ 1 * η p ^ 3)) +
          η p ^ 4 := by
      ext p; dsimp only [Y, η]; ring
    have hi0 : Integrable (fun p ↦ ρ ^ 4 * p.1.1 ^ 4) ν :=
      (integrable_stationaryRoundLaw_of_continuous obj noise (hx_cont.pow 4)).const_mul _
    have hi1 : Integrable (fun p ↦ 4 * ρ ^ 3 * (p.1.1 ^ 3 * η p ^ 1)) ν :=
      (integrable_stationaryRoundLaw_of_continuous obj noise
        ((hx_cont.pow 3).mul (hη_cont.pow 1))).const_mul _
    have hi2 : Integrable (fun p ↦ 6 * ρ ^ 2 * (p.1.1 ^ 2 * η p ^ 2)) ν :=
      (integrable_stationaryRoundLaw_of_continuous obj noise
        ((hx_cont.pow 2).mul (hη_cont.pow 2))).const_mul _
    have hi3 : Integrable (fun p ↦ 4 * ρ * (p.1.1 ^ 1 * η p ^ 3)) ν :=
      (integrable_stationaryRoundLaw_of_continuous obj noise
        ((hx_cont.pow 1).mul (hη_cont.pow 3))).const_mul _
    have hi4 : Integrable (fun p ↦ η p ^ 4) ν :=
      integrable_stationaryRoundLaw_of_continuous obj noise (hη_cont.pow 4)
    rw [hid, integral_add5 hi0 hi1 hi2 hi3 hi4]
    simp only [integral_const_mul]
    dsimp only [η]
    rw [integral_stationaryRoundLaw_fst obj noise (g := fun z : ZeroSumState N ↦ z.1 ^ 4)
        (continuous_fst.pow 4), ← stationaryMoment_def,
      integral_fst_pow_mul_roundLinearNoise_pow obj noise N H γ 3 1,
      integral_fst_pow_mul_roundLinearNoise_pow obj noise N H γ 2 2,
      integral_fst_pow_mul_roundLinearNoise_pow obj noise N H γ 1 3, stationaryMoment_one]
    simp_rw [pow_one, integral_roundLinearNoise_eq_zero obj noise N H γ]
    ring
  have hM2_η2 : stationaryMoment obj noise N H γ 2 *
        ∫ p, (roundLinearNoise obj γ p.2) ^ 2 ∂ν ≤
      C₂ * C_η2 * (γ * fourthScale γ N) := by
    have hη2_0 : 0 ≤ ∫ p, (roundLinearNoise obj γ p.2) ^ 2 ∂ν :=
      integral_nonneg fun p ↦ sq_nonneg _
    have hmul := mul_le_mul (hC₂ hN hγ0 hγ)
      (integral_sq_roundLinearNoise_le obj noise hN_pos (by omega) hγ0.le hγ_stat)
      hη2_0 (mul_nonneg hC₂0 (smallScale_nonneg hγ0.le N))
    have hscale : smallScale γ N * (γ ^ 2 / (N : ℝ)) ≤ γ * fourthScale γ N := by
      rw [smallScale_def, fourthScale_def]
      have hN_le_N2 : γ ^ 3 / (N : ℝ) ≤ γ ^ 3 := div_le_self (pow_nonneg hγ0.le 3) hN1
      have hexp : (γ / (N : ℝ) + γ ^ 2) * (γ ^ 2 / (N : ℝ)) =
          γ ^ 3 / (N : ℝ) ^ 2 + γ * (γ ^ 3 / (N : ℝ)) := by ring
      have hrhs : γ * (γ ^ 2 / (N : ℝ) ^ 2 + γ ^ 3) = γ ^ 3 / (N : ℝ) ^ 2 + γ * γ ^ 3 := by ring
      linarith [mul_le_mul_of_nonneg_left hN_le_N2 hγ0.le]
    refine hmul.trans ?_
    calc (C₂ * smallScale γ N) * (C_η2 * (γ ^ 2 / (N : ℝ)))
        = C₂ * C_η2 * (smallScale γ N * (γ ^ 2 / (N : ℝ))) := by ring
      _ ≤ C₂ * C_η2 * (γ * fourthScale γ N) :=
          mul_le_mul_of_nonneg_left hscale (mul_nonneg hC₂0 hCη20)
  have hb_η3 : |stationaryBias obj noise N H γ * ∫ p, (roundLinearNoise obj γ p.2) ^ 3 ∂ν| ≤
      C_b * C_η3 * (γ * fourthScale γ N) := by
    rw [abs_mul]
    have hmul := mul_le_mul (hCb hN hγ0 hγ) (hCη3 hN hγ0 hγ)
      (abs_nonneg _) (mul_nonneg hCb0 (smallScale_nonneg hγ0.le N))
    have hscale : smallScale γ N * (γ ^ 3 / (N : ℝ) ^ 2) ≤ γ * fourthScale γ N := by
      rw [smallScale_def, fourthScale_def]
      have hγ4 : γ ^ 4 / (N : ℝ) ^ 3 ≤ γ ^ 3 / (N : ℝ) ^ 2 := by
        calc γ ^ 4 / (N : ℝ) ^ 3
            ≤ γ ^ 4 / (N : ℝ) ^ 2 := by gcongr; nlinarith
          _ = γ * (γ ^ 3 / (N : ℝ) ^ 2) := by ring
          _ ≤ 1 * (γ ^ 3 / (N : ℝ) ^ 2) := mul_le_mul_of_nonneg_right hγ1 (by positivity)
          _ = γ ^ 3 / (N : ℝ) ^ 2 := one_mul _
      have hγ5 : γ ^ 5 / (N : ℝ) ^ 2 ≤ γ ^ 4 :=
        (div_le_self (pow_nonneg hγ0.le 5) (by nlinarith)).trans
          (pow_le_pow_of_le_one hγ0.le hγ1 (by decide : 4 ≤ 5))
      have hexp : (γ / (N : ℝ) + γ ^ 2) * (γ ^ 3 / (N : ℝ) ^ 2) =
          γ ^ 4 / (N : ℝ) ^ 3 + γ ^ 5 / (N : ℝ) ^ 2 := by ring
      have hrhs : γ * (γ ^ 2 / (N : ℝ) ^ 2 + γ ^ 3) = γ ^ 3 / (N : ℝ) ^ 2 + γ ^ 4 := by ring
      linarith
    refine hmul.trans ?_
    calc (C_b * smallScale γ N) * (C_η3 * γ ^ 3 / (N : ℝ) ^ 2)
        = C_b * C_η3 * (smallScale γ N * (γ ^ 3 / (N : ℝ) ^ 2)) := by ring
      _ ≤ C_b * C_η3 * (γ * fourthScale γ N) :=
          mul_le_mul_of_nonneg_left hscale (mul_nonneg hCb0 hCη30)
  have hη4_le : ∫ p, (roundLinearNoise obj γ p.2) ^ 4 ∂ν ≤ C_η4 * (γ * fourthScale γ N) := by
    have hγ4_3 : γ ^ 4 / (N : ℝ) ^ 2 ≤ γ * fourthScale γ N := by
      rw [fourthScale_def]
      have hdiv : γ ^ 4 / (N : ℝ) ^ 2 ≤ γ ^ 3 / (N : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right (pow_le_pow_of_le_one hγ0.le hγ1 (by decide : 3 ≤ 4))
          (by positivity)
      have hrhs : γ * (γ ^ 2 / (N : ℝ) ^ 2 + γ ^ 3) = γ ^ 3 / (N : ℝ) ^ 2 + γ ^ 4 := by ring
      linarith [pow_nonneg hγ0.le 4]
    calc ∫ p, (roundLinearNoise obj γ p.2) ^ 4 ∂ν
        ≤ C_η4 * γ ^ 4 / (N : ℝ) ^ 2 := hCη4 hN hγ0 hγ
      _ = C_η4 * (γ ^ 4 / (N : ℝ) ^ 2) := by ring
      _ ≤ C_η4 * (γ * fourthScale γ N) := mul_le_mul_of_nonneg_left hγ4_3 hCη40
  have hY4_le : ∫ p, Y p ^ 4 ∂ν ≤
      8 * stationaryMoment obj noise N H γ 4 + 8 * (C_η4 * (γ * fourthScale γ N)) := by
    have hpt : ∀ p : ZeroSumState N × NoiseArray N H,
        Y p ^ 4 ≤ 8 * p.1.1 ^ 4 + 8 * (roundLinearNoise obj γ p.2) ^ 4 := fun p ↦ by
      have h1 : Y p ^ 4 ≤ 8 * (ρ * p.1.1) ^ 4 + 8 * (roundLinearNoise obj γ p.2) ^ 4 := by
        dsimp only [Y]
        nlinarith [sq_nonneg ((ρ * p.1.1) ^ 2 - (roundLinearNoise obj γ p.2) ^ 2),
          sq_nonneg (ρ * p.1.1 - roundLinearNoise obj γ p.2),
          sq_nonneg (ρ * p.1.1 + roundLinearNoise obj γ p.2)]
      have hρ4 : (ρ * p.1.1) ^ 4 ≤ p.1.1 ^ 4 := by
        rw [mul_pow]
        exact mul_le_of_le_one_left (by positivity : 0 ≤ p.1.1 ^ 4) (pow_le_one₀ hρ0 hρ1)
      linarith
    have hiL : Integrable (fun p ↦ Y p ^ 4) ν :=
      integrable_stationaryRoundLaw_of_continuous obj noise (hY_cont.pow 4)
    have hiR1 : Integrable (fun p ↦ 8 * p.1.1 ^ 4) ν :=
      (integrable_stationaryRoundLaw_of_continuous obj noise
        ((continuous_fst.comp continuous_fst).pow 4)).const_mul 8
    have hiR2 : Integrable (fun p ↦ 8 * (roundLinearNoise obj γ p.2) ^ 4) ν :=
      (integrable_stationaryRoundLaw_of_continuous obj noise
        (((continuous_roundLinearNoise obj γ).pow 4).comp continuous_snd)).const_mul 8
    have hmono := (integral_mono hiL (hiR1.add hiR2) hpt).trans_eq (integral_add hiR1 hiR2)
    rw [integral_const_mul, integral_const_mul,
      integral_stationaryRoundLaw_fst obj noise (g := fun z : ZeroSumState N ↦ z.1 ^ 4)
        (continuous_fst.pow 4), ← stationaryMoment_def] at hmono
    linarith [mul_le_mul_of_nonneg_left hη4_le (by norm_num : (0 : ℝ) ≤ 8)]
  have hD4_le : ∫ p, D p ^ 4 ∂ν ≤ C_Δ4 * γ ^ 7 := hCΔ4 hN hγ0 hγ
  have hγ4_le_fv : γ ^ 4 ≤ γ * fourthScale γ N := gamma_pow_four_le_gamma_fourthScale hγ0.le N
  have hγ6_le_4 : γ ^ 6 ≤ γ ^ 4 := pow_le_pow_of_le_one hγ0.le hγ1 (by decide : 4 ≤ 6)
  have hγ7_le_4 : γ ^ 7 ≤ γ ^ 4 := pow_le_pow_of_le_one hγ0.le hγ1 (by decide : 4 ≤ 7)
  have ht_pos : 0 < eps * γ := mul_pos heps_pos hγ0
  have ht_le_one : eps * γ ≤ 1 :=
    (mul_le_mul heps_le_one hγ1 hγ0.le zero_le_one).trans_eq (one_mul 1)
  have hY4_mul : ∀ k : ℝ, 0 ≤ k → k * (eps * γ) * ∫ p, Y p ^ 4 ∂ν ≤
      8 * k * eps * γ * stationaryMoment obj noise N H γ 4 +
        8 * k * eps * C_η4 * (γ * fourthScale γ N) := fun k hk ↦ by
    have hmul := mul_le_mul_of_nonneg_left hY4_le (by positivity : 0 ≤ k * (eps * γ))
    have hγfv : 8 * k * eps * γ * (C_η4 * (γ * fourthScale γ N)) ≤
        8 * k * eps * C_η4 * (γ * fourthScale γ N) := by
      have hfv0 : 0 ≤ fourthScale γ N := fourthScale_nonneg hγ0.le N
      calc 8 * k * eps * γ * (C_η4 * (γ * fourthScale γ N))
          = γ * (8 * k * eps * C_η4 * (γ * fourthScale γ N)) := by ring
        _ ≤ 1 * (8 * k * eps * C_η4 * (γ * fourthScale γ N)) :=
            mul_le_mul_of_nonneg_right hγ1 (by positivity)
        _ = 8 * k * eps * C_η4 * (γ * fourthScale γ N) := one_mul _
    linarith
  have hD4_inv : 3 * (eps * γ)⁻¹ * ∫ p, D p ^ 4 ∂ν ≤ 3 * eps⁻¹ * C_Δ4 * (γ * fourthScale γ N) :=
    calc 3 * (eps * γ)⁻¹ * ∫ p, D p ^ 4 ∂ν
        ≤ 3 * (eps * γ)⁻¹ * (C_Δ4 * γ ^ 7) := mul_le_mul_of_nonneg_left hD4_le (by positivity)
      _ = 3 * eps⁻¹ * C_Δ4 * γ ^ 6 := by field_simp [heps_pos.ne', hγ0.ne']
      _ ≤ 3 * eps⁻¹ * C_Δ4 * (γ * fourthScale γ N) :=
          mul_le_mul_of_nonneg_left (hγ6_le_4.trans hγ4_le_fv) (by positivity)
  have hY3D : 4 * ∫ p, Y p ^ 3 * D p ∂ν ≤
      24 * eps * γ * stationaryMoment obj noise N H γ 4 +
        (24 * eps * C_η4 + eps⁻¹ ^ 3 * C_Δ4) * (γ * fourthScale γ N) := by
    have hpt : ∀ p : ZeroSumState N × NoiseArray N H,
        4 * (Y p ^ 3 * D p) ≤ 3 * (eps * γ) * Y p ^ 4 + (eps * γ)⁻¹ ^ 3 * D p ^ 4 := fun p ↦
      (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num)).trans (young_3_1 ht_pos (Y p) (D p))
    have hiL : Integrable (fun p : ZeroSumState N × NoiseArray N H ↦ 4 * (Y p ^ 3 * D p)) ν :=
      (integrable_stationaryRoundLaw_of_continuous obj noise (γ := γ)
        ((hY_cont.pow 3).mul hD_cont)).const_mul 4
    have hiR1 : Integrable (fun p : ZeroSumState N × NoiseArray N H ↦
        3 * (eps * γ) * Y p ^ 4) ν :=
      (integrable_stationaryRoundLaw_of_continuous obj noise (γ := γ)
        (hY_cont.pow 4)).const_mul (3 * (eps * γ))
    have hiR2 : Integrable (fun p : ZeroSumState N × NoiseArray N H ↦
        (eps * γ)⁻¹ ^ 3 * D p ^ 4) ν :=
      (integrable_stationaryRoundLaw_of_continuous obj noise (γ := γ)
        (hD_cont.pow 4)).const_mul ((eps * γ)⁻¹ ^ 3)
    have hmono := (integral_mono hiL (hiR1.add hiR2) hpt).trans_eq (integral_add hiR1 hiR2)
    rw [integral_const_mul, integral_const_mul, integral_const_mul] at hmono
    have h1 : 3 * (eps * γ) * ∫ p, Y p ^ 4 ∂ν ≤
        24 * eps * γ * stationaryMoment obj noise N H γ 4 +
          24 * eps * C_η4 * (γ * fourthScale γ N) :=
      (hY4_mul 3 (by norm_num)).trans_eq (by ring)
    have h2 : (eps * γ)⁻¹ ^ 3 * ∫ p, D p ^ 4 ∂ν ≤ eps⁻¹ ^ 3 * C_Δ4 * (γ * fourthScale γ N) :=
      calc (eps * γ)⁻¹ ^ 3 * ∫ p, D p ^ 4 ∂ν
          ≤ (eps * γ)⁻¹ ^ 3 * (C_Δ4 * γ ^ 7) := mul_le_mul_of_nonneg_left hD4_le (by positivity)
        _ = eps⁻¹ ^ 3 * C_Δ4 * γ ^ 4 := by field_simp [heps_pos.ne', hγ0.ne']
        _ ≤ eps⁻¹ ^ 3 * C_Δ4 * (γ * fourthScale γ N) :=
            mul_le_mul_of_nonneg_left hγ4_le_fv (by positivity)
    linarith
  have hY2D2 : 6 * ∫ p, Y p ^ 2 * D p ^ 2 ∂ν ≤
      24 * eps * γ * stationaryMoment obj noise N H γ 4 +
        (24 * eps * C_η4 + 3 * eps⁻¹ * C_Δ4) * (γ * fourthScale γ N) := by
    have hpt : ∀ p : ZeroSumState N × NoiseArray N H,
        6 * (Y p ^ 2 * D p ^ 2) ≤ 3 * (eps * γ) * Y p ^ 4 + 3 * (eps * γ)⁻¹ * D p ^ 4 :=
      fun p ↦ young_2_2 ht_pos (Y p) (D p)
    have hiL : Integrable
        (fun p : ZeroSumState N × NoiseArray N H ↦ 6 * (Y p ^ 2 * D p ^ 2)) ν :=
      (integrable_stationaryRoundLaw_of_continuous obj noise (γ := γ)
        ((hY_cont.pow 2).mul (hD_cont.pow 2))).const_mul 6
    have hiR1 : Integrable (fun p : ZeroSumState N × NoiseArray N H ↦
        3 * (eps * γ) * Y p ^ 4) ν :=
      (integrable_stationaryRoundLaw_of_continuous obj noise (γ := γ)
        (hY_cont.pow 4)).const_mul (3 * (eps * γ))
    have hiR2 : Integrable (fun p : ZeroSumState N × NoiseArray N H ↦
        3 * (eps * γ)⁻¹ * D p ^ 4) ν :=
      (integrable_stationaryRoundLaw_of_continuous obj noise (γ := γ)
        (hD_cont.pow 4)).const_mul (3 * (eps * γ)⁻¹)
    have hmono := (integral_mono hiL (hiR1.add hiR2) hpt).trans_eq (integral_add hiR1 hiR2)
    rw [integral_const_mul, integral_const_mul, integral_const_mul] at hmono
    have h1 : 3 * (eps * γ) * ∫ p, Y p ^ 4 ∂ν ≤
        24 * eps * γ * stationaryMoment obj noise N H γ 4 +
          24 * eps * C_η4 * (γ * fourthScale γ N) :=
      (hY4_mul 3 (by norm_num)).trans_eq (by ring)
    linarith
  have hYD3 : 4 * ∫ p, Y p * D p ^ 3 ∂ν ≤
      8 * eps * γ * stationaryMoment obj noise N H γ 4 +
        (8 * eps * C_η4 + 3 * eps⁻¹ * C_Δ4) * (γ * fourthScale γ N) := by
    have hpt : ∀ p : ZeroSumState N × NoiseArray N H,
        4 * (Y p * D p ^ 3) ≤ eps * γ * Y p ^ 4 + 3 * (eps * γ)⁻¹ * D p ^ 4 := fun p ↦
      (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num)).trans
        (young_1_3 ht_pos ht_le_one (Y p) (D p))
    have hiL : Integrable (fun p : ZeroSumState N × NoiseArray N H ↦ 4 * (Y p * D p ^ 3)) ν :=
      (integrable_stationaryRoundLaw_of_continuous obj noise (γ := γ)
        (hY_cont.mul (hD_cont.pow 3))).const_mul 4
    have hiR1 : Integrable (fun p : ZeroSumState N × NoiseArray N H ↦ eps * γ * Y p ^ 4) ν :=
      (integrable_stationaryRoundLaw_of_continuous obj noise (γ := γ)
        (hY_cont.pow 4)).const_mul (eps * γ)
    have hiR2 : Integrable (fun p : ZeroSumState N × NoiseArray N H ↦
        3 * (eps * γ)⁻¹ * D p ^ 4) ν :=
      (integrable_stationaryRoundLaw_of_continuous obj noise (γ := γ)
        (hD_cont.pow 4)).const_mul (3 * (eps * γ)⁻¹)
    have hmono := (integral_mono hiL (hiR1.add hiR2) hpt).trans_eq (integral_add hiR1 hiR2)
    rw [integral_const_mul, integral_const_mul, integral_const_mul] at hmono
    have h1 : eps * γ * ∫ p, Y p ^ 4 ∂ν ≤
        8 * eps * γ * stationaryMoment obj noise N H γ 4 +
          8 * eps * C_η4 * (γ * fourthScale γ N) :=
      by simpa only [one_mul, mul_one] using hY4_mul 1 zero_le_one
    linarith
  have hD4_fv : ∫ p, D p ^ 4 ∂ν ≤ C_Δ4 * (γ * fourthScale γ N) :=
    hD4_le.trans (mul_le_mul_of_nonneg_left (hγ7_le_4.trans hγ4_le_fv) hCΔ40)
  have hY4_main : ∫ p, Y p ^ 4 ∂ν ≤
      ρ ^ 4 * stationaryMoment obj noise N H γ 4 +
        (6 * C₂ * C_η2 + 4 * C_b * C_η3 + C_η4) * (γ * fourthScale γ N) := by
    have hρ2 : ρ ^ 2 ≤ 1 := pow_le_one₀ hρ0 hρ1
    have h6 : 6 * ρ ^ 2 * (stationaryMoment obj noise N H γ 2 *
          ∫ p, (roundLinearNoise obj γ p.2) ^ 2 ∂ν) ≤
        6 * C₂ * C_η2 * (γ * fourthScale γ N) := by
      have ht1 : 6 * ρ ^ 2 * (stationaryMoment obj noise N H γ 2 *
            ∫ p, (roundLinearNoise obj γ p.2) ^ 2 ∂ν) ≤
          6 * 1 * (stationaryMoment obj noise N H γ 2 *
            ∫ p, (roundLinearNoise obj γ p.2) ^ 2 ∂ν) := by
        gcongr
        exact mul_nonneg (stationaryMoment_even_nonneg obj noise N H γ (Or.inl rfl))
          (integral_nonneg fun p ↦ sq_nonneg _)
      linarith [mul_le_mul_of_nonneg_left hM2_η2 (by norm_num : (0 : ℝ) ≤ 6)]
    have h4 : 4 * ρ * (stationaryBias obj noise N H γ *
          ∫ p, (roundLinearNoise obj γ p.2) ^ 3 ∂ν) ≤
        4 * C_b * C_η3 * (γ * fourthScale γ N) := by
      have hle := le_abs_self (4 * ρ * (stationaryBias obj noise N H γ *
        ∫ p, (roundLinearNoise obj γ p.2) ^ 3 ∂ν))
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_nonneg hρ0] at hle
      have h4ρ : 4 * ρ ≤ 4 := by linarith
      have habs : 4 * ρ * |stationaryBias obj noise N H γ *
            ∫ p, (roundLinearNoise obj γ p.2) ^ 3 ∂ν| ≤
          4 * (C_b * C_η3 * (γ * fourthScale γ N)) :=
        mul_le_mul h4ρ hb_η3 (abs_nonneg _) (by norm_num)
      linarith
    linarith
  have hM4_0 : 0 ≤ stationaryMoment obj noise N H γ 4 :=
    stationaryMoment_even_nonneg obj noise N H γ (Or.inr (Or.inl rfl))
  have hrestore : obj.a * γ * stationaryMoment obj noise N H γ 4 ≤
      (1 - ρ ^ 4) * stationaryMoment obj noise N H γ 4 :=
    mul_le_mul_of_nonneg_right
      (one_sub_roundLinearFactor_pow_ge obj (by omega) (by decide) hγ0.le hγ_stat) hM4_0
  have habs_M4 : 56 * eps * γ * stationaryMoment obj noise N H γ 4 ≤
      (obj.a / 2) * γ * stationaryMoment obj noise N H γ 4 := by
    have hmul := mul_le_mul_of_nonneg_right h56_eps (mul_nonneg hγ0.le hM4_0)
    linarith
  have hleft : (obj.a / 2) * γ * stationaryMoment obj noise N H γ 4 ≤
      C_num * (γ * fourthScale γ N) := by
    dsimp only [C_num, C_Y, C_Δ]
    linarith
  refine le_of_mul_le_mul_left (hleft.trans_eq ?_) (mul_pos (half_pos ha) hγ0)
  calc C_num * (γ * fourthScale γ N)
      = ((obj.a / 2) * (C_num / (obj.a / 2))) * (γ * fourthScale γ N) := by
        rw [mul_div_cancel₀ _ (half_pos ha).ne']
    _ = (obj.a / 2) * γ * (C_num / (obj.a / 2) * fourthScale γ N) := by ring

end GlobalFourthMoment

section GlobalThirdMoment

private lemma abs_three_integral_Y_sq_mul_D_le (obj : SmoothObjective) (noise : BoundedNoiseLaw)
    {N H : ℕ} (hN : 2 ≤ N) (hH : 2 ≤ H) {γ : ℝ} (hγ0 : 0 < γ) (hγ : γ ≤ gammaCoarse obj H)
    {C₄ C_η4 C_D4 : ℝ}
    (hC₄ : stationaryMoment obj noise N H γ 4 ≤ C₄ * fourthScale γ N)
    (hCη4 : ∫ p, (roundLinearNoise obj γ p.2) ^ 4 ∂(stationaryRoundLaw obj noise N H γ) ≤
      C_η4 * γ ^ 4 / (N : ℝ) ^ 2) (hCη40 : 0 ≤ C_η4)
    (hCD4 : ∀ ⦃h : ℕ⦄, h ≤ H →
      (N : ℝ)⁻¹ * ∑ c : Fin N,
        ∫ p, (localIter obj γ p.1 p.2 c h - p.1.1) ^ 4
          ∂(stationaryRoundLaw obj noise N H γ) ≤ C_D4 * γ ^ 4) (hCD40 : 0 ≤ C_D4) :
    |3 * ∫ p, (roundLinearFactor obj H γ * p.1.1 + roundLinearNoise obj γ p.2) ^ 2 *
        roundNonlinearIncr obj γ p.1 p.2 ∂(stationaryRoundLaw obj noise N H γ)| ≤
      3 * (H : ℝ) * (obj.K₃ / 2) * (8 * C₄ + 4 * C_η4 + 4 * C_D4) * (γ * fourthScale γ N) := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hγ_stat : γ ≤ gammaStationary obj H := hγ.trans (gammaCoarse_le_gammaStationary obj H)
  have hγ1 : γ ≤ 1 := hγ.trans (gammaCoarse_le_one obj H)
  have hlam0 : 0 ≤ linearFactor obj γ := linearFactor_nonneg obj (by omega) hγ_stat
  have hlam1 : linearFactor obj γ ≤ 1 := linearFactor_le_one obj hγ0.le
  have hK₃0 : 0 ≤ obj.K₃ := obj.K₃_nonneg
  let ν := stationaryRoundLaw obj noise N H γ
  let ρ : ℝ := roundLinearFactor obj H γ
  have hρ0 : 0 ≤ ρ := roundLinearFactor_nonneg obj (by omega) hγ_stat
  have hρ1 : ρ ≤ 1 := roundLinearFactor_le_one obj H hγ0.le (by omega) hγ_stat
  have hρ2 : ρ ^ 2 ≤ 1 := pow_le_one₀ hρ0 hρ1
  let Y : ZeroSumState N × NoiseArray N H → ℝ := fun p ↦ ρ * p.1.1 + roundLinearNoise obj γ p.2
  let D : ZeroSumState N × NoiseArray N H → ℝ := fun p ↦ roundNonlinearIncr obj γ p.1 p.2
  have hY_cont : Continuous Y := continuous_roundLinPart obj N H γ
  have hη4_fv : ∫ p, (roundLinearNoise obj γ p.2) ^ 4 ∂ν ≤ C_η4 * fourthScale γ N := by
    have hγ4_2 : γ ^ 4 / (N : ℝ) ^ 2 ≤ fourthScale γ N := by
      rw [fourthScale_def]
      have hγ4 : γ ^ 4 ≤ γ ^ 2 := pow_le_pow_of_le_one hγ0.le hγ1 (by decide : 2 ≤ 4)
      linarith [div_le_div_of_nonneg_right hγ4 (by positivity : 0 ≤ (N : ℝ) ^ 2),
        pow_nonneg hγ0.le 3]
    calc ∫ p, (roundLinearNoise obj γ p.2) ^ 4 ∂ν
        ≤ C_η4 * γ ^ 4 / (N : ℝ) ^ 2 := hCη4
      _ = C_η4 * (γ ^ 4 / (N : ℝ) ^ 2) := by ring
      _ ≤ C_η4 * fourthScale γ N := mul_le_mul_of_nonneg_left hγ4_2 hCη40
  have hpt : ∀ p : ZeroSumState N × NoiseArray N H,
      |Y p ^ 2 * D p| ≤
        γ * (obj.K₃ / 2) * ∑ h : Fin H, (N : ℝ)⁻¹ * ∑ c : Fin N,
          (8 * p.1.1 ^ 4 + 4 * (roundLinearNoise obj γ p.2) ^ 4 +
            4 * (localIter obj γ p.1 p.2 c h.1 - p.1.1) ^ 4) := fun p ↦ by
    have hD_abs : |D p| ≤
        γ * (obj.K₃ / 2) * ∑ h : Fin H, (N : ℝ)⁻¹ *
          ∑ c : Fin N, (localIter obj γ p.1 p.2 c h.1) ^ 2 := by
      dsimp only [D]
      rw [roundNonlinearIncr_def, abs_mul, abs_neg, abs_of_pos hγ0]
      have hsum : |∑ h : Fin H, (linearFactor obj γ) ^ (H - 1 - h.1) *
            avgNonlinearGrad obj γ p.1 p.2 h.1| ≤
          (obj.K₃ / 2) * ∑ h : Fin H, (N : ℝ)⁻¹ *
            ∑ c : Fin N, (localIter obj γ p.1 p.2 c h.1) ^ 2 := by
        rw [Finset.mul_sum]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun h _ ↦ ?_)
        rw [abs_mul, abs_of_nonneg (pow_nonneg hlam0 _)]
        refine (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hlam0 hlam1)).trans ?_
        rw [avgNonlinearGrad_def, abs_mul, abs_of_pos (inv_pos.mpr hN0),
          mul_left_comm (obj.K₃ / 2) (N : ℝ)⁻¹]
        refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_)
          (inv_nonneg.mpr hN0.le)
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun c _ ↦ obj.abs_q_le_quad _
      exact (mul_le_mul_of_nonneg_left hsum hγ0.le).trans_eq (by ring)
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    calc Y p ^ 2 * |D p|
        ≤ Y p ^ 2 * (γ * (obj.K₃ / 2) * ∑ h : Fin H, (N : ℝ)⁻¹ *
            ∑ c : Fin N, (localIter obj γ p.1 p.2 c h.1) ^ 2) :=
          mul_le_mul_of_nonneg_left hD_abs (sq_nonneg _)
      _ = γ * (obj.K₃ / 2) * ∑ h : Fin H, (N : ℝ)⁻¹ *
            ∑ c : Fin N, (Y p ^ 2 * (localIter obj γ p.1 p.2 c h.1) ^ 2) := by
          simp_rw [Finset.mul_sum, mul_left_comm (Y p ^ 2)]
      _ ≤ γ * (obj.K₃ / 2) * ∑ h : Fin H, (N : ℝ)⁻¹ * ∑ c : Fin N,
            (8 * p.1.1 ^ 4 + 4 * (roundLinearNoise obj γ p.2) ^ 4 +
              4 * (localIter obj γ p.1 p.2 c h.1 - p.1.1) ^ 4) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun h _ ↦
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ ↦
              sq_add_mul_sq_add_le ρ p.1.1 (roundLinearNoise obj γ p.2)
                (localIter obj γ p.1 p.2 c h.1) hρ2)
              (inv_nonneg.mpr hN0.le)) (by positivity)
  let K : ℝ := γ * (obj.K₃ / 2)
  have hK0 : 0 ≤ K := by dsimp only [K]; positivity
  let R_fun : Fin H → Fin N → ZeroSumState N × NoiseArray N H → ℝ := fun h c p ↦
    8 * p.1.1 ^ 4 + 4 * (roundLinearNoise obj γ p.2) ^ 4 +
      4 * (localIter obj γ p.1 p.2 c h.1 - p.1.1) ^ 4
  have hR_cont : ∀ h c, Continuous (R_fun h c) := fun h c ↦
    ((continuous_const.mul ((continuous_fst.comp continuous_fst).pow 4)).add
      (continuous_const.mul
        (((continuous_roundLinearNoise obj γ).pow 4).comp continuous_snd))).add
      (continuous_const.mul (((continuous_localIter obj γ c h.1).sub
        (continuous_fst.comp continuous_fst)).pow 4))
  have hR_int : ∀ h c, Integrable (R_fun h c) ν := fun h c ↦
    integrable_stationaryRoundLaw_of_continuous obj noise (γ := γ) (hR_cont h c)
  have hrhs_cont : Continuous (fun p : ZeroSumState N × NoiseArray N H ↦
      K * ∑ h : Fin H, (N : ℝ)⁻¹ * ∑ c : Fin N, R_fun h c p) :=
    continuous_const.mul (continuous_sum_finset Finset.univ fun h _ ↦
      continuous_const.mul (continuous_sum_finset Finset.univ fun c _ ↦ hR_cont h c))
  have hnorm : |∫ p, Y p ^ 2 * D p ∂ν| ≤ ∫ p, |Y p ^ 2 * D p| ∂ν := by
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun p ↦ Y p ^ 2 * D p)
  have hi_abs : Integrable (fun p ↦ |Y p ^ 2 * D p|) ν :=
    (integrable_stationaryRoundLaw_of_continuous obj noise (γ := γ)
      ((hY_cont.pow 2).mul (continuous_roundNonlinearIncr obj γ))).norm
  have hmono := hnorm.trans (integral_mono hi_abs
    (integrable_stationaryRoundLaw_of_continuous obj noise (γ := γ) hrhs_cont) hpt)
  have hR_eval : ∀ h : Fin H, (N : ℝ)⁻¹ * ∑ c : Fin N, ∫ p, R_fun h c p ∂ν ≤
      (8 * C₄ + 4 * C_η4 + 4 * C_D4) * fourthScale γ N := fun h ↦ by
    have hc_eq : ∀ c : Fin N, ∫ p, R_fun h c p ∂ν =
        8 * stationaryMoment obj noise N H γ 4 +
          4 * ∫ p, (roundLinearNoise obj γ p.2) ^ 4 ∂ν +
          4 * ∫ p, (localIter obj γ p.1 p.2 c h.1 - p.1.1) ^ 4 ∂ν := fun c ↦ by
      have ha1 : Integrable (fun p : ZeroSumState N × NoiseArray N H ↦ 8 * p.1.1 ^ 4) ν :=
        (integrable_stationaryRoundLaw_of_continuous obj noise (γ := γ)
          ((continuous_fst.comp continuous_fst).pow 4)).const_mul 8
      have ha2 : Integrable (fun p : ZeroSumState N × NoiseArray N H ↦
          4 * (roundLinearNoise obj γ p.2) ^ 4) ν :=
        (integrable_stationaryRoundLaw_of_continuous obj noise (γ := γ)
          (((continuous_roundLinearNoise obj γ).pow 4).comp continuous_snd)).const_mul 4
      have ha3 : Integrable (fun p : ZeroSumState N × NoiseArray N H ↦
          4 * (localIter obj γ p.1 p.2 c h.1 - p.1.1) ^ 4) ν :=
        (integrable_stationaryRoundLaw_of_continuous obj noise (γ := γ)
          (((continuous_localIter obj γ c h.1).sub
            (continuous_fst.comp continuous_fst)).pow 4)).const_mul 4
      change ∫ p, (8 * p.1.1 ^ 4 + 4 * (roundLinearNoise obj γ p.2) ^ 4 +
        4 * (localIter obj γ p.1 p.2 c h.1 - p.1.1) ^ 4) ∂ν = _
      rw [integral_add3 ha1 ha2 ha3, integral_const_mul, integral_const_mul, integral_const_mul,
        integral_stationaryRoundLaw_fst obj noise (g := fun z : ZeroSumState N ↦ z.1 ^ 4)
          (continuous_fst.pow 4), ← stationaryMoment_def]
    simp_rw [hc_eq, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      mul_add, ← Finset.mul_sum]
    have h1 : (N : ℝ)⁻¹ * ((N : ℝ) * (8 * stationaryMoment obj noise N H γ 4)) =
        8 * stationaryMoment obj noise N H γ 4 := by field_simp [hN0.ne']
    have h2 : (N : ℝ)⁻¹ * ((N : ℝ) * (4 * ∫ p, (roundLinearNoise obj γ p.2) ^ 4 ∂ν)) =
        4 * ∫ p, (roundLinearNoise obj γ p.2) ^ 4 ∂ν := by field_simp [hN0.ne']
    have hdisp : (N : ℝ)⁻¹ * ∑ c : Fin N, ∫ p, (localIter obj γ p.1 p.2 c h.1 - p.1.1) ^ 4 ∂ν ≤
        C_D4 * fourthScale γ N := by
      have hγ4_3 : γ ^ 4 ≤ fourthScale γ N := by
        rw [fourthScale_def]
        have hγ4 : γ ^ 4 ≤ γ ^ 3 := pow_le_pow_of_le_one hγ0.le hγ1 (by decide : 3 ≤ 4)
        linarith [show 0 ≤ γ ^ 2 / (N : ℝ) ^ 2 by positivity]
      exact (hCD4 h.2.le).trans (mul_le_mul_of_nonneg_left hγ4_3 hCD40)
    rw [h1, h2]
    calc 8 * stationaryMoment obj noise N H γ 4 +
            4 * ∫ p, (roundLinearNoise obj γ p.2) ^ 4 ∂ν +
            (N : ℝ)⁻¹ * (4 * ∑ c : Fin N, ∫ p, (localIter obj γ p.1 p.2 c h.1 - p.1.1) ^ 4 ∂ν)
        ≤ 8 * (C₄ * fourthScale γ N) + 4 * (C_η4 * fourthScale γ N) +
            4 * (C_D4 * fourthScale γ N) := by
          refine add_le_add (add_le_add (mul_le_mul_of_nonneg_left hC₄ (by norm_num))
            (mul_le_mul_of_nonneg_left hη4_fv (by norm_num))) ?_
          rw [mul_left_comm]
          exact mul_le_mul_of_nonneg_left hdisp (by norm_num)
      _ = (8 * C₄ + 4 * C_η4 + 4 * C_D4) * fourthScale γ N := by ring
  have hrhs_eq : ∫ p, K * ∑ h : Fin H, (N : ℝ)⁻¹ * ∑ c : Fin N, R_fun h c p ∂ν =
      K * ∑ h : Fin H, (N : ℝ)⁻¹ * ∑ c : Fin N, ∫ p, R_fun h c p ∂ν := by
    have hint_h : ∀ h : Fin H, Integrable
        (fun p : ZeroSumState N × NoiseArray N H ↦ (N : ℝ)⁻¹ * ∑ c : Fin N, R_fun h c p) ν :=
      fun h ↦ (integrable_stationaryRoundLaw_of_continuous obj noise (γ := γ)
        (continuous_sum_finset Finset.univ fun c _ ↦ hR_cont h c)).const_mul (N : ℝ)⁻¹
    rw [integral_const_mul, integral_finsetSum Finset.univ fun h _ ↦ hint_h h]
    congr 1
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [integral_const_mul, integral_finsetSum Finset.univ fun c _ ↦ hR_int h c]
  rw [hrhs_eq] at hmono
  have hsum_le : ∑ h : Fin H, (N : ℝ)⁻¹ * ∑ c : Fin N, ∫ p, R_fun h c p ∂ν ≤
      (H : ℝ) * ((8 * C₄ + 4 * C_η4 + 4 * C_D4) * fourthScale γ N) :=
    (Finset.sum_le_sum fun h _ ↦ hR_eval h).trans_eq (by simp)
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
  refine (mul_le_mul_of_nonneg_left (hmono.trans (mul_le_mul_of_nonneg_left hsum_le hK0))
    (by norm_num : (0 : ℝ) ≤ 3)).trans_eq (by dsimp only [K]; ring)

/-- Strong global signed third-moment bound
$|M_3| = |\mathbb{E}[x^3]| \le C_H v_{\gamma,N}$ without noise symmetry
(`appendix/E_mean_and_global_moments.tex` `\label{lem:M3}`). -/
theorem abs_stationaryMoment_three_le_fourthScale (obj : SmoothObjective) (noise : BoundedNoiseLaw)
    {H : ℕ} (hH : 2 ≤ H) :
    ∃ C ≥ 0, ∀ ⦃N : ℕ⦄, 2 ≤ N → ∀ ⦃γ : ℝ⦄, 0 < γ → γ ≤ gammaCoarse obj H →
      |stationaryMoment obj noise N H γ 3| ≤ C * fourthScale γ N := by
  obtain ⟨C₂, hC₂0, hC₂⟩ := stationaryMoment_two_le_smallScale obj noise hH
  obtain ⟨C₄, hC₄0, hC₄⟩ := stationaryMoment_four_le_fourthScale obj noise hH
  obtain ⟨C_D4, hCD40, hCD4⟩ := local_displacement_fourth_moment_le obj noise hH
  obtain ⟨C_b, hCb0, hCb⟩ := abs_stationaryBias_le_smallScale obj noise hH
  obtain ⟨C_η3, hCη30, hCη3⟩ := abs_integral_cube_roundLinearNoise_le obj noise hH
  obtain ⟨C_η4, hCη40, hCη4⟩ := integral_pow_four_roundLinearNoise_le obj noise hH
  obtain ⟨C_Δ4, hCΔ40, hCΔ4⟩ := roundNonlinearIncr_fourth_moment_le_sharp obj noise hH
  obtain ⟨C_Δ6, hCΔ60, hCΔ6⟩ := roundNonlinearIncr_sixth_moment_le obj noise hH
  have ha : 0 < obj.a := obj.a_pos
  have hK₃0 : 0 ≤ obj.K₃ := obj.K₃_nonneg
  let C_η2 : ℝ := (H : ℝ) * noise.σ ^ 2
  have hCη20 : 0 ≤ C_η2 := by dsimp only [C_η2]; positivity
  let C_Y2Δ : ℝ := 3 * (H : ℝ) * (obj.K₃ / 2) * (8 * C₄ + 4 * C_η4 + 4 * C_D4)
  let C_Y2 : ℝ := 2 * C₂ + 2 * C_η2
  let C_YΔ2 : ℝ := (3 / 2 : ℝ) * (C_Y2 + C_Δ4)
  let C_Δ3 : ℝ := (1 / 2 : ℝ) * (C_Δ6 + 1)
  let C_num : ℝ := 3 * C_b * C_η2 + C_η3 + C_Y2Δ + C_YΔ2 + C_Δ3
  refine ⟨C_num / obj.a, by dsimp only [C_num, C_Y2Δ, C_YΔ2, C_Y2, C_Δ3]; positivity, ?_⟩
  intro N hN γ hγ0 hγ
  have hN_pos : 0 < N := by omega
  have hγ_stat : γ ≤ gammaStationary obj H := hγ.trans (gammaCoarse_le_gammaStationary obj H)
  have hγ1 : γ ≤ 1 := hγ.trans (gammaCoarse_le_one obj H)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  let ν := stationaryRoundLaw obj noise N H γ
  let ρ : ℝ := roundLinearFactor obj H γ
  have hρ0 : 0 ≤ ρ := roundLinearFactor_nonneg obj (by omega) hγ_stat
  have hρ1 : ρ ≤ 1 := roundLinearFactor_le_one obj H hγ0.le (by omega) hγ_stat
  let Y : ZeroSumState N × NoiseArray N H → ℝ := fun p ↦ ρ * p.1.1 + roundLinearNoise obj γ p.2
  let D : ZeroSumState N × NoiseArray N H → ℝ := fun p ↦ roundNonlinearIncr obj γ p.1 p.2
  have hY_cont : Continuous Y := continuous_roundLinPart obj N H γ
  have hD_cont : Continuous D := continuous_roundNonlinearIncr obj γ
  have hstat_eq : stationaryMoment obj noise N H γ 3 =
      ∫ p, Y p ^ 3 ∂ν +
        (3 * ∫ p, Y p ^ 2 * D p ∂ν + 3 * ∫ p, Y p * D p ^ 2 ∂ν + ∫ p, D p ^ 3 ∂ν) := by
    have hinv := integral_nextState_stationaryRoundLaw obj noise hN hH hγ0 hγ_stat
      (φ := fun z : ZeroSumState N ↦ z.1 ^ 3) (continuous_fst.pow 3)
    simp only [nextState_fst] at hinv
    have hnext_eq : (fun p : ZeroSumState N × NoiseArray N H ↦ (nextGlobal obj γ p.1 p.2) ^ 3) =
        fun p ↦ Y p ^ 3 + 3 * (Y p ^ 2 * D p) + 3 * (Y p * D p ^ 2) + D p ^ 3 := by
      ext p; dsimp only [Y, D, ρ]
      rw [nextGlobal_eq_linear_add_noise_add_incr obj hN_pos γ p.1 p.2]; ring
    have hi0 : Integrable (fun p : ZeroSumState N × NoiseArray N H ↦ Y p ^ 3) ν :=
      integrable_stationaryRoundLaw_of_continuous obj noise (γ := γ) (hY_cont.pow 3)
    have hi1 : Integrable (fun p : ZeroSumState N × NoiseArray N H ↦ 3 * (Y p ^ 2 * D p)) ν :=
      (integrable_stationaryRoundLaw_of_continuous obj noise (γ := γ)
        ((hY_cont.pow 2).mul hD_cont)).const_mul 3
    have hi2 : Integrable (fun p : ZeroSumState N × NoiseArray N H ↦ 3 * (Y p * D p ^ 2)) ν :=
      (integrable_stationaryRoundLaw_of_continuous obj noise (γ := γ)
        (hY_cont.mul (hD_cont.pow 2))).const_mul 3
    have hi3 : Integrable (fun p : ZeroSumState N × NoiseArray N H ↦ D p ^ 3) ν :=
      integrable_stationaryRoundLaw_of_continuous obj noise (γ := γ) (hD_cont.pow 3)
    rw [stationaryMoment_def, ← hinv, hnext_eq, integral_add4 hi0 hi1 hi2 hi3,
      integral_const_mul, integral_const_mul]; ring
  have hY3_eq : ∫ p, Y p ^ 3 ∂ν =
      ρ ^ 3 * stationaryMoment obj noise N H γ 3 +
        3 * ρ * (stationaryBias obj noise N H γ * ∫ p, (roundLinearNoise obj γ p.2) ^ 2 ∂ν) +
        ∫ p, (roundLinearNoise obj γ p.2) ^ 3 ∂ν := by
    let η : ZeroSumState N × NoiseArray N H → ℝ := fun p ↦ roundLinearNoise obj γ p.2
    have hη_cont : Continuous η := (continuous_roundLinearNoise obj γ).comp continuous_snd
    have hx_cont : Continuous (fun p : ZeroSumState N × NoiseArray N H ↦ p.1.1) :=
      continuous_fst.comp continuous_fst
    have hid : (fun p : ZeroSumState N × NoiseArray N H ↦ Y p ^ 3) =
        fun p ↦ (ρ ^ 3 * p.1.1 ^ 3) + (3 * ρ ^ 2 * (p.1.1 ^ 2 * η p ^ 1)) +
          (3 * ρ * (p.1.1 ^ 1 * η p ^ 2)) + η p ^ 3 := by
      ext p; dsimp only [Y, η]; ring
    have hi0 : Integrable (fun p ↦ ρ ^ 3 * p.1.1 ^ 3) ν :=
      (integrable_stationaryRoundLaw_of_continuous obj noise (hx_cont.pow 3)).const_mul _
    have hi1 : Integrable (fun p ↦ 3 * ρ ^ 2 * (p.1.1 ^ 2 * η p ^ 1)) ν :=
      (integrable_stationaryRoundLaw_of_continuous obj noise
        ((hx_cont.pow 2).mul (hη_cont.pow 1))).const_mul _
    have hi2 : Integrable (fun p ↦ 3 * ρ * (p.1.1 ^ 1 * η p ^ 2)) ν :=
      (integrable_stationaryRoundLaw_of_continuous obj noise
        ((hx_cont.pow 1).mul (hη_cont.pow 2))).const_mul _
    have hi3 : Integrable (fun p ↦ η p ^ 3) ν :=
      integrable_stationaryRoundLaw_of_continuous obj noise (hη_cont.pow 3)
    rw [hid, integral_add4 hi0 hi1 hi2 hi3]
    simp only [integral_const_mul]
    dsimp only [η]
    rw [integral_stationaryRoundLaw_fst obj noise (g := fun z : ZeroSumState N ↦ z.1 ^ 3)
        (continuous_fst.pow 3), ← stationaryMoment_def,
      integral_fst_pow_mul_roundLinearNoise_pow obj noise N H γ 2 1,
      integral_fst_pow_mul_roundLinearNoise_pow obj noise N H γ 1 2, stationaryMoment_one]
    simp_rw [pow_one, integral_roundLinearNoise_eq_zero obj noise N H γ]
    ring
  have hb_η2 : |3 * ρ * (stationaryBias obj noise N H γ *
        ∫ p, (roundLinearNoise obj γ p.2) ^ 2 ∂ν)| ≤
      3 * C_b * C_η2 * (γ * fourthScale γ N) := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_of_nonneg hρ0, abs_mul]
    have h2 : |∫ p, (roundLinearNoise obj γ p.2) ^ 2 ∂ν| ≤ C_η2 * (γ ^ 2 / (N : ℝ)) := by
      rw [abs_of_nonneg (integral_nonneg fun p ↦ sq_nonneg _)]
      exact integral_sq_roundLinearNoise_le obj noise hN_pos (by omega) hγ0.le hγ_stat
    have hmul := mul_le_mul (hCb hN hγ0 hγ) h2 (abs_nonneg _)
      (mul_nonneg hCb0 (smallScale_nonneg hγ0.le N))
    have hscale : smallScale γ N * (γ ^ 2 / (N : ℝ)) ≤ γ * fourthScale γ N := by
      rw [smallScale_def, fourthScale_def]
      have hN_le : γ ^ 3 / (N : ℝ) ≤ γ ^ 3 := div_le_self (pow_nonneg hγ0.le 3) hN1
      have hexp : (γ / (N : ℝ) + γ ^ 2) * (γ ^ 2 / (N : ℝ)) =
          γ ^ 3 / (N : ℝ) ^ 2 + γ * (γ ^ 3 / (N : ℝ)) := by ring
      have hrhs : γ * (γ ^ 2 / (N : ℝ) ^ 2 + γ ^ 3) = γ ^ 3 / (N : ℝ) ^ 2 + γ * γ ^ 3 := by ring
      linarith [mul_le_mul_of_nonneg_left hN_le hγ0.le]
    have hprod : |stationaryBias obj noise N H γ| * |∫ p, (roundLinearNoise obj γ p.2) ^ 2 ∂ν| ≤
        C_b * C_η2 * (γ * fourthScale γ N) := by
      calc |stationaryBias obj noise N H γ| * |∫ p, (roundLinearNoise obj γ p.2) ^ 2 ∂ν|
          ≤ C_b * C_η2 * (smallScale γ N * (γ ^ 2 / (N : ℝ))) := hmul.trans_eq (by ring)
        _ ≤ C_b * C_η2 * (γ * fourthScale γ N) :=
            mul_le_mul_of_nonneg_left hscale (mul_nonneg hCb0 hCη20)
    have h3ρ : 3 * ρ ≤ 3 := by linarith
    exact (mul_le_mul h3ρ hprod (by positivity) (by norm_num)).trans_eq (by ring)
  have hη3_le : |∫ p, (roundLinearNoise obj γ p.2) ^ 3 ∂ν| ≤
      C_η3 * (γ * fourthScale γ N) := by
    have hscale : γ ^ 3 / (N : ℝ) ^ 2 ≤ γ * fourthScale γ N := by
      rw [fourthScale_def]
      have hrhs : γ * (γ ^ 2 / (N : ℝ) ^ 2 + γ ^ 3) = γ ^ 3 / (N : ℝ) ^ 2 + γ ^ 4 := by ring
      linarith [pow_nonneg hγ0.le 4]
    exact (hCη3 hN hγ0 hγ).trans ((by ring : C_η3 * γ ^ 3 / (N : ℝ) ^ 2 =
      C_η3 * (γ ^ 3 / (N : ℝ) ^ 2)) ▸ mul_le_mul_of_nonneg_left hscale hCη30)
  have hY2D : |3 * ∫ p, Y p ^ 2 * D p ∂ν| ≤ C_Y2Δ * (γ * fourthScale γ N) :=
    abs_three_integral_Y_sq_mul_D_le obj noise hN hH hγ0 hγ
      (hC₄ hN hγ0 hγ) (hCη4 hN hγ0 hγ) hCη40 (fun _ hh ↦ hCD4 hN hγ0 hγ hh) hCD40
  have hY2_le : ∫ p, Y p ^ 2 ∂ν ≤ C_Y2 * γ := by
    have hpt : ∀ p : ZeroSumState N × NoiseArray N H,
        Y p ^ 2 ≤ 2 * p.1.1 ^ 2 + 2 * (roundLinearNoise obj γ p.2) ^ 2 := fun p ↦ by
      have h1 : Y p ^ 2 ≤ 2 * (ρ * p.1.1) ^ 2 + 2 * (roundLinearNoise obj γ p.2) ^ 2 := by
        dsimp only [Y]; nlinarith [sq_nonneg (ρ * p.1.1 - roundLinearNoise obj γ p.2)]
      have hρ2 : (ρ * p.1.1) ^ 2 ≤ p.1.1 ^ 2 :=
        (mul_pow ρ p.1.1 2).symm ▸ mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hρ0 hρ1)
      linarith
    have hiL : Integrable (fun p : ZeroSumState N × NoiseArray N H ↦ Y p ^ 2) ν :=
      integrable_stationaryRoundLaw_of_continuous obj noise (γ := γ) (hY_cont.pow 2)
    have hiR1 : Integrable (fun p : ZeroSumState N × NoiseArray N H ↦ 2 * p.1.1 ^ 2) ν :=
      (integrable_stationaryRoundLaw_of_continuous obj noise (γ := γ)
        ((continuous_fst.comp continuous_fst).pow 2)).const_mul 2
    have hiR2 : Integrable (fun p : ZeroSumState N × NoiseArray N H ↦
        2 * (roundLinearNoise obj γ p.2) ^ 2) ν :=
      (integrable_stationaryRoundLaw_of_continuous obj noise (γ := γ)
        (((continuous_roundLinearNoise obj γ).pow 2).comp continuous_snd)).const_mul 2
    have hmono := (integral_mono hiL (hiR1.add hiR2) hpt).trans_eq (integral_add hiR1 hiR2)
    rw [integral_const_mul, integral_const_mul,
      integral_stationaryRoundLaw_fst obj noise (g := fun z : ZeroSumState N ↦ z.1 ^ 2)
        (continuous_fst.pow 2), ← stationaryMoment_def] at hmono
    have hM2_γ : stationaryMoment obj noise N H γ 2 ≤ C₂ * γ := by
      have hs_γ : smallScale γ N ≤ γ := by
        rw [smallScale_def]
        have hH2 : (2 : ℝ) ≤ H := by exact_mod_cast hH
        have hL : 0 < obj.L := obj.L_pos
        have hHL2 : 0 ≤ (H : ℝ) * obj.L ^ 2 := by positivity
        have hfrac : obj.μ / (2 * (H : ℝ) * obj.L * (9 * obj.L + 8)) ≤ obj.L / (32 * obj.L) :=
          div_le_div₀ hL.le obj.μ_le_L (by positivity) (by nlinarith)
        have hγ_half : γ ≤ 1 / 2 := by
          rw [show obj.L / (32 * obj.L) = 1 / 32 by field_simp [hL.ne']] at hfrac
          linarith [(hγ_stat.trans_eq (gammaStationary_def obj H)).trans (min_le_right _ _)]
        have hdiv : γ / (N : ℝ) ≤ γ / 2 :=
          div_le_div_of_nonneg_left hγ0.le (by norm_num) (by exact_mod_cast hN)
        have hγ2 : γ ^ 2 ≤ (1 / 2 : ℝ) * γ := by nlinarith
        linarith
      exact (hC₂ hN hγ0 hγ).trans (mul_le_mul_of_nonneg_left hs_γ hC₂0)
    have hη2_γ : ∫ p, (roundLinearNoise obj γ p.2) ^ 2 ∂ν ≤ C_η2 * γ := by
      have hdiv : γ ^ 2 / (N : ℝ) ≤ γ :=
        (div_le_self (sq_nonneg γ) hN1).trans
          ((pow_le_pow_of_le_one hγ0.le hγ1 (by decide : 1 ≤ 2)).trans_eq (pow_one γ))
      exact (integral_sq_roundLinearNoise_le obj noise hN_pos (by omega) hγ0.le hγ_stat).trans
        (mul_le_mul_of_nonneg_left hdiv hCη20)
    dsimp only [C_Y2]; nlinarith
  have hYΔ2 : |3 * ∫ p, Y p * D p ^ 2 ∂ν| ≤ C_YΔ2 * (γ * fourthScale γ N) := by
    have hpt : ∀ p : ZeroSumState N × NoiseArray N H,
        |Y p * D p ^ 2| ≤ (1 / 2 : ℝ) * (γ ^ 3 * Y p ^ 2 + γ⁻¹ ^ 3 * D p ^ 4) := fun p ↦
      abs_mul_sq_le_cube_young hγ0 (Y p) (D p)
    have hiL : Integrable (fun p : ZeroSumState N × NoiseArray N H ↦ Y p * D p ^ 2) ν :=
      integrable_stationaryRoundLaw_of_continuous obj noise (γ := γ) (hY_cont.mul (hD_cont.pow 2))
    have hiR1 : Integrable (fun p : ZeroSumState N × NoiseArray N H ↦ γ ^ 3 * Y p ^ 2) ν :=
      (integrable_stationaryRoundLaw_of_continuous obj noise (γ := γ)
        (hY_cont.pow 2)).const_mul (γ ^ 3)
    have hiR2 : Integrable (fun p : ZeroSumState N × NoiseArray N H ↦ γ⁻¹ ^ 3 * D p ^ 4) ν :=
      (integrable_stationaryRoundLaw_of_continuous obj noise (γ := γ)
        (hD_cont.pow 4)).const_mul (γ⁻¹ ^ 3)
    have hiR : Integrable (fun p : ZeroSumState N × NoiseArray N H ↦
        (1 / 2 : ℝ) * (γ ^ 3 * Y p ^ 2 + γ⁻¹ ^ 3 * D p ^ 4)) ν :=
      (hiR1.add hiR2).const_mul (1 / 2 : ℝ)
    have hnorm : |∫ p, Y p * D p ^ 2 ∂ν| ≤ ∫ p, |Y p * D p ^ 2| ∂ν := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun p ↦ Y p * D p ^ 2)
    have hmono := hnorm.trans (integral_mono hiL.norm hiR hpt)
    rw [integral_const_mul, integral_add hiR1 hiR2, integral_const_mul, integral_const_mul] at hmono
    have h1 : γ ^ 3 * ∫ p, Y p ^ 2 ∂ν ≤ C_Y2 * γ ^ 4 :=
      (mul_le_mul_of_nonneg_left hY2_le (pow_nonneg hγ0.le 3)).trans_eq (by ring)
    have h2 : γ⁻¹ ^ 3 * ∫ p, D p ^ 4 ∂ν ≤ C_Δ4 * γ ^ 4 :=
      (mul_le_mul_of_nonneg_left (hCΔ4 hN hγ0 hγ) (by positivity)).trans_eq
        (by field_simp [hγ0.ne'])
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    have h3 : 3 * |∫ p, Y p * D p ^ 2 ∂ν| ≤ C_YΔ2 * γ ^ 4 := by dsimp only [C_YΔ2]; linarith
    exact h3.trans (mul_le_mul_of_nonneg_left (gamma_pow_four_le_gamma_fourthScale hγ0.le N)
      (by dsimp only [C_YΔ2]; positivity))
  have hΔ3 : |∫ p, D p ^ 3 ∂ν| ≤ C_Δ3 * (γ * fourthScale γ N) := by
    have hpt : ∀ p : ZeroSumState N × NoiseArray N H,
        |D p ^ 3| ≤ (1 / 2 : ℝ) * (γ⁻¹ ^ 4 * D p ^ 6 + γ ^ 4) := fun p ↦
      abs_cube_le_sixth_young hγ0 (D p)
    have hiL : Integrable (fun p : ZeroSumState N × NoiseArray N H ↦ D p ^ 3) ν :=
      integrable_stationaryRoundLaw_of_continuous obj noise (γ := γ) (hD_cont.pow 3)
    have hiR1 : Integrable (fun p : ZeroSumState N × NoiseArray N H ↦ γ⁻¹ ^ 4 * D p ^ 6) ν :=
      (integrable_stationaryRoundLaw_of_continuous obj noise (γ := γ)
        (hD_cont.pow 6)).const_mul (γ⁻¹ ^ 4)
    have hiR : Integrable (fun p : ZeroSumState N × NoiseArray N H ↦
        (1 / 2 : ℝ) * (γ⁻¹ ^ 4 * D p ^ 6 + γ ^ 4)) ν :=
      (hiR1.add (integrable_const (γ ^ 4))).const_mul (1 / 2 : ℝ)
    have hnorm : |∫ p, D p ^ 3 ∂ν| ≤ ∫ p, |D p ^ 3| ∂ν := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun p ↦ D p ^ 3)
    have hmono := hnorm.trans (integral_mono hiL.norm hiR hpt)
    have hν1 : ν.real Set.univ = 1 := by rw [Measure.real, measure_univ, ENNReal.toReal_one]
    rw [integral_const_mul, integral_add hiR1 (integrable_const _), integral_const_mul,
      integral_const, smul_eq_mul, hν1, one_mul] at hmono
    have hD6 : γ⁻¹ ^ 4 * ∫ p, D p ^ 6 ∂ν ≤ C_Δ6 * γ ^ 4 :=
      ((mul_le_mul_of_nonneg_left (hCΔ6 hN hγ0 hγ) (by positivity)).trans_eq
        (by field_simp [hγ0.ne'])).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hγ0.le hγ1 (by decide : 4 ≤ 5)) hCΔ60)
    have h3 : |∫ p, D p ^ 3 ∂ν| ≤ C_Δ3 * γ ^ 4 := by dsimp only [C_Δ3]; linarith
    exact h3.trans (mul_le_mul_of_nonneg_left (gamma_pow_four_le_gamma_fourthScale hγ0.le N)
      (by dsimp only [C_Δ3]; positivity))
  have h1mρ3_M3 : (1 - ρ ^ 3) * |stationaryMoment obj noise N H γ 3| =
      |(1 - ρ ^ 3) * stationaryMoment obj noise N H γ 3| := by
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (pow_le_one₀ hρ0 hρ1))]
  have hid_M3 : (1 - ρ ^ 3) * stationaryMoment obj noise N H γ 3 =
      3 * ρ * (stationaryBias obj noise N H γ * ∫ p, (roundLinearNoise obj γ p.2) ^ 2 ∂ν) +
        ∫ p, (roundLinearNoise obj γ p.2) ^ 3 ∂ν +
        3 * ∫ p, Y p ^ 2 * D p ∂ν + 3 * ∫ p, Y p * D p ^ 2 ∂ν + ∫ p, D p ^ 3 ∂ν := by
    rw [sub_mul, one_mul]; nth_rw 1 [hstat_eq]; rw [hY3_eq]; ring
  have hrhs_abs : |(1 - ρ ^ 3) * stationaryMoment obj noise N H γ 3| ≤
      C_num * (γ * fourthScale γ N) := by
    rw [hid_M3]
    have htri : |3 * ρ * (stationaryBias obj noise N H γ *
            ∫ p, (roundLinearNoise obj γ p.2) ^ 2 ∂ν) +
          ∫ p, (roundLinearNoise obj γ p.2) ^ 3 ∂ν +
          3 * ∫ p, Y p ^ 2 * D p ∂ν + 3 * ∫ p, Y p * D p ^ 2 ∂ν + ∫ p, D p ^ 3 ∂ν| ≤
        |3 * ρ * (stationaryBias obj noise N H γ *
            ∫ p, (roundLinearNoise obj γ p.2) ^ 2 ∂ν)| +
          |∫ p, (roundLinearNoise obj γ p.2) ^ 3 ∂ν| +
          |3 * ∫ p, Y p ^ 2 * D p ∂ν| + |3 * ∫ p, Y p * D p ^ 2 ∂ν| + |∫ p, D p ^ 3 ∂ν| := by
      refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
      refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
      refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
      exact abs_add_le _ _
    dsimp only [C_num]; linarith
  have hrestore : obj.a * γ * |stationaryMoment obj noise N H γ 3| ≤
      (1 - ρ ^ 3) * |stationaryMoment obj noise N H γ 3| :=
    mul_le_mul_of_nonneg_right
      (one_sub_roundLinearFactor_pow_ge obj (by omega) (by decide) hγ0.le hγ_stat) (abs_nonneg _)
  have hleft : obj.a * γ * |stationaryMoment obj noise N H γ 3| ≤ C_num * (γ * fourthScale γ N) :=
    hrestore.trans (h1mρ3_M3.trans_le hrhs_abs)
  exact le_of_mul_le_mul_left
    (hleft.trans_eq (by field_simp [ha.ne'])) (mul_pos ha hγ0)

/-- Global signed third-moment bound $|M_3| = |\mathbb{E}[x^3]| \le C_H r_{\gamma,N}$
needed for the main theorem. -/
theorem abs_stationaryMoment_three_le_remScale (obj : SmoothObjective) (noise : BoundedNoiseLaw)
    {H : ℕ} (hH : 2 ≤ H) :
    ∃ C ≥ 0, ∀ ⦃N : ℕ⦄, 2 ≤ N → ∀ ⦃γ : ℝ⦄, 0 < γ → γ ≤ gammaCoarse obj H →
      |stationaryMoment obj noise N H γ 3| ≤ C * remScale γ N := by
  obtain ⟨C, hC0, hC⟩ := abs_stationaryMoment_three_le_fourthScale obj noise hH
  exact ⟨C, hC0, fun N hN γ hγ0 hγ ↦
    (hC hN hγ0 hγ).trans (mul_le_mul_of_nonneg_left (fourthScale_le_remScale γ (by omega)) hC0)⟩

end GlobalThirdMoment

section AveragedLocalDisplacement

/-- Client-averaged local displacement
$\bar\delta_h := \frac{1}{N} \sum_{c=1}^N (\theta_{c,h} - x)$. -/
def avgLocalDiff (obj : SmoothObjective) {N H : ℕ} (γ : ℝ) (z : ZeroSumState N)
    (ω : NoiseArray N H) (h : ℕ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ c : Fin N, (localIter obj γ z ω c h - z.1)

/-- Unfolding equation for `avgLocalDiff`. -/
theorem avgLocalDiff_def (obj : SmoothObjective) {N H : ℕ} (γ : ℝ) (z : ZeroSumState N)
    (ω : NoiseArray N H) (h : ℕ) :
    avgLocalDiff obj γ z ω h = (N : ℝ)⁻¹ * ∑ c : Fin N, (localIter obj γ z ω c h - z.1) := by
  rfl

/-- At round start ($h = 0$), $\bar\delta_0 = 0$. -/
@[simp]
theorem avgLocalDiff_zero (obj : SmoothObjective) {N H : ℕ} (γ : ℝ) (z : ZeroSumState N)
    (ω : NoiseArray N H) :
    avgLocalDiff obj γ z ω 0 = 0 := by
  simp [avgLocalDiff]

/-- Joint continuity of `(z, ω) ↦ avgLocalDiff obj γ z ω h`. -/
theorem continuous_avgLocalDiff (obj : SmoothObjective) {N H : ℕ} (γ : ℝ) (h : ℕ) :
    Continuous (fun p : ZeroSumState N × NoiseArray N H ↦ avgLocalDiff obj γ p.1 p.2 h) := by
  simp_rw [avgLocalDiff_def]
  exact continuous_const.mul (continuous_sum_finset Finset.univ fun c _ ↦
    (continuous_localIter obj γ c h).sub (continuous_fst.comp continuous_fst))

/-- Exact unrolled expression
$\bar\delta_h = -\gamma \sum_{\ell=0}^{h-1} \overline{f'(\theta_\ell)} -
\gamma \sum_{j=0}^{h-1} \bar\varepsilon_{j+1}$ for $h \le H$. -/
theorem avgLocalDiff_eq_unroll (obj : SmoothObjective) {N H : ℕ} (γ : ℝ)
    (z : ZeroSumState N) (ω : NoiseArray N H) {h : ℕ} (hh : h ≤ H) :
    avgLocalDiff obj γ z ω h =
      -γ * ∑ l : Fin h, avgGrad obj γ z ω l.1 -
        γ * ∑ j : Fin h, avgNoise ω ⟨j.1, j.2.trans_le hh⟩ := by
  rw [avgLocalDiff_def]
  simp_rw [localIter_sub_fst_of_le obj γ z ω _ hh, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_zeroSumSubspace, mul_zero, sub_zero,
    Finset.sum_comm (f := fun c (l : Fin h) ↦ _)]
  simp_rw [avgGrad_def, avgNoise_def, ← Finset.mul_sum]
  ring

/-- Second-moment bound on the averaged local displacement:
$\mathbb{E}[\bar\delta_h^2] \le C_H \gamma^2 \left(s_{\gamma,N} + \frac{1}{N}\right)$ for $h \le
H$. -/
theorem avgLocalDiff_sq_moment_le (obj : SmoothObjective) (noise : BoundedNoiseLaw)
    {H : ℕ} (hH : 2 ≤ H) :
    ∃ C ≥ 0, ∀ ⦃N : ℕ⦄, 2 ≤ N → ∀ ⦃γ : ℝ⦄, 0 < γ → γ ≤ gammaCoarse obj H →
      ∀ ⦃h : ℕ⦄, h ≤ H →
        ∫ p, (avgLocalDiff obj γ p.1 p.2 h) ^ 2 ∂(stationaryRoundLaw obj noise N H γ) ≤
          C * γ ^ 2 * (smallScale γ N + 1 / (N : ℝ)) := by
  obtain ⟨C_S, hCS0, hCS⟩ := local_second_moment_le_smallScale obj noise hH
  have hL : 0 < obj.L := obj.L_pos
  let C : ℝ := max (2 * (H : ℝ) ^ 2 * obj.L ^ 2 * C_S) (2 * (H : ℝ) * noise.σ ^ 2)
  refine ⟨C, by dsimp only [C]; have := noise.σ_nonneg; positivity, ?_⟩
  intro N hN γ hγ0 hγ h hh
  have hN_pos : 0 < N := by omega
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  let ν := stationaryRoundLaw obj noise N H γ
  let G : ZeroSumState N × NoiseArray N H → ℝ :=
    fun p ↦ -γ * ∑ l : Fin h, avgGrad obj γ p.1 p.2 l.1
  let E : NoiseArray N H → ℝ :=
    fun ω ↦ -γ * ∑ j : Fin h, avgNoise ω ⟨j.1, j.2.trans_le hh⟩
  have hG_cont : Continuous G := continuous_const.mul
    (continuous_sum_finset Finset.univ fun l _ ↦ continuous_avgGrad obj γ l.1)
  have hE_cont : Continuous E := by
    dsimp only [E]; simp_rw [avgNoise_def]
    exact continuous_const.mul (continuous_sum_finset Finset.univ fun j _ ↦
      continuous_const.mul (continuous_sum_finset Finset.univ fun c _ ↦
        continuous_apply (c, (⟨j.1, j.2.trans_le hh⟩ : Fin H))))
  have hG_pt : ∀ p : ZeroSumState N × NoiseArray N H,
      G p ^ 2 ≤ γ ^ 2 * (H : ℝ) * obj.L ^ 2 * ∑ l : Fin h, (N : ℝ)⁻¹ *
        ∑ c : Fin N, (localIter obj γ p.1 p.2 c l.1) ^ 2 := fun p ↦ by
    dsimp only [G]; rw [mul_pow, neg_sq]
    have hcs1 := sq_sum_le_card_mul_sum_sq Finset.univ (fun l : Fin h ↦ avgGrad obj γ p.1 p.2 l.1)
    simp only [Finset.card_univ, Fintype.card_fin] at hcs1
    have hgrad : ∀ l : Fin h, (avgGrad obj γ p.1 p.2 l.1) ^ 2 ≤
        obj.L ^ 2 * ((N : ℝ)⁻¹ * ∑ c : Fin N, (localIter obj γ p.1 p.2 c l.1) ^ 2) :=
      fun l ↦ by
      rw [avgGrad_def, mul_pow]
      have hcs2 := sq_sum_le_card_mul_sum_sq Finset.univ
        (fun c : Fin N ↦ deriv obj.f (localIter obj γ p.1 p.2 c l.1))
      simp only [Finset.card_univ, Fintype.card_fin] at hcs2
      have hder : ∑ c : Fin N, (deriv obj.f (localIter obj γ p.1 p.2 c l.1)) ^ 2 ≤
          obj.L ^ 2 * ∑ c : Fin N, (localIter obj γ p.1 p.2 c l.1) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun c _ ↦ ?_
        calc (deriv obj.f (localIter obj γ p.1 p.2 c l.1)) ^ 2
            = |deriv obj.f (localIter obj γ p.1 p.2 c l.1)| ^ 2 := (sq_abs _).symm
          _ ≤ (obj.L * |localIter obj γ p.1 p.2 c l.1|) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) (obj.abs_deriv_le _) 2
          _ = obj.L ^ 2 * (localIter obj γ p.1 p.2 c l.1) ^ 2 := by rw [mul_pow, sq_abs]
      calc (N : ℝ)⁻¹ ^ 2 * (∑ c : Fin N, deriv obj.f (localIter obj γ p.1 p.2 c l.1)) ^ 2
          ≤ (N : ℝ)⁻¹ ^ 2 * ((N : ℝ) * (obj.L ^ 2 *
              ∑ c : Fin N, (localIter obj γ p.1 p.2 c l.1) ^ 2)) :=
            mul_le_mul_of_nonneg_left (hcs2.trans (mul_le_mul_of_nonneg_left hder hN0.le))
              (sq_nonneg _)
        _ = obj.L ^ 2 * ((N : ℝ)⁻¹ * ∑ c : Fin N, (localIter obj γ p.1 p.2 c l.1) ^ 2) := by
            field_simp [hN0.ne']
    have hhH : (h : ℝ) ≤ H := Nat.cast_le.mpr hh
    have hsum_nn : 0 ≤ ∑ l : Fin h, (N : ℝ)⁻¹ *
        ∑ c : Fin N, (localIter obj γ p.1 p.2 c l.1) ^ 2 :=
      Finset.sum_nonneg fun l _ ↦ mul_nonneg (inv_nonneg.mpr hN0.le)
        (Finset.sum_nonneg fun c _ ↦ sq_nonneg _)
    calc γ ^ 2 * (∑ l : Fin h, avgGrad obj γ p.1 p.2 l.1) ^ 2
        ≤ γ ^ 2 * ((h : ℝ) * (obj.L ^ 2 * ∑ l : Fin h, (N : ℝ)⁻¹ *
            ∑ c : Fin N, (localIter obj γ p.1 p.2 c l.1) ^ 2)) := by
          refine mul_le_mul_of_nonneg_left (hcs1.trans ?_) (sq_nonneg γ)
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg h)
          rw [Finset.mul_sum]; exact Finset.sum_le_sum fun l _ ↦ hgrad l
      _ ≤ γ ^ 2 * ((H : ℝ) * (obj.L ^ 2 * ∑ l : Fin h, (N : ℝ)⁻¹ *
            ∑ c : Fin N, (localIter obj γ p.1 p.2 c l.1) ^ 2)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hhH (mul_nonneg (sq_nonneg obj.L) hsum_nn)) (sq_nonneg γ)
      _ = _ := by ring
  have hG_int : ∫ p, G p ^ 2 ∂ν ≤
      (H : ℝ) ^ 2 * obj.L ^ 2 * C_S * γ ^ 2 * smallScale γ N := by
    let R_G : ZeroSumState N × NoiseArray N H → ℝ := fun p ↦
      γ ^ 2 * (H : ℝ) * obj.L ^ 2 * ∑ l : Fin h, (N : ℝ)⁻¹ *
        ∑ c : Fin N, (localIter obj γ p.1 p.2 c l.1) ^ 2
    have hRG_cont : Continuous R_G := continuous_const.mul (continuous_sum_finset Finset.univ
      fun l _ ↦ continuous_const.mul (continuous_sum_finset Finset.univ fun c _ ↦
        (continuous_localIter obj γ c l.1).pow 2))
    have hmono := integral_mono (integrable_stationaryRoundLaw_of_continuous obj noise (γ := γ)
      (hG_cont.pow 2)) (integrable_stationaryRoundLaw_of_continuous obj noise (γ := γ) hRG_cont)
      hG_pt
    have hrhs_eq : ∫ p, R_G p ∂ν = γ ^ 2 * (H : ℝ) * obj.L ^ 2 *
        ∑ l : Fin h, (N : ℝ)⁻¹ * ∑ c : Fin N, ∫ p, (localIter obj γ p.1 p.2 c l.1) ^ 2 ∂ν := by
      have hint_l : ∀ l : Fin h, Integrable (fun p : ZeroSumState N × NoiseArray N H ↦
          (N : ℝ)⁻¹ * ∑ c : Fin N, (localIter obj γ p.1 p.2 c l.1) ^ 2) ν := fun l ↦
        (integrable_stationaryRoundLaw_of_continuous obj noise (γ := γ)
          (continuous_sum_finset Finset.univ fun c _ ↦
            (continuous_localIter obj γ c l.1).pow 2)).const_mul (N : ℝ)⁻¹
      dsimp only [R_G]
      rw [integral_const_mul, integral_finsetSum Finset.univ fun l _ ↦ hint_l l]
      congr 1; refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [integral_const_mul, integral_finsetSum Finset.univ fun c _ ↦
        integrable_stationaryRoundLaw_of_continuous obj noise (γ := γ)
          (G := fun p : ZeroSumState N × NoiseArray N H ↦ (localIter obj γ p.1 p.2 c l.1) ^ 2)
          ((continuous_localIter obj γ c l.1).pow 2)]
    rw [hrhs_eq] at hmono
    have hsum_le : ∑ l : Fin h, (N : ℝ)⁻¹ * ∑ c : Fin N,
          ∫ p, (localIter obj γ p.1 p.2 c l.1) ^ 2 ∂ν ≤
        (H : ℝ) * (C_S * smallScale γ N) := by
      calc ∑ l : Fin h, (N : ℝ)⁻¹ * ∑ c : Fin N, ∫ p, (localIter obj γ p.1 p.2 c l.1) ^ 2 ∂ν
          ≤ ∑ _l : Fin h, (C_S * smallScale γ N) :=
            Finset.sum_le_sum fun l _ ↦ hCS hN hγ0 hγ (l.2.le.trans hh)
        _ = (h : ℝ) * (C_S * smallScale γ N) := by simp
        _ ≤ (H : ℝ) * (C_S * smallScale γ N) := mul_le_mul_of_nonneg_right
            (Nat.cast_le.mpr hh) (mul_nonneg hCS0 (smallScale_nonneg hγ0.le N))
    exact hmono.trans ((mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq (by ring))
  have hE_int : ∫ p, E p.2 ^ 2 ∂ν ≤ (H : ℝ) * noise.σ ^ 2 * γ ^ 2 * (1 / (N : ℝ)) := by
    let α : Fin N × Fin H → ℝ := fun i ↦ if i.2.1 < h then -(γ * (N : ℝ)⁻¹) else 0
    have hE_lin : ∀ ω : NoiseArray N H, E ω = ∑ i : Fin N × Fin H, α i * ω i := fun ω ↦ by
      dsimp only [E]; simp_rw [avgNoise_def, Finset.mul_sum]
      conv_rhs => rw [Fintype.sum_prod_type, Finset.sum_comm]
      have hid_j : ∀ j : Fin H, (∑ c : Fin N, α (c, j) * ω (c, j)) =
          if j.1 < h then ∑ c : Fin N, -(γ * (N : ℝ)⁻¹) * ω (c, j) else 0 := fun j ↦ by
        by_cases hj : j.1 < h <;> simp [hj, α]
      simp_rw [hid_j]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
      refine Finset.sum_bij (fun (j : Fin h) _ ↦ (⟨j.1, j.2.trans_le hh⟩ : Fin H))
        (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
        (fun _ _ _ _ heq ↦ Fin.ext (Fin.mk.inj heq))
        (fun j hj ↦ ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun j _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring)
    rw [integral_stationaryRoundLaw_snd obj noise (g := fun ω ↦ E ω ^ 2) (hE_cont.pow 2)]
    simp_rw [hE_lin]; rw [integral_sq_linear_noiseProductLaw noise α]
    have hsum_α : ∑ i : Fin N × Fin H, α i ^ 2 ≤ (H : ℝ) * (γ ^ 2 / (N : ℝ)) := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      have hrow : ∀ j : Fin H, ∑ _c : Fin N, α (_c, j) ^ 2 ≤ γ ^ 2 / (N : ℝ) := fun j ↦ by
        by_cases hj : j.1 < h
        · have hterm : ∀ c : Fin N, α (c, j) ^ 2 = γ ^ 2 * (N : ℝ)⁻¹ ^ 2 := fun c ↦ by
            simp only [α, hj, ↓reduceIte, neg_sq, mul_pow]
          simp_rw [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
          exact le_of_eq (by field_simp [hN0.ne'])
        · simp only [α, hj, ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
            Finset.sum_const_zero]
          positivity
      exact (Finset.sum_le_sum fun j _ ↦ hrow j).trans_eq (by simp)
    exact (mul_le_mul_of_nonneg_left hsum_α (sq_nonneg noise.σ)).trans_eq (by ring)
  have hpt : ∀ p : ZeroSumState N × NoiseArray N H,
      (avgLocalDiff obj γ p.1 p.2 h) ^ 2 ≤ 2 * G p ^ 2 + 2 * E p.2 ^ 2 := fun p ↦ by
    rw [avgLocalDiff_eq_unroll obj γ p.1 p.2 hh]
    have hid : -γ * ∑ l : Fin h, avgGrad obj γ p.1 p.2 l.1 -
        γ * ∑ j : Fin h, avgNoise p.2 ⟨j.1, j.2.trans_le hh⟩ = G p + E p.2 := by
      dsimp only [G, E]; ring
    rw [hid]; nlinarith [sq_nonneg (G p - E p.2)]
  have hiL : Integrable (fun p : ZeroSumState N × NoiseArray N H ↦
      (avgLocalDiff obj γ p.1 p.2 h) ^ 2) ν :=
    integrable_stationaryRoundLaw_of_continuous obj noise (γ := γ)
      ((continuous_avgLocalDiff obj γ h).pow 2)
  have hiR1 : Integrable (fun p : ZeroSumState N × NoiseArray N H ↦ 2 * G p ^ 2) ν :=
    (integrable_stationaryRoundLaw_of_continuous obj noise (γ := γ) (hG_cont.pow 2)).const_mul 2
  have hiR2 : Integrable (fun p : ZeroSumState N × NoiseArray N H ↦ 2 * E p.2 ^ 2) ν :=
    (integrable_stationaryRoundLaw_of_continuous obj noise (γ := γ)
      ((hE_cont.pow 2).comp continuous_snd)).const_mul 2
  have hmono := (integral_mono hiL (hiR1.add hiR2) hpt).trans_eq (integral_add hiR1 hiR2)
  rw [integral_const_mul, integral_const_mul] at hmono
  have h1 : 2 * ∫ p, G p ^ 2 ∂ν ≤ C * γ ^ 2 * smallScale γ N := by
    have hmul := mul_le_mul_of_nonneg_right (le_max_left _ _ : _ ≤ C)
      (mul_nonneg (sq_nonneg γ) (smallScale_nonneg hγ0.le N))
    linarith
  have h2 : 2 * ∫ p, E p.2 ^ 2 ∂ν ≤ C * γ ^ 2 * (1 / (N : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_right (le_max_right _ _ : _ ≤ C)
      (mul_nonneg (sq_nonneg γ) (by positivity : 0 ≤ 1 / (N : ℝ)))
    linarith
  linarith

/-- Weighted cross-moment bound $\mathbb{E}[x^2 |\bar\delta_h|] \le C_H r_{\gamma,N}$ used in both
Lemma `\label{lem:G5b}` (Step 3) and Lemma `\label{lem:G6local}`. -/
theorem integral_fst_sq_mul_abs_avgLocalDiff_le (obj : SmoothObjective) (noise : BoundedNoiseLaw)
    {H : ℕ} (hH : 2 ≤ H) :
    ∃ C ≥ 0, ∀ ⦃N : ℕ⦄, 2 ≤ N → ∀ ⦃γ : ℝ⦄, 0 < γ → γ ≤ gammaCoarse obj H →
      ∀ ⦃h : ℕ⦄, h ≤ H →
        ∫ p, p.1.1 ^ 2 * |avgLocalDiff obj γ p.1 p.2 h|
            ∂(stationaryRoundLaw obj noise N H γ) ≤
          C * remScale γ N := by
  obtain ⟨C₄, hC₄0, hC₄⟩ := stationaryMoment_four_le_fourthScale obj noise hH
  obtain ⟨C_δ, hCδ0, hCδ⟩ := avgLocalDiff_sq_moment_le obj noise hH
  refine ⟨(1 / 2 : ℝ) * (C₄ + 2 * C_δ), by positivity, ?_⟩
  intro N hN γ hγ0 hγ h hh
  have hγ1 : γ ≤ 1 := hγ.trans (gammaCoarse_le_one obj H)
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  let ν := stationaryRoundLaw obj noise N H γ
  let eps : ℝ := remScale γ N / fourthScale γ N
  have heps_pos : 0 < eps := by
    dsimp only [eps]; rw [remScale_def, fourthScale_def]; positivity
  have hpt : ∀ p : ZeroSumState N × NoiseArray N H,
      p.1.1 ^ 2 * |avgLocalDiff obj γ p.1 p.2 h| ≤
        (1 / 2 : ℝ) * (eps * p.1.1 ^ 4 + eps⁻¹ * (avgLocalDiff obj γ p.1 p.2 h) ^ 2) := fun p ↦
    sq_mul_abs_le_half_eps heps_pos p.1.1 (avgLocalDiff obj γ p.1 p.2 h)
  have hiL : Integrable (fun p ↦ p.1.1 ^ 2 * |avgLocalDiff obj γ p.1 p.2 h|) ν :=
    integrable_stationaryRoundLaw_of_continuous obj noise
      (((continuous_fst.comp continuous_fst).pow 2).mul (continuous_avgLocalDiff obj γ h).abs)
  have hiR1 : Integrable (fun p ↦ eps * p.1.1 ^ 4) ν :=
    (integrable_stationaryRoundLaw_of_continuous obj noise
      ((continuous_fst.comp continuous_fst).pow 4)).const_mul eps
  have hiR2 : Integrable (fun p ↦ eps⁻¹ * (avgLocalDiff obj γ p.1 p.2 h) ^ 2) ν :=
    (integrable_stationaryRoundLaw_of_continuous obj noise
      ((continuous_avgLocalDiff obj γ h).pow 2)).const_mul eps⁻¹
  have hmono := integral_mono hiL ((hiR1.add hiR2).const_mul (1 / 2 : ℝ)) hpt
  dsimp only [Pi.add_apply] at hmono
  rw [integral_const_mul, integral_add hiR1 hiR2, integral_const_mul, integral_const_mul,
    integral_stationaryRoundLaw_fst obj noise (g := fun z : ZeroSumState N ↦ z.1 ^ 4)
      (continuous_fst.pow 4), ← stationaryMoment_def] at hmono
  have h1 : eps * stationaryMoment obj noise N H γ 4 ≤ C₄ * remScale γ N := by
    have hfv : fourthScale γ N ≠ 0 := by rw [fourthScale_def]; positivity
    refine (mul_le_mul_of_nonneg_left (hC₄ hN hγ0 hγ) heps_pos.le).trans_eq ?_
    dsimp only [eps]; field_simp [hfv]
  have h2 : eps⁻¹ * ∫ p, (avgLocalDiff obj γ p.1 p.2 h) ^ 2 ∂ν ≤
      2 * C_δ * remScale γ N := by
    have hsum_le : smallScale γ N + 1 / (N : ℝ) ≤ 2 * (1 / (N : ℝ) + γ) := by
      rw [smallScale_def]
      have hdiv : γ / (N : ℝ) ≤ 1 / (N : ℝ) := div_le_div_of_nonneg_right hγ1 hN0.le
      have hγ2 : γ ^ 2 ≤ γ :=
        (pow_le_pow_of_le_one hγ0.le hγ1 (by decide : 1 ≤ 2)).trans_eq (pow_one γ)
      linarith [show (0 : ℝ) ≤ 1 / (N : ℝ) by positivity]
    have hprod_le : fourthScale γ N * (1 / (N : ℝ) + γ) ≤ (smallScale γ N) ^ 2 := by
      rw [fourthScale_def, smallScale_def]
      have hsub : (γ / (N : ℝ) + γ ^ 2) ^ 2 -
          (γ ^ 2 / (N : ℝ) ^ 2 + γ ^ 3) * (1 / (N : ℝ) + γ) =
          (γ ^ 2 / (N : ℝ) ^ 2 + γ ^ 3 / (N : ℝ)) * (1 - 1 / (N : ℝ)) := by ring
      have h1mN : 0 ≤ 1 - 1 / (N : ℝ) := by
        have : 1 / (N : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ N)) hN0.le
        linarith
      linarith [mul_nonneg (by positivity : 0 ≤ γ ^ 2 / (N : ℝ) ^ 2 + γ ^ 3 / (N : ℝ)) h1mN]
    have hδ_le := (hCδ hN hγ0 hγ hh).trans (mul_le_mul_of_nonneg_left hsum_le (by positivity))
    have hs_pos : 0 < smallScale γ N := by rw [smallScale_def]; positivity
    have hr_eq : remScale γ N = γ * smallScale γ N := remScale_eq_mul_smallScale γ N
    have hrew : eps⁻¹ * (C_δ * γ ^ 2 * (2 * (1 / (N : ℝ) + γ))) =
        2 * C_δ * γ * (fourthScale γ N * (1 / (N : ℝ) + γ) / smallScale γ N) := by
      dsimp only [eps]; rw [hr_eq]; field_simp [hγ0.ne', hs_pos.ne']
    have hdiv_s : fourthScale γ N * (1 / (N : ℝ) + γ) / smallScale γ N ≤ smallScale γ N := by
      rw [div_le_iff₀ hs_pos, ← sq]; exact hprod_le
    have heps_inv : eps⁻¹ * (C_δ * γ ^ 2 * (2 * (1 / (N : ℝ) + γ))) ≤ 2 * C_δ * remScale γ N :=
      calc eps⁻¹ * (C_δ * γ ^ 2 * (2 * (1 / (N : ℝ) + γ)))
          = 2 * C_δ * γ * (fourthScale γ N * (1 / (N : ℝ) + γ) / smallScale γ N) := hrew
        _ ≤ 2 * C_δ * γ * smallScale γ N := mul_le_mul_of_nonneg_left hdiv_s (by positivity)
        _ = 2 * C_δ * remScale γ N := by rw [mul_assoc (2 * C_δ), ← hr_eq]
    exact (mul_le_mul_of_nonneg_left hδ_le (inv_nonneg.mpr heps_pos.le)).trans heps_inv
  linarith

/-- Cross-moment bound $|\mathbb{E}[x^2 \bar\delta_h]| \le C_H r_{\gamma,N}$ used in both
Lemma `\label{lem:G5b}` (Step 3) and Lemma `\label{lem:G6local}`. -/
theorem abs_integral_fst_sq_mul_avgLocalDiff_le (obj : SmoothObjective) (noise : BoundedNoiseLaw)
    {H : ℕ} (hH : 2 ≤ H) :
    ∃ C ≥ 0, ∀ ⦃N : ℕ⦄, 2 ≤ N → ∀ ⦃γ : ℝ⦄, 0 < γ → γ ≤ gammaCoarse obj H →
      ∀ ⦃h : ℕ⦄, h ≤ H →
        |∫ p, p.1.1 ^ 2 * avgLocalDiff obj γ p.1 p.2 h
            ∂(stationaryRoundLaw obj noise N H γ)| ≤
          C * remScale γ N := by
  obtain ⟨C, hC0, hC⟩ := integral_fst_sq_mul_abs_avgLocalDiff_le obj noise hH
  refine ⟨C, hC0, fun N hN γ hγ0 hγ h hh ↦ ?_⟩
  have hnorm : |∫ p, p.1.1 ^ 2 * avgLocalDiff obj γ p.1 p.2 h
        ∂(stationaryRoundLaw obj noise N H γ)| ≤
      ∫ p, |p.1.1 ^ 2 * avgLocalDiff obj γ p.1 p.2 h|
        ∂(stationaryRoundLaw obj noise N H γ) := by
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
      (fun p : ZeroSumState N × NoiseArray N H ↦ p.1.1 ^ 2 * avgLocalDiff obj γ p.1 p.2 h)
  have heq : (fun p : ZeroSumState N × NoiseArray N H ↦
        |p.1.1 ^ 2 * avgLocalDiff obj γ p.1 p.2 h|) =
      fun p ↦ p.1.1 ^ 2 * |avgLocalDiff obj γ p.1 p.2 h| := by
    ext p; rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
  exact hnorm.trans (heq ▸ hC hN hγ0 hγ hh)

/-- Client-averaged mixed global-displacement third-order bound
$\frac{1}{N} \sum_{c=1}^N \mathbb{E}[|x| (\theta_{c,h} - x)^2] \le C_H r_{\gamma,N}$ used in
Lemma `\label{lem:G5b}` (Step 3) and Lemma `\label{lem:G6local}`. -/
theorem avg_integral_abs_fst_mul_sq_localDiff_le (obj : SmoothObjective) (noise : BoundedNoiseLaw)
    {H : ℕ} (hH : 2 ≤ H) :
    ∃ C ≥ 0, ∀ ⦃N : ℕ⦄, 2 ≤ N → ∀ ⦃γ : ℝ⦄, 0 < γ → γ ≤ gammaCoarse obj H →
      ∀ ⦃h : ℕ⦄, h ≤ H →
        (N : ℝ)⁻¹ * ∑ c : Fin N,
          ∫ p, |p.1.1| * (localIter obj γ p.1 p.2 c h - p.1.1) ^ 2
            ∂(stationaryRoundLaw obj noise N H γ) ≤
          C * remScale γ N := by
  obtain ⟨C₂, hC₂0, hC₂⟩ := stationaryMoment_two_le_smallScale obj noise hH
  obtain ⟨C_D4, hCD40, hCD4⟩ := local_displacement_fourth_moment_le obj noise hH
  refine ⟨C₂ + C_D4, by positivity, ?_⟩
  intro N hN γ hγ0 hγ h hh
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  let ν := stationaryRoundLaw obj noise N H γ
  let s : ℝ := smallScale γ N
  have hs_pos : 0 < s := lt_of_lt_of_le (sq_pos_of_pos hγ0) (gamma_sq_le_smallScale γ N hγ0.le)
  have hsqrt_pos : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs_pos
  let eps : ℝ := γ ^ 2 / Real.sqrt s
  have heps_pos : 0 < eps := div_pos (sq_pos_of_pos hγ0) hsqrt_pos
  have hc_le : ∀ c : Fin N,
      ∫ p, |p.1.1| * (localIter obj γ p.1 p.2 c h - p.1.1) ^ 2 ∂ν ≤
        (1 / 2 : ℝ) * (eps * stationaryMoment obj noise N H γ 2 +
          eps⁻¹ * ∫ p, (localIter obj γ p.1 p.2 c h - p.1.1) ^ 4 ∂ν) := fun c ↦ by
    have hpt : ∀ p : ZeroSumState N × NoiseArray N H,
        |p.1.1| * (localIter obj γ p.1 p.2 c h - p.1.1) ^ 2 ≤
          (1 / 2 : ℝ) * (eps * p.1.1 ^ 2 +
            eps⁻¹ * (localIter obj γ p.1 p.2 c h - p.1.1) ^ 4) := fun p ↦
      abs_mul_sq_le_half_eps heps_pos p.1.1 (localIter obj γ p.1 p.2 c h - p.1.1)
    have hiL : Integrable (fun p ↦ |p.1.1| * (localIter obj γ p.1 p.2 c h - p.1.1) ^ 2) ν :=
      integrable_stationaryRoundLaw_of_continuous obj noise
        ((continuous_fst.comp continuous_fst).abs.mul
          (((continuous_localIter obj γ c h).sub (continuous_fst.comp continuous_fst)).pow 2))
    have hiR1 : Integrable (fun p ↦ eps * p.1.1 ^ 2) ν :=
      (integrable_stationaryRoundLaw_of_continuous obj noise
        ((continuous_fst.comp continuous_fst).pow 2)).const_mul eps
    have hiR2 : Integrable
        (fun p ↦ eps⁻¹ * (localIter obj γ p.1 p.2 c h - p.1.1) ^ 4) ν :=
      (integrable_stationaryRoundLaw_of_continuous obj noise
        (((continuous_localIter obj γ c h).sub
          (continuous_fst.comp continuous_fst)).pow 4)).const_mul eps⁻¹
    have hmono := integral_mono hiL ((hiR1.add hiR2).const_mul (1 / 2 : ℝ)) hpt
    dsimp only [Pi.add_apply] at hmono
    rw [integral_const_mul, integral_add hiR1 hiR2, integral_const_mul, integral_const_mul,
      integral_stationaryRoundLaw_fst obj noise (g := fun z : ZeroSumState N ↦ z.1 ^ 2)
        (continuous_fst.pow 2), ← stationaryMoment_def] at hmono
    exact hmono
  have hsum : (N : ℝ)⁻¹ * ∑ c : Fin N,
        ∫ p, |p.1.1| * (localIter obj γ p.1 p.2 c h - p.1.1) ^ 2 ∂ν ≤
      (1 / 2 : ℝ) * (eps * stationaryMoment obj noise N H γ 2 +
        eps⁻¹ * ((N : ℝ)⁻¹ * ∑ c : Fin N,
          ∫ p, (localIter obj γ p.1 p.2 c h - p.1.1) ^ 4 ∂ν)) := by
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ ↦ hc_le c)
      (inv_nonneg.mpr hN0.le)).trans_eq ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum]
    field_simp [hN0.ne']
  have hscale := gamma_sq_sqrt_smallScale_le hγ0.le (by omega : 1 ≤ N)
  have h1 : eps * stationaryMoment obj noise N H γ 2 ≤ 2 * C₂ * remScale γ N := by
    have hs_div : s / Real.sqrt s = Real.sqrt s := by
      rw [div_eq_iff hsqrt_pos.ne', Real.mul_self_sqrt hs_pos.le]
    calc eps * stationaryMoment obj noise N H γ 2
        ≤ eps * (C₂ * s) := mul_le_mul_of_nonneg_left (hC₂ hN hγ0 hγ) heps_pos.le
      _ = C₂ * (γ ^ 2 * (s / Real.sqrt s)) := by dsimp only [eps]; ring
      _ = C₂ * (γ ^ 2 * Real.sqrt s) := by rw [hs_div]
      _ ≤ C₂ * (2 * remScale γ N) := mul_le_mul_of_nonneg_left hscale hC₂0
      _ = 2 * C₂ * remScale γ N := by ring
  have h2 : eps⁻¹ * ((N : ℝ)⁻¹ * ∑ c : Fin N,
        ∫ p, (localIter obj γ p.1 p.2 c h - p.1.1) ^ 4 ∂ν) ≤ 2 * C_D4 * remScale γ N := by
    calc eps⁻¹ * ((N : ℝ)⁻¹ * ∑ c : Fin N,
            ∫ p, (localIter obj γ p.1 p.2 c h - p.1.1) ^ 4 ∂ν)
        ≤ eps⁻¹ * (C_D4 * γ ^ 4) :=
          mul_le_mul_of_nonneg_left (hCD4 hN hγ0 hγ hh) (inv_nonneg.mpr heps_pos.le)
      _ = C_D4 * (γ ^ 2 * Real.sqrt s) := by
          dsimp only [eps]; field_simp [hγ0.ne', hsqrt_pos.ne']
      _ ≤ C_D4 * (2 * remScale γ N) := mul_le_mul_of_nonneg_left hscale hCD40
      _ = 2 * C_D4 * remScale γ N := by ring
  linarith

end AveragedLocalDisplacement

end Papers.arxiv_2608_26765
