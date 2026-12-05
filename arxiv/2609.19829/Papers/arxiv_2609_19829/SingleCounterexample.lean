module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gopal Datt, Ritesh Pal, "On φ-Normality
   of Harmonic Mappings and Their Families", arXiv:2609.19829 (v1),
   https://arxiv.org/abs/2609.19829. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_19829.Defs
public import PaperLib.Analysis.HarmonicMapping.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Counterexample Pair `(phiEx, fEx)` for `arXiv:2609.19829v1`

This module constructs an explicit smoothly increasing weight `phiEx r = (1 - r) ^ (-3 / 2)` and
a sense-preserving harmonic mapping `fEx = hEx + conj ∘ gEx` on the unit ball
`Metric.ball (0 : ℂ) 1` given by
`fEx z = Re(log((2 - z) / (2 * (1 - z)))) + i * Im(z / (1 - z))`.

We prove that:
1. `phiEx` satisfies `IsSmoothlyIncreasing phiEx`.
2. `fEx` is harmonic, sense-preserving, and non-constant on `Metric.ball (0 : ℂ) 1`, with
   `gEx 0 = 0` and `fEx '' Metric.ball (0 : ℂ) 1` containing `[0, ∞)`.
3. For every `R : ℝ`, `‖1 - z‖ ≥ (1 / 2) * exp (-R)` on `{z ∈ ball 0 1 | ‖fEx z‖ ≤ R}`;
   consequently every iterated derivative, extended spherical derivative, higher-order derivative
   quotient, and nonnegative polynomial of `harmonicSphericalDeriv fEx` is bounded on
   `Metric.ball (0 : ℂ) 1 ∩ fEx ⁻¹' E` for every finite set `E : Finset ℂ`.
4. `fEx` is not `phiEx`-normal, yet admits no non-constant harmonic rescaling limit under the
   `phiEx`-normalization.
-/

namespace Papers.arxiv_2609_19829

open Filter Metric Set Topology InnerProductSpace
open scoped ComplexConjugate Nat

public section

/-! ### Smoothly increasing weight `phiEx` -/

/-- The smoothly increasing weight `φ(r) = (1 - r) ^ (-3 / 2)` on `[0, 1)`. -/
noncomputable def phiEx (r : ℝ) : ℝ :=
  (1 - r) ^ (-(3 / 2 : ℝ))

/-- Function-level unfolding of `phiEx`. -/
lemma phiEx_def : phiEx = fun r ↦ (1 - r) ^ (-(3 / 2 : ℝ)) := by rfl

/-- Pointwise evaluation of `phiEx`. -/
@[simp]
lemma phiEx_apply (r : ℝ) : phiEx r = (1 - r) ^ (-(3 / 2 : ℝ)) := by rfl

/-- `phiEx r` is strictly positive on `[0, 1)`. -/
lemma phiEx_pos_of_mem_Ico {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) : 0 < phiEx r := by
  rw [phiEx_apply]
  exact Real.rpow_pos_of_pos (sub_pos.mpr hr.2) _

/-- `1 ≤ phiEx r` on `[0, 1)`. -/
lemma one_le_phiEx_of_mem_Ico {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) : 1 ≤ phiEx r := by
  rw [phiEx_apply]
  have h1 : 0 < 1 - r := sub_pos.mpr hr.2
  have h2 : 1 - r ≤ 1 := by linarith [hr.1]
  simpa using Real.rpow_le_rpow_of_nonpos h1 h2 (by norm_num : (-(3 / 2 : ℝ)) ≤ 0)

private lemma continuousOn_phiEx : ContinuousOn phiEx (Ico 0 1) := by
  rw [phiEx_def]
  refine (continuous_const.sub continuous_id).continuousOn.rpow_const fun r hr ↦ ?_
  exact Or.inl (sub_pos.mpr hr.2).ne'

private lemma monotoneOn_phiEx : MonotoneOn phiEx (Ico 0 1) := by
  intro r₁ hr₁ r₂ hr₂ hle
  rw [phiEx_apply, phiEx_apply]
  exact Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hr₂.2) (by linarith) (by norm_num)

private lemma one_le_phiEx_mul_one_sub {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) :
    1 ≤ phiEx r * (1 - r) := by
  have ht_pos : 0 < 1 - r := sub_pos.mpr hr.2
  have ht_le : 1 - r ≤ 1 := by linarith [hr.1]
  have hmul : phiEx r * (1 - r) = (1 - r) ^ (-(1 / 2 : ℝ)) := by
    rw [phiEx_apply]
    conv_lhs => rhs; rw [← Real.rpow_one (1 - r)]
    rw [← Real.rpow_add ht_pos]
    norm_num
  rw [hmul]
  simpa using Real.rpow_le_rpow_of_nonpos ht_pos ht_le (by norm_num : (-(1 / 2 : ℝ)) ≤ 0)

private lemma tendsto_phiEx_mul_one_sub :
    Tendsto (fun r : ℝ ↦ phiEx r * (1 - r)) (𝓝[<] 1) atTop := by
  have hsub : Tendsto (fun r : ℝ ↦ 1 - r) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hcont : ContinuousAt (fun r : ℝ ↦ 1 - r) 1 :=
        (continuous_const.sub continuous_id).continuousAt
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact sub_pos.mpr hr
  have hrpow : Tendsto (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ))) (𝓝[>] 0) atTop :=
    tendsto_rpow_neg_nhdsGT_zero (by norm_num)
  refine (hrpow.comp hsub).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have ht_pos : 0 < 1 - r := sub_pos.mpr hr
  dsimp only [Function.comp_def]
  rw [phiEx_apply]
  conv_rhs => rhs; rw [← Real.rpow_one (1 - r)]
  rw [← Real.rpow_add ht_pos]
  norm_num

private lemma phiEx_rescaling_uniform :
    ∀ K : Set ℂ, IsCompact K → ∀ ε > 0, ∃ δ ∈ Ico (0 : ℝ) 1,
      ∀ a : ℂ, δ ≤ ‖a‖ → ‖a‖ < 1 → ∀ z ∈ K,
        ‖a + z / (phiEx ‖a‖ : ℂ)‖ < 1 ∧
        |phiEx ‖a + z / (phiEx ‖a‖ : ℂ)‖ / phiEx ‖a‖ - 1| < ε := by
  intro K hK ε hε
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  let M : ℝ := max R 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  have hKM : ∀ z ∈ K, ‖z‖ ≤ M := fun z hz ↦ by
    have hzR : ‖z‖ ≤ R := by simpa [mem_closedBall_zero_iff] using hR hz
    exact hzR.trans (le_max_left R 1)
  have hcont_pos : ContinuousAt (fun s : ℝ ↦ (1 + s) ^ (-(3 / 2 : ℝ))) 0 :=
    ((continuousAt_const.add continuousAt_id).rpow continuousAt_const
      (Or.inl (by norm_num)))
  have hcont_neg : ContinuousAt (fun s : ℝ ↦ (1 - s) ^ (-(3 / 2 : ℝ))) 0 :=
    ((continuousAt_const.sub continuousAt_id).rpow continuousAt_const
      (Or.inl (by norm_num)))
  have hnhds_pos : ∀ᶠ s in 𝓝 (0 : ℝ), 1 - ε < (1 + s) ^ (-(3 / 2 : ℝ)) := by
    have h0 : (1 : ℝ) - ε < (1 + (0 : ℝ)) ^ (-(3 / 2 : ℝ)) := by norm_num; linarith
    exact hcont_pos.tendsto.eventually (Ioi_mem_nhds h0)
  have hnhds_neg : ∀ᶠ s in 𝓝 (0 : ℝ), (1 - s) ^ (-(3 / 2 : ℝ)) < 1 + ε := by
    have h0 : (1 - (0 : ℝ)) ^ (-(3 / 2 : ℝ)) < 1 + ε := by norm_num; linarith
    exact hcont_neg.tendsto.eventually (Iio_mem_nhds h0)
  obtain ⟨s₁, hs₁_pos, hs₁⟩ := Metric.eventually_nhds_iff.mp (hnhds_pos.and hnhds_neg)
  let s₀ : ℝ := min (1 / 2) (s₁ / 2)
  have hs₀_pos : 0 < s₀ := lt_min (by norm_num) (half_pos hs₁_pos)
  have hs₀_le_half : s₀ ≤ 1 / 2 := min_le_left _ _
  have hs₀_lt_s₁ : s₀ < s₁ := (min_le_right _ _).trans_lt (half_lt_self hs₁_pos)
  let η : ℝ := min (1 / 2) ((s₀ / M) ^ 2)
  have hη_pos : 0 < η := lt_min (by norm_num) (sq_pos_of_pos (div_pos hs₀_pos hM_pos))
  have hη_le_half : η ≤ 1 / 2 := min_le_left _ _
  let δ : ℝ := 1 - η
  refine ⟨δ, ⟨by linarith, by linarith⟩, fun a haδ ha1 z hzK ↦ ?_⟩
  have ha_mem : ‖a‖ ∈ Ico (0 : ℝ) 1 := ⟨norm_nonneg a, ha1⟩
  have hφ_pos : 0 < phiEx ‖a‖ := phiEx_pos_of_mem_Ico ha_mem
  let t : ℝ := 1 - ‖a‖
  have ht_pos : 0 < t := sub_pos.mpr ha1
  have ht_le_η : t ≤ η := by linarith
  have hsqrt_le : M * Real.sqrt t ≤ s₀ := by
    have h1 : Real.sqrt t ≤ s₀ / M := by
      rw [Real.sqrt_le_iff]
      exact ⟨(div_pos hs₀_pos hM_pos).le, ht_le_η.trans (min_le_right _ _)⟩
    calc
      M * Real.sqrt t ≤ M * (s₀ / M) := mul_le_mul_of_nonneg_left h1 hM_pos.le
      _ = s₀ := mul_div_cancel₀ s₀ hM_pos.ne'
  have hz_div : ‖z / (phiEx ‖a‖ : ℂ)‖ ≤ M * t * Real.sqrt t := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hφ_pos.le, phiEx_apply]
    have hinv : (t ^ (-(3 / 2 : ℝ)))⁻¹ = t * Real.sqrt t := by
      rw [← Real.rpow_neg ht_pos.le, neg_neg, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
        Real.rpow_add ht_pos, Real.rpow_one, Real.sqrt_eq_rpow]
    rw [div_eq_mul_inv, hinv, mul_assoc]
    exact mul_le_mul_of_nonneg_right (hKM z hzK) (by positivity)
  have hupper : ‖a + z / (phiEx ‖a‖ : ℂ)‖ ≤ ‖a‖ + M * t * Real.sqrt t :=
    (norm_add_le _ _).trans (add_le_add le_rfl hz_div)
  have hlower : ‖a‖ - M * t * Real.sqrt t ≤ ‖a + z / (phiEx ‖a‖ : ℂ)‖ := by
    have h := norm_sub_le (a + z / (phiEx ‖a‖ : ℂ)) (z / (phiEx ‖a‖ : ℂ))
    rw [add_sub_cancel_right] at h
    linarith
  have hfac : M * t * Real.sqrt t = t * (M * Real.sqrt t) := by ring
  let u : ℝ := M * Real.sqrt t
  have hu_nonneg : 0 ≤ u := by positivity
  have hu_le_s₀ : u ≤ s₀ := hsqrt_le
  have hu_le_half : u ≤ 1 / 2 := hu_le_s₀.trans hs₀_le_half
  have h1_sub_low : t * (1 - u) ≤ 1 - ‖a + z / (phiEx ‖a‖ : ℂ)‖ := by
    dsimp only [t, u]; linarith
  have h1_sub_high : 1 - ‖a + z / (phiEx ‖a‖ : ℂ)‖ ≤ t * (1 + u) := by
    dsimp only [t, u]; linarith
  have h1_sub_pos : 0 < 1 - ‖a + z / (phiEx ‖a‖ : ℂ)‖ := by
    have htu : 0 < t * (1 - u) := mul_pos ht_pos (by linarith)
    linarith
  refine ⟨by linarith, ?_⟩
  have hratio_low : (1 + u) ^ (-(3 / 2 : ℝ)) ≤
      phiEx ‖a + z / (phiEx ‖a‖ : ℂ)‖ / phiEx ‖a‖ := by
    rw [phiEx_apply, phiEx_apply]
    have hle : (t * (1 + u)) ^ (-(3 / 2 : ℝ)) ≤
        (1 - ‖a + z / (phiEx ‖a‖ : ℂ)‖) ^ (-(3 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos h1_sub_pos h1_sub_high (by norm_num)
    rw [Real.mul_rpow ht_pos.le (by linarith)] at hle
    exact le_trans (le_of_eq (by
      rw [mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos ht_pos _).ne']))
      ((div_le_div_iff_of_pos_right (Real.rpow_pos_of_pos ht_pos _)).mpr hle)
  have hratio_high : phiEx ‖a + z / (phiEx ‖a‖ : ℂ)‖ / phiEx ‖a‖ ≤
      (1 - u) ^ (-(3 / 2 : ℝ)) := by
    rw [phiEx_apply, phiEx_apply]
    have htu_pos : 0 < t * (1 - u) := mul_pos ht_pos (by linarith)
    have hle : (1 - ‖a + z / (phiEx ‖a‖ : ℂ)‖) ^ (-(3 / 2 : ℝ)) ≤
        (t * (1 - u)) ^ (-(3 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos htu_pos h1_sub_low (by norm_num)
    rw [Real.mul_rpow ht_pos.le (by linarith)] at hle
    exact le_trans ((div_le_div_iff_of_pos_right (Real.rpow_pos_of_pos ht_pos _)).mpr hle)
      (le_of_eq (mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos ht_pos _).ne'))
  have hu_dist : dist u 0 < s₁ := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hu_nonneg]
    exact hu_le_s₀.trans_lt hs₀_lt_s₁
  obtain ⟨hu_pos_bnd, hu_neg_bnd⟩ := hs₁ hu_dist
  rw [abs_sub_lt_iff]
  constructor <;> linarith

/-- `phiEx` is smoothly increasing (`IsSmoothlyIncreasing phiEx`). -/
theorem isSmoothlyIncreasing_phiEx : IsSmoothlyIncreasing phiEx := by
  rw [isSmoothlyIncreasing_def]
  exact ⟨continuousOn_phiEx, fun _ hr ↦ phiEx_pos_of_mem_Ico hr, monotoneOn_phiEx,
    fun _ hr ↦ one_le_phiEx_mul_one_sub hr, tendsto_phiEx_mul_one_sub, phiEx_rescaling_uniform⟩

/-! ### Explicit counterexample mapping `fEx` -/

/-- Auxiliary Möbius transform `w(z) = (2 - z) / (1 - z)`. -/
noncomputable def wEx (z : ℂ) : ℂ :=
  (2 - z) / (1 - z)

/-- Function-level unfolding of `wEx`. -/
lemma wEx_def : wEx = fun z ↦ (2 - z) / (1 - z) := by rfl

/-- Pointwise evaluation of `wEx`. -/
@[simp]
lemma wEx_apply (z : ℂ) : wEx z = (2 - z) / (1 - z) := by rfl

/-- Auxiliary logarithmic term `u(z) = log((2 - z) / (1 - z)) - log 2`. -/
noncomputable def uEx (z : ℂ) : ℂ :=
  Complex.log (wEx z) - (Real.log 2 : ℂ)

/-- Function-level unfolding of `uEx`. -/
lemma uEx_def : uEx = fun z ↦ Complex.log (wEx z) - (Real.log 2 : ℂ) := by rfl

/-- Pointwise evaluation of `uEx`. -/
@[simp]
lemma uEx_apply (z : ℂ) : uEx z = Complex.log (wEx z) - (Real.log 2 : ℂ) := by rfl

/-- Auxiliary rational term `v(z) = z / (1 - z)`. -/
noncomputable def vEx (z : ℂ) : ℂ :=
  z / (1 - z)

/-- Function-level unfolding of `vEx`. -/
lemma vEx_def : vEx = fun z ↦ z / (1 - z) := by rfl

/-- Pointwise evaluation of `vEx`. -/
@[simp]
lemma vEx_apply (z : ℂ) : vEx z = z / (1 - z) := by rfl

/-- Analytic part `h(z) = (u(z) + v(z)) / 2` of `fEx`. -/
noncomputable def hEx (z : ℂ) : ℂ :=
  (uEx z + vEx z) / 2

/-- Function-level unfolding of `hEx`. -/
lemma hEx_def : hEx = fun z ↦ (uEx z + vEx z) / 2 := by rfl

/-- Pointwise evaluation of `hEx`. -/
@[simp]
lemma hEx_apply (z : ℂ) : hEx z = (uEx z + vEx z) / 2 := by rfl

/-- Co-analytic part `g(z) = (u(z) - v(z)) / 2` of `fEx`. -/
noncomputable def gEx (z : ℂ) : ℂ :=
  (uEx z - vEx z) / 2

/-- Function-level unfolding of `gEx`. -/
lemma gEx_def : gEx = fun z ↦ (uEx z - vEx z) / 2 := by rfl

/-- Pointwise evaluation of `gEx`. -/
@[simp]
lemma gEx_apply (z : ℂ) : gEx z = (uEx z - vEx z) / 2 := by rfl

/-- The harmonic counterexample mapping `fEx z = hEx z + conj (gEx z)`. -/
noncomputable def fEx (z : ℂ) : ℂ :=
  hEx z + conj (gEx z)

/-- Function-level unfolding of `fEx`. -/
lemma fEx_def : fEx = fun z ↦ hEx z + conj (gEx z) := by rfl

/-- Pointwise evaluation of `fEx`. -/
@[simp]
lemma fEx_apply (z : ℂ) : fEx z = hEx z + conj (gEx z) := by rfl

/-- Normalization `gEx 0 = 0`. -/
lemma gEx_zero : gEx 0 = 0 := by
  rw [gEx_apply, uEx_apply, wEx_apply, vEx_apply, sub_zero, sub_zero, div_one, zero_div]
  have hlog : Complex.log (2 : ℂ) = (Real.log 2 : ℂ) :=
    (Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 2)).symm
  rw [hlog, sub_self, sub_zero, zero_div]

/-- Value of `hEx` at the origin: `hEx 0 = 0`. -/
lemma hEx_zero : hEx 0 = 0 := by
  rw [hEx_apply, uEx_apply, wEx_apply, vEx_apply, sub_zero, sub_zero, div_one, zero_div]
  have hlog : Complex.log (2 : ℂ) = (Real.log 2 : ℂ) :=
    (Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 2)).symm
  rw [hlog, sub_self, add_zero, zero_div]

/-- Value of `fEx` at the origin: `fEx 0 = 0`. -/
lemma fEx_zero : fEx 0 = 0 := by
  rw [fEx_apply, hEx_zero, gEx_zero, map_zero, add_zero]

/-- Explicit real and imaginary parts of `fEx`: `fEx z = Re(uEx z) + i * Im(vEx z)`. -/
lemma fEx_eq_re_uEx_add_I_im_vEx (z : ℂ) :
    fEx z = ((uEx z).re : ℂ) + Complex.I * ((vEx z).im : ℂ) := by
  rw [fEx_apply, hEx_apply, gEx_apply, map_div₀, map_sub, map_ofNat]
  have hsum : (uEx z + vEx z) / 2 + (conj (uEx z) - conj (vEx z)) / 2 =
      (uEx z + conj (uEx z)) / 2 + (vEx z - conj (vEx z)) / 2 := by ring
  rw [hsum, Complex.add_conj, Complex.sub_conj]
  push_cast
  ring

/-! ### Analyticity, harmonicity, sense-preserving, and range properties on `ball 0 1` -/

/-- For `z ∈ ball 0 1`, `1 - z ≠ 0`. -/
lemma one_sub_ne_zero_of_mem_ball {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : 1 - z ≠ 0 := by
  intro h
  have hz1 : z = 1 := (sub_eq_zero.mp h).symm
  rw [mem_ball_zero_iff, hz1, norm_one] at hz
  exact lt_irrefl 1 hz

/-- For `z ∈ ball 0 1`, `2 - z ≠ 0`. -/
lemma two_sub_ne_zero_of_mem_ball {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : 2 - z ≠ 0 := by
  intro h
  have hz2 : z = 2 := (sub_eq_zero.mp h).symm
  rw [mem_ball_zero_iff, hz2] at hz
  norm_num at hz

/-- For `z ∈ ball 0 1`, `Re(wEx z) > 3 / 2`. -/
theorem three_halves_lt_re_wEx {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    (3 / 2 : ℝ) < (wEx z).re := by
  have h1z : 1 - z ≠ 0 := one_sub_ne_zero_of_mem_ball hz
  have hw : wEx z = 1 + (1 - z)⁻¹ := by
    rw [wEx_apply]
    field_simp [h1z]
    ring
  rw [hw, Complex.add_re, Complex.one_re, Complex.inv_re, Complex.sub_re, Complex.one_re]
  have hnorm : Complex.normSq z < 1 := by
    rw [Complex.normSq_eq_norm_sq]
    have hz_norm : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    nlinarith [norm_nonneg z]
  have hns_pos : 0 < Complex.normSq (1 - z) := Complex.normSq_pos.mpr h1z
  have hns_eq : Complex.normSq (1 - z) = 1 - 2 * z.re + Complex.normSq z := by
    rw [Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, zero_sub]
    ring
  have hhalf : (1 / 2 : ℝ) < (1 - z.re) / Complex.normSq (1 - z) := by
    rw [div_lt_div_iff₀ (by norm_num) hns_pos]
    linarith
  linarith

/-- For `z ∈ ball 0 1`, `wEx z ∈ Complex.slitPlane`. -/
lemma wEx_mem_slitPlane {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : wEx z ∈ Complex.slitPlane :=
  Or.inl (by linarith [three_halves_lt_re_wEx hz])

private lemma analyticAt_uEx_of_slitPlane {z : ℂ} (h1 : 1 - z ≠ 0)
    (hsl : wEx z ∈ Complex.slitPlane) : AnalyticAt ℂ uEx z := by
  have hw_an : AnalyticAt ℂ wEx z := by
    rw [wEx_def]
    exact (analyticAt_const.sub analyticAt_id).div (analyticAt_const.sub analyticAt_id) h1
  rw [uEx_def]
  exact ((analyticAt_clog hsl).comp hw_an).sub analyticAt_const

private lemma analyticAt_vEx_of_ne {z : ℂ} (h1 : 1 - z ≠ 0) : AnalyticAt ℂ vEx z := by
  rw [vEx_def]
  exact analyticAt_id.div (analyticAt_const.sub analyticAt_id) h1

/-- `uEx` is complex-analytic on `ball (0 : ℂ) 1`. -/
theorem analyticOnNhd_uEx : AnalyticOnNhd ℂ uEx (ball (0 : ℂ) 1) :=
  fun _ hz ↦ analyticAt_uEx_of_slitPlane (one_sub_ne_zero_of_mem_ball hz) (wEx_mem_slitPlane hz)

/-- `vEx` is complex-analytic on `ball (0 : ℂ) 1`. -/
theorem analyticOnNhd_vEx : AnalyticOnNhd ℂ vEx (ball (0 : ℂ) 1) :=
  fun _ hz ↦ analyticAt_vEx_of_ne (one_sub_ne_zero_of_mem_ball hz)

/-- `hEx` is complex-analytic on `ball (0 : ℂ) 1`. -/
theorem analyticOnNhd_hEx : AnalyticOnNhd ℂ hEx (ball (0 : ℂ) 1) := by
  rw [hEx_def]
  exact (analyticOnNhd_uEx.add analyticOnNhd_vEx).div_const

/-- `gEx` is complex-analytic on `ball (0 : ℂ) 1`. -/
theorem analyticOnNhd_gEx : AnalyticOnNhd ℂ gEx (ball (0 : ℂ) 1) := by
  rw [gEx_def]
  exact (analyticOnNhd_uEx.sub analyticOnNhd_vEx).div_const

/-- `fEx` is harmonic on `ball (0 : ℂ) 1`. -/
theorem harmonicOnNhd_fEx : HarmonicOnNhd fEx (ball (0 : ℂ) 1) := by
  rw [fEx_def]
  exact Complex.harmonicOnNhd_add_conj_of_analyticOnNhd analyticOnNhd_hEx analyticOnNhd_gEx

private lemma hasDerivAt_uEx_of_slitPlane {z : ℂ} (h1 : 1 - z ≠ 0) (h2 : 2 - z ≠ 0)
    (hsl : wEx z ∈ Complex.slitPlane) :
    HasDerivAt uEx (((1 - z) * (2 - z))⁻¹) z := by
  have h1_deriv : HasDerivAt (fun w : ℂ ↦ 1 - w) (-1) z := (hasDerivAt_id z).const_sub 1
  have hinv_deriv : HasDerivAt (fun w : ℂ ↦ (1 - w)⁻¹) ((1 - z)⁻¹ ^ 2) z := by
    convert h1_deriv.inv h1 using 1
    field_simp [h1]
  have hw_deriv : HasDerivAt wEx ((1 - z)⁻¹ ^ 2) z := by
    have heq : (fun w : ℂ ↦ 1 + (1 - w)⁻¹) =ᶠ[𝓝 z] wEx := by
      filter_upwards [eventually_ne_nhds (sub_ne_zero.mp h1).symm] with w hw
      have hw1 : 1 - w ≠ 0 := sub_ne_zero.mpr hw.symm
      rw [wEx_apply]
      field_simp [hw1]
      ring
    have hadd := ((hasDerivAt_const z (1 : ℂ)).add hinv_deriv).congr_of_eventuallyEq heq.symm
    simpa only [zero_add] using hadd
  have hlog : HasDerivAt Complex.log (wEx z)⁻¹ (wEx z) := Complex.hasDerivAt_log hsl
  have hcomp : HasDerivAt (fun w ↦ Complex.log (wEx w)) ((wEx z)⁻¹ * (1 - z)⁻¹ ^ 2) z :=
    hlog.comp z hw_deriv
  have hsub : HasDerivAt uEx ((wEx z)⁻¹ * (1 - z)⁻¹ ^ 2 - 0) z :=
    (hcomp.sub (hasDerivAt_const z (Real.log 2 : ℂ))).congr_of_eventuallyEq
      (Eventually.of_forall fun w ↦ (uEx_apply w).symm)
  convert hsub using 1
  rw [wEx_apply]
  field_simp [h1, h2]
  ring

private lemma hasDerivAt_vEx_of_ne {z : ℂ} (h1 : 1 - z ≠ 0) :
    HasDerivAt vEx ((1 - z)⁻¹ ^ 2) z := by
  have h1_deriv : HasDerivAt (fun w : ℂ ↦ 1 - w) (-1) z := (hasDerivAt_id z).const_sub 1
  have hd : HasDerivAt vEx ((1 * (1 - z) - z * -1) / (1 - z) ^ 2) z :=
    ((hasDerivAt_id z).div h1_deriv h1).congr_of_eventuallyEq
      (Eventually.of_forall fun w ↦ (vEx_apply w).symm)
  convert hd using 1
  field_simp [h1]
  ring

/-- Derivative of `uEx` at `z ∈ ball 0 1`. -/
lemma deriv_uEx_of_mem_ball {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    deriv uEx z = ((1 - z) * (2 - z))⁻¹ :=
  (hasDerivAt_uEx_of_slitPlane (one_sub_ne_zero_of_mem_ball hz)
    (two_sub_ne_zero_of_mem_ball hz) (wEx_mem_slitPlane hz)).deriv

/-- Derivative of `vEx` at `z ∈ ball 0 1`. -/
lemma deriv_vEx_of_mem_ball {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    deriv vEx z = (1 - z)⁻¹ ^ 2 :=
  (hasDerivAt_vEx_of_ne (one_sub_ne_zero_of_mem_ball hz)).deriv

private lemma norm_sq_add_div_two_sub (a b : ℂ) :
    ‖(a + b) / 2‖ ^ 2 - ‖(a - b) / 2‖ ^ 2 = (b * conj a).re := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, Complex.div_re, Complex.div_im, Complex.add_re,
    Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.conj_re,
    Complex.conj_im]
  norm_num
  ring

/-- `fEx` is sense-preserving on `ball (0 : ℂ) 1`. -/
theorem isSensePreservingOn_fEx : Complex.IsSensePreservingOn fEx (ball (0 : ℂ) 1) := by
  rw [fEx_def, Complex.isSensePreservingOn_add_conj_iff
    (fun z hz ↦ (analyticOnNhd_hEx z hz).differentiableAt)
    (fun z hz ↦ (analyticOnNhd_gEx z hz).differentiableAt)]
  intro z hz
  have h1z : 1 - z ≠ 0 := one_sub_ne_zero_of_mem_ball hz
  have h2z : 2 - z ≠ 0 := two_sub_ne_zero_of_mem_ball hz
  have hu_an : AnalyticAt ℂ uEx z := analyticOnNhd_uEx z hz
  have hv_an : AnalyticAt ℂ vEx z := analyticOnNhd_vEx z hz
  have hh_deriv : deriv hEx z = (deriv uEx z + deriv vEx z) / 2 := by
    have hd : HasDerivAt hEx ((deriv uEx z + deriv vEx z) / 2) z := by
      rw [hEx_def]
      exact (hu_an.differentiableAt.hasDerivAt.add hv_an.differentiableAt.hasDerivAt).div_const 2
    exact hd.deriv
  have hg_deriv : deriv gEx z = (deriv uEx z - deriv vEx z) / 2 := by
    have hd : HasDerivAt gEx ((deriv uEx z - deriv vEx z) / 2) z := by
      rw [gEx_def]
      exact (hu_an.differentiableAt.hasDerivAt.sub hv_an.differentiableAt.hasDerivAt).div_const 2
    exact hd.deriv
  have ha_ne : deriv uEx z ≠ 0 := by
    rw [deriv_uEx_of_mem_ball hz]
    exact inv_ne_zero (mul_ne_zero h1z h2z)
  have hba : deriv vEx z = wEx z * deriv uEx z := by
    rw [deriv_uEx_of_mem_ball hz, deriv_vEx_of_mem_ball hz, wEx_apply]
    field_simp [h1z, h2z]
  have hdiff : ‖deriv hEx z‖ ^ 2 - ‖deriv gEx z‖ ^ 2 =
      (wEx z).re * ‖deriv uEx z‖ ^ 2 := by
    rw [hh_deriv, hg_deriv, norm_sq_add_div_two_sub, hba, mul_assoc, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero]
  have hpos : 0 < ‖deriv hEx z‖ ^ 2 - ‖deriv gEx z‖ ^ 2 := by
    rw [hdiff]
    have hw_pos : 0 < (wEx z).re := by linarith [three_halves_lt_re_wEx hz]
    exact mul_pos hw_pos (sq_pos_of_pos (norm_pos_iff.mpr ha_ne))
  exact (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (sub_pos.mp hpos)

/-- Explicit real formula for `fEx` on `[0, 1)`. -/
lemma fEx_ofReal_nonneg {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    fEx (x : ℂ) = ((Real.log ((2 - x) / (2 * (1 - x))) : ℝ) : ℂ) := by
  have hx1 : 1 - x ≠ 0 := sub_ne_zero.mpr hx.2.ne'
  have hx1_pos : 0 < 1 - x := sub_pos.mpr hx.2
  have hx2_pos : 0 < 2 - x := by linarith [hx.2]
  have hw : wEx (x : ℂ) = (((2 - x) / (1 - x) : ℝ) : ℂ) := by
    rw [wEx_apply]
    push_cast
    rfl
  have hv : vEx (x : ℂ) = ((x / (1 - x) : ℝ) : ℂ) := by
    rw [vEx_apply]
    push_cast
    rfl
  have hlog : Complex.log (wEx (x : ℂ)) = ((Real.log ((2 - x) / (1 - x)) : ℝ) : ℂ) := by
    rw [hw]
    exact (Complex.ofReal_log (div_pos hx2_pos hx1_pos).le).symm
  have hu_re : (uEx (x : ℂ)).re = Real.log ((2 - x) / (2 * (1 - x))) := by
    rw [uEx_apply, hlog]
    simp only [Complex.sub_re, Complex.ofReal_re]
    rw [← Real.log_div (div_pos hx2_pos hx1_pos).ne' two_ne_zero, div_div, mul_comm (1 - x) 2]
  have hv_im : (vEx (x : ℂ)).im = 0 := by rw [hv, Complex.ofReal_im]
  rw [fEx_eq_re_uEx_add_I_im_vEx, hu_re, hv_im, Complex.ofReal_zero, mul_zero, add_zero]

/-- For every `y ≥ 0`, there is `x ∈ [0, 1)` with `fEx x = y`. -/
theorem exists_mem_ball_fEx_eq_ofReal {y : ℝ} (hy : 0 ≤ y) :
    ∃ x ∈ Ico (0 : ℝ) 1, (x : ℂ) ∈ ball (0 : ℂ) 1 ∧ fEx (x : ℂ) = (y : ℂ) := by
  let e : ℝ := Real.exp y
  have he1 : 1 ≤ e := Real.one_le_exp hy
  have hden_pos : 0 < 2 * e - 1 := by linarith
  let x : ℝ := 2 * (e - 1) / (2 * e - 1)
  have hx_nonneg : 0 ≤ x := div_nonneg (by linarith) hden_pos.le
  have hx_lt_one : x < 1 := by
    rw [div_lt_one hden_pos]
    linarith
  have hx_mem : x ∈ Ico (0 : ℝ) 1 := ⟨hx_nonneg, hx_lt_one⟩
  have hball : (x : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hx_nonneg]
    exact hx_lt_one
  refine ⟨x, hx_mem, hball, ?_⟩
  rw [fEx_ofReal_nonneg hx_mem]
  have h1x : 1 - x = 1 / (2 * e - 1) := by
    dsimp only [x]
    field_simp [hden_pos.ne']
    ring
  have h2x : 2 - x = 2 * e / (2 * e - 1) := by
    dsimp only [x]
    field_simp [hden_pos.ne']
    ring
  have hratio : (2 - x) / (2 * (1 - x)) = e := by
    rw [h1x, h2x]
    field_simp [hden_pos.ne']
  rw [hratio]
  dsimp only [e]
  rw [Real.log_exp]

/-- `fEx` is non-constant on `ball (0 : ℂ) 1`. -/
theorem not_const_fEx : ¬ ∃ c : ℂ, ∀ z ∈ ball (0 : ℂ) 1, fEx z = c := by
  rintro ⟨c, hc⟩
  obtain ⟨x₀, _, hx₀_ball, hx₀_eq⟩ := exists_mem_ball_fEx_eq_ofReal (le_refl 0)
  obtain ⟨x₁, _, hx₁_ball, hx₁_eq⟩ := exists_mem_ball_fEx_eq_ofReal zero_le_one
  have h0 : (0 : ℂ) = c := hx₀_eq.symm.trans (hc (x₀ : ℂ) hx₀_ball)
  have h1 : (1 : ℂ) = c := hx₁_eq.symm.trans (hc (x₁ : ℂ) hx₁_ball)
  exact zero_ne_one (h0.trans h1.symm)

/-! ### Boundary blowup, preimage separation, and derivative bounds -/

/-- Lower bound `log (1 / (2 * ‖1 - z‖)) ≤ (fEx z).re` for `z ∈ ball 0 1`. -/
theorem re_fEx_ge_of_mem_ball {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    Real.log (1 / (2 * ‖1 - z‖)) ≤ (fEx z).re := by
  have h1z : 1 - z ≠ 0 := one_sub_ne_zero_of_mem_ball hz
  have h2z : 2 - z ≠ 0 := two_sub_ne_zero_of_mem_ball hz
  have h1z_pos : 0 < ‖1 - z‖ := norm_pos_iff.mpr h1z
  have hw_ne : wEx z ≠ 0 := by
    rw [wEx_apply]
    exact div_ne_zero h2z h1z
  have hre : (fEx z).re = Real.log (‖2 - z‖ / (2 * ‖1 - z‖)) := by
    rw [fEx_eq_re_uEx_add_I_im_vEx, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    simp only [zero_mul, mul_zero, sub_self, add_zero, uEx_apply, Complex.sub_re,
      Complex.ofReal_re, Complex.log_re, wEx_apply, norm_div]
    rw [← Real.log_div (div_pos (norm_pos_iff.mpr h2z) h1z_pos).ne' two_ne_zero, div_div,
      mul_comm ‖1 - z‖ 2]
  rw [hre]
  have h2_ge : 1 ≤ ‖2 - z‖ := by
    have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hsub := norm_sub_norm_le (2 : ℂ) z
    have h2n : ‖(2 : ℂ)‖ = 2 := by norm_num
    linarith
  exact Real.log_le_log (div_pos one_pos (by positivity))
    (div_le_div_of_nonneg_right h2_ge (by positivity))

/-- Preimage separation: if `z ∈ ball 0 1` and `‖fEx z‖ ≤ R`, then
`‖1 - z‖ ≥ (1 / 2) * exp (-R)`. -/
private lemma norm_one_sub_ge_of_mem_ball_of_norm_le {z : ℂ} {R : ℝ}
    (hz : z ∈ ball (0 : ℂ) 1) (hfz : ‖fEx z‖ ≤ R) :
    (1 / 2 : ℝ) * Real.exp (-R) ≤ ‖1 - z‖ := by
  have h1z_pos : 0 < ‖1 - z‖ := norm_pos_iff.mpr (one_sub_ne_zero_of_mem_ball hz)
  have hlog : Real.log (1 / (2 * ‖1 - z‖)) ≤ R :=
    (re_fEx_ge_of_mem_ball hz).trans ((Complex.re_le_norm (fEx z)).trans hfz)
  have hexp : 1 / (2 * ‖1 - z‖) ≤ Real.exp R := by
    calc
      1 / (2 * ‖1 - z‖) = Real.exp (Real.log (1 / (2 * ‖1 - z‖))) :=
        (Real.exp_log (div_pos one_pos (by positivity))).symm
      _ ≤ Real.exp R := Real.exp_le_exp.mpr hlog
  rw [Real.exp_neg, ← div_eq_mul_inv, one_div, div_le_iff₀ (Real.exp_pos R)]
  have h := (div_le_iff₀ (by positivity : 0 < 2 * ‖1 - z‖)).mp hexp
  linarith

private lemma iteratedDeriv_inv_const_sub_complex (a : ℂ) :
    ∀ (n : ℕ) {z : ℂ}, z ≠ a →
      iteratedDeriv n (fun w : ℂ ↦ (a - w)⁻¹) z = (n.factorial : ℂ) * (a - z)⁻¹ ^ (n + 1)
  | 0, z, _ => by simp
  | n + 1, z, hz => by
      have hev : iteratedDeriv n (fun w : ℂ ↦ (a - w)⁻¹) =ᶠ[𝓝 z]
          fun w : ℂ ↦ (n.factorial : ℂ) * (a - w)⁻¹ ^ (n + 1) := by
        filter_upwards [eventually_ne_nhds hz] with w hw
        exact iteratedDeriv_inv_const_sub_complex a n hw
      rw [iteratedDeriv_succ, hev.deriv_eq]
      have haz : a - z ≠ 0 := sub_ne_zero.mpr hz.symm
      have hsub : HasDerivAt (fun w : ℂ ↦ a - w) (-1) z :=
        (hasDerivAt_id z).const_sub a
      have hinv : HasDerivAt (fun w : ℂ ↦ (a - w)⁻¹) ((a - z)⁻¹ ^ 2) z := by
        convert hsub.inv haz using 1
        field_simp [haz]
      have hpow : HasDerivAt (fun w : ℂ ↦ (a - w)⁻¹ ^ (n + 1))
          (((n + 1 : ℕ) : ℂ) * (a - z)⁻¹ ^ (n + 2)) z := by
        convert hinv.pow (n + 1) using 1
        rw [Nat.add_sub_cancel]
        ring
      rw [(hpow.const_mul (n.factorial : ℂ)).deriv, Nat.factorial_succ]
      push_cast
      ring

/-- Exact formula for `iteratedDeriv m uEx z` on `ball (0 : ℂ) 1` (`1 ≤ m`). -/
theorem iteratedDeriv_uEx_eq {m : ℕ} (hm : 1 ≤ m) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    iteratedDeriv m uEx z =
      (((m - 1).factorial : ℕ) : ℂ) * ((1 - z)⁻¹ ^ m - (2 - z)⁻¹ ^ m) := by
  cases m with
  | zero => omega
  | succ k =>
      have hev : deriv uEx =ᶠ[𝓝 z] fun w : ℂ ↦ (1 - w)⁻¹ - (2 - w)⁻¹ := by
        filter_upwards [isOpen_ball.mem_nhds hz] with w hw
        have h1w : 1 - w ≠ 0 := one_sub_ne_zero_of_mem_ball hw
        have h2w : 2 - w ≠ 0 := two_sub_ne_zero_of_mem_ball hw
        rw [deriv_uEx_of_mem_ball hw]
        field_simp [h1w, h2w]
        ring
      have h1z : z ≠ 1 := (sub_ne_zero.mp (one_sub_ne_zero_of_mem_ball hz)).symm
      have h2z : z ≠ 2 := (sub_ne_zero.mp (two_sub_ne_zero_of_mem_ball hz)).symm
      have ha1 : AnalyticAt ℂ (fun w : ℂ ↦ (1 - w)⁻¹) z :=
        (analyticAt_const.sub analyticAt_id).inv (one_sub_ne_zero_of_mem_ball hz)
      have ha2 : AnalyticAt ℂ (fun w : ℂ ↦ (2 - w)⁻¹) z :=
        (analyticAt_const.sub analyticAt_id).inv (two_sub_ne_zero_of_mem_ball hz)
      rw [iteratedDeriv_succ', hev.iteratedDeriv_eq k]
      change iteratedDeriv k ((fun w : ℂ ↦ (1 - w)⁻¹) - (fun w : ℂ ↦ (2 - w)⁻¹)) z = _
      rw [iteratedDeriv_sub (ha1.contDiffAt.of_le le_top) (ha2.contDiffAt.of_le le_top),
        iteratedDeriv_inv_const_sub_complex 1 k h1z,
        iteratedDeriv_inv_const_sub_complex 2 k h2z]
      simp only [Nat.add_sub_cancel]
      ring

/-- Exact formula for `iteratedDeriv m vEx z` on `ball (0 : ℂ) 1` (`1 ≤ m`). -/
theorem iteratedDeriv_vEx_eq {m : ℕ} (hm : 1 ≤ m) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    iteratedDeriv m vEx z = (m.factorial : ℂ) * (1 - z)⁻¹ ^ (m + 1) := by
  cases m with
  | zero => omega
  | succ k =>
      have hev : vEx =ᶠ[𝓝 z] fun w : ℂ ↦ (1 - w)⁻¹ - 1 := by
        filter_upwards [isOpen_ball.mem_nhds hz] with w hw
        have h1w : 1 - w ≠ 0 := one_sub_ne_zero_of_mem_ball hw
        rw [vEx_apply]
        field_simp [h1w]
        ring
      have h1z : z ≠ 1 := (sub_ne_zero.mp (one_sub_ne_zero_of_mem_ball hz)).symm
      have ha1 : AnalyticAt ℂ (fun w : ℂ ↦ (1 - w)⁻¹) z :=
        (analyticAt_const.sub analyticAt_id).inv (one_sub_ne_zero_of_mem_ball hz)
      rw [hev.iteratedDeriv_eq (k + 1)]
      change iteratedDeriv (k + 1) ((fun w : ℂ ↦ (1 - w)⁻¹) - fun _ : ℂ ↦ (1 : ℂ)) z = _
      rw [iteratedDeriv_sub (ha1.contDiffAt.of_le le_top) contDiffAt_const,
        iteratedDeriv_inv_const_sub_complex 1 (k + 1) h1z, iteratedDeriv_succ', deriv_const']
      simp

private lemma harmonicAnalyticDeriv_fEx_eq {m : ℕ} (hm : 1 ≤ m) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    harmonicAnalyticDeriv fEx m z = (iteratedDeriv m uEx z + iteratedDeriv m vEx z) / 2 := by
  have heq : fEx =ᶠ[𝓝 z] fun w ↦ hEx w + conj (gEx w) :=
    Filter.Eventually.of_forall fun _ ↦ rfl
  rw [harmonicAnalyticDeriv_add_conj (analyticOnNhd_hEx z hz) (analyticOnNhd_gEx z hz) heq hm]
  have heq_h : hEx =ᶠ[𝓝 z] fun w ↦ (2 : ℂ)⁻¹ * (uEx + vEx) w :=
    Filter.Eventually.of_forall fun w ↦ by rw [hEx_apply, div_eq_inv_mul]; rfl
  have hu_cd : ContDiffAt ℂ m uEx z := (analyticOnNhd_uEx z hz).contDiffAt.of_le le_top
  have hv_cd : ContDiffAt ℂ m vEx z := (analyticOnNhd_vEx z hz).contDiffAt.of_le le_top
  rw [heq_h.iteratedDeriv_eq m, iteratedDeriv_const_mul_field (2 : ℂ)⁻¹ (uEx + vEx),
    iteratedDeriv_add hu_cd hv_cd, div_eq_inv_mul]

private lemma harmonicCoanalyticDeriv_fEx_eq {m : ℕ} (hm : 1 ≤ m) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    harmonicCoanalyticDeriv fEx m z = (iteratedDeriv m uEx z - iteratedDeriv m vEx z) / 2 := by
  have heq : fEx =ᶠ[𝓝 z] fun w ↦ hEx w + conj (gEx w) :=
    Filter.Eventually.of_forall fun _ ↦ rfl
  rw [harmonicCoanalyticDeriv_add_conj (analyticOnNhd_hEx z hz) (analyticOnNhd_gEx z hz) heq hm]
  have heq_g : gEx =ᶠ[𝓝 z] fun w ↦ (2 : ℂ)⁻¹ * (uEx - vEx) w :=
    Filter.Eventually.of_forall fun w ↦ by rw [gEx_apply, div_eq_inv_mul]; rfl
  have hu_cd : ContDiffAt ℂ m uEx z := (analyticOnNhd_uEx z hz).contDiffAt.of_le le_top
  have hv_cd : ContDiffAt ℂ m vEx z := (analyticOnNhd_vEx z hz).contDiffAt.of_le le_top
  rw [heq_g.iteratedDeriv_eq m, iteratedDeriv_const_mul_field (2 : ℂ)⁻¹ (uEx - vEx),
    iteratedDeriv_sub hu_cd hv_cd, div_eq_inv_mul]

private lemma norm_iteratedDeriv_uEx_le_of_norm_le {m : ℕ} (hm : 1 ≤ m) {z : ℂ} {R : ℝ}
    (hz : z ∈ ball (0 : ℂ) 1) (hfz : ‖fEx z‖ ≤ R) :
    ‖iteratedDeriv m uEx z‖ ≤
      ((m - 1).factorial : ℝ) * (((1 / 2 : ℝ) * Real.exp (-R))⁻¹ ^ m + 1) := by
  let δ : ℝ := (1 / 2 : ℝ) * Real.exp (-R)
  have hδ_pos : 0 < δ := by positivity
  have h1z_ge : δ ≤ ‖1 - z‖ := norm_one_sub_ge_of_mem_ball_of_norm_le hz hfz
  have h2z_ge : 1 ≤ ‖2 - z‖ := by
    have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hsub := norm_sub_norm_le (2 : ℂ) z
    have h2n : ‖(2 : ℂ)‖ = 2 := by norm_num
    linarith
  have hinv1 : ‖(1 - z)⁻¹‖ ≤ δ⁻¹ := by
    rw [norm_inv]
    exact inv_anti₀ hδ_pos h1z_ge
  have hinv2 : ‖(2 - z)⁻¹‖ ≤ 1 := by
    rw [norm_inv]
    exact inv_le_one_of_one_le₀ h2z_ge
  rw [iteratedDeriv_uEx_eq hm hz, norm_mul, Complex.norm_natCast]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  refine (norm_sub_le _ _).trans ?_
  rw [norm_pow, norm_pow]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) hinv1 m)
    ((pow_le_pow_left₀ (norm_nonneg _) hinv2 m).trans (by simp))

private lemma norm_iteratedDeriv_vEx_le_of_norm_le {m : ℕ} (hm : 1 ≤ m) {z : ℂ} {R : ℝ}
    (hz : z ∈ ball (0 : ℂ) 1) (hfz : ‖fEx z‖ ≤ R) :
    ‖iteratedDeriv m vEx z‖ ≤
      (m.factorial : ℝ) * ((1 / 2 : ℝ) * Real.exp (-R))⁻¹ ^ (m + 1) := by
  let δ : ℝ := (1 / 2 : ℝ) * Real.exp (-R)
  have hδ_pos : 0 < δ := by positivity
  have h1z_ge : δ ≤ ‖1 - z‖ := norm_one_sub_ge_of_mem_ball_of_norm_le hz hfz
  have hinv1 : ‖(1 - z)⁻¹‖ ≤ δ⁻¹ := by
    rw [norm_inv]
    exact inv_anti₀ hδ_pos h1z_ge
  rw [iteratedDeriv_vEx_eq hm hz, norm_mul, Complex.norm_natCast, norm_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hinv1 _) (Nat.cast_nonneg _)

/-- Boundedness of `‖harmonicAnalyticDeriv fEx m z‖` on `{z ∈ ball 0 1 | ‖fEx z‖ ≤ R}`. -/
theorem bddAbove_norm_harmonicAnalyticDeriv_of_norm_le (m : ℕ) (R : ℝ) :
    BddAbove ((fun z ↦ ‖harmonicAnalyticDeriv fEx m z‖) ''
      {z ∈ ball (0 : ℂ) 1 | ‖fEx z‖ ≤ R}) := by
  cases m with
  | zero =>
      refine ⟨0, ?_⟩
      rintro _ ⟨z, _, rfl⟩
      simp
  | succ k =>
      let C : ℝ := (((k.factorial : ℝ) * (((1 / 2 : ℝ) * Real.exp (-R))⁻¹ ^ (k + 1) + 1)) +
        (((k + 1).factorial : ℝ) * ((1 / 2 : ℝ) * Real.exp (-R))⁻¹ ^ (k + 2))) / 2
      refine ⟨C, ?_⟩
      rintro _ ⟨z, ⟨hz, hfz⟩, rfl⟩
      dsimp only
      rw [harmonicAnalyticDeriv_fEx_eq (Nat.succ_pos k) hz, norm_div, Complex.norm_ofNat]
      refine div_le_div_of_nonneg_right ?_ (by norm_num)
      refine (norm_add_le _ _).trans ?_
      exact add_le_add
        (norm_iteratedDeriv_uEx_le_of_norm_le (Nat.succ_pos k) hz hfz)
        (norm_iteratedDeriv_vEx_le_of_norm_le (Nat.succ_pos k) hz hfz)

/-- Boundedness of `‖harmonicCoanalyticDeriv fEx m z‖` on `{z ∈ ball 0 1 | ‖fEx z‖ ≤ R}`. -/
theorem bddAbove_norm_harmonicCoanalyticDeriv_of_norm_le (m : ℕ) (R : ℝ) :
    BddAbove ((fun z ↦ ‖harmonicCoanalyticDeriv fEx m z‖) ''
      {z ∈ ball (0 : ℂ) 1 | ‖fEx z‖ ≤ R}) := by
  cases m with
  | zero =>
      refine ⟨0, ?_⟩
      rintro _ ⟨z, _, rfl⟩
      simp
  | succ k =>
      let C : ℝ := (((k.factorial : ℝ) * (((1 / 2 : ℝ) * Real.exp (-R))⁻¹ ^ (k + 1) + 1)) +
        (((k + 1).factorial : ℝ) * ((1 / 2 : ℝ) * Real.exp (-R))⁻¹ ^ (k + 2))) / 2
      refine ⟨C, ?_⟩
      rintro _ ⟨z, ⟨hz, hfz⟩, rfl⟩
      dsimp only
      rw [harmonicCoanalyticDeriv_fEx_eq (Nat.succ_pos k) hz, norm_div, Complex.norm_ofNat]
      refine div_le_div_of_nonneg_right ?_ (by norm_num)
      refine (norm_sub_le _ _).trans ?_
      exact add_le_add
        (norm_iteratedDeriv_uEx_le_of_norm_le (Nat.succ_pos k) hz hfz)
        (norm_iteratedDeriv_vEx_le_of_norm_le (Nat.succ_pos k) hz hfz)

/-- Boundedness of `‖harmonicIteratedDeriv fEx i z‖` on `{z ∈ ball 0 1 | ‖fEx z‖ ≤ R}`. -/
lemma bddAbove_norm_harmonicIteratedDeriv_of_norm_le (i : ℕ) (R : ℝ) :
    BddAbove ((fun z ↦ ‖harmonicIteratedDeriv fEx i z‖) ''
      {z ∈ ball (0 : ℂ) 1 | ‖fEx z‖ ≤ R}) := by
  cases i with
  | zero =>
      refine ⟨max R 0, ?_⟩
      rintro _ ⟨z, ⟨_, hfz⟩, rfl⟩
      dsimp only
      rw [harmonicIteratedDeriv_zero]
      exact hfz.trans (le_max_left R 0)
  | succ k =>
      obtain ⟨Ma, hMa⟩ := bddAbove_norm_harmonicAnalyticDeriv_of_norm_le (k + 1) R
      obtain ⟨Mc, hMc⟩ := bddAbove_norm_harmonicCoanalyticDeriv_of_norm_le (k + 1) R
      refine ⟨Ma + Mc, ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      dsimp only
      rw [harmonicIteratedDeriv_succ]
      refine (norm_add_le _ _).trans ?_
      rw [Complex.norm_conj]
      exact add_le_add (hMa ⟨z, hz, rfl⟩) (hMc ⟨z, hz, rfl⟩)

/-- Uniform upper bound on `‖harmonicIteratedDeriv fEx i z‖` over `i < k` on `fEx ⁻¹' {0}`. -/
lemma exists_norm_harmonicIteratedDeriv_le_of_zero_preimage (k : ℕ) :
    ∃ M : ℝ, ∀ z ∈ ball (0 : ℂ) 1, fEx z = 0 → ∀ i < k,
      ‖harmonicIteratedDeriv fEx i z‖ ≤ M := by
  induction k with
  | zero => exact ⟨0, fun _ _ _ i hi ↦ by omega⟩
  | succ k ih =>
      obtain ⟨Mprev, hprev⟩ := ih
      obtain ⟨Mk, hMk⟩ := bddAbove_norm_harmonicIteratedDeriv_of_norm_le k 0
      refine ⟨max Mprev Mk, fun z hz hfz i hi ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl
      · exact (hprev z hz hfz i hi').trans (le_max_left _ _)
      · have hnorm0 : ‖fEx z‖ ≤ 0 := by rw [hfz, norm_zero]
        exact (hMk ⟨z, ⟨hz, hnorm0⟩, rfl⟩).trans (le_max_right _ _)

/-- Boundedness of `‖harmonicIteratedDeriv fEx i z‖` over `i < k` on
`ball 0 1 ∩ fEx ⁻¹' {0}`. -/
theorem bddAbove_norm_harmonicIteratedDeriv_of_zero_preimage (k : ℕ) :
    BddAbove {r : ℝ | ∃ z ∈ ball (0 : ℂ) 1 ∩ fEx ⁻¹' ({0} : Set ℂ),
      ∃ i < k, r = ‖harmonicIteratedDeriv fEx i z‖} := by
  obtain ⟨M, hM⟩ := exists_norm_harmonicIteratedDeriv_le_of_zero_preimage k
  refine ⟨M, ?_⟩
  rintro r ⟨z, ⟨hz, hfz⟩, i, hi, rfl⟩
  exact hM z hz (by simpa using hfz) i hi

private lemma norm_le_sum_of_mem_finset (E : Finset ℂ) {w : ℂ} (hw : w ∈ E) :
    ‖w‖ ≤ ∑ u ∈ E, ‖u‖ :=
  Finset.single_le_sum (f := fun u : ℂ ↦ ‖u‖) (fun _ _ ↦ norm_nonneg _) hw

/-- Boundedness of `harmonicExtendedSphericalDeriv fEx k` on `ball 0 1 ∩ fEx ⁻¹' E` for any
finite set `E : Finset ℂ`. -/
theorem bddAbove_harmonicExtendedSphericalDeriv_preimage (E : Finset ℂ) (k : ℕ) :
    BddAbove ((fun z ↦ harmonicExtendedSphericalDeriv fEx k z) ''
      (ball (0 : ℂ) 1 ∩ fEx ⁻¹' (E : Set ℂ))) := by
  let R : ℝ := ∑ u ∈ E, ‖u‖
  obtain ⟨Ma, hMa⟩ := bddAbove_norm_harmonicAnalyticDeriv_of_norm_le k R
  obtain ⟨Mc, hMc⟩ := bddAbove_norm_harmonicCoanalyticDeriv_of_norm_le k R
  refine ⟨max (Ma + Mc) 0, ?_⟩
  rintro _ ⟨z, ⟨hz, hfz⟩, rfl⟩
  dsimp only
  have hleR : ‖fEx z‖ ≤ R := norm_le_sum_of_mem_finset E hfz
  rw [harmonicExtendedSphericalDeriv_apply]
  have hden : 1 ≤ 1 + ‖fEx z‖ ^ (k + 1) := by
    have : 0 ≤ ‖fEx z‖ ^ (k + 1) := by positivity
    linarith
  have hnum : ‖harmonicAnalyticDeriv fEx k z‖ + ‖harmonicCoanalyticDeriv fEx k z‖ ≤ Ma + Mc :=
    add_le_add (hMa ⟨z, ⟨hz, hleR⟩, rfl⟩) (hMc ⟨z, ⟨hz, hleR⟩, rfl⟩)
  exact (div_le_self (by positivity) hden).trans (hnum.trans (le_max_left _ _))

/-- Boundedness of `harmonicExtendedSphericalDeriv fEx k z / phiEx ‖z‖ ^ k` on
`ball 0 1 ∩ fEx ⁻¹' E` for any finite set `E : Finset ℂ`. -/
theorem bddAbove_harmonicExtendedSphericalDeriv_div_phiEx_preimage (E : Finset ℂ) (k : ℕ) :
    BddAbove ((fun z ↦ harmonicExtendedSphericalDeriv fEx k z / phiEx ‖z‖ ^ k) ''
      (ball (0 : ℂ) 1 ∩ fEx ⁻¹' (E : Set ℂ))) := by
  obtain ⟨M, hM⟩ := bddAbove_harmonicExtendedSphericalDeriv_preimage E k
  refine ⟨max M 0, ?_⟩
  rintro _ ⟨z, ⟨hz, hfz⟩, rfl⟩
  dsimp only
  have hφ : 1 ≤ phiEx ‖z‖ := one_le_phiEx_of_mem_Ico ⟨norm_nonneg z, mem_ball_zero_iff.mp hz⟩
  have hden : 1 ≤ phiEx ‖z‖ ^ k := one_le_pow₀ hφ
  exact (div_le_self (harmonicExtendedSphericalDeriv_nonneg fEx k z) hden).trans
    ((hM ⟨z, ⟨hz, hfz⟩, rfl⟩).trans (le_max_left _ _))

/-- Boundedness of `harmonicSphericalDeriv fEx z / phiEx ‖z‖` on `ball 0 1 ∩ fEx ⁻¹' E` for any
finite set `E : Finset ℂ`. -/
theorem bddAbove_harmonicSphericalDeriv_div_phiEx_preimage (E : Finset ℂ) :
    BddAbove ((fun z ↦ harmonicSphericalDeriv fEx z / phiEx ‖z‖) ''
      (ball (0 : ℂ) 1 ∩ fEx ⁻¹' (E : Set ℂ))) := by
  simpa only [← harmonicExtendedSphericalDeriv_one, pow_one] using
    bddAbove_harmonicExtendedSphericalDeriv_div_phiEx_preimage E 1

/-- Boundedness of the higher-order derivative quotient
`(|h^{(k+1)}(z)| + |g^{(k+1)}(z)|) / (1 + (|h^{(k)}(z)| + |g^{(k)}(z)|)^{k+1})`
on `ball 0 1 ∩ fEx ⁻¹' E` for any finite set `E : Finset ℂ`. -/
theorem bddAbove_higherDerivRatio_preimage (E : Finset ℂ) (k : ℕ) :
    BddAbove ((fun z ↦
      (‖harmonicAnalyticDeriv fEx (k + 1) z‖ + ‖harmonicCoanalyticDeriv fEx (k + 1) z‖) /
        (1 + (‖harmonicAnalyticDeriv fEx k z‖ + ‖harmonicCoanalyticDeriv fEx k z‖) ^ (k + 1))) ''
      (ball (0 : ℂ) 1 ∩ fEx ⁻¹' (E : Set ℂ))) := by
  let R : ℝ := ∑ u ∈ E, ‖u‖
  obtain ⟨Ma, hMa⟩ := bddAbove_norm_harmonicAnalyticDeriv_of_norm_le (k + 1) R
  obtain ⟨Mc, hMc⟩ := bddAbove_norm_harmonicCoanalyticDeriv_of_norm_le (k + 1) R
  refine ⟨max (Ma + Mc) 0, ?_⟩
  rintro _ ⟨z, ⟨hz, hfz⟩, rfl⟩
  dsimp only
  have hleR : ‖fEx z‖ ≤ R := norm_le_sum_of_mem_finset E hfz
  have hden : 1 ≤ 1 + (‖harmonicAnalyticDeriv fEx k z‖ +
      ‖harmonicCoanalyticDeriv fEx k z‖) ^ (k + 1) := by
    have : 0 ≤ (‖harmonicAnalyticDeriv fEx k z‖ +
        ‖harmonicCoanalyticDeriv fEx k z‖) ^ (k + 1) := by positivity
    linarith
  have hnum : ‖harmonicAnalyticDeriv fEx (k + 1) z‖ +
      ‖harmonicCoanalyticDeriv fEx (k + 1) z‖ ≤ Ma + Mc :=
    add_le_add (hMa ⟨z, ⟨hz, hleR⟩, rfl⟩) (hMc ⟨z, ⟨hz, hleR⟩, rfl⟩)
  exact (div_le_self (by positivity) hden).trans (hnum.trans (le_max_left _ _))

/-- Boundedness of `P.eval (harmonicSphericalDeriv fEx z)` on `ball 0 1 ∩ fEx ⁻¹' E` for any
finite set `E : Finset ℂ` and any real polynomial `P`. -/
theorem bddAbove_poly_harmonicSphericalDeriv_preimage (E : Finset ℂ) (P : Polynomial ℝ) :
    BddAbove ((fun z ↦ P.eval (harmonicSphericalDeriv fEx z)) ''
      (ball (0 : ℂ) 1 ∩ fEx ⁻¹' (E : Set ℂ))) := by
  obtain ⟨M0, hM0⟩ := bddAbove_harmonicExtendedSphericalDeriv_preimage E 1
  let M : ℝ := max M0 0
  have hbdd : BddAbove ((fun t : ℝ ↦ P.eval t) '' Icc 0 M) :=
    isCompact_Icc.bddAbove_image P.continuous.continuousOn
  obtain ⟨B, hB⟩ := hbdd
  refine ⟨B, ?_⟩
  rintro _ ⟨z, ⟨hz, hfz⟩, rfl⟩
  refine hB ⟨harmonicSphericalDeriv fEx z, ⟨harmonicSphericalDeriv_nonneg fEx z, ?_⟩, rfl⟩
  rw [← harmonicExtendedSphericalDeriv_one]
  exact (hM0 ⟨z, ⟨hz, hfz⟩, rfl⟩).trans (le_max_left _ _)

/-- Boundedness of `P.eval (harmonicSphericalDeriv fEx z) / phiEx ‖z‖` on
`ball 0 1 ∩ fEx ⁻¹' E` for any finite set `E : Finset ℂ` and any real polynomial `P`. -/
theorem bddAbove_poly_harmonicSphericalDeriv_div_phiEx_preimage (E : Finset ℂ)
    (P : Polynomial ℝ) :
    BddAbove ((fun z ↦ P.eval (harmonicSphericalDeriv fEx z) / phiEx ‖z‖) ''
      (ball (0 : ℂ) 1 ∩ fEx ⁻¹' (E : Set ℂ))) := by
  obtain ⟨M0, hM0⟩ := bddAbove_harmonicExtendedSphericalDeriv_preimage E 1
  let M : ℝ := max M0 0
  have hbdd : BddAbove ((fun t : ℝ ↦ |P.eval t|) '' Icc 0 M) :=
    isCompact_Icc.bddAbove_image (continuous_abs.comp P.continuous).continuousOn
  obtain ⟨B, hB⟩ := hbdd
  refine ⟨max B 0, ?_⟩
  rintro _ ⟨z, ⟨hz, hfz⟩, rfl⟩
  have hφ : 1 ≤ phiEx ‖z‖ := one_le_phiEx_of_mem_Ico ⟨norm_nonneg z, mem_ball_zero_iff.mp hz⟩
  have hmem : harmonicSphericalDeriv fEx z ∈ Icc 0 M := by
    refine ⟨harmonicSphericalDeriv_nonneg fEx z, ?_⟩
    rw [← harmonicExtendedSphericalDeriv_one]
    exact (hM0 ⟨z, ⟨hz, hfz⟩, rfl⟩).trans (le_max_left _ _)
  have hle_abs : P.eval (harmonicSphericalDeriv fEx z) / phiEx ‖z‖ ≤
      |P.eval (harmonicSphericalDeriv fEx z)| / phiEx ‖z‖ :=
    div_le_div_of_nonneg_right (le_abs_self _) (by linarith)
  exact hle_abs.trans ((div_le_self (abs_nonneg _) hφ).trans
    ((hB ⟨harmonicSphericalDeriv fEx z, hmem, rfl⟩).trans (le_max_left _ _)))

/-! ### Failure of `φ`-normality and non-existence of rescaling limits -/

private lemma lower_bound_real_harmonicSphericalDeriv_div_phiEx {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    (1 - x) ^ (-(1 / 2 : ℝ)) / (1 + (Real.log (1 - x)) ^ 2) ≤
      harmonicSphericalDeriv fEx (x : ℂ) / phiEx ‖(x : ℂ)‖ := by
  have hx_ball : (x : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hx.1]
    exact hx.2
  have h1x_pos : 0 < 1 - x := sub_pos.mpr hx.2
  have hh_an : AnalyticAt ℂ hEx (x : ℂ) := analyticOnNhd_hEx (x : ℂ) hx_ball
  have hg_an : AnalyticAt ℂ gEx (x : ℂ) := analyticOnNhd_gEx (x : ℂ) hx_ball
  have hsph : harmonicSphericalDeriv fEx (x : ℂ) =
      (‖deriv hEx (x : ℂ)‖ + ‖deriv gEx (x : ℂ)‖) / (1 + ‖fEx (x : ℂ)‖ ^ 2) :=
    harmonicSphericalDeriv_add_conj hh_an hg_an (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hsub_deriv : deriv hEx (x : ℂ) - deriv gEx (x : ℂ) = deriv vEx (x : ℂ) := by
    have hsub : HasDerivAt (fun w ↦ hEx w - gEx w)
        (deriv hEx (x : ℂ) - deriv gEx (x : ℂ)) (x : ℂ) :=
      hh_an.differentiableAt.hasDerivAt.sub hg_an.differentiableAt.hasDerivAt
    have heq : (fun w ↦ hEx w - gEx w) = vEx := by
      ext w
      rw [hEx_apply, gEx_apply]
      ring
    rw [heq] at hsub
    exact hsub.deriv.symm
  have hnum : (1 - x)⁻¹ ^ 2 ≤ ‖deriv hEx (x : ℂ)‖ + ‖deriv gEx (x : ℂ)‖ := by
    calc
      (1 - x)⁻¹ ^ 2 = ‖((1 - (x : ℂ))⁻¹ ^ 2)‖ := by
        rw [norm_pow, norm_inv, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_of_nonneg h1x_pos.le]
      _ = ‖deriv vEx (x : ℂ)‖ := by rw [deriv_vEx_of_mem_ball hx_ball]
      _ = ‖deriv hEx (x : ℂ) - deriv gEx (x : ℂ)‖ := by rw [hsub_deriv]
      _ ≤ ‖deriv hEx (x : ℂ)‖ + ‖deriv gEx (x : ℂ)‖ := norm_sub_le _ _
  have hlog_le : ‖fEx (x : ℂ)‖ ≤ -Real.log (1 - x) := by
    rw [fEx_ofReal_nonneg hx, Complex.norm_real, Real.norm_eq_abs]
    have harg_ge : 1 ≤ (2 - x) / (2 * (1 - x)) := by
      rw [one_le_div (by positivity)]
      linarith [hx.1]
    have harg_le : (2 - x) / (2 * (1 - x)) ≤ 1 / (1 - x) := by
      rw [div_le_div_iff₀ (by positivity) h1x_pos]
      nlinarith [hx.1, h1x_pos]
    have hlog_nonneg : 0 ≤ Real.log ((2 - x) / (2 * (1 - x))) := Real.log_nonneg harg_ge
    rw [abs_of_nonneg hlog_nonneg]
    calc
      Real.log ((2 - x) / (2 * (1 - x))) ≤ Real.log (1 / (1 - x)) :=
        Real.log_le_log (by positivity) harg_le
      _ = -Real.log (1 - x) := by rw [one_div, Real.log_inv]
  have hden : 1 + ‖fEx (x : ℂ)‖ ^ 2 ≤ 1 + (Real.log (1 - x)) ^ 2 := by
    have hsq : ‖fEx (x : ℂ)‖ ^ 2 ≤ (-Real.log (1 - x)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hlog_le 2
    linarith [neg_sq (Real.log (1 - x))]
  have hφ_eq : phiEx ‖(x : ℂ)‖ = (1 - x) ^ (-(3 / 2 : ℝ)) := by
    rw [Complex.norm_real, Real.norm_of_nonneg hx.1, phiEx_apply]
  have hφ_pos : 0 < phiEx ‖(x : ℂ)‖ := by
    rw [hφ_eq]
    exact Real.rpow_pos_of_pos h1x_pos _
  have hdiv_sph : (1 - x)⁻¹ ^ 2 / (1 + (Real.log (1 - x)) ^ 2) ≤
      harmonicSphericalDeriv fEx (x : ℂ) := by
    rw [hsph]
    exact div_le_div₀ (by positivity) hnum (by positivity) hden
  have hdiv_phi : ((1 - x)⁻¹ ^ 2 / (1 + (Real.log (1 - x)) ^ 2)) / phiEx ‖(x : ℂ)‖ ≤
      harmonicSphericalDeriv fEx (x : ℂ) / phiEx ‖(x : ℂ)‖ :=
    div_le_div_of_nonneg_right hdiv_sph hφ_pos.le
  have hpow_simp : ((1 - x)⁻¹ ^ 2) / phiEx ‖(x : ℂ)‖ = (1 - x) ^ (-(1 / 2 : ℝ)) := by
    rw [hφ_eq, div_eq_mul_inv, ← Real.rpow_neg h1x_pos.le, neg_neg, ← Real.rpow_neg_one,
      ← Real.rpow_natCast ((1 - x) ^ (-1 : ℝ)) 2, ← Real.rpow_mul h1x_pos.le,
      ← Real.rpow_add h1x_pos]
    norm_num
  calc
    (1 - x) ^ (-(1 / 2 : ℝ)) / (1 + (Real.log (1 - x)) ^ 2)
        = ((1 - x)⁻¹ ^ 2 / (1 + (Real.log (1 - x)) ^ 2)) / phiEx ‖(x : ℂ)‖ := by
          rw [div_right_comm, hpow_simp]
    _ ≤ harmonicSphericalDeriv fEx (x : ℂ) / phiEx ‖(x : ℂ)‖ := hdiv_phi

/-- `fEx` is not `phiEx`-normal on `ball (0 : ℂ) 1`. -/
theorem not_isPhiNormalHarmonic_fEx : ¬ IsPhiNormalHarmonic phiEx fEx := by
  rw [isPhiNormalHarmonic_iff]
  rintro ⟨_, ⟨M, hM⟩⟩
  have hM_nonneg : 0 ≤ M := by
    have h0 : harmonicSphericalDeriv fEx 0 / phiEx ‖(0 : ℂ)‖ ≤ M :=
      hM ⟨0, mem_ball_self one_pos, rfl⟩
    rw [norm_zero] at h0
    exact (div_nonneg (harmonicSphericalDeriv_nonneg _ _)
      (phiEx_pos_of_mem_Ico ⟨le_rfl, one_pos⟩).le).trans h0
  have hbound : ∀ t ∈ Ioc (0 : ℝ) 1,
      1 ≤ M * (t ^ (1 / 2 : ℝ) + (Real.log t) ^ 2 * t ^ (1 / 2 : ℝ)) := by
    intro t ht
    have hx : 1 - t ∈ Ico (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hx_ball : ((1 - t : ℝ) : ℂ) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hx.1]
      exact hx.2
    have hleM : harmonicSphericalDeriv fEx ((1 - t : ℝ) : ℂ) / phiEx ‖((1 - t : ℝ) : ℂ)‖ ≤ M :=
      hM ⟨((1 - t : ℝ) : ℂ), hx_ball, rfl⟩
    have hlow := lower_bound_real_harmonicSphericalDeriv_div_phiEx hx
    rw [show 1 - (1 - t) = t by ring] at hlow
    have hle : t ^ (-(1 / 2 : ℝ)) / (1 + (Real.log t) ^ 2) ≤ M := hlow.trans hleM
    have hpos_den : 0 < 1 + (Real.log t) ^ 2 := by positivity
    have hmul : t ^ (-(1 / 2 : ℝ)) ≤ M * (1 + (Real.log t) ^ 2) := (div_le_iff₀ hpos_den).mp hle
    have hpow_pos : 0 < t ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos ht.1 _
    have hmul2 := mul_le_mul_of_nonneg_right hmul hpow_pos.le
    have hid : t ^ (-(1 / 2 : ℝ)) * t ^ (1 / 2 : ℝ) = 1 := by
      rw [← Real.rpow_add ht.1]
      norm_num
    rw [hid] at hmul2
    linarith [show M * (1 + (Real.log t) ^ 2) * t ^ (1 / 2 : ℝ) =
      M * (t ^ (1 / 2 : ℝ) + (Real.log t) ^ 2 * t ^ (1 / 2 : ℝ)) by ring]
  have ht_rpow : Tendsto (fun t : ℝ ↦ t ^ (1 / 2 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun t : ℝ ↦ t ^ (1 / 2 : ℝ)) 0 :=
      (continuous_id.rpow_const (fun _ ↦ Or.inr (by norm_num : (0 : ℝ) ≤ 1 / 2))).continuousAt
    have h0 : ((0 : ℝ) ^ (1 / 2 : ℝ)) = 0 := Real.zero_rpow (by norm_num)
    simpa [h0] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have ht_log : Tendsto (fun t : ℝ ↦ (Real.log t) ^ 2 * t ^ (1 / 2 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have ho : (fun t : ℝ ↦ |Real.log t| ^ (2 : ℝ)) =o[𝓝[>] 0] fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ)) :=
      isLittleO_abs_log_rpow_rpow_nhdsGT_zero 2 (by norm_num)
    refine ho.tendsto_div_nhds_zero.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have htp : 0 < t := ht
    rw [Real.rpow_two, sq_abs, Real.rpow_neg htp.le, div_inv_eq_mul]
  have hlim : Tendsto (fun t : ℝ ↦ M * (t ^ (1 / 2 : ℝ) + (Real.log t) ^ 2 * t ^ (1 / 2 : ℝ)))
      (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (ht_rpow.add ht_log)
  have hev_lt : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      M * (t ^ (1 / 2 : ℝ) + (Real.log t) ^ 2 * t ^ (1 / 2 : ℝ)) < 1 :=
    hlim.eventually (Iio_mem_nhds zero_lt_one)
  have hev_mem : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioc (0 : ℝ) 1 :=
    Ioc_mem_nhdsGT zero_lt_one
  obtain ⟨t, ht_mem, ht_lt⟩ := (hev_mem.and hev_lt).exists
  linarith [hbound t ht_mem]

private lemma wEx_mem_slitPlane_of_ball_sep {z₀ w : ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hz₀ : z₀ ∈ ball (0 : ℂ) 1) (hsep : δ ≤ ‖1 - z₀‖) (hw : w ∈ ball z₀ (δ / 2)) :
    1 - w ≠ 0 ∧ 2 - w ≠ 0 ∧ wEx w ∈ Complex.slitPlane := by
  have hdist : ‖w - z₀‖ < δ / 2 := mem_ball_iff_norm.mp hw
  have h1w_ge : δ / 2 < ‖1 - w‖ := by
    have htri : ‖1 - z₀‖ ≤ ‖1 - w‖ + ‖w - z₀‖ := by
      simpa [sub_eq_add_neg, add_assoc] using norm_add_le (1 - w) (w - z₀)
    linarith
  have h1w : 1 - w ≠ 0 := norm_pos_iff.mp (by linarith)
  have h2w_ne : 2 - w ≠ 0 := by
    have htri : ‖2 - z₀‖ ≤ ‖2 - w‖ + ‖w - z₀‖ := by
      simpa [sub_eq_add_neg, add_assoc] using norm_add_le (2 - w) (w - z₀)
    have h2z₀ : 1 ≤ ‖2 - z₀‖ := by
      have hz₀_lt : ‖z₀‖ < 1 := mem_ball_zero_iff.mp hz₀
      have hsub := norm_sub_norm_le (2 : ℂ) z₀
      have h2n : ‖(2 : ℂ)‖ = 2 := by norm_num
      linarith
    have h1z₀_le_2 : ‖1 - z₀‖ < 2 := by
      have hz₀_lt : ‖z₀‖ < 1 := mem_ball_zero_iff.mp hz₀
      have hadd := norm_sub_le (1 : ℂ) z₀
      rw [norm_one] at hadd
      linarith
    have hδ_lt_2 : δ < 2 := hsep.trans_lt h1z₀_le_2
    have h2w_pos : 0 < ‖2 - w‖ := by linarith
    exact norm_pos_iff.mp h2w_pos
  refine ⟨h1w, h2w_ne, ?_⟩
  by_contra hsl
  rw [Complex.slitPlane, mem_ofPred_eq, not_or, not_lt, not_ne_iff] at hsl
  obtain ⟨hre, him⟩ := hsl
  let t : ℝ := (wEx w).re
  have ht : t ≤ 0 := hre
  have hwt : wEx w = (t : ℂ) := Complex.ext rfl him
  rw [wEx_apply] at hwt
  have hmul : 2 - w = (t : ℂ) * (1 - w) := (div_eq_iff h1w).mp hwt
  have h1mt : (1 - t : ℝ) ≠ 0 := by linarith
  have hw_real : w = (((2 - t) / (1 - t) : ℝ) : ℂ) := by
    have h1c : (1 - (t : ℂ)) ≠ 0 := by
      have : (((1 - t : ℝ) : ℂ)) ≠ 0 := by exact_mod_cast h1mt
      simpa using this
    push_cast
    rw [eq_div_iff h1c]
    linear_combination -hmul
  have hw_im : w.im = 0 := by rw [hw_real, Complex.ofReal_im]
  have hw_re : 1 ≤ w.re := by
    rw [hw_real, Complex.ofReal_re, one_le_div (by linarith)]
    linarith
  have hz₀_re : z₀.re < 1 := by
    have hz₀_lt : ‖z₀‖ < 1 := mem_ball_zero_iff.mp hz₀
    exact (Complex.re_le_norm z₀).trans_lt hz₀_lt
  have hsq : ‖1 - z₀‖ ^ 2 ≤ ‖w - z₀‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, hw_im, zero_sub]
    have hre1 : 0 ≤ 1 - z₀.re := by linarith
    have hre2 : 1 - z₀.re ≤ w.re - z₀.re := by linarith
    nlinarith
  have hlt_sq : ‖w - z₀‖ ^ 2 < (δ / 2) ^ 2 := by
    have h0 : 0 ≤ ‖w - z₀‖ := norm_nonneg _
    nlinarith
  have hsep_sq : δ ^ 2 ≤ ‖1 - z₀‖ ^ 2 := by nlinarith
  nlinarith

private lemma norm_fderiv_fEx_le_of_ball_sep {z₀ w : ℂ} {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hz₀ : z₀ ∈ ball (0 : ℂ) 1) (hsep : δ ≤ ‖1 - z₀‖) (hw : w ∈ ball z₀ (δ / 2)) :
    DifferentiableAt ℝ fEx w ∧
      ‖fderiv ℝ fEx w‖ ≤ (δ / 2)⁻¹ * (1 / 2 : ℝ)⁻¹ + (δ / 2)⁻¹ ^ 2 := by
  obtain ⟨h1w, h2w, hsl⟩ := wEx_mem_slitPlane_of_ball_sep hδ hz₀ hsep hw
  have hu_an : AnalyticAt ℂ uEx w := analyticAt_uEx_of_slitPlane h1w hsl
  have hv_an : AnalyticAt ℂ vEx w := analyticAt_vEx_of_ne h1w
  have hh_an : AnalyticAt ℂ hEx w := by
    rw [hEx_def]; exact (hu_an.add hv_an).div_const
  have hg_an : AnalyticAt ℂ gEx w := by
    rw [gEx_def]; exact (hu_an.sub hv_an).div_const
  have hfd : DifferentiableAt ℝ fEx w := by
    rw [fEx_def]
    exact (hh_an.differentiableAt.restrictScalars ℝ).add
      (Complex.conjCLE.differentiableAt.comp w (hg_an.differentiableAt.restrictScalars ℝ))
  have h1w_ge : δ / 2 ≤ ‖1 - w‖ := by
    have hdist : ‖w - z₀‖ < δ / 2 := mem_ball_iff_norm.mp hw
    have htri : ‖1 - z₀‖ ≤ ‖1 - w‖ + ‖w - z₀‖ := by
      simpa [sub_eq_add_neg, add_assoc] using norm_add_le (1 - w) (w - z₀)
    linarith
  have h2w_ge : 1 / 2 ≤ ‖2 - w‖ := by
    have hdist : ‖w - z₀‖ < δ / 2 := mem_ball_iff_norm.mp hw
    have htri : ‖2 - z₀‖ ≤ ‖2 - w‖ + ‖w - z₀‖ := by
      simpa [sub_eq_add_neg, add_assoc] using norm_add_le (2 - w) (w - z₀)
    have h2z₀ : 1 ≤ ‖2 - z₀‖ := by
      have hz₀_lt : ‖z₀‖ < 1 := mem_ball_zero_iff.mp hz₀
      have hsub := norm_sub_norm_le (2 : ℂ) z₀
      have h2n : ‖(2 : ℂ)‖ = 2 := by norm_num
      linarith
    linarith
  have hu_deriv : deriv uEx w = ((1 - w) * (2 - w))⁻¹ :=
    (hasDerivAt_uEx_of_slitPlane h1w h2w hsl).deriv
  have hv_deriv : deriv vEx w = (1 - w)⁻¹ ^ 2 :=
    (hasDerivAt_vEx_of_ne h1w).deriv
  have hh_deriv : deriv hEx w = (deriv uEx w + deriv vEx w) / 2 := by
    rw [hEx_def]
    have hd := (hu_an.differentiableAt.hasDerivAt.add
      hv_an.differentiableAt.hasDerivAt).div_const 2
    exact hd.deriv
  have hg_deriv : deriv gEx w = (deriv uEx w - deriv vEx w) / 2 := by
    rw [gEx_def]
    have hd := (hu_an.differentiableAt.hasDerivAt.sub
      hv_an.differentiableAt.hasDerivAt).div_const 2
    exact hd.deriv
  have hu_norm : ‖deriv uEx w‖ ≤ (δ / 2)⁻¹ * (1 / 2 : ℝ)⁻¹ := by
    rw [hu_deriv, norm_inv, norm_mul, mul_inv]
    exact mul_le_mul (inv_anti₀ (half_pos hδ) h1w_ge) (inv_anti₀ (by norm_num) h2w_ge)
      (by positivity) (by positivity)
  have hv_norm : ‖deriv vEx w‖ ≤ (δ / 2)⁻¹ ^ 2 := by
    rw [hv_deriv, norm_pow, norm_inv]
    exact pow_le_pow_left₀ (by positivity) (inv_anti₀ (half_pos hδ) h1w_ge) 2
  have hsum_norm : ‖deriv hEx w‖ + ‖deriv gEx w‖ ≤
      (δ / 2)⁻¹ * (1 / 2 : ℝ)⁻¹ + (δ / 2)⁻¹ ^ 2 := by
    have hh_le : ‖deriv hEx w‖ ≤ (‖deriv uEx w‖ + ‖deriv vEx w‖) / 2 := by
      rw [hh_deriv, norm_div, Complex.norm_ofNat]
      exact div_le_div_of_nonneg_right (norm_add_le _ _) (by norm_num)
    have hg_le : ‖deriv gEx w‖ ≤ (‖deriv uEx w‖ + ‖deriv vEx w‖) / 2 := by
      rw [hg_deriv, norm_div, Complex.norm_ofNat]
      exact div_le_div_of_nonneg_right (norm_sub_le _ _) (by norm_num)
    linarith
  refine ⟨hfd, ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ξ ↦ ?_⟩
  rw [Complex.fderiv_apply_eq_planarWirtingerDeriv_add_planarWirtingerDerivBar]
  have hW1 : Complex.planarWirtingerDeriv fEx w = deriv hEx w := by
    rw [fEx_def]
    exact Complex.planarWirtingerDeriv_add_conj hh_an.differentiableAt hg_an.differentiableAt
  have hW2 : Complex.planarWirtingerDerivBar fEx w = conj (deriv gEx w) := by
    rw [fEx_def]
    exact Complex.planarWirtingerDerivBar_add_conj hh_an.differentiableAt hg_an.differentiableAt
  rw [hW1, hW2]
  calc
    ‖deriv hEx w * ξ + conj (deriv gEx w) * conj ξ‖
        ≤ ‖deriv hEx w * ξ‖ + ‖conj (deriv gEx w) * conj ξ‖ := norm_add_le _ _
    _ = (‖deriv hEx w‖ + ‖deriv gEx w‖) * ‖ξ‖ := by
        rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj]; ring
    _ ≤ ((δ / 2)⁻¹ * (1 / 2 : ℝ)⁻¹ + (δ / 2)⁻¹ ^ 2) * ‖ξ‖ :=
        mul_le_mul_of_nonneg_right hsum_norm (norm_nonneg _)

/-- Non-existence of non-constant harmonic rescaling limits for `(phiEx, fEx)`. -/
theorem not_exists_rescaling_fEx :
    ¬ ∃ (z : ℕ → ℂ) (ρ : ℕ → ℝ) (F : ℂ → ℂ),
      (∀ n, z n ∈ ball (0 : ℂ) 1) ∧
      (∀ n, 0 < ρ n) ∧
      Tendsto ρ atTop (𝓝 0) ∧
      HarmonicOnNhd F univ ∧
      (¬ ∃ c : ℂ, ∀ ζ, F ζ = c) ∧
      TendstoLocallyUniformlyOn
        (fun n ζ ↦ fEx (z n + (ρ n : ℂ) * ζ / (phiEx ‖z n‖ : ℂ))) F atTop univ := by
  rintro ⟨z, ρ, F, hz, hρ_pos, hρ_lim, _, hF_nonconst, hlim⟩
  have hpt : ∀ ζ : ℂ,
      Tendsto (fun n ↦ fEx (z n + (ρ n : ℂ) * ζ / (phiEx ‖z n‖ : ℂ))) atTop (𝓝 (F ζ)) :=
    fun ζ ↦ hlim.tendsto_at (mem_univ ζ)
  have h0_lim : Tendsto (fun n ↦ fEx (z n)) atTop (𝓝 (F 0)) := by
    simpa only [mul_zero, zero_div, add_zero] using hpt 0
  let R : ℝ := ‖F 0‖ + 1
  have hR_pos : 0 < R := by positivity
  have hev_norm : ∀ᶠ n in atTop, ‖fEx (z n)‖ ≤ R := by
    have hnorm_lim : Tendsto (fun n ↦ ‖fEx (z n)‖) atTop (𝓝 ‖F 0‖) := h0_lim.norm
    exact (hnorm_lim.eventually (Iio_mem_nhds (by linarith : ‖F 0‖ < R))).mono fun _ hn ↦ hn.le
  let δ : ℝ := (1 / 2 : ℝ) * Real.exp (-R)
  have hδ_pos : 0 < δ := by positivity
  have hδ_le_one : δ ≤ 1 := by
    have hexp : Real.exp (-R) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    dsimp only [δ]
    linarith
  have hev_sep : ∀ᶠ n in atTop, δ ≤ ‖1 - z n‖ :=
    hev_norm.mono fun n hn ↦ norm_one_sub_ge_of_mem_ball_of_norm_le (hz n) hn
  let C : ℝ := (δ / 2)⁻¹ * (1 / 2 : ℝ)⁻¹ + (δ / 2)⁻¹ ^ 2
  have hC_nonneg : 0 ≤ C := by positivity
  have hconst : ∀ ζ : ℂ, F ζ = F 0 := by
    intro ζ
    have hev_step : ∀ᶠ n in atTop,
        ‖(ρ n : ℂ) * ζ / (phiEx ‖z n‖ : ℂ)‖ < δ / 2 := by
      have hmul_lim : Tendsto (fun n ↦ ρ n * ‖ζ‖) atTop (𝓝 0) := by
        simpa only [zero_mul] using hρ_lim.mul_const ‖ζ‖
      refine (hmul_lim.eventually (Iio_mem_nhds (half_pos hδ_pos))).mono fun n hn ↦ ?_
      have hφ_ge : 1 ≤ phiEx ‖z n‖ :=
        one_le_phiEx_of_mem_Ico ⟨norm_nonneg (z n), mem_ball_zero_iff.mp (hz n)⟩
      have hstep_le : ‖(ρ n : ℂ) * ζ / (phiEx ‖z n‖ : ℂ)‖ ≤ ρ n * ‖ζ‖ := by
        rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (hρ_pos n).le, Real.norm_of_nonneg (by linarith)]
        exact div_le_self (mul_nonneg (hρ_pos n).le (norm_nonneg ζ)) hφ_ge
      exact hstep_le.trans_lt hn
    have hev_diff : ∀ᶠ n in atTop,
        ‖fEx (z n + (ρ n : ℂ) * ζ / (phiEx ‖z n‖ : ℂ)) - fEx (z n)‖ ≤
          C * (ρ n * ‖ζ‖) := by
      refine (hev_sep.and hev_step).mono fun n ⟨hn_sep, hn_step⟩ ↦ ?_
      have hmem₀ : z n ∈ ball (z n) (δ / 2) := mem_ball_self (half_pos hδ_pos)
      have hmem₁ : z n + (ρ n : ℂ) * ζ / (phiEx ‖z n‖ : ℂ) ∈ ball (z n) (δ / 2) := by
        simpa [mem_ball_iff_norm] using hn_step
      have hmvt := (convex_ball (z n) (δ / 2)).norm_image_sub_le_of_norm_fderiv_le
        (fun w hw ↦ (norm_fderiv_fEx_le_of_ball_sep hδ_pos hδ_le_one (hz n) hn_sep hw).1)
        (fun w hw ↦ (norm_fderiv_fEx_le_of_ball_sep hδ_pos hδ_le_one (hz n) hn_sep hw).2)
        hmem₀ hmem₁
      rw [add_sub_cancel_left] at hmvt
      have hφ_ge : 1 ≤ phiEx ‖z n‖ :=
        one_le_phiEx_of_mem_Ico ⟨norm_nonneg (z n), mem_ball_zero_iff.mp (hz n)⟩
      have hstep_le : ‖(ρ n : ℂ) * ζ / (phiEx ‖z n‖ : ℂ)‖ ≤ ρ n * ‖ζ‖ := by
        rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (hρ_pos n).le, Real.norm_of_nonneg (by linarith)]
        exact div_le_self (mul_nonneg (hρ_pos n).le (norm_nonneg ζ)) hφ_ge
      exact hmvt.trans (mul_le_mul_of_nonneg_left hstep_le hC_nonneg)
    have hdiff_zero :
        Tendsto (fun n ↦ fEx (z n + (ρ n : ℂ) * ζ / (phiEx ‖z n‖ : ℂ)) - fEx (z n))
          atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hC_lim : Tendsto (fun n ↦ C * (ρ n * ‖ζ‖)) atTop (𝓝 0) := by
        simpa only [zero_mul, mul_zero] using tendsto_const_nhds.mul (hρ_lim.mul_const ‖ζ‖)
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hC_lim
        (Eventually.of_forall fun _ ↦ norm_nonneg _) hev_diff
    have hdiff_F :
        Tendsto (fun n ↦ fEx (z n + (ρ n : ℂ) * ζ / (phiEx ‖z n‖ : ℂ)) - fEx (z n))
          atTop (𝓝 (F ζ - F 0)) :=
      (hpt ζ).sub h0_lim
    exact sub_eq_zero.mp (tendsto_nhds_unique hdiff_F hdiff_zero)
  exact hF_nonconst ⟨F 0, hconst⟩

end

end Papers.arxiv_2609_19829
