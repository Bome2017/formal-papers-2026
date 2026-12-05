module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muneya Matsui, "Can we further improve the
   central limit theorem for stationary $\rho$-mixing sequences $?$", arXiv:2609.04638,
   https://arxiv.org/abs/2609.04638. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_04638.MainCLT
public import PaperLib.Analysis.Asymptotics.RegularVariation

import Mathlib.Analysis.Calculus.MeanValue

/-!
Copyright (c) 2026 Muneya Matsui (original LaTeX source, `arXiv:2609.04638`, CC BY 4.0)
and the Formal Papers contributors (Lean 4 formalization).
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0).
See `SOURCE_LICENSE.txt`.

# Classical Central Limit Theorems under $\rho$-Mixing (`arXiv:2609.04638v1`)

This module deduces Peligrad's 1987 general central limit theorem (`peligrad_1987_clt_thm`) from
the main theorem (`thm_main1`), and
establishes Ibragimov's 1975 variance slow-variation theorem (`thm_Ibragimov_slowlyVarying`) and
central limit theorem (`thm_Ibragimov`) from Muneya Matsui, *"Can we
further improve the central limit theorem for stationary $\rho$-mixing sequences $?$"*,
`arXiv:2609.04638v1`, under the standard Lean axioms.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2609_04638

section ClassicalCLTHelpers

private lemma neg_log_one_sub_le_div {x b : ℝ} (hx0 : 0 ≤ x) (hxb : x ≤ b) (hb1 : b < 1) :
    -Real.log (1 - x) ≤ x / (1 - b) := by
  let f : ℝ → ℝ := fun t ↦ t / (1 - b) + Real.log (1 - t)
  have hf_cont : ContinuousOn f (Set.Icc 0 b) := by
    intro t ht
    have h1mt : 1 - t ≠ 0 := by linarith [ht.2]
    exact ((continuousAt_id.div_const (1 - b)).add
      ((Real.continuousAt_log h1mt).comp
        (continuousAt_const.sub continuousAt_id))).continuousWithinAt
  have hf_deriv : ∀ t ∈ Set.Ioo 0 b,
      HasDerivAt f ((1 - b)⁻¹ - (1 - t)⁻¹) t := by
    intro t ht
    have h1mt : 1 - t ≠ 0 := by linarith [ht.2]
    have hlin : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) t :=
      ((hasDerivAt_id t).const_sub (1 : ℝ)).congr_deriv (by norm_num)
    have hlog := (Real.hasDerivAt_log h1mt).comp t hlin
    have hd := ((hasDerivAt_id t).div_const (1 - b)).add hlog
    refine hd.congr_deriv ?_
    ring
  have hf_mono : MonotoneOn f (Set.Icc 0 b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 b) hf_cont ?_ ?_
    · rw [interior_Icc]
      exact fun t ht ↦ (hf_deriv t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      rw [(hf_deriv t ht).deriv]
      have h1mb_pos : 0 < 1 - b := by linarith
      have h1mt_ge : 1 - b ≤ 1 - t := by linarith [ht.2]
      have hinv : (1 - t)⁻¹ ≤ (1 - b)⁻¹ := inv_anti₀ h1mb_pos h1mt_ge
      linarith
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 b := ⟨le_rfl, hx0.trans hxb⟩
  have hx_mem : x ∈ Set.Icc 0 b := ⟨hx0, hxb⟩
  have hle := hf_mono h0_mem hx_mem hx0
  dsimp only [f] at hle
  simp only [zero_div, sub_zero, Real.log_one, add_zero] at hle
  linarith

private lemma one_sub_quarter_cube_gt {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    1 - η < (1 - η / 4) ^ 3 := by
  have hsq : η ^ 3 ≤ η ^ 2 := by nlinarith
  nlinarith

private lemma truncArg_le_sqrt {Ω : Type*} [MeasurableSpace Ω]
    (X : ℤ → Ω → ℝ) (μ : Measure Ω) (ellUnder : ℕ → ℝ) (k₀ : ℕ)
    {δ : ℝ} (hδ0 : 0 < δ) {n : ℕ} (hn : 1 ≤ n)
    (hrho_lt : ∀ i ∈ Finset.Icc k₀ (intPart (log2 (n : ℝ))),
      rhoCoeff X μ (twoStar ellUnder i) < 1) :
    truncArg X μ ellUnder k₀ δ n ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
  rw [truncArg_def]
  have hd_ge1 : 1 ≤ hDelta X μ δ n := hDelta_ge_one X μ δ n
  have hD_ge1 : 1 ≤ hD X μ ellUnder k₀ n := hD_ge_one X μ ellUnder k₀ n hrho_lt
  have hDp_ge1 : 1 ≤ hD X μ ellUnder k₀ n ^ ((2 + δ) / 4) :=
    Real.one_le_rpow hD_ge1 (by positivity)
  have hprod_ge1 : 1 ≤ hDelta X μ δ n * hD X μ ellUnder k₀ n ^ ((2 + δ) / 4) :=
    one_le_mul_of_one_le_of_one_le hd_ge1 hDp_ge1
  have hpow_le1 : (hDelta X μ δ n * hD X μ ellUnder k₀ n ^ ((2 + δ) / 4)) ^ (-(1 / δ)) ≤ 1 := by
    rw [Real.rpow_neg (by positivity), inv_le_one_iff₀]
    exact Or.inr (Real.one_le_rpow hprod_ge1 (by positivity))
  have hn_nn : 0 ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by positivity
  calc
    (n : ℝ) ^ (1 / 2 : ℝ) *
        (hDelta X μ δ n * hD X μ ellUnder k₀ n ^ ((2 + δ) / 4)) ^ (-(1 / δ))
        ≤ (n : ℝ) ^ (1 / 2 : ℝ) * 1 := mul_le_mul_of_nonneg_left hpow_le1 hn_nn
    _ = (n : ℝ) ^ (1 / 2 : ℝ) := mul_one _

end ClassicalCLTHelpers

/-- Peligrad's general central limit theorem (`\label{peligrad:1987:clt:thm}` in
`arXiv:2609.04638v1`): if $(X_t)_{t \in \mathbb{Z}}$ satisfies `\label{condition:Ibragimov}` and
$g : [0, \infty) \to [0, \infty)$ is non-decreasing with $\mathbb{E}[X_0^2 g(|X_0|)] < \infty$ and
$$g(n^{1/2}) \gg \exp\Bigl(\frac{2}{1 - \eta} \sum_{i = 1}^{[\log_2 n]} \rho(2^i)\Bigr)$$
for some $\eta \in (0, 1)$, then $S_n / \sigma_n \xrightarrow{d} \mathcal{N}(0, 1)$. -/
theorem peligrad_1987_clt_thm {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hX : IbragimovCondition X μ)
    {g : ℝ → ℝ} (hg_nonneg : ∀ x : ℝ, 0 ≤ x → 0 ≤ g x)
    (hg_mono : MonotoneOn g (Set.Ici 0))
    (hg_int : Integrable (fun ω ↦ X 0 ω ^ 2 * g |X 0 ω|) μ)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    (hg_rate : ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ᶠ n : ℕ in atTop,
      c₀ * Real.exp
        (2 * (∑ i ∈ Finset.Icc 1 (intPart (log2 (n : ℝ))), rhoCoeff X μ (2 ^ i)) / (1 - η)) ≤
        g ((n : ℝ) ^ (1 / 2 : ℝ)))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun n : ℕ ↦ fun ω ↦ partialSum X n ω / partialSumStd X μ n) atTop Z (fun _ ↦ μ) P' := by
  obtain ⟨c₁, c₂, _hc₁_pos, hc₂_pos, hpel⟩ :=
    peligrad_lemma1 hX (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)
  have hunder : ∀ n : ℕ, 1 ≤ n →
      (n : ℝ) * underlineH X μ c₂ (1 / 4) (1 / 2) n ≤ sigma X μ n ^ 2 :=
    fun n hn ↦ (hpel n hn).2
  let ellUnder : ℕ → ℝ := underlineEll qZero (underlineH X μ c₂ (1 / 4) (1 / 2))
  have hstar_half := twoStar_eventually_ge_rpow_one_sub hX hc₂_pos (ε₁ := 1 / 4) (ε₂ := 1 / 2)
    (by norm_num) (by norm_num) (fun m _ ↦ qZero_pos m) qZero_isSlowlyVarying
    (θ := 1 / 2) (by norm_num) (by norm_num)
  have hstar_top : Tendsto (fun i : ℕ ↦ twoStar ellUnder i) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    obtain ⟨K, hK⟩ := eventually_atTop.mp hstar_half
    refine ⟨max K (2 * b + 2), fun i hi ↦ ?_⟩
    have hiK : K ≤ i := (le_max_left _ _).trans hi
    have hib : b ≤ intPart ((1 - 1 / 2 : ℝ) * (i : ℝ)) := by
      rw [intPart_def, Nat.le_floor_iff (by positivity)]
      have : (2 * b + 2 : ℝ) ≤ (i : ℝ) := by exact_mod_cast (le_max_right K _).trans hi
      linarith
    exact (hib.trans Nat.lt_two_pow_self.le).trans (hK i hiK)
  have hrho_small : ∀ᶠ i : ℕ in atTop, rhoCoeff X μ (twoStar ellUnder i) ≤ η / 4 := by
    obtain ⟨K, hK⟩ := eventually_atTop.mp
      ((tendsto_order.mp hX.rho_tendsto_zero).2 (η / 4) (by positivity))
    filter_upwards [hstar_top.eventually_ge_atTop K] with i hi
    exact (hK _ hi).le
  have hstar_alpha := twoStar_eventually_ge_rpow_one_sub hX hc₂_pos (ε₁ := 1 / 4) (ε₂ := 1 / 2)
    (by norm_num) (by norm_num) (fun m _ ↦ qZero_pos m) qZero_isSlowlyVarying
    (θ := η / 4) (by positivity) (by linarith)
  have h1m4_pos : 0 < 1 - η / 4 := by linarith
  have h1m4_lt1 : 1 - η / 4 < 1 := by linarith
  let K_int : ℕ := Nat.ceil (1 / (1 - η / 4)) + 1
  have hK_int : ∀ i : ℕ, K_int ≤ i → 1 ≤ intPart ((1 - η / 4) * (i : ℝ)) := by
    intro i hi
    rw [intPart_def, Nat.le_floor_iff (by positivity)]
    have h1 : 1 / (1 - η / 4) ≤ (i : ℝ) := by
      have hceil : 1 / (1 - η / 4) ≤ (Nat.ceil (1 / (1 - η / 4)) : ℝ) := Nat.le_ceil _
      exact hceil.trans (by exact_mod_cast (Nat.le_succ _).trans hi)
    have h2 := (div_le_iff₀' h1m4_pos).mp h1
    linarith
  have hEv_k : ∀ᶠ i : ℕ in atTop,
      rhoCoeff X μ (twoStar ellUnder i) ≤ η / 4 ∧
      2 ^ intPart ((1 - η / 4) * (i : ℝ)) ≤ twoStar ellUnder i ∧
      1 ≤ intPart ((1 - η / 4) * (i : ℝ)) := by
    filter_upwards [hrho_small, hstar_alpha, eventually_ge_atTop K_int] with i hr hs hki
    exact ⟨hr, hs, hK_int i hki⟩
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp hEv_k
  have hrho_lt1 : ∀ k : ℕ, k₀ ≤ k → rhoCoeff X μ (twoStar ellUnder k) < 1 := fun k hk ↦
    (hk₀ k hk).1.trans_lt (by linarith)
  have hhD_bound : ∀ n : ℕ, 1 ≤ n →
      Real.log (hD X μ ellUnder k₀ n) ≤
        2 / (1 - η / 4) ^ 2 +
          (2 / (1 - η / 4) ^ 2) *
            ∑ s ∈ Finset.Icc 1 (intPart (log2 (n : ℝ))), rhoCoeff X μ (2 ^ s) := by
    intro n _hn
    set r : ℕ := intPart (log2 (n : ℝ))
    have hlog_eq : Real.log (hD X μ ellUnder k₀ n) =
        2 * ∑ i ∈ Finset.Icc k₀ r, (-Real.log (1 - rhoCoeff X μ (twoStar ellUnder i))) := by
      rw [hD_def, Real.log_exp, Finset.sum_neg_distrib]; ring
    have hsum1 : ∑ i ∈ Finset.Icc k₀ r, (-Real.log (1 - rhoCoeff X μ (twoStar ellUnder i))) ≤
        (1 / (1 - η / 4)) *
          ∑ i ∈ Finset.Icc k₀ r, rhoCoeff X μ (2 ^ intPart ((1 - η / 4) * (i : ℝ))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hik₀ : k₀ ≤ i := (Finset.mem_Icc.mp hi).1
      obtain ⟨hri, hsi, _⟩ := hk₀ i hik₀
      have hneglog : -Real.log (1 - rhoCoeff X μ (twoStar ellUnder i)) ≤
          rhoCoeff X μ (twoStar ellUnder i) / (1 - η / 4) :=
        neg_log_one_sub_le_div (rhoCoeff_nonneg X μ _) hri (by linarith : η / 4 < 1)
      have hanti : rhoCoeff X μ (twoStar ellUnder i) ≤
          rhoCoeff X μ (2 ^ intPart ((1 - η / 4) * (i : ℝ))) :=
        rhoCoeff_anti X μ hsi
      calc
        -Real.log (1 - rhoCoeff X μ (twoStar ellUnder i))
            ≤ rhoCoeff X μ (twoStar ellUnder i) / (1 - η / 4) := hneglog
        _ ≤ rhoCoeff X μ (2 ^ intPart ((1 - η / 4) * (i : ℝ))) / (1 - η / 4) :=
              div_le_div_of_nonneg_right hanti h1m4_pos.le
        _ = (1 / (1 - η / 4)) * rhoCoeff X μ (2 ^ intPart ((1 - η / 4) * (i : ℝ))) := by ring
    have habel := abel_floor_sum_le_simple (α := 1 - η / 4) h1m4_pos h1m4_lt1
      (f := fun s ↦ rhoCoeff X μ (2 ^ s)) (fun s ↦ rhoCoeff_nonneg X μ (2 ^ s))
      (fun _ _ _ _ hij ↦ rhoCoeff_anti X μ (Nat.pow_le_pow_right (by norm_num) hij)) k₀ r
      (fun i hi ↦ (hk₀ i (Finset.mem_Icc.mp hi).1).2.2)
      (fun i hi ↦ by
        rw [intPart_def]
        exact Nat.floor_le_of_le (by
          have hir : (i : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr (Finset.mem_Icc.mp hi).2
          nlinarith))
    have hrho1 : rhoCoeff X μ (2 ^ 1) ≤ 1 := rhoCoeff_le_one X μ (2 ^ 1)
    have hsum2 : ∑ i ∈ Finset.Icc k₀ r, rhoCoeff X μ (2 ^ intPart ((1 - η / 4) * (i : ℝ))) ≤
        (1 / (1 - η / 4)) * (1 + ∑ s ∈ Finset.Icc 1 r, rhoCoeff X μ (2 ^ s)) := by
      have h1 : (1 - η / 4) *
          ∑ i ∈ Finset.Icc k₀ r, rhoCoeff X μ (2 ^ intPart ((1 - η / 4) * (i : ℝ))) ≤
          1 + ∑ s ∈ Finset.Icc 1 r, rhoCoeff X μ (2 ^ s) := habel.trans (by linarith)
      rw [one_div]
      exact (le_inv_mul_iff₀ h1m4_pos).mpr h1
    rw [hlog_eq]
    calc
      2 * ∑ i ∈ Finset.Icc k₀ r, (-Real.log (1 - rhoCoeff X μ (twoStar ellUnder i)))
          ≤ 2 * ((1 / (1 - η / 4)) *
              ((1 / (1 - η / 4)) * (1 + ∑ s ∈ Finset.Icc 1 r, rhoCoeff X μ (2 ^ s)))) :=
            mul_le_mul_of_nonneg_left
              (hsum1.trans (mul_le_mul_of_nonneg_left hsum2 (by positivity))) (by norm_num)
      _ = 2 / (1 - η / 4) ^ 2 +
            (2 / (1 - η / 4) ^ 2) * ∑ s ∈ Finset.Icc 1 r, rhoCoeff X μ (2 ^ s) := by
          field_simp [h1m4_pos.ne']
  obtain ⟨hArg_sub, hArg_top⟩ := truncArg_ge_rpow_half_sub hX (δ := 1 / 2) (by norm_num)
    (ε₁ := 1 / 4) (ε₂ := 1 / 2) hc₂_pos (by norm_num) (by norm_num) (fun m _ ↦ qZero_pos m)
    qZero_isSlowlyVarying hrho_lt1 (θ := η / 16) (by positivity) (by linarith)
  obtain ⟨c₀, hc₀_pos, hrate⟩ := hg_rate
  obtain ⟨N_rate, hN_rate⟩ := eventually_atTop.mp hrate
  let m : ℕ → ℕ := fun n ↦ Nat.floor (truncArg X μ ellUnder k₀ (1 / 2) n ^ 2)
  have hm_top : Tendsto m atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
      ((tendsto_atTop.mp hArg_top) (Real.sqrt ((b : ℝ) + 1)))
    refine ⟨N₁, fun n hn ↦ ?_⟩
    have hbn : Real.sqrt ((b : ℝ) + 1) ≤ truncArg X μ ellUnder k₀ (1 / 2) n := hN₁ n hn
    have hsq : (b : ℝ) + 1 ≤ truncArg X μ ellUnder k₀ (1 / 2) n ^ 2 := by
      calc
        (b : ℝ) + 1 = Real.sqrt ((b : ℝ) + 1) ^ 2 := (Real.sq_sqrt (by positivity)).symm
        _ ≤ truncArg X μ ellUnder k₀ (1 / 2) n ^ 2 :=
              pow_le_pow_left₀ (Real.sqrt_nonneg _) hbn 2
    have hm_gt : (b : ℝ) < (m n : ℝ) := by
      have := Nat.sub_one_lt_floor (truncArg X μ ellUnder k₀ (1 / 2) n ^ 2)
      dsimp only [m]
      linarith
    exact_mod_cast hm_gt.le
  have hn_exp_top : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 - η / 8)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith : 0 < 1 - η / 8)).comp tendsto_natCast_atTop_atTop
  let C_shift : ℝ := Real.exp (-(2 / (1 - η / 4) ^ 2))
  have hCshift_pos : 0 < C_shift := Real.exp_pos _
  have hmain_rate : ∃ c₀' : ℝ, 0 < c₀' ∧ ∀ᶠ n : ℕ in atTop,
      c₀' * hD X μ ellUnder k₀ n ≤ g (truncArg X μ ellUnder k₀ (1 / 2) n) := by
    refine ⟨c₀ * C_shift, mul_pos hc₀_pos hCshift_pos, ?_⟩
    filter_upwards [eventually_ge_atTop 4, hArg_sub,
      (tendsto_atTop.mp hn_exp_top) 4,
      (tendsto_atTop.mp tendsto_log2_natCast_atTop) (16 / η),
      (tendsto_atTop.mp hm_top) N_rate] with n hn4 hsub hpow4 hlog2_big hm_big
    have hn1 : 1 ≤ n := by omega
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hbn_pos : 0 < truncArg X μ ellUnder k₀ (1 / 2) n :=
      truncArg_pos X μ ellUnder k₀ (1 / 2) hn1
    have hbn_le_sqrt : truncArg X μ ellUnder k₀ (1 / 2) n ≤ (n : ℝ) ^ (1 / 2 : ℝ) :=
      truncArg_le_sqrt X μ ellUnder k₀ (by norm_num) hn1 fun i hi ↦
        hrho_lt1 i (Finset.mem_Icc.mp hi).1
    have hbn_sq_ge : (n : ℝ) ^ (1 - η / 8) ≤ truncArg X μ ellUnder k₀ (1 / 2) n ^ 2 := by
      have h1 := pow_le_pow_left₀ (by positivity) hsub 2
      rwa [← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hn_pos.le,
        show (1 / 2 - η / 16) * ((2 : ℕ) : ℝ) = 1 - η / 8 by push_cast; ring] at h1
    have hm_ge_half : (n : ℝ) ^ (1 - η / 8) / 2 ≤ (m n : ℝ) := by
      have hlt : truncArg X μ ellUnder k₀ (1 / 2) n ^ 2 - 1 < (m n : ℝ) :=
        Nat.sub_one_lt_floor _
      linarith
    have hm_ge2 : (2 : ℝ) ≤ (m n : ℝ) := by linarith
    have hm_le_n : m n ≤ n := by
      have hsq : truncArg X μ ellUnder k₀ (1 / 2) n ^ 2 ≤ (n : ℝ) := by
        calc
          truncArg X μ ellUnder k₀ (1 / 2) n ^ 2
              ≤ ((n : ℝ) ^ (1 / 2 : ℝ)) ^ 2 := pow_le_pow_left₀ hbn_pos.le hbn_le_sqrt 2
          _ = (n : ℝ) := by
                rw [← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hn_pos.le]
                norm_num
      have hfl : (m n : ℝ) ≤ (n : ℝ) :=
        (Nat.floor_le (sq_nonneg _)).trans hsq
      exact_mod_cast hfl
    set r : ℕ := intPart (log2 (n : ℝ))
    set r' : ℕ := intPart (log2 (m n : ℝ))
    have hr'_le_r : r' ≤ r := intPart_log2_mono hm_le_n
    have hr'_ge1 : 1 ≤ r' := by
      dsimp only [r']
      rw [intPart_def, Nat.le_floor_iff (log2_nonneg (by linarith))]
      exact_mod_cast log2_ge_one_of_two_le hm_ge2
    have hlog_mn_ge : (1 - η / 8) * log2 (n : ℝ) - 1 ≤ log2 (m n : ℝ) := by
      have h1 := log2_mono (by positivity : (0 : ℝ) < (n : ℝ) ^ (1 - η / 8) / 2) hm_ge_half
      rw [log2_div_pos (by positivity) two_pos, log2_rpow_pos hn_pos, log2_two_eq_one] at h1
      exact h1
    have hr'_ge_log : (1 - η / 4) * (r : ℝ) ≤ (r' : ℝ) := by
      have hlt : log2 (m n : ℝ) - 1 < (r' : ℝ) := Nat.sub_one_lt_floor _
      have hr_le : (r : ℝ) ≤ log2 (n : ℝ) := Nat.floor_le (log2_nonneg hn_ge1)
      have hmul : (1 - η / 4) * (r : ℝ) ≤ (1 - η / 4) * log2 (n : ℝ) :=
        mul_le_mul_of_nonneg_left hr_le h1m4_pos.le
      have h_eta_log : 16 ≤ η * log2 (n : ℝ) := (div_le_iff₀' hη0).mp hlog2_big
      have hgap : (1 - η / 8) * log2 (n : ℝ) - (1 - η / 4) * log2 (n : ℝ) =
          (η * log2 (n : ℝ)) / 8 := by ring
      linarith
    have hsum_ratio : (r' : ℝ) * ∑ i ∈ Finset.Icc 1 r, rhoCoeff X μ (2 ^ i) ≤
        (r : ℝ) * ∑ i ∈ Finset.Icc 1 r', rhoCoeff X μ (2 ^ i) :=
      antitone_Icc_sum_le_ratio (a := fun i ↦ rhoCoeff X μ (2 ^ i))
        (fun i _ j _ hij ↦ rhoCoeff_anti X μ (Nat.pow_le_pow_right (by norm_num) hij))
        hr'_ge1 hr'_le_r
    have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (hr'_ge1.trans hr'_le_r)
    have hsum_nn : 0 ≤ ∑ i ∈ Finset.Icc 1 r, rhoCoeff X μ (2 ^ i) :=
      Finset.sum_nonneg fun i _ ↦ rhoCoeff_nonneg X μ _
    have hsum_r_le : (1 - η / 4) * ∑ i ∈ Finset.Icc 1 r, rhoCoeff X μ (2 ^ i) ≤
        ∑ i ∈ Finset.Icc 1 r', rhoCoeff X μ (2 ^ i) := by
      have h1 : (r : ℝ) * ((1 - η / 4) * ∑ i ∈ Finset.Icc 1 r, rhoCoeff X μ (2 ^ i)) ≤
          (r : ℝ) * ∑ i ∈ Finset.Icc 1 r', rhoCoeff X μ (2 ^ i) := by
        calc
          (r : ℝ) * ((1 - η / 4) * ∑ i ∈ Finset.Icc 1 r, rhoCoeff X μ (2 ^ i))
              = ((1 - η / 4) * (r : ℝ)) * ∑ i ∈ Finset.Icc 1 r, rhoCoeff X μ (2 ^ i) := by ring
          _ ≤ (r' : ℝ) * ∑ i ∈ Finset.Icc 1 r, rhoCoeff X μ (2 ^ i) :=
                mul_le_mul_of_nonneg_right hr'_ge_log hsum_nn
          _ ≤ (r : ℝ) * ∑ i ∈ Finset.Icc 1 r', rhoCoeff X μ (2 ^ i) := hsum_ratio
      exact le_of_mul_le_mul_left h1 hr_pos
    have hsum_r_le' : ∑ i ∈ Finset.Icc 1 r, rhoCoeff X μ (2 ^ i) ≤
        (1 - η / 4)⁻¹ * ∑ i ∈ Finset.Icc 1 r', rhoCoeff X μ (2 ^ i) :=
      (le_inv_mul_iff₀ h1m4_pos).mpr (by linarith [hsum_r_le])
    have hcube : 1 - η < (1 - η / 4) ^ 3 := one_sub_quarter_cube_gt hη0 hη1
    have hsum'_nn : 0 ≤ ∑ i ∈ Finset.Icc 1 r', rhoCoeff X μ (2 ^ i) :=
      Finset.sum_nonneg fun i _ ↦ rhoCoeff_nonneg X μ _
    have hlog_hD_le : Real.log (hD X μ ellUnder k₀ n) ≤
        2 / (1 - η / 4) ^ 2 +
          2 * (∑ i ∈ Finset.Icc 1 r', rhoCoeff X μ (2 ^ i)) / (1 - η) := by
      have h1 := hhD_bound n hn1
      have h2 : (2 / (1 - η / 4) ^ 2) * ∑ i ∈ Finset.Icc 1 r, rhoCoeff X μ (2 ^ i) ≤
          (2 / (1 - η / 4) ^ 3) * ∑ i ∈ Finset.Icc 1 r', rhoCoeff X μ (2 ^ i) := by
        have hmul := mul_le_mul_of_nonneg_left hsum_r_le' (by positivity : 0 ≤ 2 / (1 - η / 4) ^ 2)
        refine hmul.trans_eq ?_
        field_simp [h1m4_pos.ne']
      have h3 : 2 / (1 - η / 4) ^ 3 ≤ 2 / (1 - η) :=
        div_le_div_of_nonneg_left (by norm_num) (by linarith) hcube.le
      have h4 : (2 / (1 - η / 4) ^ 3) * ∑ i ∈ Finset.Icc 1 r', rhoCoeff X μ (2 ^ i) ≤
          2 * (∑ i ∈ Finset.Icc 1 r', rhoCoeff X μ (2 ^ i)) / (1 - η) := by
        calc
          (2 / (1 - η / 4) ^ 3) * ∑ i ∈ Finset.Icc 1 r', rhoCoeff X μ (2 ^ i)
              ≤ (2 / (1 - η)) * ∑ i ∈ Finset.Icc 1 r', rhoCoeff X μ (2 ^ i) :=
                mul_le_mul_of_nonneg_right h3 hsum'_nn
          _ = 2 * (∑ i ∈ Finset.Icc 1 r', rhoCoeff X μ (2 ^ i)) / (1 - η) := by ring
      linarith
    have hhD_exp : C_shift * hD X μ ellUnder k₀ n ≤
        Real.exp (2 * (∑ i ∈ Finset.Icc 1 r', rhoCoeff X μ (2 ^ i)) / (1 - η)) := by
      have hhD_pos : 0 < hD X μ ellUnder k₀ n := by rw [hD_def]; exact Real.exp_pos _
      rw [← Real.exp_log hhD_pos]
      dsimp only [C_shift]
      rw [← Real.exp_add, Real.exp_le_exp]
      linarith
    have hmn_sqrt_le : (m n : ℝ) ^ (1 / 2 : ℝ) ≤ truncArg X μ ellUnder k₀ (1 / 2) n := by
      have hm_le : (m n : ℝ) ≤ truncArg X μ ellUnder k₀ (1 / 2) n ^ 2 :=
        Nat.floor_le (sq_nonneg _)
      have h1 := Real.rpow_le_rpow (Nat.cast_nonneg _) hm_le (by norm_num : (0 : ℝ) ≤ 1 / 2)
      refine h1.trans_eq ?_
      rw [← Real.rpow_natCast (truncArg X μ ellUnder k₀ (1 / 2) n),
        ← Real.rpow_mul hbn_pos.le]
      norm_num
    have hg_mono_step : g ((m n : ℝ) ^ (1 / 2 : ℝ)) ≤ g (truncArg X μ ellUnder k₀ (1 / 2) n) :=
      hg_mono (Real.rpow_nonneg (Nat.cast_nonneg _) _) hbn_pos.le hmn_sqrt_le
    have hg_rate_step := hN_rate (m n) hm_big
    calc
      (c₀ * C_shift) * hD X μ ellUnder k₀ n
          = c₀ * (C_shift * hD X μ ellUnder k₀ n) := by ring
      _ ≤ c₀ * Real.exp (2 * (∑ i ∈ Finset.Icc 1 r', rhoCoeff X μ (2 ^ i)) / (1 - η)) :=
            mul_le_mul_of_nonneg_left hhD_exp hc₀_pos.le
      _ ≤ g ((m n : ℝ) ^ (1 / 2 : ℝ)) := hg_rate_step
      _ ≤ g (truncArg X μ ellUnder k₀ (1 / 2) n) := hg_mono_step
  exact thm_main1 hX (by norm_num : (0 : ℝ) < 1 / 2) hg_nonneg hg_mono hg_int
    (by norm_num) (by norm_num) (by norm_num) hc₂_pos hunder
    (fun _ hm _ hn hmn ↦ qZero_anti hmn) qZero_isSlowlyVarying qZero_sqrt_summable
    hrho_lt1 hmain_rate hZ

/-- Ibragimov's variance slow-variation theorem (`\label{thm:Ibragimov}`, part 1 in
`arXiv:2609.04638v1`): under `\label{condition:Ibragimov}`, the function
$h(x) = \sigma_{\lfloor x \rfloor_+}^2 / x$ is slowly varying at $+\infty$. -/
theorem thm_Ibragimov_slowlyVarying {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hX : IbragimovCondition X μ) :
    Asymptotics.IsSlowlyVarying (fun x : ℝ ↦ sigma X μ ⌊x⌋₊ ^ 2 / x) := by
  simpa only [sq_sigma] using
    ibragimov_isSlowlyVarying_variance_div hX.measurable hX.stationary hX.memLp_two
      hX.isRhoMixing hX.variance_tendsto_atTop

/-- Ibragimov's central limit theorem (`\label{thm:Ibragimov}`, part 2 in `arXiv:2609.04638v1`):
under `\label{condition:Ibragimov}`, if either $\mathbb{E}|X_0|^{2 + \delta} < \infty$ for some
$\delta > 0$ or $\sum_{i = 0}^\infty \rho(2^i) < \infty$, then
$S_n / \sigma_n \xrightarrow{d} \mathcal{N}(0, 1)$ as $n \to \infty$. -/
theorem thm_Ibragimov {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hX : IbragimovCondition X μ)
    (hcond : (∃ δ : ℝ, 0 < δ ∧ Integrable (fun ω ↦ |X 0 ω| ^ (2 + δ)) μ) ∨
      Summable (fun i : ℕ ↦ rhoCoeff X μ (2 ^ i)))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun n : ℕ ↦ fun ω ↦ partialSum X n ω / partialSumStd X μ n) atTop Z (fun _ ↦ μ) P' := by
  rcases hcond with ⟨δ, hδ0, hmom⟩ | hsum
  · let g : ℝ → ℝ := fun x ↦ (max x 0) ^ δ
    have hg_nonneg : ∀ x : ℝ, 0 ≤ x → 0 ≤ g x := fun x _ ↦
      Real.rpow_nonneg (le_max_right x 0) δ
    have hg_mono : MonotoneOn g (Set.Ici 0) := fun x _ y _ hxy ↦
      Real.rpow_le_rpow (le_max_right x 0) (max_le_max_right 0 hxy) hδ0.le
    have hg_int : Integrable (fun ω ↦ X 0 ω ^ 2 * g |X 0 ω|) μ := by
      have heq : (fun ω ↦ |X 0 ω| ^ (2 + δ)) = fun ω ↦ X 0 ω ^ 2 * g |X 0 ω| := by
        ext ω
        have hmax : max |X 0 ω| 0 = |X 0 ω| := max_eq_left (abs_nonneg _)
        dsimp only [g]
        rw [hmax, ← sq_abs (X 0 ω)]
        rcases eq_or_lt_of_le (abs_nonneg (X 0 ω)) with h0 | hpos
        · rw [← h0, Real.zero_rpow (by linarith : (2 : ℝ) + δ ≠ 0),
            Real.zero_rpow hδ0.ne', mul_zero]
        · rw [← Real.rpow_natCast |X 0 ω| 2, ← Real.rpow_add hpos]
          norm_cast
      rwa [← heq]
    have h2_top : Tendsto (fun i : ℕ ↦ 2 ^ i) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
    have hrho_2_0 : Tendsto (fun i : ℕ ↦ rhoCoeff X μ (2 ^ i)) atTop (𝓝 0) :=
      hX.rho_tendsto_zero.comp h2_top
    have hces := cesaro_exp_eventually_le_rpow (fun i ↦ rhoCoeff_nonneg X μ (2 ^ i)) hrho_2_0
      (C := 4) (by norm_num) (η := δ / 2) (by positivity)
    have hg_rate : ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ᶠ n : ℕ in atTop,
        c₀ * Real.exp
          (2 * (∑ i ∈ Finset.Icc 1 (intPart (log2 (n : ℝ))), rhoCoeff X μ (2 ^ i)) /
            (1 - 1 / 2)) ≤
          g ((n : ℝ) ^ (1 / 2 : ℝ)) := by
      refine ⟨1, one_pos, ?_⟩
      filter_upwards [eventually_ge_atTop 1, hces] with n hn hle
      have hn_nn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
      have hexp_eq : 2 * (∑ i ∈ Finset.Icc 1 (intPart (log2 (n : ℝ))), rhoCoeff X μ (2 ^ i)) /
          (1 - (1 / 2 : ℝ)) =
          4 * ∑ i ∈ Finset.Icc 1 (intPart (log2 (n : ℝ))), rhoCoeff X μ (2 ^ i) := by ring
      have hg_eq : g ((n : ℝ) ^ (1 / 2 : ℝ)) = (n : ℝ) ^ (δ / 2) := by
        dsimp only [g]
        rw [max_eq_left (Real.rpow_nonneg hn_nn _), ← Real.rpow_mul hn_nn]
        congr 1; ring
      rw [one_mul, hexp_eq, hg_eq]
      exact hle
    exact peligrad_1987_clt_thm hX hg_nonneg hg_mono hg_int (by norm_num) (by norm_num) hg_rate hZ
  · exact tendstoInDistribution_of_summable_dyadic_rho hX hsum hZ

end Papers.arxiv_2609_04638
